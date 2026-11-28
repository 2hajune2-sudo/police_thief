#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
경찰과 도둑 - 멀티플레이 중계 서버 + 네트워크 클라이언트 (표준 라이브러리만 사용)

[서버 실행]   python police_thief_net.py            (기본 포트 7777)
              python police_thief_net.py --port 9000
[구조]        방장이 게임을 실제로 계산하고, 참가자는 입력을 보내고 화면 상태를 받습니다.
              서버는 방 코드로 방장과 참가자를 연결해 메시지만 전달합니다.
[접속]        게임 안 '멀티플레이' 메뉴에서 서버 주소(IP:포트)를 입력하세요.
              - 같은 와이파이/LAN: 방장이 '이 PC를 서버로 사용'을 체크하면 별도 서버가 필요 없습니다.
              - 인터넷: 공개 IP가 있는 PC에서 이 파일을 실행하고 포트(7777)를 열어두세요.
"""
import json
import queue
import random
import socket
import struct
import sys
import threading
import zlib

DEFAULT_PORT = 7777
CODE_CHARS = "ABCDEFGHJKLMNPQRSTUVWXYZ23456789"   # 헷갈리는 0/O/1/I 제외
MAX_PEERS = 15


def pack(obj):
    data = json.dumps(obj, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    flag = 0
    if len(data) > 400:
        z = zlib.compress(data, 1)
        if len(z) < len(data):
            data, flag = z, 1
    return struct.pack(">IB", len(data), flag) + data


def read_exact(sock, n):
    buf = bytearray()
    while len(buf) < n:
        chunk = sock.recv(n - len(buf))
        if not chunk:
            raise ConnectionError("closed")
        buf.extend(chunk)
    return bytes(buf)


def read_frame(sock):
    n, flag = struct.unpack(">IB", read_exact(sock, 5))
    if n > 8_000_000:
        raise ValueError("frame too large")
    data = read_exact(sock, n)
    if flag:
        data = zlib.decompress(data)
    return json.loads(data.decode("utf-8"))


def local_ip():
    """같은 네트워크의 다른 기기가 접속할 때 쓸 이 PC의 IP를 추정."""
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except OSError:
        return "127.0.0.1"


def parse_addr(addr, default_port=DEFAULT_PORT):
    addr = (addr or "").strip()
    if not addr:
        return "127.0.0.1", default_port
    if ":" in addr:
        host, _, port = addr.rpartition(":")
        try:
            return host or "127.0.0.1", int(port)
        except ValueError:
            return host or "127.0.0.1", default_port
    return addr, default_port


# ----------------------------------------------------------------------------
# 서버(중계)
# ----------------------------------------------------------------------------
def close_socket(sock):
    """다른 스레드가 recv 로 대기 중이어도 확실히 끊기도록 shutdown 후 close."""
    try:
        sock.shutdown(socket.SHUT_RDWR)
    except OSError:
        pass
    try:
        sock.close()
    except OSError:
        pass


class Conn:
    def __init__(self, sock):
        self.sock = sock
        self.lock = threading.Lock()

    def send(self, obj):
        try:
            with self.lock:
                self.sock.sendall(pack(obj))
            return True
        except OSError:
            return False


class Relay:
    def __init__(self, host="0.0.0.0", port=DEFAULT_PORT):
        self.host, self.port = host, port
        self.lock = threading.RLock()
        self.rooms = {}
        self.srv = None
        self.running = False

    def start(self):
        self.srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        self.srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.srv.bind((self.host, self.port))
        self.port = self.srv.getsockname()[1]
        self.srv.listen(32)
        self.running = True
        threading.Thread(target=self._accept_loop, daemon=True).start()
        return self.port

    def stop(self):
        self.running = False
        try:
            self.srv.close()
        except OSError:
            pass
        with self.lock:
            for room in list(self.rooms.values()):
                for c in room["peers"].values():
                    c.send({"t": "room_closed"})
                for c in [room["host"]] + list(room["peers"].values()):
                    close_socket(c.sock)
            self.rooms.clear()

    def _accept_loop(self):
        while self.running:
            try:
                sock, _ = self.srv.accept()
            except OSError:
                break
            sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            threading.Thread(target=self._serve, args=(Conn(sock),), daemon=True).start()

    def _new_code(self):
        while True:
            code = "".join(random.choice(CODE_CHARS) for _ in range(random.choice((5, 6))))
            if code not in self.rooms:
                return code

    def _serve(self, conn):
        room, pid, is_host = None, None, False
        try:
            while True:
                msg = read_frame(conn.sock)
                t = msg.get("t")
                if t == "create" and room is None:
                    with self.lock:
                        code = self._new_code()
                        room = {"code": code, "host": conn, "peers": {}, "next": 1, "locked": False}
                        self.rooms[code] = room
                    is_host, pid = True, 0
                    conn.send({"t": "created", "code": code, "pid": 0})
                elif t == "join" and room is None:
                    code = str(msg.get("code", "")).upper().strip()
                    err = None
                    with self.lock:
                        r = self.rooms.get(code)
                        if r is None:
                            err = "방 코드를 찾을 수 없습니다"
                        elif r["locked"]:
                            err = "이미 게임이 시작된 방입니다"
                        elif len(r["peers"]) >= MAX_PEERS:
                            err = "방이 가득 찼습니다"
                        else:
                            pid = r["next"]
                            r["next"] += 1
                            r["peers"][pid] = conn
                            room = r
                    if err:
                        conn.send({"t": "error", "msg": err})
                        continue
                    conn.send({"t": "joined", "code": code, "pid": pid})
                    room["host"].send({"t": "peer_join", "pid": pid, "name": str(msg.get("name", ""))[:12]})
                elif t == "up" and room and not is_host:
                    room["host"].send({"t": "from", "pid": pid, "d": msg.get("d")})
                elif t == "down" and room and is_host:
                    to = msg.get("to")
                    with self.lock:
                        targets = list(room["peers"].values()) if to == "all" else \
                            [room["peers"][to]] if to in room["peers"] else []
                    for c in targets:
                        c.send({"t": "msg", "d": msg.get("d")})
                elif t == "lock" and room and is_host:
                    room["locked"] = bool(msg.get("v"))
        except (OSError, ValueError, ConnectionError, zlib.error, json.JSONDecodeError):
            pass
        finally:
            if room is not None:
                with self.lock:
                    if is_host:
                        self.rooms.pop(room["code"], None)
                        peers = list(room["peers"].values())
                    else:
                        room["peers"].pop(pid, None)
                        peers = []
                if is_host:
                    for c in peers:
                        c.send({"t": "room_closed"})
                        close_socket(c.sock)
                else:
                    room["host"].send({"t": "peer_leave", "pid": pid})
            close_socket(conn.sock)


# ----------------------------------------------------------------------------
# 클라이언트(게임 쪽): 백그라운드 스레드가 받은 메시지를 큐에 쌓고, 게임 루프가 poll()로 꺼낸다
# ----------------------------------------------------------------------------
class NetClient:
    def __init__(self):
        self.q = queue.Queue()
        self.sock = None
        self.lock = threading.Lock()
        self.alive = False

    def connect(self, addr, timeout=4.0):
        host, port = parse_addr(addr)
        self.sock = socket.create_connection((host, port), timeout=timeout)
        self.sock.settimeout(None)
        self.sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        self.alive = True
        threading.Thread(target=self._reader, daemon=True).start()

    def _reader(self):
        try:
            while self.alive:
                self.q.put(read_frame(self.sock))
        except (OSError, ValueError, ConnectionError, zlib.error, json.JSONDecodeError):
            pass
        finally:
            self.alive = False
            self.q.put({"t": "closed"})

    def send(self, obj):
        if not self.alive:
            return False
        try:
            with self.lock:
                self.sock.sendall(pack(obj))
            return True
        except OSError:
            self.alive = False
            return False

    def wait(self, timeout=4.0):
        try:
            return self.q.get(timeout=timeout)
        except queue.Empty:
            return None

    def poll(self):
        out = []
        while True:
            try:
                out.append(self.q.get_nowait())
            except queue.Empty:
                return out

    def close(self):
        self.alive = False
        if self.sock is not None:
            close_socket(self.sock)


def main():
    port = DEFAULT_PORT
    if "--port" in sys.argv:
        port = int(sys.argv[sys.argv.index("--port") + 1])
    relay = Relay(port=port)
    relay.start()
    print(f"[경찰과 도둑 서버] 포트 {relay.port} 에서 대기 중")
    print(f"  같은 네트워크 기기는 서버 주소에  {local_ip()}:{relay.port}  를 입력하세요.")
    print("  인터넷으로 접속하려면 공유기에서 이 포트를 이 PC로 포트포워딩하세요. 종료: Ctrl+C")
    try:
        while True:
            threading.Event().wait(3600)
    except KeyboardInterrupt:
        relay.stop()


if __name__ == "__main__":
    main()
