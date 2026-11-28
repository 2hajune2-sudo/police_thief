#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
경찰과 도둑 (Police & Thief)  -  솔로 플레이 + AI 대체 버전 (개선판)
실행:  pip install pygame   ->   python police_thief.py

변경 요약
 - 효과음/배경음: 외부 파일 없이 코드로 합성 (sounds/*.wav 가 있으면 그 파일이 우선)
 - 최적화: 시야 부채꼴 캐싱·단일 레이어, 반투명 화면 재사용, 미니맵 캐싱, 도주 AI 계산 주기 축소
 - 버그 수정: 경찰 CCTV 상호작용 누락, 탈출 중 체포/이탈 시 탈출 상태가 남던 문제, 미니맵 비율 왜곡
 - 밸런스: AI 도둑이 미션/탈출을 수행, 양쪽 역할에 같은 승리 조건 적용, 상수는 BALANCE 블록에 모음
"""
import os
import sys
import math
import random
import heapq
import array
import json
import time
from collections import defaultdict

import pygame

try:
    import police_thief_net as pnet      # 멀티플레이(같은 폴더에 있어야 함)
except ImportError:
    pnet = None

# ----------------------------------------------------------------------------
# 상수
# ----------------------------------------------------------------------------
W, H = 1280, 720
FPS = 60
WORLD_W, WORLD_H = 4320, 3375
BW, BH = 720, 675            # 블록 크기
COLS, ROWS = 6, 5
MARGIN = 130                 # 블록 가장자리 도로 반폭
CELL = 40                    # 길찾기 격자
MINI_W, MINI_H = 240, 188    # 월드 비율(4320:3375)에 맞춘 미니맵
BIG_W, BIG_H = 768, 600

# ---- 밸런스 노브 (승률이 치우치면 여기만 조절하세요) -----------------------
ROUND_TIME = 900             # 라운드 제한시간(초)
THIEF_SPEED = 200.0
POLICE_SPEED = 196.0         # (원래 238 -> 시뮬레이션으로 검증한 값)
HEAD_START = 40.0            # 경찰 출동 지연 (원래 18) - 이 동안 CCTV 감시만 가능, 도둑은 미션 불가
POLICE_FOV = math.radians(115)
POLICE_SIGHT = 320           # 경찰 기본 시야 거리 (원래 360)
CATCH_RADIUS = 31            # 체포 판정 거리
FLEE_TRIGGER = 430           # AI 도둑이 경찰을 의식하기 시작하는 거리
LOOT_TIME = 2.5
KEY1_TIME = 4.0
KEY2_TIME = 1.8
CATCH_XP = 40
LEVEL_XP = [0, 60, 180]
CAN_RESPAWN = 70.0
GATE_OPEN_TIME = 8.0
HELI_TIME, BOAT_TIME = 6.0, 5.0
SPOT_MEMORY = 0.5            # 한 번 발각된 도둑은 시야를 벗어나도 이 시간(초) 동안 계속 보임
LOCKPICK_OPEN_CHANCE = 0.035 # 락픽 1회 사용 시 감옥문이 즉시 열릴 확률 (3.5%)
LOCKPICK_KEEP_CHANCE = 0.90  # 체포돼도 락픽이 압수되지 않을 확률 (개당)
LOCKPICK_COOLDOWN = 1.0      # 락픽 연속 시도 간격(초)
ALERT_COUNT = 1              # 금고 발각/탈출 신호에 출동하는 경찰 수 (가까운 순)
ALERT_TTL = 25.0             # 금고 발각/탈출 신호를 받은 경찰이 현장으로 향하는 최대 시간(초)
ESCAPE_WIN_FRACTION = 0.5    # 이 비율(올림) 이상의 도둑이 탈출하면 도둑 승리
CCTV_VIEW = (860, 500)       # CCTV 한 대가 비추는 범위
CCTV_SLOW_AFTER = 5.0        # 감시 화면에 이 시간(초) 이상 노출되면 둔화
CCTV_SLOW_FACTOR = 0.55      # 둔화 이동속도 배율
CCTV_SLOW_TIME = 2.0         # 둔화 지속(초)
CCTV_COOLDOWN = 6.0          # 둔화 후 재노출 면역 시간(초)
AI_WORK_START = 45           # AI 도둑 미션 착수 시작(초)
AI_WORK_STAGGER = 10

# 자원 -------------------------------------------------------------------
RES = ["plastic", "can", "sand", "flour", "bottle", "tape", "cloth", "rubber", "lighter"]
RES_KR = {"plastic": "플라스틱", "can": "알루미늄 캔", "sand": "모래", "flour": "밀가루",
          "bottle": "유리병", "tape": "테이프", "cloth": "헝겊", "rubber": "고무", "lighter": "라이터"}
RES_COL = {"plastic": (90, 190, 235), "can": (200, 205, 215), "sand": (222, 196, 130),
           "flour": (245, 240, 230), "bottle": (90, 210, 150), "tape": (235, 200, 70),
           "cloth": (200, 120, 170), "rubber": (120, 120, 130), "lighter": (240, 130, 60)}
LOOT_WEIGHT = {"plastic": 16, "can": 13, "sand": 16, "flour": 10, "bottle": 11,
               "tape": 10, "cloth": 11, "rubber": 8, "lighter": 11}

# 조합 아이템 --------------------------------------------------------------
ITEM_KR = {"key1": "급조 열쇠", "key2": "개량 열쇠", "smoke1": "연막탄", "smoke2": "개조 연막탄",
           "trap": "접착 함정", "molotov": "화염병", "boots": "고무 부츠", "shield": "알루미늄 방패",
           "flare": "신호탄", "passport": "가짜 여권", "lockpick": "락픽"}
ITEM_COL = {"key1": (230, 200, 90), "key2": (255, 225, 80), "smoke1": (170, 175, 190),
            "smoke2": (130, 140, 190), "trap": (235, 200, 70), "molotov": (240, 110, 50),
            "boots": (150, 150, 160), "shield": (190, 200, 215), "flare": (255, 100, 90), "passport": (160, 110, 210),
            "lockpick": (120, 220, 200)}
CRAFTED = list(ITEM_KR.keys())
EVIDENCE_XP = {"key1": 15, "key2": 40, "smoke1": 15, "smoke2": 35, "trap": 10,
               "molotov": 20, "boots": 25, "shield": 15, "flare": 20, "passport": 45, "lockpick": 10}
RECIPES = [
    ("key1", "1회용. 감옥문을 연다 (4.0초 소요)", {"plastic": 2, "lighter": 1, "sand": 1}),
    ("key2", "급조 열쇠 업그레이드. 무한 사용, 1.8초 만에 개방", {"key1": 1, "cloth": 1, "can": 2}),
    ("smoke1", "사용 시 6초간 은신 + 이동속도 +30%", {"sand": 2, "cloth": 1}),
    ("smoke2", "연막탄 개조. 11초 은신 + 이속 +50%, 연기 속 경찰 둔화", {"smoke1": 1, "flour": 1, "sand": 1}),
    ("trap", "바닥에 설치. 밟은 경찰을 3초간 붙잡아 둠", {"tape": 2, "plastic": 1}),
    ("molotov", "던져서 6초간 불길 지대. 닿은 경찰 기절", {"bottle": 1, "cloth": 1, "lighter": 1}),
    ("boots", "패시브. 이동속도 +8% (체포 시 압수)", {"rubber": 2, "tape": 1, "plastic": 1}),
    ("shield", "패시브. 체포를 1회 막아준다", {"can": 3, "tape": 1}),
    ("flare", "헬기 탈출용. 탈출 중 위치가 계속 발각됨", {"lighter": 1, "tape": 2, "can": 1}),
    ("passport", "배 탈출용. 맵 끝 항구에서 필요", {"flour": 2, "tape": 2, "plastic": 1}),
    ("lockpick", f"2개 제작. 수감 중 사용 {LOCKPICK_OPEN_CHANCE * 100:.1f}%로 개방, 압수 {int(LOCKPICK_KEEP_CHANCE * 100)}% 면제",
     {"can": 1, "cloth": 1}),
]
CRAFT_YIELD = {"lockpick": 2}
AIM_RANGE = {"bottle": 440, "sand": 300, "flour": 340, "molotov": 380}     # 자동 조준 사거리
AIM_SPEED = {"bottle": 780, "sand": 680, "flour": 520, "molotov": 520}
RECIPE_MAP = {r[0]: r for r in RECIPES}
HOTBAR = ["key1", "key2", "lockpick", "flare", "passport", "bottle", "sand", "flour", "can", "smoke1", "smoke2", "molotov", "trap"]
HOTBAR_DESC = {"key1": "감옥문 근처에서 E 길게: 1회용 개방", "key2": "감옥문 근처에서 E 길게: 무한 개방",
               "flare": "헬기 탈출에 사용", "passport": "배 탈출에 사용",
               "lockpick": f"수감 중 Space/클릭: {LOCKPICK_OPEN_CHANCE * 100:.1f}%로 감옥문 개방",
               "bottle": "자동 조준: 가까운 경찰에게 던져 기절 3초",
               "sand": "자동 조준: 경찰 실명 3초", "flour": "자동 조준: 가루 구름 둔화",
               "can": "던져 소음 유인", "smoke1": "은신+가속", "smoke2": "강한 은신+가속",
               "molotov": "자동 조준: 화염 지대", "trap": "함정 설치"}

# 도둑 미션과 탈출
MISSION_KR = {"vault": "금고 털이", "museum": "미술관", "jewelry": "금은방", "house": "빈집 귀중품"}
MISSION_INFO = {
    "vault": ("hard", 28.0, "오래 걸리는 금고. 20% 진행마다 위치가 발각됩니다."),
    "museum": ("hard", 18.0, "무거운 미술품을 훔쳐 헬기나 배에 내려놓으세요."),
    "jewelry": ("easy", 9.0, "금고 하위 호환. 빠르게 털 수 있습니다."),
    "house": ("easy", 7.0, "빈집에서 귀중품을 챙깁니다."),
}
ESCAPE_INFO = {"heli": ("헬기", "flare", "신호탄 필요. 탈출 중 위치가 계속 발각됩니다."),
               "boat": ("배", "passport", "가짜 여권 필요. 맵 끝 CCTV가 감시합니다.")}

# 경찰 특수 능력 (3레벨) ---------------------------------------------------
ABILITY_KR = {"drone": "드론 설치", "taser": "원거리 전기충격총", "spike": "스파이크 스트립"}
ABILITY_DESC = {"drone": "내 위치에 드론 소환. 20초간 반경 380 안의 도둑을 은신 포함 전부 노출 (쿨 26초)",
                "taser": "직선으로 발사, 맞은 도둑 2.5초 기절 (쿨 7초)",
                "spike": "설치 지점을 지나는 도둑을 3.5초 크게 둔화 (쿨 10초)"}
ABILITY_CD = {"drone": 26.0, "taser": 7.0, "spike": 10.0}

# 색
C_ROAD = (52, 57, 64)
C_WALK = (84, 90, 98)
C_GRASS = (58, 100, 70)
C_POLICE = (70, 125, 240)
C_THIEF = (240, 112, 72)


# ----------------------------------------------------------------------------
# 유틸
# ----------------------------------------------------------------------------
def dist(ax, ay, bx, by):
    return math.hypot(ax - bx, ay - by)


def clamp(v, lo, hi):
    return lo if v < lo else hi if v > hi else v


_font_path = None
_font_cache = {}
_text_cache = {}


def find_font():
    global _font_path
    if _font_path is not None:
        return _font_path or None
    here = os.path.dirname(os.path.abspath(__file__))
    for name in ("NanumGothic.ttf", "NanumGothicBold.ttf"):
        p = os.path.join(here, "fonts", name)
        if os.path.exists(p):
            _font_path = p
            return p
    for name in ("malgungothic", "applegothic", "nanumgothic", "notosanscjkkr", "notosanscjk",
                 "notosanskr", "nanumbarungothic", "gulim", "droidsansfallback"):
        p = pygame.font.match_font(name)
        if p:
            _font_path = p
            return p
    _font_path = ""
    return None


def font(size, bold=False):
    key = (size, bold)
    if key not in _font_cache:
        p = find_font()
        if p and bold:
            bp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "fonts", "NanumGothicBold.ttf")
            if os.path.exists(bp):
                p = bp
        _font_cache[key] = pygame.font.Font(p, size) if p else pygame.font.Font(None, size + 4)
    return _font_cache[key]


def text(surf, s, size, color, pos, anchor="topleft", bold=False, shadow=True):
    key = (s, size, color, bold)
    img = _text_cache.get(key)
    if img is None:
        if len(_text_cache) > 900:
            _text_cache.clear()
        img = font(size, bold).render(s, True, color)
        _text_cache[key] = img
    r = img.get_rect()
    setattr(r, anchor, pos)
    if shadow:
        sk = (s, size, (0, 0, 0), bold)
        sh = _text_cache.get(sk)
        if sh is None:
            sh = font(size, bold).render(s, True, (0, 0, 0))
            _text_cache[sk] = sh
        surf.blit(sh, (r.x + 1, r.y + 1))
    surf.blit(img, r)
    return r


def rrect(surf, color, rect, radius=8, width=0):
    pygame.draw.rect(surf, color, rect, width, border_radius=radius)


def rect_at(x, y, h=14):
    return pygame.Rect(int(x) - h, int(y) - h, h * 2, h * 2)


def wrap_text(body, n):
    lines, cur = [], ""
    for ch in body:
        cur += ch
        if len(cur) >= n:
            lines.append(cur)
            cur = ""
    if cur:
        lines.append(cur)
    return lines


# ----------------------------------------------------------------------------
# 사운드 합성 (외부 파일 불필요)
# ----------------------------------------------------------------------------
SR = 22050


def synth(freq, dur, kind="sine", vol=0.5, decay=3.0, slide=0.0, noise=0.0, vib=0.0):
    """단순 신스. slide = 지속 시간 동안 변하는 주파수(Hz)."""
    n = max(1, int(SR * dur))
    out = [0.0] * n
    ph = 0.0
    tau = math.tau
    rnd = random.uniform
    for i in range(n):
        u = i / n
        f = freq + slide * u
        if vib:
            f *= 1 + 0.04 * math.sin(i / SR * vib * tau)
        ph += tau * f / SR
        if kind == "sine":
            s = math.sin(ph)
        elif kind == "square":
            s = 1.0 if math.sin(ph) >= 0 else -1.0
        elif kind == "saw":
            s = ((ph / tau) % 1.0) * 2 - 1
        elif kind == "tri":
            s = 4 * abs((ph / tau) % 1.0 - 0.5) - 1
        else:
            s = rnd(-1, 1)
        if noise:
            s = s * (1 - noise) + rnd(-1, 1) * noise
        env = math.exp(-decay * u) * min(1.0, i / (SR * 0.004))
        out[i] = s * env * vol
    return out


def lowpass(samples, a):
    y = 0.0
    out = []
    for x in samples:
        y += a * (x - y)
        out.append(y)
    return out


def mix(parts):
    total = max(int(d * SR) + len(s) for d, s in parts)
    buf = [0.0] * total
    for d, s in parts:
        o = int(d * SR)
        for i, v in enumerate(s):
            buf[o + i] += v
    return buf


def to_sound(samples, channels=1):
    arr = array.array("h")
    for v in samples:
        iv = int(clamp(v, -1.0, 1.0) * 32000)
        arr.append(iv)
        if channels == 2:
            arr.append(iv)
    return pygame.mixer.Sound(buffer=arr.tobytes())


def arpeggio(notes, step, kind="tri", vol=0.35, dur=0.16, decay=3.0):
    return mix([(i * step, synth(f, dur, kind, vol, decay)) for i, f in enumerate(notes)])


def build_sound_samples():
    S = {}
    S["loot"] = mix([(0, synth(520, 0.07, "square", 0.22, 3)), (0.07, synth(780, 0.1, "square", 0.22, 4))])
    S["craft"] = arpeggio((392, 494, 587, 784), 0.07)
    S["alert"] = mix([(k * 0.14, synth(880 if k % 2 == 0 else 660, 0.12, "square", 0.2, 1.5)) for k in range(4)])
    S["catch"] = mix([(0, synth(200, 0.35, "saw", 0.4, 3, slide=-130)), (0, synth(1, 0.2, "noise", 0.35, 6))])
    S["escape"] = arpeggio((523, 659, 784, 1047, 1319), 0.09, "tri", 0.4, 0.3, 2.0)
    S["lose"] = arpeggio((392, 330, 262, 196), 0.18, "saw", 0.28, 0.35, 2.2)
    S["cctv"] = mix([(0, synth(1400, 0.05, "sine", 0.3, 2)), (0.07, synth(1900, 0.08, "sine", 0.3, 3))])
    S["throw"] = lowpass(synth(1, 0.18, "noise", 0.5, 3), 0.3)
    S["glass"] = mix([(0, synth(1, 0.25, "noise", 0.35, 5)), (0.02, synth(2400, 0.12, "sine", 0.2, 4)),
                      (0.07, synth(3100, 0.1, "sine", 0.18, 4))])
    S["sand"] = lowpass(synth(1, 0.28, "noise", 0.5, 3.5), 0.22)
    S["smoke"] = lowpass(synth(1, 0.55, "noise", 0.55, 1.8), 0.08)
    S["can"] = mix([(0, synth(900, 0.18, "tri", 0.35, 5, slide=-300)), (0.09, synth(700, 0.15, "tri", 0.25, 5))])
    S["stun"] = synth(240, 0.4, "sine", 0.4, 2.5, vib=14)
    S["taser"] = synth(1100, 0.25, "saw", 0.28, 2, vib=60, noise=0.3)
    S["trap_set"] = synth(500, 0.06, "square", 0.25, 4)
    S["trap_hit"] = mix([(0, synth(300, 0.14, "square", 0.35, 4, slide=-200)), (0, synth(1, 0.1, "noise", 0.3, 6))])
    S["spike"] = lowpass(synth(1, 0.12, "noise", 0.5, 5), 0.5)
    S["drone"] = synth(260, 0.45, "saw", 0.16, 1.8, slide=260)
    S["fire"] = lowpass(synth(1, 0.7, "noise", 0.55, 2.5), 0.12)
    S["levelup"] = arpeggio((523, 659, 784, 1047), 0.08, "square", 0.22, 0.2, 2.5)
    S["door"] = mix([(0, synth(90, 0.25, "sine", 0.5, 4)), (0.12, synth(140, 0.25, "saw", 0.18, 4, slide=200))])
    S["deposit"] = mix([(0, synth(988, 0.08, "sine", 0.35, 3)), (0.08, synth(1319, 0.2, "sine", 0.35, 4))])
    S["shield"] = mix([(0, synth(1500, 0.3, "sine", 0.35, 5)), (0, synth(2250, 0.2, "sine", 0.2, 6))])
    S["mission"] = arpeggio((659, 784, 988), 0.09, "sine", 0.35, 0.3, 3.0)
    S["error"] = synth(130, 0.18, "square", 0.25, 3)
    S["click"] = synth(900, 0.03, "square", 0.18, 4)
    S["heartbeat"] = mix([(0, synth(60, 0.12, "sine", 0.9, 5)), (0.17, synth(52, 0.14, "sine", 0.7, 5))])
    # 배경음: 짧은 루프 두 개 (평상시 / 추격)
    calm = []
    bass = (55.0, 55.0, 43.65, 43.65, 65.4, 65.4, 49.0, 49.0)
    for i, f in enumerate(bass):
        calm.append((i * 0.75, synth(f, 1.4, "tri", 0.30, 1.6)))
        if i % 2 == 0:
            calm.append((i * 0.75 + 0.375, synth(f * 8, 0.35, "sine", 0.07, 5)))
    S["bgm_calm"] = mix(calm)[:int(6.0 * SR)]
    chase = []
    bass = (55.0, 55.0, 65.4, 55.0, 49.0, 49.0, 58.3, 49.0) * 2
    for i, f in enumerate(bass):
        chase.append((i * 0.375, synth(f, 0.32, "square", 0.13, 2.4)))
        chase.append((i * 0.375 + 0.19, lowpass(synth(1, 0.05, "noise", 0.18, 6), 0.6)))
    S["bgm_chase"] = mix(chase)[:int(6.0 * SR)]
    return S


class Audio:
    """효과음 재생기. 같은 소리 연타 제한, 거리 감쇠, 두 개의 BGM 루프."""
    GAP = {"throw": 90, "loot": 80, "heartbeat": 120, "glass": 90, "alert": 400, "stun": 120,
           "smoke": 200, "click": 40, "fire": 200}

    def __init__(self, enabled=True):
        self.ok = False
        self.sfx_on = True
        self.music_on = True
        self.sounds = {}
        self.last = {}
        self.track = None
        if not enabled:
            return
        try:
            if not pygame.mixer.get_init():
                pygame.mixer.init(SR, -16, 1, 512)
            pygame.mixer.set_num_channels(24)
            pygame.mixer.set_reserved(1)
            self.mch = pygame.mixer.Channel(0)
            chans = pygame.mixer.get_init()[2]
            for name, samples in build_sound_samples().items():
                self.sounds[name] = to_sound(samples, chans)
            self.load_overrides()
            self.ok = True
        except (pygame.error, NotImplementedError):
            self.ok = False

    def load_overrides(self):
        """sounds/이름.wav 가 있으면 합성음 대신 사용."""
        d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "sounds")
        for name in list(self.sounds):
            p = os.path.join(d, name + ".wav")
            if os.path.exists(p):
                try:
                    self.sounds[name] = pygame.mixer.Sound(p)
                except pygame.error:
                    pass

    def play(self, name, vol=1.0):
        if not (self.ok and self.sfx_on) or vol < 0.04:
            return
        snd = self.sounds.get(name)
        if snd is None:
            return
        now = pygame.time.get_ticks()
        if now - self.last.get(name, -9999) < self.GAP.get(name, 60):
            return
        self.last[name] = now
        ch = pygame.mixer.find_channel()
        if ch:
            ch.set_volume(clamp(vol, 0.0, 1.0))
            ch.play(snd)

    def set_music(self, track):
        if not self.ok or track == self.track:
            return
        self.track = track
        if track is None or not self.music_on:
            self.mch.stop()
            return
        self.mch.set_volume(0.30)
        self.mch.play(self.sounds["bgm_" + track], loops=-1, fade_ms=300)

    def toggle_sfx(self):
        self.sfx_on = not self.sfx_on
        return self.sfx_on

    def toggle_music(self):
        self.music_on = not self.music_on
        t, self.track = self.track, None
        self.set_music(t)
        return self.music_on


# ----------------------------------------------------------------------------
# 충돌용 공간 인덱스
# ----------------------------------------------------------------------------
class RectIndex:
    S = 200

    def __init__(self, rects):
        self.cells = defaultdict(list)
        for r in rects:
            for cx in range(r.left // self.S, (r.right - 1) // self.S + 1):
                for cy in range(r.top // self.S, (r.bottom - 1) // self.S + 1):
                    self.cells[(cx, cy)].append(r)

    def hit(self, rect):
        S = self.S
        get = self.cells.get
        for cx in range(rect.left // S, (rect.right - 1) // S + 1):
            for cy in range(rect.top // S, (rect.bottom - 1) // S + 1):
                for r in get((cx, cy), ()):
                    if r.colliderect(rect):
                        return True
        return False


# ----------------------------------------------------------------------------
# 맵 생성
# ----------------------------------------------------------------------------
class WorldMap:
    def __init__(self, rng):
        self.rng = rng
        self.walls = []
        self.buildings = []     # (rect, color)
        self.containers = []    # (rect, color)
        self.parks = []
        self.cans = []
        pal = [(96, 110, 128), (112, 102, 96), (88, 104, 100), (120, 118, 130),
               (104, 96, 118), (110, 124, 110), (98, 112, 140)]
        station_blk, prison_blk = (1, 2), (3, 1)
        for bx in range(COLS):
            for by in range(ROWS):
                x0, y0 = bx * BW + MARGIN, by * BH + MARGIN
                w, h = BW - 2 * MARGIN, BH - 2 * MARGIN
                if (bx, by) == station_blk:
                    self.parks.append(pygame.Rect(x0, y0, w, h))
                    cx, cy = x0 + w // 2, y0 + h // 2
                    sx, sy = cx - 150, cy - 110
                    T = 22
                    self.station = pygame.Rect(sx, sy, 300, 220)
                    for r in (pygame.Rect(sx, sy, 300, T), pygame.Rect(sx, sy, T, 220),
                              pygame.Rect(sx + 300 - T, sy, T, 220)):
                        self.walls.append(r)
                    self.station_zone = pygame.Rect(sx + T, sy + T, 300 - 2 * T, 220 - T)
                    continue
                if (bx, by) == prison_blk:
                    self.parks.append(pygame.Rect(x0, y0, w, h))
                    cx, cy = x0 + w // 2, y0 + h // 2
                    px, py = cx - 210, cy - 150
                    T = 22
                    self.prison = pygame.Rect(px, py, 420, 300)
                    self.prison_inner = pygame.Rect(px + T, py + T, 420 - 2 * T, 300 - 2 * T)
                    for r in (pygame.Rect(px, py, 420, T), pygame.Rect(px, py, T, 300),
                              pygame.Rect(px + 420 - T, py, T, 300),
                              pygame.Rect(px, py + 300 - T, 160, T),
                              pygame.Rect(px + 260, py + 300 - T, 160, T)):
                        self.walls.append(r)
                    self.door = pygame.Rect(px + 160, py + 300 - T, 100, T)
                    self.gate_out = (px + 210, py + 300 + 62)
                    self.gate_in = (px + 210, py + 300 - T - 40)
                    continue
                kind = rng.random()
                col = rng.choice(pal)
                if kind < 0.50:
                    ins = [rng.randint(0, 34) for _ in range(4)]
                    r = pygame.Rect(x0 + ins[0], y0 + ins[1], w - ins[0] - ins[2], h - ins[1] - ins[3])
                    self.add_building(r, col)
                elif kind < 0.78:
                    gap = 130
                    if rng.random() < 0.5:
                        ww = (w - gap) // 2
                        self.add_building(pygame.Rect(x0, y0 + rng.randint(0, 20), ww, h - 20), col)
                        self.add_building(pygame.Rect(x0 + ww + gap, y0, w - ww - gap, h - rng.randint(0, 20)), rng.choice(pal))
                    else:
                        hh = (h - gap) // 2
                        self.add_building(pygame.Rect(x0 + rng.randint(0, 20), y0, w - 20, hh), col)
                        self.add_building(pygame.Rect(x0, y0 + hh + gap, w - rng.randint(0, 20), h - hh - gap), rng.choice(pal))
                else:
                    self.parks.append(pygame.Rect(x0, y0, w, h))
                    placed = []
                    for _ in range(rng.randint(2, 4)):
                        for _try in range(30):
                            cw, ch = rng.randint(70, 120), rng.randint(60, 100)
                            r = pygame.Rect(x0 + rng.randint(30, w - cw - 30), y0 + rng.randint(30, h - ch - 30), cw, ch)
                            if all(not r.inflate(110, 110).colliderect(o) for o in placed):
                                placed.append(r)
                                break
                    for r in placed:
                        self.walls.append(r)
                        self.containers.append((r, rng.choice([(190, 100, 70), (70, 120, 160), (190, 160, 70), (110, 140, 110)])))
        self.index = RectIndex(self.walls)
        self.make_cans()
        self.nav_closed = self.build_nav(True)
        self.nav_open = self.build_nav(False)

    def add_building(self, r, col):
        self.walls.append(r)
        self.buildings.append((r, col))

    def blocked_static(self, rect):
        if rect.left < 0 or rect.top < 0 or rect.right > WORLD_W or rect.bottom > WORLD_H:
            return True
        return self.index.hit(rect)

    def make_cans(self):
        rng = self.rng
        solids = [r for r, _ in self.buildings] + [r for r, _ in self.containers]
        tries = 0
        while len(self.cans) < 72 and tries < 8000:
            tries += 1
            r = rng.choice(solids)
            side = rng.randint(0, 3)
            off = 34
            if side == 0:
                x, y = rng.randint(r.left, r.right), r.top - off
            elif side == 1:
                x, y = rng.randint(r.left, r.right), r.bottom + off
            elif side == 2:
                x, y = r.left - off, rng.randint(r.top, r.bottom)
            else:
                x, y = r.right + off, rng.randint(r.top, r.bottom)
            if not (80 < x < WORLD_W - 80 and 80 < y < WORLD_H - 80):
                continue
            if self.blocked_static(rect_at(x, y, 22)):
                continue
            if any(dist(x, y, c[0], c[1]) < 170 for c in self.cans):
                continue
            if self.station.inflate(200, 200).collidepoint(x, y) or self.prison.inflate(200, 200).collidepoint(x, y):
                continue
            self.cans.append((x, y))

    def build_nav(self, include_door):
        gw, gh = WORLD_W // CELL, WORLD_H // CELL
        grid = bytearray(gw * gh)
        rects = list(self.walls) + ([self.door] if include_door else [])
        pad = 24
        for r in rects:
            ir = r.inflate(pad * 2, pad * 2)
            for cx in range(max(0, ir.left // CELL), min(gw - 1, ir.right // CELL) + 1):
                for cy in range(max(0, ir.top // CELL), min(gh - 1, ir.bottom // CELL) + 1):
                    if ir.collidepoint(cx * CELL + CELL // 2, cy * CELL + CELL // 2):
                        grid[cy * gw + cx] = 1
        for cx in range(gw):
            grid[cx] = 1
            grid[(gh - 1) * gw + cx] = 1
        for cy in range(gh):
            grid[cy * gw] = 1
            grid[cy * gw + gw - 1] = 1
        return grid

    def render_static(self, fnt_big, fnt_mid):
        surf = pygame.Surface((WORLD_W, WORLD_H)).convert()
        surf.fill(C_ROAD)
        for bx in range(COLS):
            for by in range(ROWS):
                r = pygame.Rect(bx * BW + MARGIN, by * BH + MARGIN, BW - 2 * MARGIN, BH - 2 * MARGIN)
                rrect(surf, C_WALK, r.inflate(40, 40), 18)
        for p in self.parks:
            rrect(surf, C_GRASS, p.inflate(20, 20), 14)
            rr = random.Random(p.x * 7 + p.y)
            for _ in range(26):
                tx, ty = rr.randint(p.left, p.right), rr.randint(p.top, p.bottom)
                pygame.draw.circle(surf, (50, 90, 62), (tx, ty), rr.randint(6, 12))
        for k in range(COLS + 1):
            x = k * BW
            for y in range(0, WORLD_H, 70):
                pygame.draw.line(surf, (200, 190, 120), (x, y), (x, y + 34), 4)
        for k in range(ROWS + 1):
            y = k * BH
            for x in range(0, WORLD_W, 70):
                pygame.draw.line(surf, (200, 190, 120), (x, y), (x + 34, y), 4)
        rr = random.Random(5)
        for r, col in self.buildings:
            sh = pygame.Surface((r.w + 24, r.h + 24), pygame.SRCALPHA)
            rrect(sh, (0, 0, 0, 70), sh.get_rect(), 12)
            surf.blit(sh, (r.x - 6, r.y + 2))
            rrect(surf, tuple(max(0, c - 30) for c in col), r, 10)
            rrect(surf, col, r.inflate(-10, -10), 8)
            rrect(surf, tuple(min(255, c + 14) for c in col), r.inflate(-36, -36), 6)
            for _ in range(rr.randint(2, 5)):
                ax, ay = rr.randint(r.left + 24, r.right - 56), rr.randint(r.top + 24, r.bottom - 50)
                rrect(surf, (70, 76, 86), pygame.Rect(ax, ay, 34, 26), 4)
                pygame.draw.circle(surf, (110, 118, 130), (ax + 17, ay + 13), 8)
        for r, col in self.containers:
            rrect(surf, (0, 0, 0), r.move(5, 6), 6)
            rrect(surf, col, r, 6)
            for i in range(r.left + 12, r.right - 6, 16):
                pygame.draw.line(surf, tuple(max(0, c - 40) for c in col), (i, r.top + 4), (i, r.bottom - 4), 2)
        # 경찰서
        s = self.station
        rrect(surf, (46, 66, 120), self.station_zone, 4)
        building_rects = [x for x, _ in self.buildings]
        for r in self.walls:
            if s.contains(r) and r not in building_rects:
                rrect(surf, (30, 50, 110), r, 4)
                rrect(surf, (70, 110, 200), r.inflate(-6, -6), 3)
        pygame.draw.rect(surf, (220, 230, 255), self.station_zone, 2, border_radius=4)
        img = fnt_big.render("경찰서", True, (225, 235, 255))
        surf.blit(img, img.get_rect(center=(self.station_zone.centerx, self.station_zone.top + 60)))
        img = fnt_mid.render("압수품 제출 구역", True, (170, 195, 255))
        surf.blit(img, img.get_rect(center=(self.station_zone.centerx, self.station_zone.top + 100)))
        # 교도소
        p = self.prison
        rrect(surf, (96, 98, 106), self.prison_inner, 4)
        for gx in range(self.prison_inner.left, self.prison_inner.right, 40):
            pygame.draw.line(surf, (84, 86, 94), (gx, self.prison_inner.top), (gx, self.prison_inner.bottom), 1)
        for r in self.walls:
            if p.contains(r):
                rrect(surf, (58, 58, 66), r, 3)
                rrect(surf, (90, 90, 100), r.inflate(-6, -6), 2)
        img = fnt_big.render("교도소", True, (210, 210, 220))
        surf.blit(img, img.get_rect(center=(self.prison_inner.centerx, self.prison_inner.top + 50)))
        for (x, y) in self.cans:
            pygame.draw.circle(surf, (40, 44, 50), (x + 3, y + 4), 17)
        return surf

    # -- 길찾기 --------------------------------------------------------------
    def nearest_free(self, grid, cx, cy, max_rad=40):
        gw, gh = WORLD_W // CELL, WORLD_H // CELL
        cx = clamp(cx, 0, gw - 1)
        cy = clamp(cy, 0, gh - 1)
        if not grid[cy * gw + cx]:
            return cx, cy
        for rad in range(1, max_rad + 1):
            best = None
            for dx in range(-rad, rad + 1):
                for dy in range(-rad, rad + 1):
                    if max(abs(dx), abs(dy)) != rad:
                        continue
                    x, y = cx + dx, cy + dy
                    if 0 <= x < gw and 0 <= y < gh and not grid[y * gw + x]:
                        d = dx * dx + dy * dy
                        if best is None or d < best[0]:
                            best = (d, x, y)
            if best:
                return best[1], best[2]
        return None

    def open_point_near(self, x, y, margin=24, max_rad=40):
        spot = self.nearest_free(self.nav_open, int(x) // CELL, int(y) // CELL, max_rad)
        if spot is None:
            return None
        px, py = spot[0] * CELL + CELL // 2, spot[1] * CELL + CELL // 2
        if self.blocked_static(rect_at(px, py, margin)):
            return None
        return px, py

    def building_front_points(self, building, offset=48):
        r = building
        xs = (r.left + r.w // 4, r.centerx, r.right - r.w // 4)
        ys = (r.top + r.h // 4, r.centery, r.bottom - r.h // 4)
        candidates = []
        for x in xs:
            candidates.extend(((x, r.top - offset), (x, r.bottom + offset)))
        for y in ys:
            candidates.extend(((r.left - offset, y), (r.right + offset, y)))
        self.rng.shuffle(candidates)
        return [p for p in candidates if self.open_point_near(*p, margin=26, max_rad=8)]

    def find_path(self, sx, sy, gx, gy, door_open):
        grid = self.nav_open if door_open else self.nav_closed
        gw, gh = WORLD_W // CELL, WORLD_H // CELL
        s = self.nearest_free(grid, int(sx) // CELL, int(sy) // CELL)
        g = self.nearest_free(grid, int(gx) // CELL, int(gy) // CELL)
        if s is None or g is None:
            return []
        if s == g:
            return [(gx, gy)]
        si, gi = s[1] * gw + s[0], g[1] * gw + g[0]
        openh = [(0.0, si)]
        came = {si: -1}
        gs = {si: 0.0}
        best_i, best_h = si, 1e9
        n = 0
        SQ = 1.41421356
        gx0, gy0 = g
        while openh and n < 5000:
            _, cur = heapq.heappop(openh)
            n += 1
            if cur == gi:
                best_i = gi
                break
            cx, cy = cur % gw, cur // gw
            hh = max(abs(cx - gx0), abs(cy - gy0))
            if hh < best_h:
                best_h, best_i = hh, cur
            base = gs[cur]
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)):
                nx, ny = cx + dx, cy + dy
                if nx < 0 or ny < 0 or nx >= gw or ny >= gh:
                    continue
                ni = ny * gw + nx
                if grid[ni]:
                    continue
                if dx and dy and (grid[cy * gw + nx] or grid[ny * gw + cx]):
                    continue
                ng = base + (SQ if dx and dy else 1.0)
                if ng < gs.get(ni, 1e9):
                    gs[ni] = ng
                    came[ni] = cur
                    ddx, ddy = abs(nx - gx0), abs(ny - gy0)
                    hv = (ddx + ddy) + (SQ - 2) * min(ddx, ddy)
                    heapq.heappush(openh, (ng + hv, ni))
        path = []
        cur = best_i
        while cur != -1 and cur != si:
            path.append((cur % gw * CELL + CELL // 2, cur // gw * CELL + CELL // 2))
            cur = came[cur]
        path.reverse()
        if best_i == gi and path and self.nearest_free(grid, int(gx) // CELL, int(gy) // CELL) == (int(gx) // CELL, int(gy) // CELL):
            path[-1] = (gx, gy)
        return path


# ----------------------------------------------------------------------------
# 개체
# ----------------------------------------------------------------------------
class Actor:
    def __init__(self, x, y, name, is_player=False):
        self.x, self.y = x, y
        self.name = name
        self.is_player = is_player
        self.vx = self.vy = 0.0
        self.face = 0.0
        self.moving = False
        self.stun = self.root = self.blind = self.slow = self.dusty = 0.0
        self.slow_f = 1.0
        self.path = []
        self.path_goal = None
        self.repath = 0.0
        self.stuck_t = 0.0
        self.last_pos = (x, y)
        self.nudge_t = 0.0
        self.nudge = (0, 0)
        self.wander_t = 0.0
        self.wander = (0, 0)
        self.uid = ""
        self.pid = None             # 멀티플레이 참가자 번호(사람이 조종할 때)
        self.remote = False         # 다른 기기의 사람이 조종 중
        self.rin = {"mx": 0.0, "my": 0.0, "e": False, "ts": 0.0}

    def tick_status(self, dt):
        for k in ("stun", "root", "blind", "slow", "dusty"):
            v = getattr(self, k)
            if v > 0:
                setattr(self, k, max(0.0, v - dt))
        if self.slow <= 0:
            self.slow_f = 1.0


class Thief(Actor):
    is_thief = True

    def __init__(self, x, y, name, is_player=False):
        super().__init__(x, y, name, is_player)
        self.inv = defaultdict(int)
        self.jailed = False
        self.hidden = 0.0
        self.boost = 0.0
        self.boost_mult = 1.0
        self.invuln = 0.0
        self.revealed = 0.0
        self.sel = None
        self.ip = 0.0               # 상호작용 진행(초)
        self.ip_need = LOOT_TIME
        self.ip_key = None
        self.ip_active = False
        self.cand = None
        self.threats = []
        self.scan_t = random.random() * 0.2
        self.use_cd = 0.0
        self.craft_cd = random.random() * 2
        self.flee_a = None
        self.flee_cd = 0.0
        self.loot_can = None
        self.jail_goal = None
        self.mission_carry = None
        self.mission_slow = 0.0
        self.worker = False         # AI: 미션/탈출 담당
        self.work_after = 0.0
        self.escaped = False        # 탈출 성공(맵에서 퇴장)
        self.hard_done = False      # 개인 미션: 어려운 것 완료
        self.easy_done = False      # 개인 미션: 쉬운 것 완료
        self.done_sites = set()
        self.mprog = {}             # 미션 id -> 개인 진행도(0~1)
        self.esc = None             # 개인 탈출 진행 {"kind","progress"}
        self.esc_alert = 0.0
        self.watched = False        # CCTV에 감시당하는 중
        self.cctv_t = 0.0
        self.cctv_cd = 0.0

    def tick_status(self, dt):
        super().tick_status(dt)
        for k in ("hidden", "boost", "invuln", "revealed", "use_cd", "craft_cd", "mission_slow"):
            v = getattr(self, k)
            if v > 0:
                setattr(self, k, max(0.0, v - dt))
        if self.boost <= 0:
            self.boost_mult = 1.0
        if not self.ip_active:
            self.ip = 0.0
            self.ip_key = None
        self.ip_active = False

    def speed(self):
        if self.stun > 0 or self.root > 0:
            return 0.0
        s = THIEF_SPEED
        if self.inv["boots"]:
            s *= 1.08
        if self.boost > 0:
            s *= self.boost_mult
        if self.slow > 0:
            s *= self.slow_f
        if self.mission_slow > 0:
            s *= 0.52
        if self.jailed:
            s *= 0.55
        return s

    def hotbar(self):
        return [i for i in HOTBAR if self.inv[i] > 0]


class Police(Actor):
    is_thief = False

    def __init__(self, x, y, name, is_player=False):
        super().__init__(x, y, name, is_player)
        self.level = 1
        self.xp = 0
        self.evidence = []
        self.ability = None
        self.ability_cd = 0.0
        self.target = None
        self.seeing = False
        self.last_seen = None
        self.lost = 0.0
        self.vis_t = random.random() * 0.2
        self.patrol_goal = None
        self.patrol_t = 0.0
        self.invest = None
        self.guard = False
        self.catches = 0
        self.cctv_t = 0.0
        self.cctv_near = None
        self.cctv_lock = False
        self.cone = None            # 시야 부채꼴 캐시
        self.seen_until = {}        # 도둑 id -> 이 시각(elapsed)까지 발각 유지
        self.alert = None           # [x, y, ttl] 금고 발각/탈출 신호 위치
        self.watch = None           # AI 경찰이 출동 전에 보고 있는 CCTV 번호
        self.cctv_watch = None      # 사람 경찰이 지금 보고 있는 CCTV 번호

    def tick_status(self, dt):
        super().tick_status(dt)
        if self.ability_cd > 0:
            self.ability_cd = max(0.0, self.ability_cd - dt)
        if self.invest:
            self.invest[2] -= dt
            if self.invest[2] <= 0:
                self.invest = None

    def speed(self):
        if self.stun > 0 or self.root > 0:
            return 0.0
        s = POLICE_SPEED * (1 + 0.04 * (self.level - 1))
        if self.slow > 0:
            s *= self.slow_f
        return s

    def sight(self):
        return POLICE_SIGHT + 40 * (self.level - 1)


SNAP_THIEF_F = ("x", "y", "face", "vx", "vy", "moving", "stun", "root", "blind", "slow", "slow_f", "hidden",
                "boost", "boost_mult", "invuln", "revealed", "jailed", "mission_slow", "mission_carry", "ip",
                "ip_need", "hard_done", "easy_done", "watched", "cctv_t", "escaped")
SNAP_POLICE_F = ("x", "y", "face", "vx", "vy", "moving", "stun", "root", "blind", "slow", "slow_f", "dusty",
                 "level", "xp", "ability", "ability_cd")


class Proj:
    def __init__(self, kind, x, y, dx, dy, speed, maxd, owner):
        self.kind, self.x, self.y, self.dx, self.dy = kind, x, y, dx, dy
        self.speed, self.maxd, self.owner = speed, maxd, owner
        self.traveled = 0.0


class Cloud:
    def __init__(self, kind, x, y, r, ttl):
        self.kind, self.x, self.y, self.r, self.ttl, self.max = kind, x, y, r, ttl, ttl
        self.hit = set()


class Misc:
    def __init__(self, x, y, ttl, **kw):
        self.x, self.y, self.ttl = x, y, ttl
        self.__dict__.update(kw)


# ----------------------------------------------------------------------------
# 게임
# ----------------------------------------------------------------------------
class Game:
    def __init__(self, headless=False):
        if not headless:
            pygame.mixer.pre_init(SR, -16, 1, 512)
        pygame.init()
        flags = 0 if headless else pygame.RESIZABLE
        self.window = pygame.display.set_mode((W, H), flags)
        pygame.display.set_caption("경찰과 도둑")
        self.screen = pygame.Surface((W, H))
        self.clock = pygame.time.Clock()
        self.state = "menu"
        self.role = "thief"
        self.n_thieves = 6
        self.autoplay = False
        self.panel = None
        self.minimap_open = False
        self.paused = False
        self.stats = defaultdict(int)
        self.log = []
        self.tick = 0
        self.t_menu = 0.0
        self.cam = [0, 0]
        self.hb_t = 0.0
        self.mood_t = 0.0
        self.danger = 1e9
        self._vis = {}
        self._dim = {}
        self._cone_layer = None
        self._cloud_cache = {}
        self.elapsed = 0.0
        self.watched = set()
        self.watch_t = 0.0
        self.escaped_n = 0
        self.n_total = 1
        self.cctv_rects = []
        # --- 멀티플레이 상태 ---
        self.mp = None              # None | "host" | "guest"
        self.net = None
        self.relay = None
        self.my_pid = 0
        self.room_code = ""
        self.share_addr = ""
        self.lobby = {"players": {}, "n": 6}
        self.mp_status = ""
        self.srv_addr = "127.0.0.1:7777"
        self.nick = "플레이어"
        self.code_input = ""
        self.focus = None
        self.run_local_server = True
        self.ev = []
        self.pending_ev = []
        self.snap = None
        self.snap_t = 0.0
        self.in_t = 0.0
        self._sent_watch = None
        self.humans_spec = None
        self.round_info = None
        self.escaped_uids = []
        self.all_thieves = []
        self.all_police = []
        self.uid_map = {}
        self.load_cfg()
        self.pings = []
        self.spec = None
        self.esc_alert_t = 0.0
        if not headless:
            self.screen.fill((20, 24, 30))
            text(self.screen, "사운드 준비 중...", 30, (230, 230, 240), (W // 2, H // 2), "center", True)
            self.present()
        self.audio = Audio(enabled=not headless)

    @staticmethod
    def police_for(n):
        return 3 if n == 4 else n - 2

    # ----- 소리 -----
    def sfx_local(self, name, x=None, y=None, vol=1.0):
        if x is not None:
            d = dist(x, y, self.cam[0] + W / 2, self.cam[1] + H / 2)
            vol *= clamp(1 - d / 1000.0, 0.0, 1.0)
        self.audio.play(name, vol)

    def sfx(self, name, x=None, y=None, vol=1.0):
        if self.mp == "host":
            self.ev.append(["s", name, x, y, vol])
        self.sfx_local(name, x, y, vol)

    # ----- 라운드 시작 -----
    def loading(self):
        self.screen.fill((20, 24, 30))
        text(self.screen, "맵 생성 중...", 36, (230, 230, 240), (W // 2, H // 2), "center", True)
        self.present()

    def new_round(self, seed=None, humans=None):
        """humans=None: 싱글(내가 1번 자리). humans={"thief":[(pid,이름)],"police":[...]}: 멀티플레이(방장 계산)."""
        self.loading()
        self.audio.play("click", 0.6)
        seed = seed if seed is not None else random.randrange(1 << 30)
        self.rng = random.Random(seed)
        self.map = WorldMap(self.rng)
        self.map_surf = self.map.render_static(font(46, True), font(20))
        self.mini_static = pygame.transform.smoothscale(self.map_surf, (MINI_W, MINI_H))
        self.big_mini = pygame.transform.smoothscale(self.map_surf, (BIG_W, BIG_H))
        self.thieves, self.police = [], []
        nT = self.n_thieves
        nP = self.police_for(nT)
        spawn_candidates = [(4 * BW, 3 * BH), (3 * BW, 3 * BH), (5 * BW - 140, 2 * BH),
                            (4 * BW, 2 * BH), (2 * BW, 4 * BH - 140), (4 * BW, 1 * BH),
                            (5 * BW - 140, 4 * BH - 140), (3 * BW, 2 * BH)]
        used_spawns = []

        def pick_spawn(candidates, min_gap=100):
            choices = list(candidates)
            self.rng.shuffle(choices)
            for raw_x, raw_y in choices:
                spot = self.map.open_point_near(raw_x, raw_y, margin=28, max_rad=40)
                if spot and all(dist(spot[0], spot[1], ux, uy) >= min_gap for ux, uy in used_spawns):
                    used_spawns.append(spot)
                    return spot
            for _ in range(160):
                raw_x = self.rng.randint(100, WORLD_W - 100)
                raw_y = self.rng.randint(100, WORLD_H - 100)
                spot = self.map.open_point_near(raw_x, raw_y, margin=28, max_rad=40)
                if spot and all(dist(spot[0], spot[1], ux, uy) >= min_gap for ux, uy in used_spawns):
                    used_spawns.append(spot)
                    return spot
            return self.map.open_point_near(WORLD_W // 2, WORLD_H // 2, margin=20, max_rad=80) or (WORLD_W // 2, WORLD_H // 2)

        for i in range(nT):
            bx, by = pick_spawn(spawn_candidates)
            if humans is None:
                isp = (self.role == "thief" and i == 0)
                t = Thief(bx, by, "나" if isp else f"도둑{i + 1}", isp)
            elif i < len(humans["thief"]):
                pid, nm = humans["thief"][i]
                t = Thief(bx, by, nm, True)
                t.pid, t.remote = pid, (pid != self.my_pid)
            else:
                t = Thief(bx, by, f"도둑{i + 1}", False)
            t.uid = f"T{i}"
            self.thieves.append(t)
        sz = self.map.station_zone
        station_candidates = [(sz.centerx, sz.bottom + 70), (sz.centerx - 90, sz.bottom + 70),
                              (sz.centerx + 90, sz.bottom + 70)]
        for i in range(nP):
            bx, by = pick_spawn(station_candidates)
            if humans is None:
                isp = (self.role == "police" and i == 0)
                pl = Police(bx, by, "나" if isp else f"경찰{i + 1}", isp)
            elif i < len(humans["police"]):
                pid, nm = humans["police"][i]
                pl = Police(bx, by, nm, True)
                pl.pid, pl.remote = pid, (pid != self.my_pid)
            else:
                pl = Police(bx, by, f"경찰{i + 1}", False)
            pl.uid = f"P{i}"
            self.police.append(pl)
        ais = [p for p in self.police if not p.is_player]
        if len(self.police) >= 3 and ais:
            ais[-1].guard = True
        # AI 도둑은 모두 각자 자기 미션(어려운 1 + 쉬운 1)과 탈출을 수행한다
        k = 0
        for t in self.thieves:
            if not t.is_player or self.autoplay:
                t.worker = True
                t.work_after = AI_WORK_START + k * AI_WORK_STAGGER
                k += 1
        mine = self.thieves if self.role == "thief" else self.police
        if humans is None:
            self.player = mine[0]
        else:
            self.player = next(a for a in mine if a.pid == self.my_pid)
        self.cans = [{"x": x, "y": y, "cd": 0.0} for (x, y) in self.map.cans]
        # 미션은 실제 건물 외벽 앞에 배치
        mission_ids = ["vault", "museum", "jewelry", "house"]
        building_choices = list(self.map.buildings)
        self.rng.shuffle(building_choices)
        mission_points = []
        for building, _ in building_choices:
            points = self.map.building_front_points(building)
            if points:
                point = points[0]
                if all(dist(point[0], point[1], old[0], old[1]) > 180 for old in mission_points):
                    mission_points.append(point)
                    if len(mission_points) == len(mission_ids):
                        break
        fallback_points = [(BW, BH), (2 * BW, BH), (4 * BW, 2 * BH), (BW, 4 * BH)]
        while len(mission_points) < len(mission_ids):
            raw = fallback_points[len(mission_points)]
            mission_points.append(self.map.open_point_near(*raw, margin=26, max_rad=80) or raw)
        self.mission_sites = [{"id": mid, "x": pt[0], "y": pt[1]}
                              for mid, pt in zip(mission_ids, mission_points)]
        heli_point = next((self.map.open_point_near(70, y, margin=28, max_rad=20)
                           for y in (BH, 2 * BH, 3 * BH, 4 * BH)), None)
        boat_point = next((self.map.open_point_near(WORLD_W - 70, y, margin=28, max_rad=20)
                           for y in (BH, 2 * BH, 3 * BH, 4 * BH)), None)
        self.heli_exit = {"x": heli_point[0] if heli_point else 70, "y": heli_point[1] if heli_point else BH, "kind": "heli"}
        self.boat_exit = {"x": boat_point[0] if boat_point else WORLD_W - 70,
                          "y": boat_point[1] if boat_point else BH, "kind": "boat"}
        self.cctvs = [{"x": c["x"], "y": c["y"]} for i, c in enumerate(self.cans) if i % 5 == 0]
        self.cctvs.append({"x": self.boat_exit["x"], "y": self.boat_exit["y"]})
        self.cctv_index = 0
        world = pygame.Rect(0, 0, WORLD_W, WORLD_H)
        self.cctv_rects = []
        for cam in self.cctvs:
            r = pygame.Rect(0, 0, CCTV_VIEW[0], CCTV_VIEW[1])
            r.center = (int(cam["x"]), int(cam["y"]))
            r.clamp_ip(world)
            self.cctv_rects.append(r)
        self.n_total = nT
        self.escaped_n = 0
        self.watched = set()
        self.watch_t = 0.0
        self.projs, self.clouds, self.traps, self.strips, self.drones = [], [], [], [], []
        self.noises, self.ftexts, self.feed = [], [], []
        self.pings = []
        self.spec = None
        self.esc_alert_t = 0.0
        self.door_open = 0.0
        self.time_left = ROUND_TIME
        self.elapsed = 0.0
        self.head_start = HEAD_START
        self.result = None
        self.panel = "help" if not self.autoplay else None
        self.minimap_open = False
        self.paused = False
        self.stats = defaultdict(int)
        self.cam = [0, 0]
        self.state = "play"
        self.tick = 0
        self.hb_t = 0.0
        self.mood_t = 0.0
        self.danger = 1e9
        self.escaped_uids = []
        self.ev = []
        self.round_info = {
            "seed": seed, "nT": nT, "nP": nP,
            "thieves": [[t.name, t.pid] for t in self.thieves],
            "police": [[q.name, q.pid] for q in self.police],
            "sites": [{"id": z["id"], "x": z["x"], "y": z["y"]} for z in self.mission_sites],
            "heli": [self.heli_exit["x"], self.heli_exit["y"]],
            "boat": [self.boat_exit["x"], self.boat_exit["y"]],
            "cctvs": [[c["x"], c["y"]] for c in self.cctvs]}
        self.notify(f"라운드 시작! 도둑 {nT} vs 경찰 {nP}", (255, 255, 255))
        self.audio.set_music("calm")

    # ----- 공통 -----
    def notify(self, s, color=(255, 255, 255), snd=None, who=None):
        """who 를 주면 그 플레이어에게만 보이는 개인 알림(다른 기기 사람이면 네트워크로 전달)."""
        if who is not None and who is not self.player:
            if self.mp == "host" and who.remote:
                self.ev.append(["n", s, list(color), snd, who.uid])
            return
        if snd:
            self.audio.play(snd)
        self.feed.append([s, 6.0, tuple(color)])
        self.feed = self.feed[-7:]
        self.log.append(s)
        if self.mp == "host":
            self.ev.append(["n", s, list(color), snd, None])

    def float(self, x, y, s, color=(255, 255, 255)):
        self.ftexts.append(Misc(x, y, 1.4, text=s, color=tuple(color)))
        if self.mp == "host":
            self.ev.append(["f", x, y, s, list(color)])

    def blocked(self, rect):
        if self.map.blocked_static(rect):
            return True
        if self.door_open <= 0 and rect.colliderect(self.map.door):
            return True
        return False

    def los(self, x0, y0, x1, y1, step=26):
        d = math.hypot(x1 - x0, y1 - y0)
        n = int(d // step)
        for i in range(1, n + 1):
            f = i / (n + 1)
            if self.blocked(rect_at(x0 + (x1 - x0) * f, y0 + (y1 - y0) * f, 10)):
                return False
        return True

    def move_actor(self, a, dx, dy):
        nx = a.x + dx
        if not self.blocked(rect_at(nx, a.y)):
            a.x = nx
        ny = a.y + dy
        if not self.blocked(rect_at(a.x, ny)):
            a.y = ny

    def drive(self, a, ux, uy, dt, mult=1.0):
        m = math.hypot(ux, uy)
        a.moving = False
        sp = a.speed() * mult
        if m < 1e-6 or sp <= 0:
            a.vx = a.vy = 0
            return
        ux, uy = ux / m, uy / m
        a.vx, a.vy = ux * sp, uy * sp
        self.move_actor(a, ux * sp * dt, uy * sp * dt)
        a.face = math.atan2(uy, ux)
        a.moving = True

    def free_thieves(self):
        return [t for t in self.thieves if not t.jailed]

    def jailed_thieves(self):
        return [t for t in self.thieves if t.jailed]

    def apply_slow(self, a, f, dur):
        if a.slow <= 0:
            a.slow_f = f
        else:
            a.slow_f = min(a.slow_f, f)
        a.slow = max(a.slow, dur)

    # ----- 내비게이션 -----
    def nav_to(self, a, gx, gy, dt, arrive=24):
        d = dist(a.x, a.y, gx, gy)
        if d < arrive:
            a.path = []
            return True
        a.repath -= dt
        direct = d < 380 and self.los(a.x, a.y, gx, gy)
        if direct:
            a.path = [(gx, gy)]
            a.path_goal = (gx, gy)
        elif a.repath <= 0 or a.path_goal is None or dist(a.path_goal[0], a.path_goal[1], gx, gy) > 90 or not a.path:
            a.path = self.map.find_path(a.x, a.y, gx, gy, self.door_open > 0)
            a.path_goal = (gx, gy)
            a.repath = 0.6 + random.random() * 0.4
        while len(a.path) > 1 and (dist(a.x, a.y, *a.path[0]) < 30 or
                                  (dist(a.x, a.y, *a.path[1]) < 260 and self.los(a.x, a.y, *a.path[1]))):
            a.path.pop(0)
        if a.path and dist(a.x, a.y, *a.path[0]) < 18 and len(a.path) == 1 and d > arrive:
            tx, ty = gx, gy
        else:
            tx, ty = a.path[0] if a.path else (gx, gy)
        ux, uy = tx - a.x, ty - a.y
        if a.nudge_t > 0:
            a.nudge_t -= dt
            ux, uy = a.nudge
        self.drive(a, ux, uy, dt)
        a.stuck_t += dt
        if a.stuck_t > 0.6:
            if dist(a.x, a.y, *a.last_pos) < 6 and a.speed() > 0:
                a.repath = 0
                a.nudge_t = 0.35
                ang = random.random() * math.tau
                a.nudge = (math.cos(ang), math.sin(ang))
            a.last_pos = (a.x, a.y)
            a.stuck_t = 0
        return False

    # ----- 상호작용 / 파밍 / 감옥 -----
    def escape_need(self, kind):
        return HELI_TIME if kind == "heli" else BOAT_TIME

    def can_do_site(self, t, site):
        """개인 미션: 어려운 것 1개 + 쉬운 것 1개를 각자 완료해야 한다."""
        mid = site["id"]
        if mid in t.done_sites:
            return False
        kind = MISSION_INFO[mid][0]
        if kind == "hard" and (t.hard_done or t.mission_carry):
            return False
        if kind == "easy" and t.easy_done:
            return False
        return True

    def escape_goal(self):
        return max(1, math.ceil(self.n_total * ESCAPE_WIN_FRACTION))

    def interact_candidate(self, t):
        m = self.map
        if self.door_open <= 0 and self.jailed_thieves():
            if dist(t.x, t.y, m.door.centerx, m.door.centery) < 120 and t.y > m.door.top - 6:
                return ("door", None)
        for ex in (self.heli_exit, self.boat_exit):
            if t.mission_carry == "museum" and dist(t.x, t.y, ex["x"], ex["y"]) < 100:
                return ("dropoff", ex)
        if t.hard_done and t.easy_done:
            for ex in (self.heli_exit, self.boat_exit):
                if dist(t.x, t.y, ex["x"], ex["y"]) < 100:
                    return ("escape", ex)
        locked = None
        for site in self.mission_sites:
            if self.can_do_site(t, site) and dist(t.x, t.y, site["x"], site["y"]) < 88:
                if self.head_start > 0:      # 경찰 출동 전에는 미션 불가
                    locked = ("locked", site)
                    break
                return ("mission", site)
        best, bd = None, 62
        for c in self.cans:
            if c["cd"] <= 0:
                d = dist(t.x, t.y, c["x"], c["y"])
                if d < bd:
                    best, bd = c, d
        if best:
            return ("can", best)
        return locked

    def complete_mission(self, t, site):
        mid = site["id"]
        t.done_sites.add(mid)
        t.mprog[mid] = 1.0
        if MISSION_INFO[mid][0] == "easy":
            t.easy_done = True
        elif mid == "vault":
            t.hard_done = True
        mine = t.is_player or self.role == "police"
        if mid == "museum":
            t.mission_carry = "museum"
            t.mission_slow = 999.0
            if mine:
                self.notify(f"{t.name}: 미술품을 훔쳤습니다. 헬기나 배로 가져가세요!", (255, 210, 130), "mission")
        elif mine:
            self.notify(f"{t.name}: {MISSION_KR[mid]} 완료!", (255, 220, 130), "mission")
        self.stats["mission_" + mid] += 1

    def alert_police(self, x, y, ttl=ALERT_TTL):
        """위치가 발각되면 거리와 상관없이 가장 가까운 AI 경찰 ALERT_COUNT명이 그 지점으로 향한다."""
        ais = [p for p in self.police if not p.is_player or self.autoplay]
        ais.sort(key=lambda p: dist(p.x, p.y, x, y))
        for p in ais[:ALERT_COUNT]:
            p.alert = [x, y, ttl]
        self.pings.append(Misc(x, y, 6.0))

    def begin_escape(self, t, ex):
        kind = ex["kind"]
        item = ESCAPE_INFO[kind][1]
        if t.inv[item] <= 0:
            if t.is_player:
                self.notify(f"{ESCAPE_INFO[kind][0]} 탈출에는 {ITEM_KR[item]}이 필요합니다.", (255, 150, 130), "error", who=t)
            return False
        t.ip = 0.0
        t.ip_key = ("escape", kind)
        t.inv[item] -= 1
        t.esc = {"kind": kind, "progress": 0.0}
        t.esc_alert = 3.0
        t.revealed = 999.0
        self.alert_police(ex["x"], ex["y"], ALERT_TTL)
        self.notify(f"{t.name}가 {ESCAPE_INFO[kind][0]} 탈출을 시작! 위치가 계속 발각됩니다", (255, 130, 110), "alert")
        return True

    def cancel_escape(self, t, why):
        e = t.esc
        if not e:
            return
        t.revealed = 0.0
        if not t.jailed:  # 중도 이탈 시 아이템 환불
            t.inv[ESCAPE_INFO[e["kind"]][1]] += 1
        t.esc = None
        self.notify(why, (255, 170, 140), "error")

    def thief_escaped(self, t):
        """개인 탈출: 그 도둑만 맵에서 사라진다. 도둑 팀 승리는 과반 탈출 시."""
        kind = t.esc["kind"] if t.esc else "heli"
        t.escaped = True
        t.esc = None
        t.revealed = 0.0
        self.escaped_n += 1
        self.escaped_uids.append(t.uid)
        self.stats["escape"] += 1
        self.notify(f"{t.name} {ESCAPE_INFO[kind][0]} 탈출 성공! ({self.escaped_n}/{self.n_total})", (150, 255, 180), "escape")
        if self.escaped_n >= self.escape_goal():
            self.finish("thief", f"도둑 {self.escaped_n}/{self.n_total}명 탈출 성공")

    def update_special_interact(self, t, kind, obj, dt):
        if kind == "mission":
            mid = obj["id"]
            need = MISSION_INFO[mid][1]
            cur0 = t.mprog.get(mid, 0.0)
            cur = min(1.0, cur0 + dt / need)
            t.mprog[mid] = cur
            old_step, new_step = int(cur0 * 5), int(cur * 5)
            if mid == "vault" and new_step > old_step and cur < 1:
                t.revealed = 4.0
                self.noises.append(Misc(t.x, t.y, 3.0))
                self.alert_police(t.x, t.y)
                self.notify(f"{t.name} 금고 작업 발각! 진행도 {new_step * 20}%", (255, 130, 110), "alert")
            if cur >= 1:
                self.complete_mission(t, obj)
        elif kind == "dropoff":
            t.mission_carry = None
            t.mission_slow = 0.0
            t.hard_done = True
            if t.is_player or self.role == "police":
                self.notify(f"{t.name}: 미술품을 내려놓았습니다. 어려운 미션 완료!", (150, 255, 180), "mission")
        elif kind == "escape":
            if t.esc is None:
                self.begin_escape(t, obj)
            elif obj["kind"] == t.esc["kind"]:
                t.esc["progress"] += dt / self.escape_need(obj["kind"])
                if t.esc["progress"] >= 1.0:
                    self.thief_escaped(t)

    # ----- CCTV -----
    def cctv_remote_rect(self):
        return pygame.Rect(W // 2 - 110, H - 190, 220, 44)

    def open_cctv_remote(self):
        if self.head_start > 0 and self.cctvs:
            self.cctv_index %= len(self.cctvs)
            self.panel = "cctv"
            self.notify("CCTV 감시 화면에 접속했습니다.", (140, 220, 255), "cctv")

    def assign_ai_watch(self):
        """출동 전 AI 경찰은 도둑이 가장 많이 보이는 CCTV를 서로 다르게 골라 감시한다."""
        free = [t for t in self.thieves if not t.jailed]
        used = set()
        for p in self.police:
            if p.is_player and not self.autoplay:
                continue
            best, bs = None, -1e18
            for i, r in enumerate(self.cctv_rects):
                if i in used:
                    continue
                cam = self.cctvs[i]
                cnt = sum(1 for t in free if r.collidepoint(t.x, t.y))
                dmin = min((dist(cam["x"], cam["y"], t.x, t.y) for t in free), default=0.0)
                sc = cnt * 10000 - dmin
                if sc > bs:
                    best, bs = i, sc
            p.watch = best
            if best is not None:
                used.add(best)

    def watched_cams(self):
        w = set()
        for pl in self.police:
            if pl.cctv_watch is not None and self.cctvs:
                w.add(pl.cctv_watch % len(self.cctvs))
        if self.head_start > 0:
            for p in self.police:
                if (not p.is_player or self.autoplay) and p.watch is not None:
                    w.add(p.watch)
        return w

    def update_cctv(self, dt):
        if self.head_start > 0:
            self.watch_t -= dt
            if self.watch_t <= 0:
                self.watch_t = 3.0
                self.assign_ai_watch()
        watched = self.watched_cams()
        self.watched = watched
        for t in self.thieves:
            exposed = False
            if watched and not t.jailed and t.hidden <= 0:
                for i in watched:
                    if self.cctv_rects[i].collidepoint(t.x, t.y):
                        exposed = True
                        break
            t.watched = exposed
            if t.cctv_cd > 0:
                t.cctv_cd -= dt
                t.cctv_t = 0.0
            elif exposed:
                t.cctv_t += dt
                if t.cctv_t >= CCTV_SLOW_AFTER:
                    t.cctv_t = 0.0
                    t.cctv_cd = CCTV_COOLDOWN
                    self.apply_slow(t, CCTV_SLOW_FACTOR, CCTV_SLOW_TIME)
                    self.float(t.x, t.y - 34, "CCTV 감시로 둔화!", (255, 150, 130))
                    self.stats["cctv_slow"] += 1
                    if t.is_player:
                        self.notify("CCTV에 5초 이상 노출되어 잠시 느려집니다!", (255, 150, 130), "alert", who=t)
            else:
                t.cctv_t = max(0.0, t.cctv_t - dt * 1.5)

    def thief_leave_cctv(self, t, dt):
        """AI: 감시 범위에서 가장 가까운 가장자리 쪽으로 빠져나간다."""
        rect = None
        for i in self.watched:
            if self.cctv_rects[i].collidepoint(t.x, t.y):
                rect = self.cctv_rects[i]
                break
        if rect is None:
            return False
        d, ux, uy = min((t.x - rect.left, -1, 0), (rect.right - t.x, 1, 0),
                        (t.y - rect.top, 0, -1), (rect.bottom - t.y, 0, 1))
        gx = clamp(t.x + ux * (d + 140), 120, WORLD_W - 120)
        gy = clamp(t.y + uy * (d + 140), 120, WORLD_H - 120)
        spot = self.map.open_point_near(gx, gy, margin=24, max_rad=12)
        if spot is None:
            return False
        self.nav_to(t, spot[0], spot[1], dt, 40)
        return True

    def key_time(self, t):
        if t.inv["key2"]:
            return KEY2_TIME
        if t.inv["key1"]:
            return KEY1_TIME
        return None

    def update_interact(self, t, dt, wants, moving):
        if t.jailed or t.stun > 0 or t.root > 0:
            return
        cand = self.interact_candidate(t)
        t.cand = cand
        if not wants or moving or cand is None:
            return
        kind, obj = cand
        if kind == "locked":
            return
        if kind == "door":
            need = self.key_time(t)
        elif kind == "can":
            need = LOOT_TIME
        elif kind == "mission":
            need = MISSION_INFO[obj["id"]][1]
        elif kind == "escape":
            need = self.escape_need(obj["kind"])
        else:
            need = 2.0
        if kind == "door" and need is None:
            return
        key = (kind, id(obj))
        if t.ip_key != key:
            t.ip = 0.0
            t.ip_key = key
        t.ip_active = True
        t.ip += dt
        t.ip_need = need
        if kind in ("mission", "dropoff", "escape"):
            self.update_special_interact(t, kind, obj, dt)
            t.ip = 0.0 if kind != "mission" else t.mprog.get(obj["id"], 0.0) * need
        elif t.ip >= need:
            t.ip = 0.0
            t.ip_key = None
            if kind == "can":
                self.loot(t, obj)
            else:
                self.open_gate(t)

    def loot(self, t, c):
        c["cd"] = CAN_RESPAWN
        roll = random.random()
        n = 3 if roll < 0.07 else 2 if roll < 0.30 else 1
        got = []
        pool = RES[:]
        for _ in range(n):
            choices = pool if pool else RES
            r = random.choices(choices, weights=[LOOT_WEIGHT[k] for k in choices])[0]
            t.inv[r] += 1
            got.append(RES_KR[r])
            if r in pool and len(pool) > 4:
                pool.remove(r)
        self.stats["loot"] += n
        self.sfx("loot", t.x, t.y)
        self.float(t.x, t.y - 30, "+" + ", ".join(got), (255, 240, 160))

    def open_gate(self, t):
        if t.inv["key2"]:
            used = "개량 열쇠"
        else:
            t.inv["key1"] -= 1
            used = "급조 열쇠"
        self.release_prisoners(t.name, used)

    def release_prisoners(self, opener, used):
        freed = self.jailed_thieves()
        self.door_open = GATE_OPEN_TIME
        for f in freed:
            f.jailed = False
            f.invuln = 3.0
            f.path = []
            f.mission_slow = 0.0
        if self.spec is not None:
            self.spec = None
        self.stats["rescue"] += len(freed)
        self.notify(f"{opener}가 {used}로 감옥문을 열었다! 도둑 {len(freed)}명 탈출", (120, 255, 160), "door")

    def use_lockpick(self, t):
        """수감 중에만 사용. 시도마다 LOCKPICK_OPEN_CHANCE 확률로 감옥문이 즉시 열린다."""
        if not t.jailed or t.inv["lockpick"] <= 0 or t.use_cd > 0 or self.door_open > 0:
            return False
        t.inv["lockpick"] -= 1
        t.use_cd = LOCKPICK_COOLDOWN
        self.stats["use_lockpick"] += 1
        if random.random() < LOCKPICK_OPEN_CHANCE:
            self.release_prisoners(t.name, "락픽")
        else:
            self.float(t.x, t.y - 30, "딸깍... 실패", (200, 205, 215))
            self.sfx("click", t.x, t.y, 0.8)
        return True

    def jail_spots(self, n):
        inner = self.map.prison_inner.inflate(-60, -60)
        pts = []
        for _ in range(n):
            p = (inner.centerx, inner.centery)
            for _try in range(30):
                p = (self.rng.randint(inner.left, inner.right), self.rng.randint(inner.top, inner.bottom - 30))
                if all(dist(p[0], p[1], q[0], q[1]) > 55 for q in pts):
                    break
            pts.append(p)
        return pts

    # ----- 아이템 사용 -----
    def can_craft(self, t, rid):
        r = RECIPE_MAP[rid]
        if rid in ("boots", "shield", "flare", "passport") and t.inv[rid] > 0:
            return False
        if rid == "lockpick" and t.inv[rid] >= 4:
            return False
        if rid in ("key1", "key2") and t.inv[rid] >= 2:
            return False
        return all(t.inv[k] >= n for k, n in r[2].items())

    def craft(self, t, rid):
        if t.jailed or not self.can_craft(t, rid):
            return False
        for k, n in RECIPE_MAP[rid][2].items():
            t.inv[k] -= n
        t.inv[rid] += CRAFT_YIELD.get(rid, 1)
        self.stats["craft"] += 1
        self.sfx("craft", t.x, t.y, 0.8)
        if t.is_player:
            self.float(t.x, t.y - 34, f"{ITEM_KR[rid]} 완성!", (160, 255, 200))
        return True

    def use_item(self, t, item, ax, ay):
        if t.inv[item] <= 0 or t.stun > 0 or t.jailed:
            return False
        d = dist(t.x, t.y, ax, ay)
        ang = math.atan2(ay - t.y, ax - t.x)
        dx, dy = math.cos(ang), math.sin(ang)
        if item == "bottle":
            self.projs.append(Proj("bottle", t.x, t.y, dx, dy, 780, 440, t))
            self.sfx("throw", t.x, t.y)
        elif item == "sand":
            self.projs.append(Proj("sand", t.x, t.y, dx, dy, 680, 300, t))
            self.sfx("throw", t.x, t.y)
        elif item == "flour":
            self.projs.append(Proj("flour", t.x, t.y, dx, dy, 520, min(d, 340), t))
            self.sfx("throw", t.x, t.y)
        elif item == "can":
            self.projs.append(Proj("can", t.x, t.y, dx, dy, 520, min(d, 420), t))
            self.sfx("throw", t.x, t.y)
        elif item == "molotov":
            self.projs.append(Proj("molotov", t.x, t.y, dx, dy, 520, min(d, 380), t))
            self.sfx("throw", t.x, t.y)
        elif item == "smoke1":
            t.hidden, t.boost, t.boost_mult = 6.0, 6.0, 1.30
            self.clouds.append(Cloud("smoke", t.x, t.y, 110, 7.0))
            self.sfx("smoke", t.x, t.y)
        elif item == "smoke2":
            t.hidden, t.boost, t.boost_mult = 11.0, 11.0, 1.50
            self.clouds.append(Cloud("smoke2", t.x, t.y, 190, 11.0))
            self.sfx("smoke", t.x, t.y)
        elif item == "trap":
            self.traps.append(Misc(t.x, t.y, 60.0, arm=0.7, owner=t))
            self.sfx("trap_set", t.x, t.y)
        else:
            return False
        t.inv[item] -= 1
        self.stats["use_" + item] += 1
        t.use_cd = 0.5
        return True

    def use_ability(self, p, ax, ay):
        if not p.ability or p.stun > 0:
            return False
        if p.ability_cd > 0:
            if p.is_player:
                self.sfx("error", vol=0.6)
            return False
        ang = math.atan2(ay - p.y, ax - p.x)
        dx, dy = math.cos(ang), math.sin(ang)
        if p.ability == "taser":
            self.projs.append(Proj("taser", p.x, p.y, dx, dy, 950, 540, p))
            self.sfx("taser", p.x, p.y)
        elif p.ability == "drone":
            self.drones.append(Misc(p.x, p.y, 20.0, r=380, owner=p, ang=0.0))  # 내 위치에 소환
            self.notify(f"{p.name}가 드론을 설치했다", (150, 200, 255), None)
            self.sfx("drone", p.x, p.y)
        elif p.ability == "spike":
            d = min(dist(p.x, p.y, ax, ay), 260)
            self.strips.append(Misc(p.x + dx * d, p.y + dy * d, 28.0, uses=2, ang=ang))
            self.sfx("spike", p.x, p.y)
        p.ability_cd = ABILITY_CD[p.ability]
        self.stats["ability_" + p.ability] += 1
        return True

    # ----- 경찰 XP -----
    def add_xp(self, p, n):
        if p.level >= 3:
            return
        p.xp += n
        while p.level < 3 and p.xp >= LEVEL_XP[p.level]:
            p.level += 1
            self.notify(f"{p.name} 레벨 업! Lv.{p.level}", (255, 220, 100))
            self.sfx("levelup", p.x, p.y)
            self.float(p.x, p.y - 40, f"LEVEL {p.level}!", (255, 220, 100))
            self.stats["levelup"] += 1
            if p.level == 3 and p.ability is None:
                if p.remote:
                    self.ev.append(["c", p.uid])
                elif p.is_player and not self.autoplay:
                    self.panel = "choose"
                else:
                    self.set_ability(p, random.choice(list(ABILITY_KR)))
        if p.level >= 3:
            p.xp = min(p.xp, LEVEL_XP[2])

    def set_ability(self, p, ab):
        p.ability = ab
        p.ability_cd = 3.0
        self.notify(f"{p.name} 특수능력 획득: {ABILITY_KR[ab]}", (255, 200, 120))

    # ----- 체포 -----
    def try_catch(self, p, t):
        if t.jailed or t.invuln > 0 or p.stun > 0 or p.root > 0:
            return
        if t.inv["shield"] > 0:
            t.inv["shield"] -= 1
            t.invuln = 1.8
            p.stun = max(p.stun, 1.6)
            self.notify(f"{t.name}의 방패가 체포를 막았다!", (200, 220, 255), "shield")
            self.stats["shield_block"] += 1
            return
        t.jailed = True
        t.hidden = t.boost = t.revealed = 0
        t.stun = t.root = 0
        t.slow = 0
        t.path = []
        t.mission_carry = None
        t.mission_slow = 0.0
        taken = []
        for k in CRAFTED:
            n = t.inv[k]
            if k == "lockpick":   # 락픽은 개당 90% 확률로 압수를 피한다
                kept = sum(1 for _ in range(n) if random.random() < LOCKPICK_KEEP_CHANCE)
                taken.extend([k] * (n - kept))
                t.inv[k] = kept
                continue
            taken.extend([k] * n)
            t.inv[k] = 0
        p.evidence.extend(taken)
        p.catches += 1
        self.stats["catch"] += 1
        t.x, t.y = self.jail_spots(1)[0]
        t.jail_goal = None
        extra = f" (압수 {len(taken)}개)" if taken else ""
        if t.inv["lockpick"]:
            extra += f" (락픽 {t.inv['lockpick']}개 은닉)"
        self.notify(f"{p.name}가 {t.name}를 체포!{extra}", (255, 140, 120), "catch")
        self.float(p.x, p.y - 30, f"+{CATCH_XP} XP", (255, 230, 130))
        self.add_xp(p, CATCH_XP)

    def deposit(self, p):
        if not p.evidence:
            return
        xp = sum(EVIDENCE_XP[k] for k in p.evidence)
        self.notify(f"{p.name} 압수품 {len(p.evidence)}개 제출 (+{xp} XP)", (170, 210, 255))
        self.sfx("deposit", p.x, p.y)
        self.float(p.x, p.y - 30, f"압수품 +{xp} XP", (170, 210, 255))
        self.stats["deposit"] += len(p.evidence)
        p.evidence = []
        self.add_xp(p, xp)

    # ----- 시야 (AI·플레이어 공유) -----
    def police_can_see(self, p, t):
        if t.jailed:
            return True
        d = dist(p.x, p.y, t.x, t.y)
        if t.revealed > 0 and d < 900:
            return True
        if t.hidden > 0:
            return d < 110
        if self.police_sees_now(p, t, d):
            p.seen_until[id(t)] = self.elapsed + SPOT_MEMORY
            return True
        # 시야각/거리를 막 벗어났어도 SPOT_MEMORY 동안은 보이는 것으로 판정
        return p.seen_until.get(id(t), -1.0) > self.elapsed

    def police_sees_now(self, p, t, d):
        if d >= p.sight():
            return False
        angle_to = math.atan2(t.y - p.y, t.x - p.x)
        angle_delta = abs((angle_to - p.face + math.pi) % (2 * math.pi) - math.pi)
        if not (angle_delta <= POLICE_FOV / 2 or d < 105):
            return False
        return self.los(p.x, p.y, t.x, t.y, 28)

    def police_scan(self, p):
        best, bd = None, 1e9
        for t in self.thieves:
            if t.jailed:
                continue
            d = dist(p.x, p.y, t.x, t.y)
            if d < bd and self.police_can_see(p, t):
                best, bd = t, d
        if best:
            p.target, p.seeing = best, True
            p.last_seen = [best.x, best.y, 0.0]
            p.lost = 0
        else:
            p.seeing = False

    # ----- AI: 경찰 -----
    def police_ai(self, p, dt):
        if p.stun > 0 or p.root > 0 or self.head_start > 0:
            return
        if p.blind > 0:
            p.wander_t -= dt
            if p.wander_t <= 0:
                a = random.random() * math.tau
                p.wander = (math.cos(a), math.sin(a))
                p.wander_t = 0.6
            self.drive(p, p.wander[0], p.wander[1], dt, 0.7)
            return
        p.vis_t -= dt
        if p.vis_t <= 0:
            p.vis_t = 0.22 + random.random() * 0.1
            self.police_scan(p)
        if not p.seeing and not p.invest:
            for n in self.noises:
                if dist(p.x, p.y, n.x, n.y) < 850:
                    p.invest = [n.x, n.y, 7.0]
                    break
        self.police_ai_ability(p)
        if p.seeing and p.target and not p.target.jailed:
            t = p.target
            d = dist(p.x, p.y, t.x, t.y)
            lead = min(0.35, d / 700)
            self.nav_to(p, t.x + t.vx * lead, t.y + t.vy * lead, dt, 6)
            return
        if p.last_seen and p.last_seen[2] < 4.0:
            p.last_seen[2] += dt
            if self.nav_to(p, p.last_seen[0], p.last_seen[1], dt, 30):
                p.last_seen = None
            return
        if p.alert and not (p.guard and self.jailed_thieves()):
            p.alert[2] -= dt
            if p.alert[2] > 0 and not self.nav_to(p, p.alert[0], p.alert[1], dt, 90):
                return
            p.alert = None
        if p.evidence:
            z = self.map.station_zone
            self.nav_to(p, z.centerx, z.centery + 20, dt, 30)
            return
        if p.invest:
            if self.nav_to(p, p.invest[0], p.invest[1], dt, 40):
                p.invest = None
            return
        if p.guard and self.jailed_thieves():
            p.patrol_t -= dt
            if p.patrol_goal is None or p.patrol_t <= 0:
                gx, gy = self.map.gate_out
                a = random.random() * math.tau
                p.patrol_goal = (gx + math.cos(a) * 170, gy + math.sin(a) * 120)
                p.patrol_t = 4.0
            self.nav_to(p, p.patrol_goal[0], p.patrol_goal[1], dt, 40)
            return
        p.patrol_t -= dt
        if p.patrol_goal is None or p.patrol_t <= 0:
            r = random.random()
            if r < 0.25:
                # 순찰 일부는 미션 지점 (도둑이 반드시 오는 곳)
                s = random.choice(self.mission_sites)
                p.patrol_goal = (s["x"], s["y"])
            elif r < 0.85:
                c = random.choice(self.cans)
                p.patrol_goal = (c["x"], c["y"])
            else:
                p.patrol_goal = (random.randint(150, WORLD_W - 150), random.randint(150, WORLD_H - 150))
            p.patrol_t = 14.0
        if self.nav_to(p, p.patrol_goal[0], p.patrol_goal[1], dt, 70):
            p.patrol_goal = None

    def police_ai_ability(self, p):
        if not p.ability or p.ability_cd > 0:
            return
        t = p.target
        if p.ability == "taser" and p.seeing and t:
            d = dist(p.x, p.y, t.x, t.y)
            if 80 < d < 460 and self.los(p.x, p.y, t.x, t.y, 30):
                self.use_ability(p, t.x + t.vx * 0.25, t.y + t.vy * 0.25)
        elif p.ability == "drone" and not p.seeing and not p.invest:
            self.use_ability(p, p.x, p.y)
        elif p.ability == "spike" and p.seeing and t:
            d = dist(p.x, p.y, t.x, t.y)
            if 140 < d < 380:
                self.use_ability(p, t.x + t.vx * 0.6, t.y + t.vy * 0.6)

    # ----- AI: 도둑 -----
    def thief_ai(self, t, dt):
        if t.jailed:
            if t.inv["lockpick"] > 0 and t.use_cd <= 0:
                self.use_lockpick(t)
            t.wander_t -= dt
            if t.jail_goal is None or t.wander_t <= 0:
                t.jail_goal = self.jail_spots(1)[0]
                t.wander_t = 3 + random.random() * 3
            if dist(t.x, t.y, *t.jail_goal) > 8:
                self.drive(t, t.jail_goal[0] - t.x, t.jail_goal[1] - t.y, dt)
            return
        if t.stun > 0 or t.root > 0:
            return
        t.scan_t -= dt
        if t.scan_t <= 0:
            t.scan_t = 0.18 + random.random() * 0.1
            th = []
            for p in self.police:
                d = dist(t.x, t.y, p.x, p.y)
                if d < FLEE_TRIGGER and (d < 230 or self.los(t.x, t.y, p.x, p.y, 36)):
                    th.append((d, p))
            th.sort(key=lambda z: z[0])
            t.threats = [p for _, p in th[:3]]
        if t.esc:
            # 탈출 중에는 도망가지 않고 끝까지 버틴다 (예전엔 도망쳐서 탈출이 매번 취소됐음)
            if t.threats:
                near = t.threats[0]
                self.thief_ai_items(t, near, dist(t.x, t.y, near.x, near.y))
            t.moving = False
            t.vx = t.vy = 0
            self.update_interact(t, dt, True, False)
            return
        if t.threats:
            near = t.threats[0]
            self.thief_ai_items(t, near, dist(t.x, t.y, near.x, near.y))
            self.thief_flee(t, dt)
            return
        t.flee_a = None
        if t.watched and t.cctv_t > 1.0 and not t.mission_carry:
            c = self.interact_candidate(t)
            if not (c and c[0] in ("mission", "escape", "dropoff")):   # 중요한 일이 아니면 감시 범위를 벗어난다
                if self.thief_leave_cctv(t, dt):
                    return
        self.thief_ai_craft(t)
        key = t.inv["key1"] or t.inv["key2"]
        jailed = self.jailed_thieves()
        m = self.map
        if jailed and key and self.door_open <= 0:
            gx, gy = m.gate_out
            if dist(t.x, t.y, m.door.centerx, m.door.centery) < 100:
                t.moving = False
                t.vx = t.vy = 0
                self.update_interact(t, dt, True, False)
            else:
                self.nav_to(t, gx, gy + 10, dt, 30)
            return
        if self.thief_ai_objective(t, dt):
            return
        c = t.loot_can
        if c is None or c["cd"] > 0:
            cand = [x for x in self.cans if x["cd"] <= 0 and
                    all(dist(x["x"], x["y"], p.x, p.y) > 260 for p in self.police)]
            if cand:
                cand.sort(key=lambda x: dist(t.x, t.y, x["x"], x["y"]) + random.random() * 250)
                c = t.loot_can = cand[0]
            else:
                c = None
        if c:
            if dist(t.x, t.y, c["x"], c["y"]) < 44:
                t.moving = False
                t.vx = t.vy = 0
                self.update_interact(t, dt, True, False)
            else:
                self.nav_to(t, c["x"], c["y"], dt, 40)

    def thief_ai_objective(self, t, dt):
        """AI 도둑 개인 목표: 쉬운 미션 -> 어려운 미션 -> (미술품 운반) -> 탈출. 경찰 출동 전에는 미션 금지."""
        if not t.worker or self.head_start > 0 or self.elapsed < t.work_after:
            return False

        def go(x, y, hold):
            if dist(t.x, t.y, x, y) < hold:
                t.moving = False
                t.vx = t.vy = 0
                self.update_interact(t, dt, True, False)
            else:
                self.nav_to(t, x, y, dt, 50)

        if t.mission_carry:
            ex = min((self.heli_exit, self.boat_exit), key=lambda e: dist(t.x, t.y, e["x"], e["y"]))
            go(ex["x"], ex["y"], 70)
            return True
        if t.hard_done and t.easy_done:
            kind = "heli" if t.inv["flare"] else "boat" if t.inv["passport"] else None
            if kind is None:
                return False
            ex = self.heli_exit if kind == "heli" else self.boat_exit
            go(ex["x"], ex["y"], 70)
            return True
        wanted = ("house", "jewelry") if not t.easy_done else ("vault", "museum")
        sites = [x for x in self.mission_sites if x["id"] in wanted and self.can_do_site(t, x)]
        if not sites:
            return False
        site = min(sites, key=lambda z: dist(t.x, t.y, z["x"], z["y"]))
        go(site["x"], site["y"], 60)
        return True

    def thief_ai_craft(self, t):
        if t.craft_cd > 0:
            return
        t.craft_cd = 1.5
        jailed = bool(self.jailed_thieves())
        has_key = t.inv["key1"] or t.inv["key2"]
        order = ["key1", "key2", "shield", "boots", "lockpick", "smoke1", "trap", "molotov", "smoke2"]
        if t.worker and (t.easy_done or t.hard_done or self.elapsed > 240):
            order = ["key1", "flare", "passport"] + order[1:]
        for rid in order:
            if rid == "key1" and has_key:
                continue
            if rid == "key2" and not t.inv["key1"]:
                continue
            if rid in ("smoke1", "trap", "molotov", "smoke2") and t.inv[rid] >= 2:
                continue
            if rid == "passport" and t.inv["flare"]:
                continue
            if rid in ("smoke1", "trap", "molotov", "smoke2", "shield", "boots") and jailed and not has_key:
                continue
            if self.can_craft(t, rid):
                self.craft(t, rid)
                return

    def thief_ai_items(self, t, p, d):
        if t.use_cd > 0:
            return
        los = self.los(t.x, t.y, p.x, p.y, 30)
        lead = d / 700
        ax, ay = p.x + p.vx * lead, p.y + p.vy * lead
        if d < 240 and t.hidden <= 0 and (t.inv["smoke2"] or t.inv["smoke1"]):
            self.use_item(t, "smoke2" if t.inv["smoke2"] else "smoke1", t.x, t.y)
        elif d < 340 and los and t.inv["bottle"] and p.stun <= 0:
            self.use_item(t, "bottle", ax, ay)
        elif d < 300 and los and t.inv["molotov"] and p.stun <= 0:
            self.use_item(t, "molotov", p.x, p.y)
        elif d < 240 and los and t.inv["sand"] > (3 if not (t.inv["key1"] or t.inv["key2"]) else 1) and p.blind <= 0:
            self.use_item(t, "sand", ax, ay)
        elif d < 270 and t.inv["trap"]:
            self.use_item(t, "trap", t.x, t.y)
        elif d < 250 and los and t.inv["flour"] and p.slow <= 0:
            self.use_item(t, "flour", p.x, p.y)
        else:
            return
        t.use_cd = 0.9

    def thief_flee(self, t, dt):
        """도주 방향은 0.1초마다만 재계산 (16방향 x 충돌검사가 비싸다)."""
        t.flee_cd -= dt
        if t.flee_a is None or t.flee_cd <= 0:
            t.flee_cd = 0.1
            thr = t.threats
            best, bs = None, -1e9
            for i in range(16):
                a = i * math.pi / 8
                dx, dy = math.cos(a), math.sin(a)
                free = 0
                for k in range(1, 7):
                    if self.blocked(rect_at(t.x + dx * 40 * k, t.y + dy * 40 * k)):
                        break
                    free = k
                if free < 2:
                    continue
                px, py = t.x + dx * 40 * free, t.y + dy * 40 * free
                sc = free * 14
                for p in thr:
                    d0 = dist(t.x, t.y, p.x, p.y)
                    d1 = dist(px, py, p.x, p.y)
                    sc += (d1 - d0) * 1.6 + min(d1, 500) * 0.4
                if t.flee_a is not None:
                    sc += 55 * math.cos(a - t.flee_a)
                if sc > bs:
                    best, bs = a, sc
            t.flee_a = best if best is not None else random.random() * math.tau
        self.drive(t, math.cos(t.flee_a), math.sin(t.flee_a), dt)

    # ----- 업데이트 -----
    def update(self, dt):
        if self.state != "play" or self.paused:
            return
        ts = 1.0 if self.mp else (0.25 if self.panel == "cctv" else (0.15 if self.panel else 1.0))
        dt *= ts
        self.tick += 1
        self.time_left -= dt
        self.elapsed += dt
        if self.head_start > 0:
            self.head_start -= dt
            if self.head_start <= 0:
                self.notify("경찰 출동!", (140, 190, 255), "alert")
        m = self.map
        for a in self.thieves + self.police:
            a.tick_status(dt)
        for c in self.cans:
            if c["cd"] > 0:
                c["cd"] = max(0, c["cd"] - dt)
        if self.door_open > 0:
            self.door_open -= dt
            if self.door_open <= 0:
                for a in self.thieves + self.police:
                    if m.prison_inner.collidepoint(a.x, a.y):
                        a.x, a.y = m.gate_out[0] + random.randint(-30, 30), m.gate_out[1] + 20
        for t in self.thieves:
            if t.remote:
                self.remote_thief_input(t, dt)
            elif t.is_player and not self.autoplay:
                self.player_thief_input(t, dt)
            else:
                self.thief_ai(t, dt)
        for p in self.police:
            if p.remote:
                self.remote_police_input(p, dt)
            elif p.is_player and not self.autoplay:
                self.player_police_input(p, dt)
            else:
                self.police_ai(p, dt)
        if any(t.escaped for t in self.thieves):
            self.thieves = [t for t in self.thieves if not t.escaped]
        self.update_projectiles(dt)
        self.update_world_objects(dt)
        if self.role == "police" and not self.autoplay and self.player in self.police and not self.player.remote:
            self.player.cctv_watch = (self.cctv_index % len(self.cctvs)) if self.panel == "cctv" else None
        self.update_cctv(dt)
        # 개인 탈출 상태 정리: 체포되거나 탈출구에서 멀어지면 취소, 진행 중이면 3초마다 위치 신호
        for t in self.thieves:
            if t.esc:
                ex = self.heli_exit if t.esc["kind"] == "heli" else self.boat_exit
                if t.jailed:
                    self.cancel_escape(t, f"{t.name} 탈출 중 체포되어 탈출이 취소되었습니다")
                elif dist(t.x, t.y, ex["x"], ex["y"]) > 180:
                    self.cancel_escape(t, f"{t.name} 탈출구를 벗어나 탈출이 취소되었습니다 (아이템 환불)")
                else:
                    t.esc_alert -= dt
                    if t.esc_alert <= 0:
                        t.esc_alert = 3.0
                        self.alert_police(ex["x"], ex["y"], ALERT_TTL)
        for p in self.police:
            for t in self.thieves:
                if not t.jailed and dist(p.x, p.y, t.x, t.y) < CATCH_RADIUS:
                    self.try_catch(p, t)
            if p.evidence and m.station_zone.collidepoint(p.x, p.y):
                self.deposit(p)
        # 종료 판정: 남은 자유 도둑이 없으면 탈출 인원으로 판정, 시간 종료는 무승부
        free = self.free_thieves()
        if self.state == "play":
            e, n = self.escaped_n, self.n_total
            if not free:
                if e >= self.escape_goal():
                    self.finish("thief", f"도둑 {e}/{n}명 탈출 성공")
                elif e == 0:
                    self.finish("police", "모든 도둑이 체포되었습니다")
                else:
                    self.finish("police", f"탈출 {e}명뿐 - 남은 {len(self.thieves)}명은 체포되었습니다")
            elif self.time_left <= 0:
                self.finish("draw", f"시간 종료 - 탈출 {e}명 / 수감 {len(self.thieves) - len(free)}명 / 자유 {len(free)}명")
        self.update_cosmetics(dt)
        if self.mp == "host":
            self.host_net_tick(dt)

    def update_cosmetics(self, dt):
        for f in self.feed:
            f[1] -= dt
        self.feed = [f for f in self.feed if f[1] > 0]
        for f in self.ftexts:
            f.ttl -= dt
            f.y -= 22 * dt
        self.ftexts = [f for f in self.ftexts if f.ttl > 0]
        foc = self.player
        if self.role == "thief":
            pl = self.player
            if not pl.jailed and not pl.escaped:
                self.spec = None
            elif self.spec is not None and (self.spec.jailed or self.spec.escaped):
                self.spec = None
            if pl.escaped and self.spec is None:      # 탈출 후에는 남은 동료를 자동 관전
                fr = [t for t in self.free_thieves() if t is not pl]
                if fr:
                    self.spec = fr[0]
            if self.spec is not None:
                foc = self.spec
        self.cam[0] = clamp(foc.x - W / 2, 0, WORLD_W - W)
        self.cam[1] = clamp(foc.y - H / 2, 0, WORLD_H - H)
        self.update_audio_mood(dt)

    def update_audio_mood(self, dt):
        """위험 거리 기반 심장 박동 + 평상시/추격 BGM 전환."""
        self.mood_t -= dt
        if self.mood_t <= 0:
            self.mood_t = 0.25
            me = self.player
            danger = 1e9
            if self.role == "thief" and not me.jailed and not me.escaped:
                for p in self.police:
                    d = dist(p.x, p.y, me.x, me.y)
                    if d < 420 and d < danger and self.police_can_see(p, me):
                        danger = d
            elif self.role == "police":
                for t in self.thieves:
                    if not t.jailed and self.police_can_see(me, t):
                        danger = min(danger, dist(me.x, me.y, t.x, t.y))
            self.danger = danger
            self.audio.set_music("chase" if danger < 420 else "calm")
        self.hb_t -= dt
        if self.role == "thief" and self.danger < 420 and self.hb_t <= 0:
            f = self.danger / 420.0
            self.hb_t = 0.35 + f * 0.7
            self.audio.play("heartbeat", 0.35 + (1 - f) * 0.65)

    def finish(self, winner, why):
        if self.state != "play":
            return
        self.state = "over"
        self.result = (winner, why)
        self.log.append("RESULT " + winner + " " + why)
        if self.mp == "host" and self.net:
            self.net.send({"t": "down", "to": "all", "d": {"k": "over", "w": winner, "why": why, "st": dict(self.stats)}})
        mine = (winner == "thief") == (self.role == "thief")
        self.audio.play("deposit" if winner == "draw" else ("escape" if mine else "lose"), 0.9)
        self.audio.set_music(None)

    def player_thief_input(self, t, dt):
        k = pygame.key.get_pressed()
        mx = (k[pygame.K_d] or k[pygame.K_RIGHT]) - (k[pygame.K_a] or k[pygame.K_LEFT])
        my = (k[pygame.K_s] or k[pygame.K_DOWN]) - (k[pygame.K_w] or k[pygame.K_UP])
        if self.panel:
            mx = my = 0
        moving = bool(mx or my)
        t.cand = None
        if t.jailed:
            self.drive(t, mx, my, dt)
            hb = t.hotbar()
            if t.sel not in hb:
                t.sel = hb[0] if hb else None
            return
        wants = bool(k[pygame.K_e]) and not self.panel
        self.update_interact(t, dt, wants, moving)
        self.drive(t, mx, my, dt)
        hb = t.hotbar()
        if t.sel not in hb:
            t.sel = hb[0] if hb else None

    def near_cctv(self, p, r=72):
        best, bd = None, r
        for cam in self.cctvs:
            d = dist(p.x, p.y, cam["x"], cam["y"])
            if d < bd:
                best, bd = cam, d
        return best

    def player_police_input(self, p, dt):
        k = pygame.key.get_pressed()
        mx = (k[pygame.K_d] or k[pygame.K_RIGHT]) - (k[pygame.K_a] or k[pygame.K_LEFT])
        my = (k[pygame.K_s] or k[pygame.K_DOWN]) - (k[pygame.K_w] or k[pygame.K_UP])
        if self.panel or self.head_start > 0:
            mx = my = 0
        # CCTV: 가까이 가서 E 길게 (경찰 전용)
        p.cctv_near = self.near_cctv(p)
        if not k[pygame.K_e]:
            p.cctv_lock = False
        if p.cctv_near and k[pygame.K_e] and not self.panel and not (mx or my) and not p.cctv_lock:
            p.cctv_t += dt
            if p.cctv_t >= 0.8:
                p.cctv_t = 0.0
                p.cctv_lock = True
                self.cctv_index = self.cctvs.index(p.cctv_near)
                self.panel = "cctv"
                self.notify("CCTV 감시 화면에 접속했습니다.", (140, 220, 255), "cctv")
        else:
            p.cctv_t = 0.0
        self.drive(p, mx, my, dt)

    def mouse_world(self):
        mx, my = self.mouse_pos()
        return mx + self.cam[0], my + self.cam[1]

    def mouse_pos(self):
        wx, wy = pygame.mouse.get_pos()
        ww, wh = self.window.get_size()
        sc = min(ww / W, wh / H)
        ox, oy = (ww - W * sc) / 2, (wh - H * sc) / 2
        return (wx - ox) / sc, (wy - oy) / sc

    def update_projectiles(self, dt):
        keep = []
        for pr in self.projs:
            step = pr.speed * dt
            nx, ny = pr.x + pr.dx * step, pr.y + pr.dy * step
            pr.traveled += step
            if self.blocked(rect_at(nx, ny, 5)):
                self.proj_land(pr)
                continue
            pr.x, pr.y = nx, ny
            done = False
            if pr.kind in ("bottle", "sand"):
                for p in self.police:
                    if dist(pr.x, pr.y, p.x, p.y) < 22:
                        if pr.kind == "bottle":
                            p.stun = max(p.stun, 3.0)
                            self.notify(f"{p.name}가 유리병에 맞아 기절!", (140, 255, 180))
                            self.float(p.x, p.y - 30, "기절!", (140, 255, 180))
                            self.noises.append(Misc(pr.x, pr.y, 0.6))
                            self.sfx("glass", pr.x, pr.y)
                            self.sfx("stun", pr.x, pr.y, 0.7)
                        else:
                            p.blind = max(p.blind, 3.0)
                            self.apply_slow(p, 0.6, 3.0)
                            self.float(p.x, p.y - 30, "실명!", (240, 220, 150))
                            self.sfx("sand", pr.x, pr.y)
                        self.stats["hit_" + pr.kind] += 1
                        done = True
                        break
            elif pr.kind == "taser":
                for t in self.thieves:
                    if not t.jailed and dist(pr.x, pr.y, t.x, t.y) < 22:
                        t.stun = max(t.stun, 2.5)
                        t.revealed = 3.0
                        self.float(t.x, t.y - 30, "감전!", (255, 255, 120))
                        self.sfx("stun", t.x, t.y)
                        self.stats["hit_taser"] += 1
                        done = True
                        break
            if done:
                continue
            if pr.traveled >= pr.maxd:
                self.proj_land(pr)
                continue
            keep.append(pr)
        self.projs = keep

    def proj_land(self, pr):
        x, y = pr.x, pr.y
        if pr.kind == "flour":
            self.clouds.append(Cloud("flour", x, y, 95, 5.0))
            self.sfx("smoke", x, y, 0.7)
        elif pr.kind == "can":
            self.noises.append(Misc(x, y, 5.0))
            self.stats["noise"] += 1
            self.sfx("can", x, y)
        elif pr.kind == "molotov":
            self.clouds.append(Cloud("fire", x, y, 85, 6.0))
            self.sfx("fire", x, y)
        elif pr.kind == "bottle":
            self.noises.append(Misc(x, y, 3.0))
            self.sfx("glass", x, y)

    def update_world_objects(self, dt):
        for pg in self.pings:
            pg.ttl -= dt
        self.pings = [pg for pg in self.pings if pg.ttl > 0]
        for n in self.noises:
            n.ttl -= dt
        self.noises = [n for n in self.noises if n.ttl > 0]
        for c in self.clouds:
            c.ttl -= dt
            smoky = c.kind in ("smoke", "smoke2")
            if smoky:
                for t in self.thieves:
                    if not t.jailed and dist(t.x, t.y, c.x, c.y) < c.r:
                        t.hidden = max(t.hidden, 0.35)
            for p in self.police:
                if dist(p.x, p.y, c.x, c.y) < c.r:
                    if c.kind in ("flour", "smoke2"):
                        self.apply_slow(p, 0.5, 0.35)
                        p.dusty = 0.4
                    elif c.kind == "fire":
                        if p not in c.hit:
                            c.hit.add(p)
                            p.stun = max(p.stun, 2.2)
                            self.float(p.x, p.y - 30, "화상!", (255, 160, 90))
                            self.sfx("stun", p.x, p.y)
                            self.stats["hit_molotov"] += 1
                        else:
                            self.apply_slow(p, 0.6, 0.35)
        self.clouds = [c for c in self.clouds if c.ttl > 0]
        for tr in self.traps:
            tr.ttl -= dt
            tr.arm -= dt
            if tr.arm <= 0:
                for p in self.police:
                    if dist(p.x, p.y, tr.x, tr.y) < 26:
                        p.root = max(p.root, 3.0)
                        tr.ttl = 0
                        self.float(p.x, p.y - 30, "함정!", (255, 220, 100))
                        self.sfx("trap_hit", p.x, p.y)
                        self.stats["hit_trap"] += 1
                        break
        self.traps = [x for x in self.traps if x.ttl > 0]
        for s in self.strips:
            s.ttl -= dt
            for t in self.thieves:
                if not t.jailed and dist(t.x, t.y, s.x, s.y) < 36 and s.uses > 0:
                    self.apply_slow(t, 0.35, 3.5)
                    s.uses -= 1
                    self.float(t.x, t.y - 30, "펑크!", (255, 180, 120))
                    self.sfx("trap_hit", t.x, t.y)
                    self.stats["hit_spike"] += 1
        self.strips = [s for s in self.strips if s.ttl > 0 and s.uses > 0]
        for d in self.drones:
            d.ttl -= dt
            d.ang += dt * 9
            for t in self.thieves:
                if not t.jailed and dist(t.x, t.y, d.x, d.y) < d.r:
                    t.revealed = max(t.revealed, 0.4)
        self.drones = [d for d in self.drones if d.ttl > 0]

    # ----------------------------------------------------------------------
    # 입력 이벤트
    # ----------------------------------------------------------------------

    # =====================================================================
    # 멀티플레이: 방장이 게임을 계산하고 참가자는 입력을 보내 화면 상태를 받는다
    # =====================================================================
    def cfg_path(self):
        return os.path.join(os.path.dirname(os.path.abspath(__file__)), "mp_config.json")

    def load_cfg(self):
        try:
            with open(self.cfg_path(), encoding="utf-8") as f:
                c = json.load(f)
            self.srv_addr = str(c.get("addr", self.srv_addr))
            self.nick = str(c.get("nick", self.nick))[:8]
            self.run_local_server = bool(c.get("local", True))
        except (OSError, ValueError):
            pass

    def save_cfg(self):
        try:
            with open(self.cfg_path(), "w", encoding="utf-8") as f:
                json.dump({"addr": self.srv_addr, "nick": self.nick, "local": self.run_local_server}, f, ensure_ascii=False)
        except OSError:
            pass

    def send_up(self, d):
        if self.net:
            self.net.send({"t": "up", "d": d})

    def send_down(self, d, to="all"):
        if self.net:
            self.net.send({"t": "down", "to": to, "d": d})

    def mp_open(self, create):
        self.mp_status = ""
        if pnet is None:
            self.mp_status = "police_thief_net.py 파일이 같은 폴더에 있어야 합니다"
            return False
        self.nick = (self.nick.strip() or "플레이어")[:8]
        addr = self.srv_addr.strip() or "127.0.0.1:7777"
        self.share_addr = addr
        own_relay = None
        if create and self.run_local_server:
            try:
                own_relay = pnet.Relay(port=pnet.parse_addr(addr)[1])
                own_relay.start()
                addr = "127.0.0.1:%d" % own_relay.port
                self.share_addr = "%s:%d" % (pnet.local_ip(), own_relay.port)
            except OSError:
                own_relay = None        # 이미 서버가 켜져 있으면 그 서버에 접속
        net = pnet.NetClient()
        try:
            net.connect(addr)
        except OSError as ex:
            self.mp_status = f"서버에 연결할 수 없습니다 ({ex})"
            if own_relay:
                own_relay.stop()
            return False
        if create:
            net.send({"t": "create", "name": self.nick})
        else:
            net.send({"t": "join", "code": self.code_input.strip().upper(), "name": self.nick})
        reply = net.wait(4.0)
        if not reply or reply.get("t") not in ("created", "joined"):
            self.mp_status = (reply or {}).get("msg") or "서버 응답이 없습니다"
            net.close()
            if own_relay:
                own_relay.stop()
            return False
        self.net, self.relay = net, own_relay
        self.room_code, self.my_pid = reply["code"], reply["pid"]
        self.mp = "host" if create else "guest"
        self.save_cfg()
        self.lobby = {"players": {0: {"name": self.nick, "role": None}} if create else {}, "n": self.n_thieves}
        self.state = "lobby"
        self.audio.play("click", 0.6)
        return True

    def mp_leave(self, status=""):
        if self.net:
            self.net.close()
            self.net = None
        if self.relay:
            self.relay.stop()
            self.relay = None
        was = self.mp
        self.mp = None
        self.panel = None
        self.paused = False
        if was is not None or self.state in ("lobby", "play", "over"):
            self.state = "menu"
        self.mp_status = status
        self.audio.set_music(None)

    def mp_lost(self, msg):
        self.mp_leave(msg)
        self.state = "mp_menu"

    def leave_round(self):
        if self.mp:
            self.mp_leave()
        else:
            self.state = "menu"
            self.audio.set_music(None)

    def leave_buttons(self):
        return {"yes": pygame.Rect(W // 2 - 190, 340, 170, 50), "no": pygame.Rect(W // 2 + 20, 340, 170, 50)}

    def mp_poll(self):
        if not self.net:
            return
        for m in self.net.poll():
            t = m.get("t")
            if t == "closed":
                if self.mp:
                    self.mp_lost("서버와 연결이 끊어졌습니다")
                return
            if self.mp == "host":
                if t == "peer_join":
                    self.host_peer_join(m["pid"], m.get("name", ""))
                elif t == "peer_leave":
                    self.host_peer_leave(m["pid"])
                elif t == "from" and isinstance(m.get("d"), dict):
                    self.host_on_msg(m["pid"], m["d"])
            elif self.mp == "guest":
                if t == "msg" and isinstance(m.get("d"), dict):
                    self.guest_on_msg(m["d"])
                elif t == "room_closed":
                    self.mp_lost("방장이 방을 닫았습니다")
                    return

    # ----- 대기실 -----
    def lobby_slots(self):
        n = self.lobby["n"]
        return {"thief": n, "police": self.police_for(n)}

    def lobby_counts(self, skip=None):
        c = {"thief": 0, "police": 0}
        for pid, pl in self.lobby["players"].items():
            if pid != skip and pl["role"] in c:
                c[pl["role"]] += 1
        return c

    def lobby_ready(self):
        pls = self.lobby["players"]
        if not pls:
            return False, "참가자가 없습니다"
        if any(pl["role"] is None for pl in pls.values()):
            return False, "모든 참가자가 직업을 골라야 시작할 수 있습니다"
        return True, ""

    def host_send_lobby(self):
        self.send_down({"k": "lobby", "players": {str(p): v for p, v in self.lobby["players"].items()},
                        "n": self.lobby["n"]})

    def lobby_set_role(self, pid, role):
        pl = self.lobby["players"].get(pid)
        if pl is None or role not in ("thief", "police", None):
            return False
        if role is not None and self.lobby_counts(skip=pid)[role] >= self.lobby_slots()[role]:
            if pid == self.my_pid:
                self.mp_status = "그 직업의 자리가 모두 찼습니다"
            return False
        pl["role"] = role
        self.host_send_lobby()
        return True

    def lobby_set_n(self, n):
        n = int(clamp(n, 4, 8))
        c = self.lobby_counts()
        if c["thief"] > n or c["police"] > self.police_for(n):
            self.mp_status = "이미 고른 직업 인원보다 줄일 수 없습니다"
            return False
        self.lobby["n"] = self.n_thieves = n
        self.host_send_lobby()
        return True

    def mp_pick_role(self, role):
        if self.mp == "host":
            self.lobby_set_role(self.my_pid, role)
        elif self.mp == "guest":
            self.send_up({"k": "role", "role": role})
        self.audio.play("click", 0.5)

    def host_peer_join(self, pid, name):
        names = {pl["name"] for pl in self.lobby["players"].values()}
        base = (name or f"P{pid}")[:8]
        nm, i = base, 2
        while nm in names:
            nm, i = f"{base}{i}", i + 1
        self.lobby["players"][pid] = {"name": nm, "role": None}
        self.host_send_lobby()

    def host_peer_leave(self, pid):
        self.lobby["players"].pop(pid, None)
        if self.state == "lobby":
            self.host_send_lobby()
            return
        a = self.find_actor(pid)
        if a is not None:       # 게임 중 나가면 AI가 이어받는다
            a.remote, a.is_player = False, False
            if a.is_thief:
                a.worker, a.work_after = True, self.elapsed
            self.notify(f"{a.name} 접속 종료 - AI가 이어받습니다", (255, 200, 150))

    def find_actor(self, pid):
        for a in self.thieves + self.police:
            if a.pid == pid:
                return a
        return None

    def host_start_game(self):
        ok, why = self.lobby_ready()
        if not ok:
            self.mp_status = why
            return
        pls = self.lobby["players"]
        humans = {r: [(pid, pl["name"]) for pid, pl in sorted(pls.items()) if pl["role"] == r]
                  for r in ("thief", "police")}
        self.role = pls[self.my_pid]["role"]
        self.n_thieves = self.lobby["n"]
        self.humans_spec = humans
        if self.net:
            self.net.send({"t": "lock", "v": True})
        self.new_round(humans=humans)
        self.broadcast_start()

    def broadcast_start(self):
        self.send_down({"k": "start", "info": self.round_info,
                        "roles": {str(pid): pl["role"] for pid, pl in self.lobby["players"].items()}})

    def host_restart(self):
        if self.humans_spec is not None:
            self.new_round(humans=self.humans_spec)
            self.broadcast_start()

    # ----- 방장: 원격 입력 처리 -----
    def host_on_msg(self, pid, d):
        k = d.get("k")
        if k == "role":
            if self.state == "lobby":
                self.lobby_set_role(pid, d.get("role"))
            return
        a = self.find_actor(pid)
        if a is None or not a.remote:
            return
        if k == "in":
            try:
                a.rin = {"mx": clamp(float(d.get("mx", 0)), -1, 1), "my": clamp(float(d.get("my", 0)), -1, 1),
                         "e": bool(d.get("e")), "ts": time.time()}
            except (TypeError, ValueError):
                pass
        elif k == "act":
            try:
                self.host_apply_act(a, d)
            except (TypeError, ValueError, KeyError):
                pass

    def host_apply_act(self, a, d):
        kind = d.get("a")
        if a.is_thief:
            if kind == "use":
                self.do_use(a, d.get("sel"), float(d.get("x", 0)), float(d.get("y", 0)))
            elif kind == "craft" and d.get("rid") in RECIPE_MAP:
                self.craft(a, d["rid"])
        else:
            if kind == "ability":
                self.use_ability(a, float(d.get("x", 0)), float(d.get("y", 0)))
            elif kind == "choose":
                if a.level >= 3 and a.ability is None and d.get("ab") in ABILITY_KR:
                    self.set_ability(a, d["ab"])
            elif kind == "cctv":
                idx = d.get("idx")
                if idx is None:
                    a.cctv_watch = None
                elif isinstance(idx, int) and 0 <= idx < len(self.cctvs):
                    cam = self.cctvs[idx]
                    if self.head_start > 0 or dist(a.x, a.y, cam["x"], cam["y"]) < 160:
                        a.cctv_watch = idx

    def remote_input(self, a):
        r = a.rin
        if time.time() - r["ts"] > 1.0:       # 입력이 끊기면 멈춘다
            return 0.0, 0.0, False
        return r["mx"], r["my"], r["e"]

    def remote_thief_input(self, t, dt):
        mx, my, e = self.remote_input(t)
        if t.jailed:
            self.drive(t, mx, my, dt)
            return
        self.update_interact(t, dt, e, bool(mx or my))
        self.drive(t, mx, my, dt)

    def remote_police_input(self, p, dt):
        mx, my, _e = self.remote_input(p)
        if self.head_start > 0:
            mx = my = 0
        self.drive(p, mx, my, dt)

    # ----- 방장: 상태 전송 -----
    def host_net_tick(self, dt):
        self.snap_t -= dt
        if self.snap_t <= 0 and self.state == "play":
            self.snap_t = 1 / 15
            self.send_down(self.make_snapshot())

    def make_snapshot(self):
        def r(v):
            return round(v, 1) if isinstance(v, float) else v
        th, po = [], []
        for t in self.thieves:
            d = {"u": t.uid}
            for f in SNAP_THIEF_F:
                d[f] = r(getattr(t, f))
            d["inv"] = {k: v for k, v in t.inv.items() if v}
            d["ds"] = sorted(t.done_sites)
            d["mp"] = {k: round(v, 3) for k, v in t.mprog.items()}
            d["es"] = t.esc
            th.append(d)
        for q in self.police:
            d = {"u": q.uid}
            for f in SNAP_POLICE_F:
                d[f] = r(getattr(q, f))
            d["ev"] = len(q.evidence)
            po.append(d)
        sn = {"k": "snap", "tl": round(self.time_left, 2), "el": round(self.elapsed, 2),
              "hs": round(self.head_start, 2), "do": round(self.door_open, 2), "en": self.escaped_n,
              "th": th, "po": po, "esc": list(self.escaped_uids),
              "cans": [int(c["cd"] + 0.99) if c["cd"] > 0 else 0 for c in self.cans],
              "pr": [[q.kind, r(q.x), r(q.y), round(q.dx, 3), round(q.dy, 3), q.speed, q.maxd, r(q.traveled)]
                     for q in self.projs],
              "cl": [[c.kind, r(c.x), r(c.y), c.r, r(c.ttl)] for c in self.clouds],
              "tr": [[r(x.x), r(x.y), r(x.ttl)] for x in self.traps],
              "st": [[r(x.x), r(x.y), round(x.ang, 2), x.uses, r(x.ttl)] for x in self.strips],
              "dr": [[r(x.x), r(x.y), x.r, round(x.ang, 2), r(x.ttl)] for x in self.drones],
              "no": [[r(x.x), r(x.y), r(x.ttl)] for x in self.noises],
              "pi": [[r(x.x), r(x.y), r(x.ttl)] for x in self.pings],
              "w": sorted(self.watched), "ev": self.ev}
        self.ev = []
        return sn

    # ----- 참가자(클라이언트) -----
    def guest_on_msg(self, d):
        k = d.get("k")
        if k == "lobby":
            self.lobby = {"players": {int(p): v for p, v in d["players"].items()}, "n": d["n"]}
            self.n_thieves = d["n"]
        elif k == "start":
            self.setup_client_round(d["info"], d["roles"])
        elif k == "snap":
            self.pending_ev.extend(d.get("ev", []))
            self.snap = d
        elif k == "over":
            self.apply_over(d)

    def build_cctv_rects(self):
        world = pygame.Rect(0, 0, WORLD_W, WORLD_H)
        self.cctv_rects = []
        for cam in self.cctvs:
            r = pygame.Rect(0, 0, CCTV_VIEW[0], CCTV_VIEW[1])
            r.center = (int(cam["x"]), int(cam["y"]))
            r.clamp_ip(world)
            self.cctv_rects.append(r)

    def setup_client_round(self, info, roles):
        self.loading()
        self.rng = random.Random(info["seed"])
        self.map = WorldMap(self.rng)
        self.map_surf = self.map.render_static(font(46, True), font(20))
        self.mini_static = pygame.transform.smoothscale(self.map_surf, (MINI_W, MINI_H))
        self.big_mini = pygame.transform.smoothscale(self.map_surf, (BIG_W, BIG_H))
        self.thieves, self.police = [], []
        for i, (nm, pid) in enumerate(info["thieves"]):
            t = Thief(0, 0, nm, pid is not None)
            t.uid, t.pid = f"T{i}", pid
            self.thieves.append(t)
        for i, (nm, pid) in enumerate(info["police"]):
            q = Police(0, 0, nm, pid is not None)
            q.uid, q.pid = f"P{i}", pid
            self.police.append(q)
        self.all_thieves, self.all_police = list(self.thieves), list(self.police)
        self.uid_map = {a.uid: a for a in self.thieves + self.police}
        self.role = roles[str(self.my_pid)]
        mine = self.thieves if self.role == "thief" else self.police
        self.player = next(a for a in mine if a.pid == self.my_pid)
        self.cans = [{"x": x, "y": y, "cd": 0.0} for (x, y) in self.map.cans]
        self.mission_sites = [dict(z) for z in info["sites"]]
        self.heli_exit = {"x": info["heli"][0], "y": info["heli"][1], "kind": "heli"}
        self.boat_exit = {"x": info["boat"][0], "y": info["boat"][1], "kind": "boat"}
        self.cctvs = [{"x": x, "y": y} for x, y in info["cctvs"]]
        self.build_cctv_rects()
        self.projs, self.clouds, self.traps, self.strips, self.drones = [], [], [], [], []
        self.noises, self.ftexts, self.feed, self.pings = [], [], [], []
        self.door_open, self.time_left, self.elapsed = 0.0, ROUND_TIME, 0.0
        self.head_start = HEAD_START
        self.result, self.escaped_n, self.n_total = None, 0, info["nT"]
        self.watched, self.escaped_uids = set(), []
        self.cctv_index, self.spec = 0, None
        self.minimap_open, self.paused = False, False
        self.stats = defaultdict(int)
        self.cam, self.tick, self.hb_t, self.mood_t, self.danger = [0, 0], 0, 0.0, 0.0, 1e9
        self.snap, self.pending_ev, self.in_t, self._sent_watch = None, [], 0.0, None
        self.panel = "help"
        self.state = "play"
        self.notify(f"라운드 시작! 도둑 {info['nT']} vs 경찰 {info['nP']}", (255, 255, 255))
        self.audio.set_music("calm")

    def apply_actor(self, a, d, fields):
        me = a is self.player
        for f in fields:
            if f in ("x", "y"):
                continue
            if me and f in ("face", "vx", "vy", "moving"):
                continue
            setattr(a, f, d[f])
        if not hasattr(a, "_tx"):
            a.x = a._tx = d["x"]
            a.y = a._ty = d["y"]
        a._tx, a._ty = d["x"], d["y"]
        if me:
            a._hx, a._hy = d["x"], d["y"]

    def apply_snapshot(self, sn):
        self.time_left, self.elapsed = sn["tl"], sn["el"]
        self.head_start, self.door_open, self.escaped_n = sn["hs"], sn["do"], sn["en"]
        for d in sn["th"]:
            a = self.uid_map[d["u"]]
            self.apply_actor(a, d, SNAP_THIEF_F)
            a.inv = defaultdict(int, d["inv"])
            a.done_sites, a.mprog, a.esc = set(d["ds"]), d["mp"], d["es"]
        for d in sn["po"]:
            a = self.uid_map[d["u"]]
            self.apply_actor(a, d, SNAP_POLICE_F)
            a.evidence = [0] * d["ev"]
        gone = set(sn["esc"])
        for t in self.all_thieves:
            if t.uid in gone:
                t.escaped = True
        self.thieves = [t for t in self.all_thieves if not t.escaped]
        for c, cd in zip(self.cans, sn["cans"]):
            c["cd"] = cd
        self.projs = []
        for k, x, y, dx, dy, sp, md, tr in sn["pr"]:
            pr = Proj(k, x, y, dx, dy, sp, md, None)
            pr.traveled = tr
            self.projs.append(pr)
        self.clouds = [Cloud(k, x, y, rr, ttl) for k, x, y, rr, ttl in sn["cl"]]
        self.traps = [Misc(x, y, ttl, arm=0.0) for x, y, ttl in sn["tr"]]
        self.strips = [Misc(x, y, ttl, uses=u, ang=a) for x, y, a, u, ttl in sn["st"]]
        self.drones = [Misc(x, y, ttl, r=rr, ang=a) for x, y, rr, a, ttl in sn["dr"]]
        self.noises = [Misc(x, y, ttl) for x, y, ttl in sn["no"]]
        self.pings = [Misc(x, y, ttl) for x, y, ttl in sn["pi"]]
        self.watched = set(sn["w"])

    def apply_event(self, ev):
        k = ev[0]
        if k == "n":
            _, msg, color, snd, to = ev
            if to is None or to == self.player.uid:
                if snd:
                    self.audio.play(snd)
                self.feed.append([msg, 6.0, tuple(color)])
                self.feed = self.feed[-7:]
        elif k == "s":
            self.sfx_local(ev[1], ev[2], ev[3], ev[4])
        elif k == "f":
            self.ftexts.append(Misc(ev[1], ev[2], 1.4, text=ev[3], color=tuple(ev[4])))
        elif k == "c" and ev[1] == self.player.uid:
            self.panel = "choose"

    def apply_over(self, d):
        self.state = "over"
        self.panel = None
        self.result = (d["w"], d["why"])
        self.stats = defaultdict(int, d["st"])
        mine = (d["w"] == "thief") == (self.role == "thief")
        self.audio.play("deposit" if d["w"] == "draw" else ("escape" if mine else "lose"), 0.9)
        self.audio.set_music(None)

    def client_update(self, dt):
        if self.state != "play":
            return
        if self.snap is not None:
            sn, self.snap = self.snap, None
            self.apply_snapshot(sn)
        for ev in self.pending_ev:
            self.apply_event(ev)
        self.pending_ev = []
        self.tick += 1
        self.time_left -= dt
        self.elapsed += dt
        if self.head_start > 0:
            self.head_start = max(0.0, self.head_start - dt)
        me = self.player
        k = pygame.key.get_pressed()
        mx = (k[pygame.K_d] or k[pygame.K_RIGHT]) - (k[pygame.K_a] or k[pygame.K_LEFT])
        my = (k[pygame.K_s] or k[pygame.K_DOWN]) - (k[pygame.K_w] or k[pygame.K_UP])
        if self.panel or (self.role == "police" and self.head_start > 0):
            mx = my = 0
        e_held = bool(k[pygame.K_e]) and not self.panel
        out = self.role == "thief" and me.escaped
        if not out and hasattr(me, "_hx"):
            self.drive(me, mx, my, dt)           # 내 캐릭터는 즉시 반응(예측), 방장 위치로 서서히 보정
            ex, ey = me._hx - me.x, me._hy - me.y
            if math.hypot(ex, ey) > 160:
                me.x, me.y = me._hx, me._hy
            else:
                f = min(1.0, dt * 2.5)
                me.x += ex * f
                me.y += ey * f
        for a in self.thieves + self.police:
            if a is me or not hasattr(a, "_tx"):
                continue
            dx, dy = a._tx - a.x, a._ty - a.y
            if abs(dx) + abs(dy) > 400:
                a.x, a.y = a._tx, a._ty
            else:
                f = min(1.0, dt * 14)
                a.x += dx * f
                a.y += dy * f
        for pr in self.projs:
            pr.x += pr.dx * pr.speed * dt
            pr.y += pr.dy * pr.speed * dt
            pr.traveled += pr.speed * dt
        for c in self.clouds:
            c.ttl -= dt
        for lst in (self.noises, self.pings):
            for x in lst:
                x.ttl -= dt
        if self.role == "thief":
            me.cand = None if (me.jailed or out) else self.interact_candidate(me)
        else:
            me.cctv_near = self.near_cctv(me)
            if not k[pygame.K_e]:
                me.cctv_lock = False
            if me.cctv_near and e_held and not (mx or my) and not me.cctv_lock and self.head_start <= 0:
                me.cctv_t += dt
                if me.cctv_t >= 0.8:
                    me.cctv_t, me.cctv_lock = 0.0, True
                    self.cctv_index = self.cctvs.index(me.cctv_near)
                    self.panel = "cctv"
                    self.notify("CCTV 감시 화면에 접속했습니다.", (140, 220, 255), "cctv")
            else:
                me.cctv_t = 0.0
            desired = (self.cctv_index % len(self.cctvs)) if self.panel == "cctv" else None
            if desired != self._sent_watch:
                self._sent_watch = desired
                self.send_up({"k": "act", "a": "cctv", "idx": desired})
        self.in_t -= dt
        if self.in_t <= 0:
            self.in_t = 1 / 30
            self.send_up({"k": "in", "mx": mx, "my": my, "e": e_held})
        self.update_cosmetics(dt)

    # ----- 멀티플레이 UI -----
    def menu_mp_rect(self):
        return pygame.Rect(W - 270, 24, 240, 46)

    def mpm_rects(self):
        cx = W // 2
        return {"nick": pygame.Rect(cx - 200, 170, 400, 44), "addr": pygame.Rect(cx - 200, 252, 400, 44),
                "local": pygame.Rect(cx - 200, 312, 28, 28), "create": pygame.Rect(cx - 200, 372, 400, 52),
                "code": pygame.Rect(cx - 200, 462, 260, 52), "join": pygame.Rect(cx + 80, 462, 120, 52),
                "back": pygame.Rect(cx - 100, 652, 200, 46)}

    def lobby_rects(self):
        return {"thief": pygame.Rect(W // 2 - 300, 545, 280, 60), "police": pygame.Rect(W // 2 + 20, 545, 280, 60),
                "start": pygame.Rect(W - 330, 640, 270, 56), "leave": pygame.Rect(60, 640, 180, 48),
                "minus": pygame.Rect(W - 330, 300, 44, 44), "plus": pygame.Rect(W - 150, 300, 44, 44)}

    def mp_do_join(self):
        if len(self.code_input.strip()) < 4:
            self.mp_status = "방 코드를 입력하세요 (5~6자리)"
            return
        self.mp_open(False)

    def mp_click(self, pt):
        if self.state == "mp_menu":
            r = self.mpm_rects()
            self.focus = None
            for key in ("nick", "addr", "code"):
                if r[key].collidepoint(pt):
                    self.focus = key
            if r["local"].collidepoint(pt):
                self.run_local_server = not self.run_local_server
            elif r["create"].collidepoint(pt):
                self.mp_open(True)
            elif r["join"].collidepoint(pt):
                self.mp_do_join()
            elif r["back"].collidepoint(pt):
                self.state = "menu"
            return
        r = self.lobby_rects()
        if r["leave"].collidepoint(pt):
            self.mp_leave()
        elif r["thief"].collidepoint(pt):
            self.mp_pick_role("thief")
        elif r["police"].collidepoint(pt):
            self.mp_pick_role("police")
        elif self.mp == "host" and r["minus"].collidepoint(pt):
            self.lobby_set_n(self.lobby["n"] - 1)
        elif self.mp == "host" and r["plus"].collidepoint(pt):
            self.lobby_set_n(self.lobby["n"] + 1)
        elif self.mp == "host" and r["start"].collidepoint(pt):
            self.host_start_game()

    def handle_mp_event(self, e):
        if e.type == pygame.MOUSEBUTTONDOWN and e.button == 1:
            self.mp_click(self.mouse_pos())
            return True
        if e.type != pygame.KEYDOWN:
            return True
        if self.state == "lobby":
            if e.key == pygame.K_ESCAPE:
                self.mp_leave()
            elif e.key == pygame.K_1:
                self.mp_pick_role("thief")
            elif e.key == pygame.K_2:
                self.mp_pick_role("police")
            elif e.key == pygame.K_RETURN and self.mp == "host":
                self.host_start_game()
            return True
        if e.key == pygame.K_ESCAPE:
            self.state = "menu"
            return True
        order = ["nick", "addr", "code"]
        if e.key == pygame.K_TAB:
            i = order.index(self.focus) if self.focus in order else -1
            self.focus = order[(i + 1) % 3]
            return True
        if self.focus in order:
            attr = {"nick": "nick", "addr": "srv_addr", "code": "code_input"}[self.focus]
            limit = {"nick": 8, "addr": 40, "code": 6}[self.focus]
            val = getattr(self, attr)
            if e.key == pygame.K_BACKSPACE:
                val = val[:-1]
            elif e.key == pygame.K_RETURN:
                if self.focus == "code":
                    self.mp_do_join()
                else:
                    self.focus = order[order.index(self.focus) + 1]
            elif e.unicode and e.unicode.isprintable() and len(val) < limit:
                ch = e.unicode
                if self.focus == "code":
                    ch = ch.upper() if ch.isalnum() else ""
                val += ch
            setattr(self, attr, val)
        return True

    def draw_mp_menu(self, s):
        s.fill((20, 24, 32))
        r = self.mpm_rects()
        text(s, "멀티플레이", 56, (255, 255, 255), (W // 2, 70), "center", True)
        text(s, "방을 만들면 5~6자리 코드가 생기고, 친구는 그 코드를 입력해 입장합니다", 18, (190, 200, 220), (W // 2, 122), "center")
        blink = (pygame.time.get_ticks() // 500) % 2 == 0

        def field(key, label, val, rect):
            text(s, label, 16, (170, 180, 200), (rect.x, rect.y - 22))
            rrect(s, (30, 36, 50), rect, 10)
            rrect(s, (120, 190, 255) if self.focus == key else (80, 90, 110), rect, 10, 2)
            shown = val + ("|" if self.focus == key and blink else "")
            text(s, shown, 24, (255, 255, 255), (rect.x + 14, rect.centery), "midleft", True)
        field("nick", "닉네임", self.nick, r["nick"])
        field("addr", "서버 주소 (IP:포트)  - 같은 와이파이면 방장 PC의 IP", self.srv_addr, r["addr"])
        rrect(s, (30, 36, 50), r["local"], 6)
        rrect(s, (120, 220, 160), r["local"], 6, 2)
        if self.run_local_server:
            pygame.draw.lines(s, (130, 255, 180), False, [(r["local"].x + 6, r["local"].y + 14), (r["local"].x + 12, r["local"].y + 21), (r["local"].x + 23, r["local"].y + 7)], 3)
        text(s, "이 PC를 서버로 사용 (방 만들기 시 별도 서버 프로그램 불필요)", 16, (200, 210, 225), (r["local"].right + 12, r["local"].centery), "midleft")
        self.button(s, r["create"], "방 만들기", 24, (140, 255, 170))
        text(s, "방 코드 입력", 16, (170, 180, 200), (r["code"].x, r["code"].y - 22))
        rrect(s, (30, 36, 50), r["code"], 10)
        rrect(s, (120, 190, 255) if self.focus == "code" else (80, 90, 110), r["code"], 10, 2)
        text(s, self.code_input + ("|" if self.focus == "code" and blink else ""), 30, (255, 240, 160), r["code"].center, "center", True)
        self.button(s, r["join"], "방 입장", 20, (140, 200, 255))
        self.button(s, r["back"], "뒤로 (ESC)", 18)
        if self.mp_status:
            text(s, self.mp_status, 18, (255, 140, 130), (W // 2, 560), "center", True)
        hints = ["[방장] '방 만들기' → 대기실에 뜨는 코드와 서버 주소를 친구에게 알려주세요.",
                 "[참가자] 서버 주소에 방장이 알려준 IP:포트를 넣고, 방 코드를 입력한 뒤 '방 입장'.",
                 "인터넷으로 하려면 방장 공유기에서 포트 7777을 포트포워딩하거나, police_thief_net.py 를 공개 서버에서 실행하세요."]
        for i, ln in enumerate(hints):
            text(s, ln, 14, (150, 160, 180), (W // 2, 590 + i * 18), "center")

    def draw_lobby(self, s):
        s.fill((20, 24, 32))
        r = self.lobby_rects()
        pls = self.lobby["players"]
        text(s, "대기실", 40, (255, 255, 255), (W // 2, 44), "center", True)
        text(s, f"방 코드   {self.room_code}", 60, (255, 240, 160), (W // 2, 112), "center", True)
        addr = self.share_addr if self.mp == "host" else self.srv_addr
        text(s, f"서버 주소: {addr}" + ("   (친구는 이 주소 + 위 코드로 입장)" if self.mp == "host" else ""), 16, (170, 190, 220), (W // 2, 160), "center")
        panel = pygame.Rect(60, 190, 560, 340)
        rrect(s, (28, 34, 46), panel, 14)
        text(s, f"참가자 {len(pls)}명", 18, (190, 200, 220), (panel.x + 16, panel.y + 10))
        for i, (pid, pl) in enumerate(sorted(pls.items())):
            y = panel.y + 40 + i * 22
            tag = " (방장)" if pid == 0 else ""
            tag += " (나)" if pid == self.my_pid else ""
            text(s, pl["name"] + tag, 17, (255, 255, 255) if pid == self.my_pid else (220, 225, 235), (panel.x + 18, y))
            role = pl["role"]
            col = C_THIEF if role == "thief" else C_POLICE if role == "police" else (130, 135, 150)
            text(s, {"thief": "도둑", "police": "경찰", None: "직업 선택 중..."}[role], 17, col, (panel.x + 400, y))
        n = self.lobby["n"]
        slots = self.lobby_slots()
        cnt = self.lobby_counts()
        text(s, "자리 현황 (남는 자리는 AI)", 18, (190, 200, 220), (W - 330, 200))
        text(s, f"도둑  {cnt['thief']} / {slots['thief']}", 26, C_THIEF, (W - 330, 232), "topleft", True)
        text(s, f"경찰  {cnt['police']} / {slots['police']}", 26, C_POLICE, (W - 330, 264), "topleft", True)
        if self.mp == "host":
            text(s, f"도둑 {n} vs 경찰 {self.police_for(n)}", 20, (255, 235, 150), (W - 230, 322), "center", True)
            self.button(s, r["minus"], "-", 26)
            self.button(s, r["plus"], "+", 26)
        me = pls.get(self.my_pid, {"role": None})
        for key, lab, col in (("thief", "도둑 (1)", C_THIEF), ("police", "경찰 (2)", C_POLICE)):
            rect = r[key]
            sel = me["role"] == key
            rrect(s, (44, 54, 74) if rect.collidepoint(self.mouse_pos()) else (30, 36, 50), rect, 12)
            rrect(s, col if sel else (80, 90, 110), rect, 12, 4 if sel else 2)
            text(s, lab, 26, col, rect.center, "center", True)
        text(s, "직업을 선택하세요", 16, (170, 180, 200), (W // 2, 525), "center")
        ok, why = self.lobby_ready()
        if self.mp == "host":
            rect = r["start"]
            rrect(s, (40, 90, 60) if ok else (40, 44, 52), rect, 12)
            rrect(s, (140, 255, 170) if ok else (80, 86, 98), rect, 12, 3 if ok else 1)
            text(s, "게임 시작 (Enter)", 24, (255, 255, 255) if ok else (130, 135, 145), rect.center, "center", True)
            if not ok:
                text(s, why, 16, (255, 190, 150), (rect.centerx, rect.y - 16), "center")
        else:
            text(s, "방장이 시작하길 기다리는 중... (모두 직업을 골라야 시작됩니다)", 17, (190, 200, 220), (W - 360, 668), "center")
        if self.mp_status:
            text(s, self.mp_status, 16, (255, 150, 130), (W // 2, 620), "center")
        self.button(s, r["leave"], "나가기 (ESC)", 18)

    def draw_leave(self, s):
        self.dim(s, 160)
        b = self.leave_buttons()
        text(s, "방에서 나갈까요?", 36, (255, 255, 255), (W // 2, 270), "center", True)
        if self.mp == "host":
            text(s, "방장이 나가면 방이 닫히고 모두 메뉴로 돌아갑니다", 18, (255, 190, 150), (W // 2, 312), "center")
        self.button(s, b["yes"], "나가기 (M)", 20, (255, 140, 120))
        self.button(s, b["no"], "계속하기 (ESC)", 20, (140, 255, 170))

    def handle_event(self, e):
        if e.type == pygame.QUIT:
            return False
        if e.type == pygame.KEYDOWN and (e.key == pygame.K_F10 or
                (e.key == pygame.K_q and (e.mod & pygame.KMOD_CTRL))):
            return False
        if self.state in ("mp_menu", "lobby"):
            return self.handle_mp_event(e)
        if e.type == pygame.KEYDOWN and e.key == pygame.K_F2:
            on = self.audio.toggle_sfx()
            if self.state == "play":
                self.notify("효과음 " + ("켜짐" if on else "꺼짐"), (200, 210, 230))
            return True
        if e.type == pygame.KEYDOWN and e.key == pygame.K_F3:
            on = self.audio.toggle_music()
            if self.state == "play":
                self.notify("배경음 " + ("켜짐" if on else "꺼짐"), (200, 210, 230))
            return True
        if e.type == pygame.KEYDOWN and e.key in (pygame.K_F1, pygame.K_h):
            if self.state == "play":
                self.panel = None if self.panel == "help" else "help"
            return True
        if e.type == pygame.MOUSEBUTTONDOWN and e.button == 1:
            if self.handle_click(self.mouse_pos()):
                return True
        if self.state == "menu":
            if e.type == pygame.KEYDOWN:
                if e.key == pygame.K_ESCAPE:
                    return False
                if e.key in (pygame.K_1, pygame.K_LEFT):
                    self.role = "thief"
                    self.audio.play("click", 0.5)
                if e.key in (pygame.K_2, pygame.K_RIGHT):
                    self.role = "police"
                    self.audio.play("click", 0.5)
                if e.key == pygame.K_UP:
                    self.n_thieves = min(8, self.n_thieves + 1)
                    self.audio.play("click", 0.5)
                if e.key == pygame.K_DOWN:
                    self.n_thieves = max(4, self.n_thieves - 1)
                    self.audio.play("click", 0.5)
                if e.key == pygame.K_m:
                    self.state = "mp_menu"
                    self.mp_status = ""
                    self.focus = None
                if e.key in (pygame.K_RETURN, pygame.K_SPACE):
                    self.new_round()
            return True
        if self.state == "over":
            if e.type == pygame.KEYDOWN:
                if e.key == pygame.K_r:
                    if self.mp == "host":
                        self.host_restart()
                    elif not self.mp:
                        self.new_round()
                elif e.key in (pygame.K_m, pygame.K_ESCAPE):
                    self.leave_round()
            return True
        p = self.player
        if e.type == pygame.KEYDOWN:
            if e.key == pygame.K_ESCAPE:
                if self.panel and self.panel != "choose":
                    self.panel = None
                elif self.mp:
                    self.panel = "leave"        # 멀티플레이에서는 일시정지 대신 나가기 확인
                else:
                    self.paused = not self.paused
                return True
            if self.panel == "leave":
                if e.key in (pygame.K_m, pygame.K_RETURN):
                    self.leave_round()
                return True
            if self.role == "thief" and p.escaped and not self.paused:
                if e.key == pygame.K_m:          # 탈출 후: 메뉴로
                    self.leave_round()
                    return True
                if e.key == pygame.K_v:          # 탈출 후: 관전
                    self.spectate_next()
                    return True
            if e.key == pygame.K_p and not self.mp:
                self.paused = not self.paused
            if self.paused:
                if e.key == pygame.K_m:
                    self.state = "menu"
                    self.audio.set_music(None)
                return True
            if e.key == pygame.K_m and self.panel != "choose":
                self.minimap_open = not self.minimap_open
                self.audio.play("click", 0.5)
                return True
            if self.panel == "help":
                if e.key in (pygame.K_ESCAPE, pygame.K_RETURN, pygame.K_SPACE):
                    self.panel = None
                return True
            if self.panel == "cctv":
                if e.key in (pygame.K_ESCAPE, pygame.K_e, pygame.K_m):
                    self.panel = None
                elif e.key in (pygame.K_LEFT, pygame.K_a):
                    self.cctv_index = (self.cctv_index - 1) % len(self.cctvs)
                    self.sfx("cctv")
                elif e.key in (pygame.K_RIGHT, pygame.K_d):
                    self.cctv_index = (self.cctv_index + 1) % len(self.cctvs)
                    self.sfx("cctv")
                return True
            if self.panel == "choose":
                opts = list(ABILITY_KR)
                if e.key in (pygame.K_1, pygame.K_2, pygame.K_3):
                    self.act_choose(p, opts[e.key - pygame.K_1])
                    self.audio.play("click", 0.7)
                    self.panel = None
                return True
            if self.role == "thief":
                if e.key == pygame.K_c and not p.jailed and not p.escaped:
                    self.panel = None if self.panel == "craft" else "craft"
                    self.audio.play("click", 0.5)
                elif self.panel == "craft" and pygame.K_1 <= e.key <= pygame.K_9:
                    self.act_craft(p, RECIPES[e.key - pygame.K_1][0])
                elif self.panel == "craft" and e.key == pygame.K_0 and len(RECIPES) >= 10:
                    self.act_craft(p, RECIPES[9][0])
                elif self.panel == "craft" and e.key == pygame.K_MINUS and len(RECIPES) >= 11:
                    self.act_craft(p, RECIPES[10][0])
                elif e.key in (pygame.K_1, pygame.K_2, pygame.K_3, pygame.K_4, pygame.K_5,
                               pygame.K_6, pygame.K_7, pygame.K_8, pygame.K_9):
                    hb = p.hotbar()
                    i = e.key - pygame.K_1
                    if i < len(hb):
                        p.sel = hb[i]
                        self.audio.play("click", 0.4)
                elif e.key in (pygame.K_q, pygame.K_TAB):
                    hb = p.hotbar()
                    if hb:
                        i = hb.index(p.sel) if p.sel in hb else -1
                        p.sel = hb[(i + 1) % len(hb)]
                        self.audio.play("click", 0.4)
                elif e.key == pygame.K_v and (p.jailed or p.escaped):
                    self.spectate_next()
                elif e.key == pygame.K_b and p.jailed:
                    self.spec = None
                elif e.key in (pygame.K_SPACE, pygame.K_f):
                    self.player_use(p)
            else:
                if e.key == pygame.K_e and self.head_start > 0:
                    self.open_cctv_remote()
                elif e.key in (pygame.K_SPACE, pygame.K_f):
                    wx, wy = self.mouse_world()
                    self.act_ability(p, wx, wy)
        elif e.type == pygame.MOUSEBUTTONDOWN and e.button == 1 and not self.paused and not self.panel:
            if self.role == "thief":
                self.player_use(p)
            else:
                wx, wy = self.mouse_world()
                self.act_ability(p, wx, wy)
        elif e.type == pygame.MOUSEWHEEL and self.role == "thief" and not self.panel:
            hb = p.hotbar()
            if hb:
                i = hb.index(p.sel) if p.sel in hb else 0
                p.sel = hb[(i - e.y) % len(hb)]
        return True

    # ----- 마우스 UI 영역 -----
    def menu_role_rect(self, i):
        return pygame.Rect(W // 2 - 400 + i * 410, 230, 390, 140)

    def menu_buttons(self):
        return {"minus": pygame.Rect(W // 2 - 270, 385, 44, 44), "plus": pygame.Rect(W // 2 + 226, 385, 44, 44),
                "start": pygame.Rect(W // 2 - 130, 462, 260, 46)}

    def over_buttons(self):
        return {"retry": pygame.Rect(W // 2 - 190, 440, 170, 50), "menu": pygame.Rect(W // 2 + 20, 440, 170, 50)}

    def craft_rect(self):
        return pygame.Rect((W - 1120) // 2, (H - 570) // 2 - 4, 1120, 570)

    def craft_row_rect(self, i):
        r = self.craft_rect()
        return pygame.Rect(r.left + 18 + (i % 2) * 550, r.top + 54 + (i // 2) * 82, 532, 70)

    def craft_close_rect(self):
        r = self.craft_rect()
        return pygame.Rect(r.right - 44, r.top + 8, 32, 32)

    def craft_button_rect(self):
        return pygame.Rect(16 + 206, H - 168 + 6, 80, 24)

    def choose_rect(self, i):
        return pygame.Rect(W // 2 - 400 + i * 270, 220, 250, 260)

    def handle_click(self, pt):
        """왼쪽 클릭 UI. 처리했으면 True (게임 내 아이템 사용으로 넘기지 않음)."""
        if self.state in ("mp_menu", "lobby"):
            self.mp_click(pt)
            return True
        if self.state == "menu" and self.menu_mp_rect().collidepoint(pt):
            self.state = "mp_menu"
            self.mp_status = ""
            self.focus = None
            return True
        if self.state == "menu":
            for i, key in enumerate(("thief", "police")):
                if self.menu_role_rect(i).collidepoint(pt):
                    self.role = key
                    self.audio.play("click", 0.5)
            b = self.menu_buttons()
            if b["minus"].collidepoint(pt):
                self.n_thieves = max(4, self.n_thieves - 1)
                self.audio.play("click", 0.5)
            elif b["plus"].collidepoint(pt):
                self.n_thieves = min(8, self.n_thieves + 1)
                self.audio.play("click", 0.5)
            elif b["start"].collidepoint(pt):
                self.new_round()
            return True
        if self.state == "over":
            b = self.over_buttons()
            if b["retry"].collidepoint(pt) and self.mp != "guest":
                if self.mp == "host":
                    self.host_restart()
                else:
                    self.new_round()
            elif b["menu"].collidepoint(pt):
                self.leave_round()
            return True
        if self.paused:
            return True
        if self.panel == "leave":
            b = self.leave_buttons()
            if b["yes"].collidepoint(pt):
                self.leave_round()
            elif b["no"].collidepoint(pt):
                self.panel = None
            return True
        if self.panel == "craft":
            if self.craft_close_rect().collidepoint(pt) or not self.craft_rect().collidepoint(pt):
                self.panel = None
                self.audio.play("click", 0.5)
                return True
            for i, (rid, _d, _c) in enumerate(RECIPES):
                if self.craft_row_rect(i).collidepoint(pt):
                    self.act_craft(self.player, rid)
                    break
            return True
        if self.panel == "choose":
            for i, ab in enumerate(ABILITY_KR):
                if self.choose_rect(i).collidepoint(pt):
                    self.act_choose(self.player, ab)
                    self.audio.play("click", 0.7)
                    self.panel = None
            return True
        if self.panel in ("help", "cctv"):
            if self.panel == "help":
                self.panel = None
            return True
        if self.role == "police" and self.head_start > 0 and self.cctv_remote_rect().collidepoint(pt):
            self.open_cctv_remote()
            return True
        if self.role == "thief" and (self.player.jailed or self.player.escaped):
            b = self.spec_buttons()
            if b["next"].collidepoint(pt):
                self.spectate_next()
                return True
            if b["self"].collidepoint(pt):
                if self.player.escaped:
                    self.leave_round()
                else:
                    self.spec = None
                    self.audio.play("click", 0.5)
                return True
        if self.role == "thief" and not self.player.jailed and not self.player.escaped and self.craft_button_rect().collidepoint(pt):
            self.panel = "craft"
            self.audio.play("click", 0.5)
            return True
        return False

    def button(self, s, rect, label, size=20, accent=(120, 170, 255)):
        hover = rect.collidepoint(self.mouse_pos())
        rrect(s, (44, 54, 74) if hover else (30, 36, 50), rect, 10)
        rrect(s, accent if hover else (80, 90, 110), rect, 10, 2)
        text(s, label, size, (255, 255, 255), rect.center, "center", True)

    def player_use(self, p):
        if self.panel or p.escaped:
            return
        wx, wy = self.mouse_world()
        self.act_use(p, p.sel, wx, wy)

    def act_use(self, p, sel, wx, wy):
        if self.mp == "guest":
            self.send_up({"k": "act", "a": "use", "sel": sel, "x": round(wx, 1), "y": round(wy, 1)})
            return
        self.do_use(p, sel, wx, wy)

    def act_craft(self, p, rid):
        if self.mp == "guest":
            self.send_up({"k": "act", "a": "craft", "rid": rid})
            return
        if not self.craft(p, rid):
            self.audio.play("error", 0.6)

    def act_ability(self, p, x, y):
        if self.mp == "guest":
            self.send_up({"k": "act", "a": "ability", "x": round(x, 1), "y": round(y, 1)})
            return
        self.use_ability(p, x, y)

    def act_choose(self, p, ab):
        if self.mp == "guest":
            self.send_up({"k": "act", "a": "choose", "ab": ab})
            return
        self.set_ability(p, ab)

    def do_use(self, p, sel, wx, wy):
        """아이템 사용 실제 처리(방장/싱글). 조준·오류 알림은 사용한 본인에게만 보인다."""
        if p.escaped:
            return
        if p.jailed:
            if p.inv["lockpick"] > 0:
                self.use_lockpick(p)
            return
        if not sel or sel not in HOTBAR:
            return
        if sel == "lockpick":
            self.notify("락픽은 수감된 상태에서 사용합니다", (255, 230, 150), "error", who=p)
            return
        if sel in ("key1", "key2"):
            self.notify("열쇠는 감옥문 근처에서 E를 길게 눌러 사용합니다", (255, 230, 150), "error", who=p)
            return
        if sel in ("flare", "passport"):
            self.notify("탈출구 근처에서 E를 길게 눌러 사용합니다", (255, 230, 150), "error", who=p)
            return
        if sel in AIM_RANGE:   # 바라보는 방향과 무관하게 가장 가까운 경찰에게 자동 조준
            tgt = self.auto_target(p, sel)
            if tgt is None:
                self.notify("사정거리 안에 보이는 경찰이 없습니다", (255, 200, 150), "error", who=p)
                return
            self.use_item(p, sel, tgt[0], tgt[1])
            return
        self.use_item(p, sel, wx, wy)

    def auto_target(self, t, item):
        best, bd = None, 1e9
        rng = AIM_RANGE[item]
        for p in self.police:
            d = dist(t.x, t.y, p.x, p.y)
            if d <= rng and d < bd and self.los(t.x, t.y, p.x, p.y, 30):
                best, bd = p, d
        if best is None:
            return None
        lead = bd / AIM_SPEED[item]
        return best.x + best.vx * lead, best.y + best.vy * lead

    def spectate_next(self):
        fr = [t for t in self.free_thieves() if t is not self.player]
        if not fr:
            self.spec = None
            self.notify("관전할 수 있는 동료가 없습니다", (255, 200, 150), "error")
            return
        i = (fr.index(self.spec) + 1) % len(fr) if self.spec in fr else 0
        self.spec = fr[i]
        self.audio.play("click", 0.5)

    def spec_buttons(self):
        return {"next": pygame.Rect(W // 2 - 170, 156, 160, 34), "self": pygame.Rect(W // 2 + 10, 156, 160, 34)}

    # ----------------------------------------------------------------------
    # 그리기
    # ----------------------------------------------------------------------
    def present(self):
        ww, wh = self.window.get_size()
        sc = min(ww / W, wh / H)
        if abs(sc - 1) < 0.001:
            self.window.blit(self.screen, (0, 0))
        else:
            sz = (int(W * sc), int(H * sc))
            self.window.fill((0, 0, 0))
            self.window.blit(pygame.transform.smoothscale(self.screen, sz), ((ww - sz[0]) // 2, (wh - sz[1]) // 2))
        pygame.display.flip()

    def dim(self, s, alpha, color=(0, 0, 0)):
        """전체 화면 반투명 덮개. 색마다 한 장만 만들어 set_alpha로 재사용."""
        surf = self._dim.get(color)
        if surf is None:
            surf = pygame.Surface((W, H)).convert()
            surf.fill(color)
            self._dim[color] = surf
        surf.set_alpha(int(alpha))
        s.blit(surf, (0, 0))

    def draw(self):
        s = self.screen
        if self.state == "menu":
            self.draw_menu(s)
            return
        if self.state == "mp_menu":
            self.draw_mp_menu(s)
            return
        if self.state == "lobby":
            self.draw_lobby(s)
            return
        self._vis = {}
        cx, cy = int(self.cam[0]), int(self.cam[1])
        s.blit(self.map_surf, (0, 0), (cx, cy, W, H))
        view = pygame.Rect(cx - 60, cy - 60, W + 120, H + 120)
        m = self.map
        self.draw_vision_cones(s, view, cx, cy)
        for c in self.clouds:
            if view.collidepoint(c.x, c.y):
                self.draw_cloud(s, c, cx, cy)
        for st in self.strips:
            x, y = int(st.x - cx), int(st.y - cy)
            for i in range(-3, 4):
                px = x + math.cos(st.ang + math.pi / 2) * i * 8
                py = y + math.sin(st.ang + math.pi / 2) * i * 8
                pygame.draw.polygon(s, (220, 220, 230), [(px, py - 7), (px - 4, py + 4), (px + 4, py + 4)])
            pygame.draw.circle(s, (240, 120, 100), (x, y), 36, 1)
        show_enemy_traps = self.role == "thief"
        for tr in self.traps:
            x, y = int(tr.x - cx), int(tr.y - cy)
            col = (235, 200, 70) if show_enemy_traps else (110, 100, 70)
            pygame.draw.circle(s, col, (x, y), 15, 3)
            pygame.draw.circle(s, col, (x, y), 7, 1)
        for c in self.cans:
            if not view.collidepoint(c["x"], c["y"]):
                continue
            x, y = int(c["x"] - cx), int(c["y"] - cy)
            avail = c["cd"] <= 0
            body = (70, 150, 135) if avail else (70, 76, 80)
            pygame.draw.circle(s, body, (x, y), 15)
            pygame.draw.circle(s, tuple(min(255, v + 40) for v in body), (x, y), 11, 2)
            pygame.draw.circle(s, tuple(max(0, v - 25) for v in body), (x, y), 5)
            if avail and self.role == "thief":
                pulse = 19 + 2 * math.sin(self.tick * 0.1 + c["x"])
                pygame.draw.circle(s, (130, 240, 210), (x, y), int(pulse), 1)
        viewer = self.player if self.role == "thief" else None
        for site in self.mission_sites:
            x, y = int(site["x"] - cx), int(site["y"] - cy)
            done = viewer is not None and site["id"] in viewer.done_sites
            prog = viewer.mprog.get(site["id"], 0.0) if viewer else 0.0
            if done:
                col = (110, 235, 150)
            elif viewer is not None and not self.can_do_site(viewer, site):
                col = (120, 125, 135)          # 내가 이미 해당 난이도를 끝냄
            else:
                col = (240, 150, 100) if MISSION_INFO[site["id"]][0] == "hard" else (240, 210, 100)
            pygame.draw.circle(s, col, (x, y), 22, 3)
            text(s, MISSION_KR[site["id"]], 13, col, (x, y - 34), "center", True)
            if prog > 0 and not done:
                pygame.draw.arc(s, (255, 235, 120), (x - 28, y - 28, 56, 56), 0, math.tau * prog, 5)
        if self.role == "police":
            for cam in self.cctvs:
                x, y = int(cam["x"] - cx), int(cam["y"] - cy)
                pygame.draw.circle(s, (90, 210, 255), (x, y), 12, 2)
                pygame.draw.line(s, (90, 210, 255), (x - 9, y - 8), (x + 9, y + 8), 2)
                pygame.draw.circle(s, (235, 245, 255), (x, y), 3)
        for i in self.watched:
            cam = self.cctvs[i]
            r = self.cctv_rects[i]
            x, y = int(cam["x"] - cx), int(cam["y"] - cy)
            pygame.draw.circle(s, (255, 70, 70), (x, y), 14 + int(4 * math.sin(self.tick * 0.3)), 3)
            if self.role == "thief":
                pygame.draw.rect(s, (255, 70, 70), (r.x - cx, r.y - cy, r.w, r.h), 2)
                text(s, "CCTV 감시 중", 14, (255, 110, 110), (x, y - 26), "center", True)
        for ex in (self.heli_exit, self.boat_exit):
            x, y = int(ex["x"] - cx), int(ex["y"] - cy)
            col = (255, 105, 120) if ex["kind"] == "heli" else (100, 180, 255)
            pygame.draw.circle(s, col, (x, y), 32, 3)
            text(s, ESCAPE_INFO[ex["kind"]][0], 16, col, (x, y - 45), "center", True)
        d = m.door
        dr = pygame.Rect(d.x - cx, d.y - cy, d.w, d.h)
        if self.door_open <= 0:
            rrect(s, (140, 100, 70), dr, 3)
            for i in range(dr.left + 8, dr.right, 14):
                pygame.draw.line(s, (60, 45, 35), (i, dr.top + 2), (i, dr.bottom - 2), 3)
        else:
            rrect(s, (80, 220, 140), dr, 3, 2)
        for dn in self.drones:
            x, y = int(dn.x - cx), int(dn.y - cy)
            pygame.draw.circle(s, (120, 190, 255), (x, y), int(dn.r), 1)
            pygame.draw.circle(s, (40, 50, 70), (x, y), 12)
            for k in range(4):
                a = dn.ang + k * math.pi / 2
                pygame.draw.circle(s, (170, 210, 255), (int(x + math.cos(a) * 16), int(y + math.sin(a) * 16)), 6, 1)
        if self.role == "police":
            for pg in self.pings:
                x, y = int(pg.x - cx), int(pg.y - cy)
                pygame.draw.circle(s, (255, 90, 90), (x, y), 30 + (self.tick * 2) % 80, 2)
                text(s, "도둑 발각!", 16, (255, 130, 120), (x, y - 50), "center", True)
        actors = [a for a in self.thieves + self.police if view.collidepoint(a.x, a.y)]
        actors.sort(key=lambda a: a.y)
        for a in actors:
            self.draw_actor(s, a, cx, cy)
        for pr in self.projs:
            x, y = int(pr.x - cx), int(pr.y - cy)
            col = {"bottle": (110, 230, 160), "sand": (225, 200, 130), "flour": (250, 250, 245),
                   "can": (210, 215, 225), "molotov": (255, 130, 50), "taser": (255, 255, 120)}[pr.kind]
            if pr.kind == "taser":
                pygame.draw.line(s, col, (x, y), (x - pr.dx * 22, y - pr.dy * 22), 3)
            else:
                lob = pr.kind in ("flour", "can", "molotov")
                arc = math.sin(min(1, pr.traveled / max(1, pr.maxd)) * math.pi) * 18 if lob else 0
                pygame.draw.circle(s, (0, 0, 0), (x, y + 4), 4)
                pygame.draw.circle(s, col, (x, int(y - arc)), 6 if pr.kind != "sand" else 4)
        for n in self.noises:
            if n.ttl > 0.2 and view.collidepoint(n.x, n.y):
                r = int(20 + (5 - n.ttl % 5) * 18) % 110 + 10
                pygame.draw.circle(s, (255, 255, 255), (int(n.x - cx), int(n.y - cy)), r, 1)
        for f in self.ftexts:
            text(s, f.text, 18, f.color, (int(f.x - cx), int(f.y - cy)), "center", True)
        if self.minimap_open and not self.panel:
            self.draw_big_minimap(s)
        self.draw_overlays(s)
        self.draw_hud(s)
        if self.panel == "craft":
            self.draw_craft(s)
        elif self.panel == "choose":
            self.draw_choose(s)
        elif self.panel == "help":
            self.draw_help(s)
        elif self.panel == "cctv":
            self.draw_cctv_view(s)
        elif self.panel == "leave":
            self.draw_leave(s)
        if self.paused:
            self.dim(s, 150)
            text(s, "일시정지", 48, (255, 255, 255), (W // 2, H // 2 - 30), "center", True)
            text(s, "ESC/P: 계속   M: 메뉴로   F2/F3: 효과음·배경음   F10/Ctrl+Q: 종료", 22, (210, 210, 220), (W // 2, H // 2 + 20), "center")
        if self.state == "over":
            self.draw_over(s)

    def cone_points(self, p):
        """월드 좌표 부채꼴. 위치/방향이 거의 같고 6틱 안이면 캐시 재사용."""
        key = (int(p.x) // 8, int(p.y) // 8, round(p.face, 1), p.level, self.door_open > 0)
        c = p.cone
        if c and c[0] == key and self.tick - c[1] < 6:
            return c[2]
        radius = int(p.sight())
        half = POLICE_FOV / 2
        pts = [(p.x, p.y)]
        steps = list(range(24, radius + 1, 24))
        for i in range(25):
            a = p.face - half + POLICE_FOV * i / 24
            ca, sa = math.cos(a), math.sin(a)
            end_r = radius
            for rr in steps:
                if self.blocked(rect_at(p.x + ca * rr, p.y + sa * rr, 7)):
                    end_r = rr - 12
                    break
            pts.append((p.x + ca * end_r, p.y + sa * end_r))
        p.cone = (key, self.tick, pts)
        return pts

    def draw_vision_cones(self, s, view, cx, cy):
        """모든 경찰 시야를 레이어 한 장에 그려 한 번만 합성."""
        officers = [o for o in self.police if view.collidepoint(o.x, o.y)]
        if not officers:
            return
        if self._cone_layer is None:
            self._cone_layer = pygame.Surface((W, H), pygame.SRCALPHA)
        layer = self._cone_layer
        layer.fill((0, 0, 0, 0))
        for o in officers:
            pts = [(int(x - cx), int(y - cy)) for x, y in self.cone_points(o)]
            fill = (75, 150, 255, 24) if o is not self.player else (105, 185, 255, 42)
            edge = (100, 175, 255, 95) if o is not self.player else (150, 220, 255, 170)
            pygame.draw.polygon(layer, fill, pts)
            pygame.draw.lines(layer, edge, False, pts[1:], 2)
            pygame.draw.circle(layer, edge, pts[0], 5, 1)
        s.blit(layer, (0, 0))

    def draw_cloud(self, s, c, cx, cy):
        key = (c.kind, int(c.r))
        img = self._cloud_cache.get(key)
        if img is None:
            r = int(c.r)
            img = pygame.Surface((r * 2, r * 2), pygame.SRCALPHA)
            col = {"smoke": (170, 175, 185), "smoke2": (130, 140, 190), "flour": (245, 242, 235),
                   "fire": (255, 120, 40)}[c.kind]
            for i in range(10):
                rad = int(r * (1 - i * 0.09))
                pygame.draw.circle(img, (*col, 18 + i * 9), (r, r), rad)
            self._cloud_cache[key] = img
        fade = min(1.0, c.ttl / 1.2)
        if fade < 1:
            img.set_alpha(int(255 * fade))   # 캐시 이미지를 복사하지 않고 알파만 조절
        else:
            img.set_alpha(255)
        s.blit(img, (c.x - cx - c.r, c.y - cy - c.r))
        if c.kind == "fire":
            for i in range(6):
                a = self.tick * 0.2 + i * 1.05
                pygame.draw.circle(s, (255, 210, 90), (int(c.x - cx + math.cos(a) * c.r * 0.5), int(c.y - cy + math.sin(a * 1.3) * c.r * 0.5)), 6)

    def visible_to_player(self, a):
        """경찰 플레이어에게 도둑이 보이는가 (프레임 단위 캐시)."""
        if self.role != "police" or not a.is_thief:
            return True
        v = self._vis.get(id(a))
        if v is None:
            v = self._vis[id(a)] = self.police_can_see(self.player, a)
        return v

    def draw_actor(self, s, a, cx, cy):
        x, y = int(a.x - cx), int(a.y - cy)
        if not self.visible_to_player(a):
            return
        pygame.draw.ellipse(s, (22, 26, 30), (x - 14, y + 6, 30, 14))
        thief = a.is_thief
        base = C_THIEF if thief else C_POLICE
        if thief and a.jailed:
            base = (170, 130, 110)
        ghost = thief and a.hidden > 0
        if ghost:
            tmp = pygame.Surface((44, 44), pygame.SRCALPHA)
            pygame.draw.circle(tmp, (*base, 90), (22, 22), 16)
            pygame.draw.circle(tmp, (255, 255, 255, 120), (22, 22), 16, 2)
            s.blit(tmp, (x - 22, y - 22))
        else:
            pygame.draw.circle(s, tuple(max(0, v - 55) for v in base), (x, y), 17)
            pygame.draw.circle(s, base, (x, y), 15)
            hl = tuple(min(255, v + 45) for v in base)
            pygame.draw.circle(s, hl, (x - 4, y - 5), 6)
            fx, fy = x + math.cos(a.face) * 11, y + math.sin(a.face) * 11
            if thief:
                pygame.draw.circle(s, (30, 30, 36), (int(fx), int(fy)), 5)
            else:
                pygame.draw.circle(s, (240, 240, 250), (int(fx), int(fy)), 5)
                pygame.draw.circle(s, (240, 200, 70), (x, y), 4)
        if not thief:
            on = (self.tick // 12) % 2 == 0
            pygame.draw.circle(s, (255, 60, 60) if on else (70, 120, 255), (x, y - 21), 4)
            for i in range(a.level):
                pygame.draw.circle(s, (255, 215, 90), (x - (a.level - 1) * 4 + i * 8, y + 24), 3)
        if a is self.player:
            pygame.draw.circle(s, (255, 255, 255), (x, y), 21, 2)
            pygame.draw.polygon(s, (255, 255, 255), [(x, y - 36), (x - 6, y - 46), (x + 6, y - 46)])
        tags = []
        if a.stun > 0:
            tags.append(("기절", (255, 240, 120)))
        if a.root > 0:
            tags.append(("고정", (255, 190, 100)))
        if a.blind > 0:
            tags.append(("실명", (230, 210, 150)))
        if a.slow > 0:
            tags.append(("둔화", (190, 200, 255)))
        if thief and a.jailed:
            tags.append(("수감", (200, 200, 210)))
        if thief and a.hidden > 0:
            tags.append(("은신", (200, 230, 255)))
        if thief and a.inv["shield"] > 0:
            tags.append(("방패", (180, 200, 255)))
        for i, (tg, col) in enumerate(tags[:3]):
            text(s, tg, 13, col, (x, y - 50 - i * 14 + (0 if a is self.player else 12)), "center")
        if a is not self.player:
            text(s, a.name, 12, (235, 235, 240), (x, y + 38 if not thief else y + 28), "center")
        if thief and a.ip > 0:
            f = clamp(a.ip / a.ip_need, 0, 1)
            pygame.draw.rect(s, (20, 20, 24), (x - 24, y - 34, 48, 8), border_radius=4)
            pygame.draw.rect(s, (255, 220, 90), (x - 23, y - 33, int(46 * f), 6), border_radius=3)

    def draw_overlays(self, s):
        p = self.player
        if self.role == "police":
            if p.blind > 0:
                self.dim(s, min(1, p.blind / 1.0) * 190, (210, 190, 140))
            if p.dusty > 0:
                self.dim(s, 110, (245, 245, 245))
        elif p.escaped:
            ov = pygame.Surface((W, 56), pygame.SRCALPHA)
            ov.fill((0, 0, 0, 150))
            s.blit(ov, (0, 90))
            text(s, "탈출 성공! 남은 동료를 관전합니다", 22, (150, 255, 190), (W // 2, 118), "center", True)
            self.button(s, self.spec_buttons()["next"], "다음 동료 (V)", 18, (140, 200, 255))
            self.button(s, self.spec_buttons()["self"], "방 종료 (M)" if self.mp == "host" else "메뉴로 (M)", 18, (255, 200, 140))
            if self.spec is not None:
                text(s, f"관전 중: {self.spec.name}", 20, (180, 215, 255), (W // 2, 212), "center", True)
        elif p.jailed:
            ov = pygame.Surface((W, 56), pygame.SRCALPHA)
            ov.fill((0, 0, 0, 150))
            s.blit(ov, (0, 90))
            text(s, "수감됨 - 동료가 감옥문을 열어주길 기다리거나 락픽을 시도하세요", 22, (255, 200, 160), (W // 2, 118), "center", True)
            b = self.spec_buttons()
            self.button(s, b["next"], "관전 (V)", 18, (140, 200, 255))
            self.button(s, b["self"], "내 시점 (B)", 18, (255, 220, 120))
            if p.inv["lockpick"] > 0:
                text(s, f"락픽 {p.inv['lockpick']}개 - Space/클릭으로 시도 (성공 {LOCKPICK_OPEN_CHANCE * 100:.1f}%)", 18, (150, 240, 220), (W // 2, 212), "center", True)
            if self.spec is not None:
                text(s, f"관전 중: {self.spec.name}", 20, (180, 215, 255), (W // 2, 238), "center", True)

    def draw_hud(self, s):
        p = self.player
        bar = pygame.Surface((W, 54), pygame.SRCALPHA)
        bar.fill((10, 12, 16, 170))
        s.blit(bar, (0, 0))
        mins, secs = divmod(max(0, int(self.time_left)), 60)
        text(s, f"{mins:02d}:{secs:02d}", 30, (255, 255, 255), (W // 2, 27), "center", True)
        free = len(self.free_thieves())
        jn = len(self.thieves) - free
        text(s, f"도둑  자유 {free}  /  수감 {jn}  /  탈출 {self.escaped_n}", 20, C_THIEF, (20, 16), "topleft", True)
        text(s, f"경찰 {len(self.police)}명", 20, C_POLICE, (330, 16), "topleft", True)
        role_kr = "도둑" if self.role == "thief" else "경찰"
        text(s, f"내 역할: {role_kr}", 18, (230, 230, 240), (W - 280, 16), "topleft")
        if self.head_start > 0:
            msg = (f"경찰 출동까지 {self.head_start:.0f}초 - 자원을 모으세요 (미션은 출동 후)" if self.role == "thief"
                   else f"출동 대기 {self.head_start:.0f}초 - E: CCTV 감시")
            text(s, msg, 24, (255, 235, 150), (W // 2, 90), "center", True)
        text(s, "파란 부채꼴 = 경찰 시야", 14, (145, 200, 255), (W - 245, 42), "topleft")
        y = 66
        for msg, ttl, col in self.feed:
            text(s, msg, 17, col, (16, y))
            y += 22
        if self.role == "thief":
            st = "탈출 완료!" if p.escaped else f"내 미션: 어려운 {'완료' if p.hard_done else '미완료'} / 쉬운 {'완료' if p.easy_done else '미완료'}"
            text(s, st, 16, (255, 220, 130), (W - 340, 64), "topleft", True)
            text(s, "CCTV에 감시당하면 경고가 표시됩니다", 14, (145, 220, 255), (W - 340, 84), "topleft")
        if not self.minimap_open:
            self.draw_minimap(s)
        if self.role == "thief":
            self.draw_thief_hud(s, p)
        else:
            self.draw_police_hud(s, p)

    def draw_thief_hud(self, s, p):
        px, py = 16, H - 168
        panel = pygame.Surface((300, 152), pygame.SRCALPHA)
        rrect(panel, (10, 12, 16, 185), panel.get_rect(), 12)
        s.blit(panel, (px, py))
        text(s, "자원", 15, (190, 195, 205), (px + 12, py + 8))
        self.button(s, self.craft_button_rect(), "조합 (C)", 14, (110, 220, 150))
        for i, r in enumerate(RES):
            cx = px + 14 + (i % 3) * 96
            cy = py + 32 + (i // 3) * 30
            pygame.draw.circle(s, RES_COL[r], (cx + 6, cy + 8), 7)
            n = p.inv[r]
            text(s, f"{RES_KR[r]}", 13, (225, 225, 230) if n else (110, 112, 120), (cx + 18, cy))
            text(s, f"{n}", 15, (255, 255, 255) if n else (110, 112, 120), (cx + 84, cy + 8), "midright", True)
        x = px + 12
        y2 = py + 126
        any_p = False
        for k in ("key1", "key2", "boots", "shield"):
            if p.inv[k]:
                text(s, f"{ITEM_KR[k]}x{p.inv[k]}", 13, ITEM_COL[k], (x, y2))
                x += 74
                any_p = True
        if not any_p:
            text(s, "C: 조합 메뉴", 13, (150, 155, 165), (x, y2))
        hb = p.hotbar()
        sw = 72
        total = max(1, len(hb)) * (sw + 8)
        x0 = W // 2 - total // 2 + 60
        y0 = H - 100
        if not hb:
            text(s, "사용 가능한 아이템 없음  (쓰레기통에서 E 길게)", 16, (170, 175, 185), (W // 2 + 60, H - 50), "center")
        for i, it in enumerate(hb):
            r = pygame.Rect(x0 + i * (sw + 8), y0, sw, 84)
            sel = it == p.sel
            rrect(s, (24, 28, 36), r, 10)
            rrect(s, (255, 220, 90) if sel else (70, 76, 90), r, 10, 3 if sel else 1)
            col = RES_COL.get(it) or ITEM_COL.get(it)
            pygame.draw.circle(s, col, (r.centerx, r.top + 28), 15)
            pygame.draw.circle(s, (0, 0, 0), (r.centerx, r.top + 28), 15, 2)
            nm = RES_KR.get(it) or ITEM_KR.get(it)
            text(s, nm, 13, (235, 235, 240), (r.centerx, r.top + 54), "center")
            text(s, f"x{p.inv[it]}", 14, (255, 235, 150), (r.right - 6, r.top + 6), "topright", True)
            text(s, str(i + 1), 13, (160, 170, 190), (r.left + 7, r.top + 6))
        if hb and p.sel:
            text(s, f"{(RES_KR.get(p.sel) or ITEM_KR.get(p.sel))}: {HOTBAR_DESC[p.sel]}   [클릭/Space: 사용]", 15,
                 (220, 225, 235), (W // 2 + 60, H - 112), "center")
        cand = p.cand
        if cand and not p.jailed and not p.escaped:
            if cand[0] == "can":
                msg = f"E 길게: 쓰레기통 뒤지기 ({LOOT_TIME}초, 가만히)"
            elif cand[0] == "mission":
                mid = cand[1]["id"]
                msg = f"E 길게: {MISSION_KR[mid]} ({MISSION_INFO[mid][1]:.0f}초)"
            elif cand[0] == "locked":
                msg = "경찰 출동 후에 미션을 시작할 수 있습니다"
            elif cand[0] == "dropoff":
                msg = "E 길게: 미술품 내려놓기"
            elif cand[0] == "escape":
                msg = f"E 길게: {ESCAPE_INFO[cand[1]['kind']][0]} 탈출 시작"
            else:
                nt = self.key_time(p)
                msg = f"E 길게: 감옥문 열기 ({nt:.1f}초)" if nt else "감옥문 - 열쇠가 필요합니다 (C 조합)"
            text(s, msg, 18, (255, 245, 170), (W // 2, H - 150 if hb else H - 130), "center", True)
            if p.ip > 0:
                f = clamp(p.ip / p.ip_need, 0, 1)
                pygame.draw.rect(s, (20, 20, 24), (W // 2 - 90, H - 175, 180, 12), border_radius=6)
                pygame.draw.rect(s, (255, 220, 90), (W // 2 - 88, H - 173, int(176 * f), 8), border_radius=4)
        if (p.watched or p.cctv_t > 0) and not p.jailed and not p.escaped:
            blink = (self.tick // 10) % 2 == 0
            text(s, "CCTV에 감시당하는 중! 중요한 미션이 아니면 벗어나세요", 20, (255, 110, 110) if blink else (255, 175, 150), (W // 2, 176), "center", True)
            f = clamp(p.cctv_t / CCTV_SLOW_AFTER, 0, 1)
            pygame.draw.rect(s, (20, 20, 24), (W // 2 - 120, 192, 240, 10), border_radius=5)
            pygame.draw.rect(s, (255, 90, 90), (W // 2 - 118, 194, int(236 * f), 6), border_radius=3)
        if p.esc:
            f = clamp(p.esc["progress"], 0, 1)
            pygame.draw.rect(s, (20, 20, 24), (W // 2 - 140, 112, 280, 16), border_radius=8)
            pygame.draw.rect(s, (255, 120, 110), (W // 2 - 138, 114, int(276 * f), 12), border_radius=6)
            text(s, "탈출 진행 중 - 움직이지 말고 E를 유지하세요", 16, (255, 190, 170), (W // 2, 146), "center", True)

    def draw_police_hud(self, s, p):
        px, py = 16, H - 150
        panel = pygame.Surface((330, 134), pygame.SRCALPHA)
        rrect(panel, (10, 12, 16, 185), panel.get_rect(), 12)
        s.blit(panel, (px, py))
        text(s, f"경찰 Lv.{p.level}" + ("  (MAX)" if p.level >= 3 else ""), 22, (255, 225, 120), (px + 14, py + 10), "topleft", True)
        if p.level < 3:
            lo, hi = LEVEL_XP[p.level - 1], LEVEL_XP[p.level]
            f = (p.xp - lo) / (hi - lo)
            lab = f"{p.xp}/{hi} XP"
        else:
            f, lab = 1.0, f"{p.xp} XP"
        pygame.draw.rect(s, (30, 34, 42), (px + 14, py + 42, 300, 14), border_radius=7)
        pygame.draw.rect(s, (90, 170, 255), (px + 16, py + 44, int(296 * clamp(f, 0, 1)), 10), border_radius=5)
        text(s, lab, 13, (230, 235, 245), (px + 164, py + 49), "center")
        text(s, f"압수품 보관: {len(p.evidence)}개" + ("  -> 경찰서로!" if p.evidence else ""), 15,
             (170, 210, 255) if p.evidence else (150, 155, 165), (px + 14, py + 64))
        if p.ability:
            cd = p.ability_cd
            col = (130, 255, 170) if cd <= 0 else (200, 150, 130)
            text(s, f"[Space/클릭] {ABILITY_KR[p.ability]}  " + ("준비 완료" if cd <= 0 else f"{cd:.1f}초"), 16, col, (px + 14, py + 90), "topleft", True)
        else:
            text(s, "3레벨에 특수 능력을 선택할 수 있습니다", 14, (170, 175, 185), (px + 14, py + 92))
        text(s, "도둑에 닿으면 체포 / 경찰서에 압수품 제출", 13, (150, 155, 165), (px + 14, py + 112))
        if self.head_start > 0 and not self.panel:
            self.button(s, self.cctv_remote_rect(), "CCTV 감시 (E)", 20, (110, 215, 255))
            text(s, "출동 전에는 어디서든 CCTV로 도둑을 감시할 수 있습니다", 14, (150, 215, 255), (W // 2, H - 135), "center")
        elif p.cctv_near and not self.panel:
            text(s, "E 길게: CCTV 감시", 20, (130, 225, 255), (W // 2, H - 150), "center", True)
            if p.cctv_t > 0:
                f = clamp(p.cctv_t / 0.8, 0, 1)
                pygame.draw.rect(s, (20, 20, 24), (W // 2 - 90, H - 128, 180, 12), border_radius=6)
                pygame.draw.rect(s, (110, 215, 255), (W // 2 - 88, H - 126, int(176 * f), 8), border_radius=4)
        else:
            text(s, "파란 CCTV에서 E 길게: 직접 감시", 13, (120, 205, 255), (px + 14, py + 128))

    def draw_minimap(self, s):
        x0, y0 = W - MINI_W - 14, 104
        s.blit(self.mini_static, (x0, y0))
        sc = MINI_W / WORLD_W
        for c in self.cans:
            if c["cd"] <= 0:
                pygame.draw.circle(s, (110, 230, 200), (int(x0 + c["x"] * sc), int(y0 + c["y"] * sc)), 2)
        z = self.map.station_zone
        pygame.draw.rect(s, (90, 150, 255), (x0 + z.x * sc, y0 + z.y * sc, max(4, z.w * sc), max(4, z.h * sc)))
        pr = self.map.prison
        pygame.draw.rect(s, (200, 200, 210), (x0 + pr.x * sc, y0 + pr.y * sc, max(4, pr.w * sc), max(4, pr.h * sc)), 1)
        me = self.player
        for t in self.thieves:
            if self.visible_to_player(t):
                col = (180, 150, 130) if t.jailed else C_THIEF
                pygame.draw.circle(s, col, (int(x0 + t.x * sc), int(y0 + t.y * sc)), 3)
        for p in self.police:
            if self.role == "police" or dist(p.x, p.y, me.x, me.y) < 900:
                pygame.draw.circle(s, C_POLICE, (int(x0 + p.x * sc), int(y0 + p.y * sc)), 3)
        for ex in (self.heli_exit, self.boat_exit):
            ecol = (255, 90, 110) if ex["kind"] == "heli" else (80, 180, 255)
            exx, exy = int(x0 + ex["x"] * sc), int(y0 + ex["y"] * sc)
            pygame.draw.circle(s, ecol, (exx, exy), 6, 2)
            text(s, "헬기" if ex["kind"] == "heli" else "배", 11, ecol, (exx, exy - 9), "center", True)
        for i in self.watched:
            cam = self.cctvs[i]
            pygame.draw.circle(s, (255, 70, 70), (int(x0 + cam["x"] * sc), int(y0 + cam["y"] * sc)), 4 + (self.tick // 8) % 3)
        if self.role == "police":
            for pg in self.pings:
                pygame.draw.circle(s, (255, 90, 90), (int(x0 + pg.x * sc), int(y0 + pg.y * sc)), 5 + (self.tick // 6) % 6, 1)
        pygame.draw.circle(s, (255, 255, 255), (int(x0 + me.x * sc), int(y0 + me.y * sc)), 5, 1)
        pygame.draw.rect(s, (255, 255, 255), (x0 + self.cam[0] * sc, y0 + self.cam[1] * sc, W * sc, H * sc), 1)
        pygame.draw.rect(s, (160, 165, 175), (x0 - 1, y0 - 1, MINI_W + 2, MINI_H + 2), 1)

    def draw_craft(self, s):
        p = self.player
        self.dim(s, 120)
        r = self.craft_rect()
        rrect(s, (20, 24, 32), r, 16)
        rrect(s, (90, 100, 120), r, 16, 2)
        text(s, "조합  (항목을 클릭하거나 1~9/0 / 닫기: X·C·ESC·바깥 클릭 - 시간이 느려집니다)", 18, (255, 255, 255), (r.centerx, r.top + 25), "center", True)
        for i, (rid, desc, cost) in enumerate(RECIPES):
            row = self.craft_row_rect(i)
            ok = self.can_craft(p, rid)
            hov = row.collidepoint(self.mouse_pos())
            rrect(s, (46, 56, 74) if hov else ((36, 44, 58) if ok else (28, 32, 40)), row, 8)
            if ok:
                rrect(s, (110, 220, 150), row, 8, 2)
            elif hov:
                rrect(s, (120, 130, 150), row, 8, 1)
            keylabel = str(i + 1) if i < 9 else ("0" if i == 9 else "-")
            text(s, keylabel, 20, (255, 220, 100), (row.left + 13, row.top + 12), "topleft", True)
            pygame.draw.circle(s, ITEM_COL[rid], (row.left + 52, row.centery), 12)
            text(s, ITEM_KR[rid], 16, (255, 255, 255) if ok else (170, 175, 185), (row.left + 74, row.top + 5), "topleft", True)
            text(s, desc, 12, (175, 182, 195), (row.left + 74, row.top + 29))
            x = row.right - 10
            for k, n in reversed(list(cost.items())):
                have = p.inv[k]
                nm = RES_KR.get(k) or ITEM_KR.get(k)
                col = (140, 240, 170) if have >= n else (240, 120, 110)
                rr = text(s, f"{nm} {have}/{n}", 12, col, (x, row.top + 8), "topright")
                x = rr.left - 8
        self.button(s, self.craft_close_rect(), "X", 18, (240, 130, 120))
        text(s, "단독 효과: 유리병=기절 / 모래=실명 / 밀가루=둔화 구름 / 캔=소음 유인", 14, (200, 205, 215),
             (r.centerx, r.bottom - 18), "center")

    def draw_big_minimap(self, s):
        self.dim(s, 155)
        x0, y0 = (W - BIG_W) // 2, (H - BIG_H) // 2 + 10
        r = pygame.Rect(x0 - 14, y0 - 42, BIG_W + 28, BIG_H + 62)
        rrect(s, (16, 20, 28), r, 16)
        text(s, "도시 전체 지도  [M: 닫기]", 24, (245, 245, 255), (W // 2, y0 - 20), "center", True)
        s.blit(self.big_mini, (x0, y0))
        sc = BIG_W / WORLD_W

        def mp(x, y):
            return int(x0 + x * sc), int(y0 + y * sc)
        if self.role == "police":
            for cam in self.cctvs:
                pygame.draw.circle(s, (90, 220, 255), mp(cam["x"], cam["y"]), 4, 1)
        viewer = self.player if self.role == "thief" else None
        for z in self.mission_sites:
            col = (110, 235, 150) if (viewer is not None and z["id"] in viewer.done_sites) else (245, 190, 90)
            pygame.draw.circle(s, col, mp(z["x"], z["y"]), 6)
        for ex in (self.heli_exit, self.boat_exit):
            col = (255, 105, 120) if ex["kind"] == "heli" else (100, 180, 255)
            pygame.draw.circle(s, col, mp(ex["x"], ex["y"]), 8, 2)
        me = self.player
        for t in self.thieves:
            if self.visible_to_player(t):
                pygame.draw.circle(s, (235, 110, 80) if not t.jailed else (170, 150, 140), mp(t.x, t.y), 5)
        for p in self.police:
            pygame.draw.circle(s, (80, 140, 255), mp(p.x, p.y), 5)
        pygame.draw.circle(s, (255, 255, 255), mp(me.x, me.y), 8, 2)
        text(s, "● 경찰   ● 도둑   ○ CCTV   노랑=미션   빨강=헬기   파랑=배", 16, (220, 225, 235), (W // 2, y0 + BIG_H + 18), "center")

    def draw_cctv_view(self, s):
        self.dim(s, 225, (4, 8, 14))
        cam = self.cctvs[self.cctv_index % len(self.cctvs)]
        fw, fh = 1060, 500
        fx, fy = (W - fw) // 2, 92
        rrect(s, (18, 28, 38), pygame.Rect(fx - 14, fy - 54, fw + 28, fh + 100), 14)
        text(s, f"CCTV MONITOR  {self.cctv_index + 1:02d}/{len(self.cctvs):02d}", 24, (150, 220, 255), (W // 2, fy - 28), "center", True)
        text(s, "A/D 또는 ←/→: 카메라 전환   E/ESC/M: 감시 종료   (은신 중인 도둑은 보이지 않음)", 15, (210, 220, 235), (W // 2, fy + fh + 32), "center")
        src = self.cctv_rects[self.cctv_index % len(self.cctvs)].copy()
        crop_w, crop_h = src.w, src.h
        feed = pygame.transform.smoothscale(self.map_surf.subsurface(src), (fw, fh))
        s.blit(feed, (fx, fy))
        sx, sy = fw / crop_w, fh / crop_h
        for a in self.thieves + self.police:
            if a.is_thief and a.hidden > 0:
                continue
            if src.collidepoint(a.x, a.y):
                ax, ay = int(fx + (a.x - src.x) * sx), int(fy + (a.y - src.y) * sy)
                col = (240, 100, 80) if a.is_thief else (80, 150, 255)
                pygame.draw.circle(s, col, (ax, ay), 10)
                pygame.draw.circle(s, (255, 255, 255), (ax, ay), 12, 1)
                text(s, a.name, 12, (255, 255, 255), (ax, ay - 18), "center")
        for yy in range(fy + 4, fy + fh, 8):
            pygame.draw.line(s, (60, 80, 95), (fx, yy), (fx + fw, yy), 1)
        pygame.draw.circle(s, (235, 70, 70), (fx + 24, fy + 24), 6)
        text(s, "LIVE", 15, (255, 130, 130), (fx + 38, fy + 16), "topleft", True)
        text(s, f"위치: {int(cam['x'])}, {int(cam['y'])}", 13, (220, 230, 240), (fx + fw - 14, fy + 14), "topright")

    def draw_help(self, s):
        self.dim(s, 175)
        pw, ph = 1000, 590
        r = pygame.Rect((W - pw) // 2, (H - ph) // 2, pw, ph)
        rrect(s, (20, 25, 36), r, 18)
        rrect(s, (100, 120, 145), r, 18, 2)
        text(s, "처음 하는 사람을 위한 게임 안내", 32, (255, 235, 150), (r.centerx, r.top + 30), "center", True)
        text(s, "H/F1 또는 ESC: 도움말 닫기     F2: 효과음 on/off     F3: 배경음 on/off", 15, (180, 190, 210), (r.centerx, r.top + 66), "center")
        left = [
            ("목표", "도둑은 각자 어려운 미션 1개 + 쉬운 미션 1개를 완료한 뒤 헬기 또는 배로 개인 탈출합니다. 경찰 출동 전에는 미션 불가."),
            ("이동", "WASD 또는 방향키로 이동합니다. 경찰은 파란 부채꼴 시야 안에서만 도둑을 봅니다."),
            ("도둑", "쓰레기통 근처에서 E를 2.5초 길게 누르면 자원을 얻습니다. C로 조합 메뉴를 엽니다."),
            ("아이템", "숫자키/마우스 휠로 선택하고 클릭 또는 Space로 사용합니다. 열쇠·탈출 아이템은 E로 상호작용합니다."),
        ]
        right = [
            ("미션", "금고 털이·미술관은 어려운 미션, 금은방·빈집은 쉬운 미션입니다. 화면의 색 원을 찾아가세요."),
            ("탈출", "신호탄=헬기, 가짜 여권=배. 자기 미션 2개를 끝내야 탈출 가능, 탈출한 사람만 나갑니다. 시간 종료는 무승부."),
            ("CCTV", "경찰은 출동 전 E로 어디서든 감시, 이후엔 CCTV에서 E 길게. 5초 이상 노출된 도둑은 잠시 느려집니다."),
            ("경찰", "도둑에 닿으면 체포됩니다. 경찰은 체포 경험치로 성장하고 3레벨에 특수능력을 고릅니다."),
        ]
        for col, entries in enumerate((left, right)):
            x = r.left + 32 + col * 490
            for i, (head, body) in enumerate(entries):
                y = r.top + 108 + i * 92
                text(s, head, 20, (120, 210, 255) if col else (255, 165, 120), (x, y), "topleft", True)
                for j, line in enumerate(wrap_text(body, 30)):
                    text(s, line, 15, (220, 225, 235), (x, y + 30 + j * 21))
        text(s, "추천 첫 플레이: 도둑으로 시작 → 쓰레기통 파밍 → C 조합 → 미션 2개 → 탈출", 17, (255, 220, 130), (r.centerx, r.bottom - 30), "center", True)

    def draw_choose(self, s):
        self.dim(s, 160)
        text(s, "3레벨 달성! 특수 능력을 클릭하세요 (또는 1~3)", 32, (255, 230, 130), (W // 2, 150), "center", True)
        for i, ab in enumerate(ABILITY_KR):
            r = self.choose_rect(i)
            hov = r.collidepoint(self.mouse_pos())
            rrect(s, (36, 46, 64) if hov else (24, 30, 42), r, 16)
            rrect(s, (190, 220, 255) if hov else (120, 170, 255), r, 16, 3 if hov else 2)
            text(s, str(i + 1), 40, (255, 220, 100), (r.centerx, r.top + 40), "center", True)
            text(s, ABILITY_KR[ab], 22, (255, 255, 255), (r.centerx, r.top + 90), "center", True)
            for j, ln in enumerate(wrap_text(ABILITY_DESC[ab], 15)):
                text(s, ln, 15, (200, 208, 220), (r.centerx, r.top + 130 + j * 22), "center")

    def draw_over(self, s):
        self.dim(s, 170)
        win, why = self.result
        mine = (win == "thief") == (self.role == "thief")
        if win == "draw":
            text(s, "무승부", 72, (255, 225, 130), (W // 2, 210), "center", True)
            text(s, "시간 종료 - 승패 없음", 30, (255, 255, 255), (W // 2, 285), "center", True)
        else:
            text(s, "승리!" if mine else "패배...", 72, (140, 255, 170) if mine else (255, 130, 120), (W // 2, 210), "center", True)
            text(s, ("도둑" if win == "thief" else "경찰") + " 팀 승리", 30, (255, 255, 255), (W // 2, 285), "center", True)
        text(s, why, 22, (210, 215, 225), (W // 2, 330), "center")
        st = self.stats
        text(s, f"체포 {st['catch']}회  /  구출 {st['rescue']}명  /  조합 {st['craft']}개  /  압수품 제출 {st['deposit']}개", 18,
             (190, 196, 210), (W // 2, 380), "center")
        b = self.over_buttons()
        if self.mp == "guest":
            text(s, "방장이 다시 시작하길 기다리는 중...", 20, (255, 235, 150), (W // 2, 410), "center")
        else:
            self.button(s, b["retry"], "다시 시작 (R)", 20, (140, 255, 170))
        self.button(s, b["menu"], "나가기 (M)" if self.mp else "메뉴 (M)", 20)

    def draw_menu(self, s):
        s.fill((20, 24, 32))
        t = self.t_menu
        for i in range(14):
            a = t * 0.3 + i * 0.9
            x = W / 2 + math.cos(a * 0.7 + i) * (300 + i * 30)
            y = H / 2 + math.sin(a + i * 2) * (180 + i * 8)
            col = C_POLICE if i % 2 else C_THIEF
            pygame.draw.circle(s, tuple(v // 3 for v in col), (int(x), int(y)), 20 + (i % 4) * 8)
        text(s, "경찰과 도둑", 80, (255, 255, 255), (W // 2, 110), "center", True)
        self.button(s, self.menu_mp_rect(), "멀티플레이 (M)", 20, (140, 220, 255))
        text(s, "혼자서도 OK - 부족한 인원은 AI가 채웁니다", 22, (190, 200, 220), (W // 2, 170), "center")
        nP = self.police_for(self.n_thieves)
        for i, (key, nm, col, sub) in enumerate((("thief", "1  도둑", C_THIEF, "쓰레기통에서 자원을 모아 조합하고, 동료를 구출하세요"),
                                                 ("police", "2  경찰", C_POLICE, "도둑을 잡아 성장하고, 3레벨에 특수 능력을 얻으세요"))):
            r = self.menu_role_rect(i)
            sel = self.role == key
            rrect(s, (40, 48, 66) if r.collidepoint(self.mouse_pos()) else (30, 36, 50), r, 16)
            rrect(s, col if sel else (70, 76, 90), r, 16, 4 if sel else 1)
            text(s, nm, 40, col, (r.centerx, r.top + 45), "center", True)
            text(s, sub, 15, (210, 215, 225), (r.centerx, r.top + 98), "center")
        b = self.menu_buttons()
        text(s, f"인원:  도둑 {self.n_thieves}  vs  경찰 {nP}", 24, (255, 235, 150), (W // 2, 407), "center", True)
        self.button(s, b["minus"], "-", 26)
        self.button(s, b["plus"], "+", 26)
        text(s, "역할 카드와 버튼은 마우스로 클릭  (키보드: 좌/우·1/2 역할, 위/아래 인원, Enter 시작, ESC 종료)", 15, (190, 195, 210), (W // 2, 440), "center")
        self.button(s, b["start"], "시작  (Enter)", 22, (140, 255, 170))
        snd = f"효과음(F2): {'ON' if self.audio.sfx_on else 'OFF'}    배경음(F3): {'ON' if self.audio.music_on else 'OFF'}"
        if not self.audio.ok:
            snd = "오디오 장치를 열 수 없어 소리가 꺼져 있습니다"
        text(s, snd, 16, (150, 215, 190), (W // 2, 530), "center")
        lines = ["[이동] WASD / 방향키     [도둑] E 길게=상호작용(쓰레기통 2.5초, 감옥문)  C=조합  Q/휠/1~9=아이템 선택  클릭/Space=사용",
                 "[경찰] 정면 115도 시야 + 벽 가림  /  도둑에 닿으면 체포  /  CCTV에서 E 길게=감시  /  Space·클릭=특수능력(3레벨)",
                 "경찰이 더 빠르지만 수가 적습니다. 시간 종료는 무승부, 도둑은 과반이 탈출해야 승리."]
        for i, ln in enumerate(lines):
            text(s, ln, 15, (160, 168, 185), (W // 2, 565 + i * 25), "center")

    # ----------------------------------------------------------------------
    def run(self):
        running = True
        while running:
            dt = min(self.clock.tick(FPS) / 1000.0, 0.05)
            self.t_menu += dt
            for e in pygame.event.get():
                if not self.handle_event(e):
                    running = False
            self.mp_poll()
            if self.mp == "guest":
                self.client_update(dt)
            else:
                self.update(dt)
            self.draw()
            self.present()
        self.mp_leave()
        pygame.quit()


# ----------------------------------------------------------------------------
# 자가 테스트 (플레이어도 AI가 대신 조종)
# ----------------------------------------------------------------------------
def selftest(role, seconds, n_thieves=6, shot=None, step=1 / 60, draw_every=30):
    os.environ.setdefault("SDL_VIDEODRIVER", "dummy")
    os.environ.setdefault("SDL_AUDIODRIVER", "dummy")
    g = Game(headless=True)
    g.role, g.n_thieves, g.autoplay = role, n_thieves, True
    g.new_round()
    steps = int(seconds / step)
    for i in range(steps):
        g.update(step)
        if draw_every and i % draw_every == 0:
            g.draw()
        if shot and i == shot[0]:
            g.draw()
            pygame.image.save(g.screen, shot[1])
        if g.state == "over":
            break
    g.draw()
    return g


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        i = sys.argv.index("--selftest")
        role = sys.argv[i + 1] if len(sys.argv) > i + 1 else "thief"
        secs = float(sys.argv[i + 2]) if len(sys.argv) > i + 2 else 120
        g = selftest(role, secs)
        print("state", g.state, g.result, "time_left", round(g.time_left), dict(g.stats))
        for l in g.log[-15:]:
            print(" ", l)
    else:
        Game().run()
