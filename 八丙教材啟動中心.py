import tkinter as tk
from tkinter import messagebox, ttk, filedialog, simpledialog
import os
import json
import random
import math
import time
import subprocess
import winsound
import threading
import http.server
import socket
import socketserver
import urllib.request
import urllib.parse
import traceback
import sys
from datetime import datetime, timedelta

class SmartClassroomTerminal:
    def __init__(self, root):
        self.root = root
        self.root.title("803 智慧教室終端 | Smart Classroom Terminal v64.0")
        self.root.geometry("1200x800")
        self.root.configure(bg="#0f172a")
        self.set_app_icon()
        
        # 教室專用配色 (Professional & Clean)
        self.clr_bg = "#0f172a"
        self.clr_side = "#1e293b"
        self.clr_accent = "#38bdf8" # 智慧藍
        self.clr_active = "#10b981" # 成功綠
        self.clr_warn = "#f59e0b"   # 提醒橘
        self.clr_card = "#1e293b"
        self.clr_text = "#f1f5f9"
        
        self.tick = 0
        self.is_rolling = False
        self.timer_running = False
        self.timer_seconds = 0
        self.eye_protection = False
        self.remote_server_thread = None
        self.cloud_relay_thread = None
        self.focus_mode_active = False
        self.cloud_room = f"803-{random.randint(100000, 999999)}"
        self.drag_data = {"x": 0, "y": 0}
        self.last_active_cell = None
        self.last_upcoming_cell = None
        self.scoreboard_labels = {}
        self.last_click_sound_time = 0.0
        self.remote_port = 8080
        self.remote_urls = []
        self.current_view = None
        self.schedule_grid = None

        self.schedule_header_labels = []
        self.schedule_main_labels = []
        self.schedule_sub_labels = []
        self.auto_lesson_prompt_enabled = True
        self.last_lesson_prompt_key = None
        self.lesson_prompt_showing = False
        self._pending_main_wheel_units = 0
        self._pending_side_wheel_units = 0
        self._main_wheel_job = None
        self._side_wheel_job = None

        # 圓角按鈕尺寸規範 (Design System)
        self.button_size_tokens = {
            "s": {"height": 36, "font": ("Microsoft JhengHei", 10, "bold")},
            "m": {"height": 44, "font": ("Microsoft JhengHei", 12, "bold")},
            "l": {"height": 52, "font": ("Microsoft JhengHei", 14, "bold")},
            "xl": {"height": 64, "font": ("Microsoft JhengHei", 18, "bold")},
        }
        self.button_variant_tokens = {
            "primary": {"bg": self.clr_accent, "fg": "#0f172a"},
            "success": {"bg": self.clr_active, "fg": "white"},
            "danger": {"bg": "#ef4444", "fg": "white"},
            "secondary": {"bg": "#334155", "fg": "#e2e8f0"},
        }
        self.button_state_tokens = {
            "normal": {"cursor": "hand2"},
            "disabled": {"bg": "#475569", "fg": "#94a3b8", "cursor": "arrow"},
            "loading": {"bg": "#64748b", "fg": "#e2e8f0", "cursor": "watch"},
        }

        # 轉盤動畫狀態
        self.spin_state = "idle"
        self.guided_remaining = 0.0
        self.target_wheel_angle = 0.0
        self.forced_roll_result = None
        self.last_spin_sound_time = 0.0
        
        self.init_data()
        self.setup_exception_hook()
        self.setup_ui()
        self.update_loop()

    def init_data(self):
        self.appdata = os.path.join(os.environ.get('LOCALAPPDATA', os.path.expanduser("~")), "803_Smart_Classroom")
        if not os.path.exists(self.appdata): os.makedirs(self.appdata)
        self.config_file = os.path.join(self.appdata, "subjects_v64.json")
        self.memo_file = os.path.join(self.appdata, "memo803.txt")
        self.score_file = os.path.join(self.appdata, "scores803.json")
        self.exam_file = os.path.join(self.appdata, "exam803.json")
        self.students_file = os.path.join(self.appdata, "students803.json")
        self.schedule_file = os.path.join(self.appdata, "schedule803.json")
        self.events_file = os.path.join(self.appdata, "events803.json")
        self.goals_file = os.path.join(self.appdata, "goals803.json")
        self.links_file = os.path.join(self.appdata, "links803.json")
        self.reminders_file = os.path.join(self.appdata, "reminders803.json")
        self.seating_file = os.path.join(self.appdata, "seating803.json")
        self.error_log_file = os.path.join(self.appdata, "error.log")

        # 載入計分板
        self.scores = {"第1組": 0, "第2組": 0, "第3組": 0, "第4組": 0, "第5組": 0, "第6組": 0}
        if os.path.exists(self.score_file):
            try:
                with open(self.score_file, "r", encoding="utf-8") as f:
                    self.scores.update(json.load(f))
            except: pass

        # 載入大考日期
        self.exam_info = {"name": "段考", "date": (datetime.now() + timedelta(days=30)).strftime("%Y-%m-%d")}
        if os.path.exists(self.exam_file):
            try:
                with open(self.exam_file, "r", encoding="utf-8") as f:
                    self.exam_info.update(json.load(f))
            except: pass

        # 載入班級目標
        self.goals = []
        if os.path.exists(self.goals_file):
            try:
                with open(self.goals_file, "r", encoding="utf-8") as f:
                    self.goals = json.load(f)
            except: pass

        # 載入常用連結
        self.links = [
            {"name": "Google Classroom", "url": "https://classroom.google.com"},
            {"name": "教育部", "url": "https://www.edu.tw"},
        ]
        if os.path.exists(self.links_file):
            try:
                with open(self.links_file, "r", encoding="utf-8") as f:
                    self.links = json.load(f)
            except: pass

        # 載入座位表
        self.seating_chart = {}
        if os.path.exists(self.seating_file):
            try:
                with open(self.seating_file, "r", encoding="utf-8") as f:
                    self.seating_chart = json.load(f)
            except: pass

        # 載入行事曆事件（依據提供的行事曆初始化）
        self.events = [
            {"date": "2026-03-09", "name": "圖書館開始借還書", "category": "活動"},
            {"date": "2026-03-11", "name": "國中部補考", "category": "考試"},
            {"date": "2026-03-18", "name": "職場達人講座(八年級)", "category": "活動"},
            {"date": "2026-03-31", "name": "國中第1次定期評量", "category": "考試"},
            {"date": "2026-04-01", "name": "國中第1次定期評量(第2天)", "category": "考試"},
            {"date": "2026-04-22", "name": "作業抽查(國中數學)", "category": "作業"},
            {"date": "2026-05-12", "name": "八年級作業抽查", "category": "作業"},
            {"date": "2026-05-13", "name": "作業抽查(國小生活+自然)", "category": "作業"},
            {"date": "2026-05-19", "name": "國中第2次定期評量", "category": "考試"},
            {"date": "2026-05-20", "name": "國中第2次定期評量(第2天)", "category": "考試"},
            {"date": "2026-05-20", "name": "作業抽查(國中自然)", "category": "作業"},
            {"date": "2026-05-20", "name": "升學博覽會", "category": "活動"},
            {"date": "2026-06-24", "name": "作業抽查(國中作文)", "category": "作業"}
        ]
        if os.path.exists(self.events_file):
            try:
                with open(self.events_file, "r", encoding="utf-8") as f:
                    self.events = json.load(f)
            except: pass

        # 載入學生點名設定
        self.students_weights = {str(i): 1 for i in range(1, 30)}
        self.student_names = {str(i): f"學生 {i}" for i in range(1, 30)}
        self.absent_list = []
        self.picked_history = []
        self.exclude_n = 5
        self.spin_duration = 3
        self.stop_mode = "auto" # "auto" or "manual"
        self.is_muted = False
        if os.path.exists(self.students_file):
            try:
                with open(self.students_file, "r", encoding="utf-8") as f:
                    data = json.load(f)
                    self.students_weights.update(data.get("weights", {}))
                    self.student_names.update(data.get("names", {}))
                    self.absent_list = data.get("absent_list", [])
                    self.exclude_n = data.get("exclude_n", 5)
                    self.spin_duration = data.get("spin_duration", 3)
                    self.stop_mode = data.get("stop_mode", "auto")
                    self.is_muted = data.get("is_muted", False)
            except: pass

        # 標準化缺席名單格式，避免舊資料為字串造成比對失效
        try:
            self.absent_list = [int(x) for x in self.absent_list]
        except:
            self.absent_list = []

        # 預設教材路徑
        self.subjects = {
            "國文": [{"name": "國文課本", "path": r"C:\翰林電子教科書\114國中國文2下電子書\HanlinEbookX.exe"}],
            "數學": [{"name": "數學課本", "path": r"C:\114國中數學2下電子書.lnk"}],
            "自然": [{"name": "自然課本", "path": r"C:\114國中自然2下電子書.lnk"}],
            "英語": [{"name": "英語電子書", "path": r"C:\114國中英語2下電子書.lnk"}],
            "歷史": [{"name": "歷史課本", "path": r"C:\114國中歷史2下電子書.lnk"}],
            "社會": [{"name": "社會電子書", "path": r"C:\翰林電子教科書\114國中社會2下電子書\HanlinEbookX.exe"}],
            "音樂": [{"name": "音樂課本", "path": r"C:\114國中音樂2下電子書.lnk"}]
        }
        
        if os.path.exists(self.config_file):
            try:
                with open(self.config_file, "r", encoding="utf-8") as f:
                    self.subjects.update(json.load(f))
            except: pass

        self.schedule_data = [
            ("自", "07:30", "早自習", "早自習", "早自習", "早自習", "早自習"),
            ("1", "08:30", "數學", "英語", "理化", "數學", "數學"),
            ("2", "09:25", "視覺藝術", "公民", "國文", "體育", "國文"),
            ("3", "10:25", "生活科技", "英閱會", "數學", "英語", "理化"),
            ("4", "11:20", "理化", "風光大校", "家政", "國文", "資訊"),
            ("午", "12:05", "午餐午休", "午餐午休", "午餐午休", "午餐午休", "午餐午休"),
            ("5", "13:15", "國文", "體育", "領導在我", "歷史", "童軍"),
            ("6", "14:15", "地理", "本土語言", "自主學習", "表演藝術", "輔導"),
            ("7", "15:15", "健康教育", "國文", "社團活動", "音樂", "英語"),
            ("8", "16:15", "數學輔導", "英語輔導", "社團活動", "國文輔導", "社會輔導")
        ]
        if os.path.exists(self.schedule_file):
            try:
                with open(self.schedule_file, "r", encoding="utf-8") as f:
                    loaded = json.load(f)
                validated = self.normalize_schedule_rows(loaded)
                if validated:
                    self.schedule_data = validated
            except:
                pass
        self.cell_widgets = {}

    def set_app_icon(self):
        """設定應用圖示，支援開發與打包環境，確保 Windows 工作列圖示正確顯示。"""
        base_dirs = []

        if hasattr(sys, "_MEIPASS"):
            base_dirs.append(sys._MEIPASS)

        try:
            base_dirs.append(os.path.dirname(os.path.abspath(__file__)))
        except:
            pass

        # 優先使用 .ico 格式確保 Windows 工作列正確顯示
        icon_candidates = [
            "rocket.ico",
            "app_icon.ico",
            "rocket_icon.ico",
            "rocket.png",
            "rocket_icon.png",
            "app_icon.png",
        ]

        ico_found = False
        png_found = False
        
        # 第一輪：優先載入 .ico 檔案（Windows 工作列最佳支援）
        for d in base_dirs:
            for name in icon_candidates:
                if not name.endswith(".ico"):
                    continue
                p = os.path.join(d, name)
                if not os.path.exists(p):
                    continue
                try:
                    # 使用 default 參數確保 Windows 工作列圖示正確顯示
                    self.root.iconbitmap(default=p)
                    ico_found = True
                    break
                except:
                    # 備用方式
                    try:
                        self.root.iconbitmap(p)
                        ico_found = True
                        break
                    except:
                        continue
            if ico_found:
                break
        
        # 第二輪：如果沒有 .ico，嘗試 .png
        if not ico_found:
            for d in base_dirs:
                for name in icon_candidates:
                    if not name.endswith(".png"):
                        continue
                    p = os.path.join(d, name)
                    if not os.path.exists(p):
                        continue
                    try:
                        icon_img = tk.PhotoImage(file=p)
                        self.root.iconphoto(True, icon_img)
                        self._icon_img_ref = icon_img
                        png_found = True
                        break
                    except:
                        continue
                if png_found:
                    break

    def setup_exception_hook(self):
        def tk_exception_handler(exc_type, exc_value, exc_traceback):
            self.log_exception("Tk callback exception", exc_type, exc_value, exc_traceback)
            messagebox.showerror("系統錯誤", f"程式發生錯誤，已記錄到:\n{self.error_log_file}")

        self.root.report_callback_exception = tk_exception_handler

    def log_exception(self, title, exc_type, exc_value, exc_traceback):
        try:
            ts = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            detail = "".join(traceback.format_exception(exc_type, exc_value, exc_traceback))
            with open(self.error_log_file, "a", encoding="utf-8") as f:
                f.write(f"\n[{ts}] {title}\n")
                f.write(detail)
                f.write("\n" + ("-" * 60) + "\n")
        except:
            pass

    def speak(self, text):
        """調用 Windows 內建語音"""
        if self.is_muted: return
        safe_text = str(text).replace('"', "'")
        cmd = f'Add-Type -AssemblyName System.Speech; (New-Object System.Speech.Synthesis.SpeechSynthesizer).Speak("{safe_text}")'
        try:
            flags = subprocess.CREATE_NO_WINDOW if hasattr(subprocess, "CREATE_NO_WINDOW") else 0
            subprocess.Popen(["powershell.exe", "-NoProfile", "-ExecutionPolicy", "Bypass", "-Command", cmd], shell=False, creationflags=flags)
        except:
            pass

    def play_bell(self):
        """模擬鈴聲 (僅用於計時器結束)"""
        if self.is_muted: return
        for f in [659, 523, 587, 392]:
            winsound.Beep(f, 400)

    def play_sound(self, freq, duration):
        """通用音效播放，集中處理禁音與錯誤保護"""
        if self.is_muted:
            return
        try:
            winsound.Beep(int(freq), int(duration))
        except:
            pass

    def setup_global_ui_enhancements(self):
        """全域 UI 強化：按鈕觸覺回饋 + 柔和視覺風格"""
        # 統一按鈕外觀，讓整體更柔和
        self.root.option_add("*Button.relief", "flat")
        self.root.option_add("*Button.borderWidth", 0)
        self.root.option_add("*Button.highlightThickness", 1)
        self.root.option_add("*Button.cursor", "hand2")

        # 全域按鈕互動效果
        self.root.bind_class("Button", "<Enter>", self.on_button_hover_enter, add="+")
        self.root.bind_class("Button", "<Leave>", self.on_button_hover_leave, add="+")
        self.root.bind_class("Button", "<ButtonPress-1>", self.on_button_press, add="+")
        self.root.bind_class("Button", "<ButtonRelease-1>", self.on_button_release, add="+")

        # 定時掃描新建立的元件並套用柔和風格
        self.schedule_ui_polish()

    def schedule_ui_polish(self):
        try:
            self.apply_ui_polish(self.root)
        except:
            pass
        self.root.after(1200, self.schedule_ui_polish)

    def apply_ui_polish(self, parent):
        for w in parent.winfo_children():
            try:
                if isinstance(w, tk.Button):
                    self.style_button_soft(w)
                elif isinstance(w, tk.Entry):
                    self.style_entry_soft(w)
                elif isinstance(w, tk.Text):
                    self.style_text_soft(w)
                elif isinstance(w, tk.Frame):
                    self.style_frame_soft(w)
            except:
                pass
            self.apply_ui_polish(w)

    def style_button_soft(self, btn):
        try:
            current_bg = btn.cget("bg")
            fg = btn.cget("fg")
            if not hasattr(btn, "_base_bg"):
                btn._base_bg = current_bg

            btn._hover_bg = self.interpolate_color(btn._base_bg, "#ffffff", 0.08)
            btn._press_bg = self.interpolate_color(btn._base_bg, "#000000", 0.18)
            btn.config(
                relief="flat",
                bd=0,
                highlightthickness=1,
                highlightbackground=self.interpolate_color(btn._base_bg, "#ffffff", 0.10),
                highlightcolor=self.interpolate_color(btn._base_bg, "#ffffff", 0.20),
                activebackground=btn._hover_bg,
                activeforeground=fg,
            )

            txt = str(btn.cget("text"))
            if self._is_primary_cta_button(txt, btn._base_bg):
                btn.config(
                    fg="white",
                    font=("Microsoft JhengHei", 22, "bold"),
                    padx=34,
                    pady=20,
                    highlightthickness=0,
                )
        except:
            pass

    def _is_primary_cta_button(self, text, bg):
        text = text or ""
        is_green_like = bg in (self.clr_active, "#10b981", "#22c55e", "#16a34a", "#1fb786")
        keywords = ["開始", "進入", "生成", "一鍵", "儲存", "更新", "開啟"]
        return is_green_like and len(text) >= 4 and any(k in text for k in keywords)

    def style_entry_soft(self, ent):
        try:
            bg = ent.cget("bg")
            ent.config(
                relief="flat",
                bd=0,
                highlightthickness=1,
                highlightbackground=self.interpolate_color(bg, "#ffffff", 0.12),
                highlightcolor=self.clr_accent,
                insertbackground="white",
            )
        except:
            pass

    def style_text_soft(self, txt):
        try:
            bg = txt.cget("bg")
            txt.config(
                relief="flat",
                bd=0,
                highlightthickness=1,
                highlightbackground=self.interpolate_color(bg, "#ffffff", 0.12),
                highlightcolor=self.clr_accent,
                insertbackground="white",
            )
        except:
            pass

    def style_frame_soft(self, frame):
        try:
            bg = frame.cget("bg")
            # 只強化深色卡片背景，避免所有 frame 都過度描邊
            if bg in (self.clr_card, self.clr_side, "#1e1b4b"):
                frame.config(
                    bd=0,
                    highlightthickness=1,
                    highlightbackground=self.interpolate_color(bg, "#ffffff", 0.08),
                )
        except:
            pass

    def on_button_hover_enter(self, event):
        btn = event.widget
        if not isinstance(btn, tk.Button):
            return
        try:
            if str(btn.cget("state")) != "disabled":
                if not hasattr(btn, "_base_bg"):
                    btn._base_bg = btn.cget("bg")
                btn.config(bg=getattr(btn, "_hover_bg", btn._base_bg))
        except:
            pass

    def on_button_hover_leave(self, event):
        btn = event.widget
        if not isinstance(btn, tk.Button):
            return
        try:
            if hasattr(btn, "_base_bg"):
                btn.config(bg=btn._base_bg, relief="flat")
        except:
            pass

    def on_button_press(self, event):
        btn = event.widget
        if not isinstance(btn, tk.Button):
            return
        try:
            if str(btn.cget("state")) != "disabled":
                if not hasattr(btn, "_base_bg"):
                    btn._base_bg = btn.cget("bg")
                btn.config(bg=getattr(btn, "_press_bg", btn._base_bg), relief="sunken")
                self.play_click_feedback()
        except:
            pass

    def on_button_release(self, event):
        btn = event.widget
        if not isinstance(btn, tk.Button):
            return
        try:
            if str(btn.cget("state")) != "disabled":
                btn.config(bg=getattr(btn, "_hover_bg", btn.cget("bg")), relief="flat")
        except:
            pass

    def play_click_feedback(self):
        if self.is_muted:
            return
        now = time.time()
        if now - self.last_click_sound_time < 0.05:
            return
        self.last_click_sound_time = now
        threading.Thread(target=lambda: self.play_sound(1800, 12), daemon=True).start()

    def create_round_button(
        self,
        parent,
        text,
        command,
        variant="secondary",
        bg=None,
        fg=None,
        size="m",
        font=None,
        height=None,
        width=None,
        radius=None,
        text_anchor="center",
        text_pad=20,
        auto_loading=False,
        loading_text="處理中...",
    ):
        """Canvas 自訂圓角按鈕（膠囊風格）。"""
        token = self.button_size_tokens.get(size, self.button_size_tokens["m"])
        if font is None:
            font = token["font"]
        if height is None:
            height = token["height"]

        palette = self.button_variant_tokens.get(variant, self.button_variant_tokens["secondary"])
        if bg is None:
            bg = palette["bg"]
        if fg is None:
            fg = palette["fg"]

        c = tk.Canvas(parent, height=height, bg=parent.cget("bg"), highlightthickness=0, bd=0, cursor="hand2")
        c._btn_text = text
        c._btn_command = command
        c._btn_bg = bg
        c._btn_fg = fg
        c._btn_base_fg = fg
        c._btn_font = font
        c._btn_height = height
        c._btn_radius = radius if radius is not None else max(12, int(height / 2) - 2)
        c._btn_anchor = text_anchor
        c._btn_text_pad = text_pad
        c._btn_base_text = text
        c._btn_state = "normal"
        c._btn_auto_loading = auto_loading
        c._btn_loading_text = loading_text
        c._btn_hover = self.interpolate_color(bg, "#ffffff", 0.08)
        c._btn_press = self.interpolate_color(bg, "#000000", 0.14)
        c._btn_current_bg = bg

        def redraw(_event=None):
            self._draw_round_button_canvas(c)

        def on_enter(_event=None):
            if c._btn_state != "normal":
                return
            c._btn_current_bg = c._btn_hover
            self._draw_round_button_canvas(c)

        def on_leave(_event=None):
            if c._btn_state != "normal":
                return
            c._btn_current_bg = c._btn_bg
            self._draw_round_button_canvas(c)

        def on_press(_event=None):
            if c._btn_state != "normal":
                return
            c._btn_current_bg = c._btn_press
            self._draw_round_button_canvas(c)
            self.play_click_feedback()

        def on_release(event):
            if c._btn_state != "normal":
                return
            x, y = event.x, event.y
            w, h = max(2, c.winfo_width()), max(2, c.winfo_height())
            inside = 0 <= x <= w and 0 <= y <= h
            c._btn_current_bg = c._btn_hover if inside else c._btn_bg
            self._draw_round_button_canvas(c)
            if inside:
                try:
                    if c._btn_auto_loading:
                        self.set_round_button_state(c, "loading")
                        self.root.update_idletasks()
                    c._btn_command()
                except Exception as e:
                    self.log_exception("Round button command exception", type(e), e, e.__traceback__)
                finally:
                    if c._btn_auto_loading and c.winfo_exists():
                        self.set_round_button_state(c, "normal")

        c.bind("<Configure>", redraw)
        c.bind("<Enter>", on_enter)
        c.bind("<Leave>", on_leave)
        c.bind("<ButtonPress-1>", on_press)
        c.bind("<ButtonRelease-1>", on_release)
        if width is not None:
            c.config(width=width)
        redraw()
        return c

    def set_button_text(self, widget, text):
        if widget is None:
            return
        try:
            if isinstance(widget, tk.Canvas) and hasattr(widget, "_btn_text"):
                widget._btn_base_text = text
                if getattr(widget, "_btn_state", "normal") == "loading":
                    widget._btn_text = getattr(widget, "_btn_loading_text", "處理中...")
                else:
                    widget._btn_text = text
                self._draw_round_button_canvas(widget)
            else:
                widget.config(text=text)
        except:
            pass

    def set_round_button_state(self, widget, state="normal", loading_text=None):
        if widget is None:
            return
        if not (isinstance(widget, tk.Canvas) and hasattr(widget, "_btn_state")):
            return

        if state not in ("normal", "disabled", "loading"):
            return

        if loading_text:
            widget._btn_loading_text = loading_text

        widget._btn_state = state
        state_token = self.button_state_tokens.get(state, self.button_state_tokens["normal"])

        if state == "normal":
            widget._btn_text = widget._btn_base_text
            widget._btn_fg = widget._btn_base_fg
            widget._btn_current_bg = widget._btn_bg
        elif state == "disabled":
            widget._btn_text = widget._btn_base_text
            widget._btn_current_bg = state_token["bg"]
            widget._btn_fg = state_token["fg"]
        else:  # loading
            widget._btn_text = widget._btn_loading_text
            widget._btn_current_bg = state_token["bg"]
            widget._btn_fg = state_token["fg"]

        widget.config(cursor=state_token.get("cursor", "hand2"))
        self._draw_round_button_canvas(widget)

    def _draw_round_button_canvas(self, canvas):
        canvas.delete("all")
        w = max(2, canvas.winfo_width())
        h = max(2, canvas.winfo_height())
        r = min(canvas._btn_radius, int(h / 2), int(w / 2))
        color = canvas._btn_current_bg

        # rounded background
        canvas.create_rectangle(r, 1, w - r, h - 1, fill=color, outline="")
        canvas.create_rectangle(1, r, w - 1, h - r, fill=color, outline="")
        canvas.create_oval(1, 1, 1 + 2 * r, 1 + 2 * r, fill=color, outline="")
        canvas.create_oval(w - 1 - 2 * r, 1, w - 1, 1 + 2 * r, fill=color, outline="")
        canvas.create_oval(1, h - 1 - 2 * r, 1 + 2 * r, h - 1, fill=color, outline="")
        canvas.create_oval(w - 1 - 2 * r, h - 1 - 2 * r, w - 1, h - 1, fill=color, outline="")

        # subtle highlight
        stroke = self.interpolate_color(color, "#ffffff", 0.18)
        canvas.create_line(r, 1, w - r, 1, fill=stroke, width=1)

        if canvas._btn_anchor == "w":
            # 分開繪製 emoji 和文字，確保文字部分完全對齊
            text_content = canvas._btn_text
            if " " in text_content:
                # 分離 emoji 和文字
                parts = text_content.split(" ", 1)
                if len(parts) == 2:
                    emoji_part = parts[0]
                    text_part = parts[1]
                    # emoji 固定在左側
                    canvas.create_text(15, int(h / 2), text=emoji_part, fill=canvas._btn_fg, font=canvas._btn_font, anchor="center")
                    # 文字固定從 45 像素開始（確保所有按鈕文字對齊）
                    canvas.create_text(45, int(h / 2), text=text_part, fill=canvas._btn_fg, font=canvas._btn_font, anchor="w")
                else:
                    # 沒有空格，使用原來的方式
                    canvas.create_text(canvas._btn_text_pad, int(h / 2), text=text_content, fill=canvas._btn_fg, font=canvas._btn_font, anchor="w")
            else:
                # 沒有空格，使用原來的方式
                canvas.create_text(canvas._btn_text_pad, int(h / 2), text=text_content, fill=canvas._btn_fg, font=canvas._btn_font, anchor="w")
        else:
            # 居中對齊
            x = int(w / 2)
            canvas.create_text(x, int(h / 2), text=canvas._btn_text, fill=canvas._btn_fg, font=canvas._btn_font, anchor="center")

    def setup_ui(self):
        # 側邊導覽欄
        self.sidebar = tk.Frame(self.root, bg=self.clr_side, width=220)
        self.sidebar.pack(side="left", fill="y")
        self.sidebar.pack_propagate(False)
        
        self.time_label = tk.Label(self.sidebar, text="00:00:00", fg=self.clr_accent, bg=self.clr_side, font=("Arial", 32, "bold"))
        self.time_label.pack(pady=(30, 0))
        
        self.countdown_label = tk.Label(self.sidebar, text="系統就緒", fg="#94a3b8", bg=self.clr_side, font=("Microsoft JhengHei", 12), wraplength=180)
        self.countdown_label.pack(pady=(0, 10))
        
        self.exam_label = tk.Label(self.sidebar, text="", fg=self.clr_warn, bg=self.clr_side, font=("Microsoft JhengHei", 10, "bold"), wraplength=180)
        self.exam_label.pack(pady=(0, 10))

        # 側欄按鈕區改為可捲動，避免按鈕太多時看不到最後幾項
        nav_wrap = tk.Frame(self.sidebar, bg=self.clr_side)
        nav_wrap.pack(fill="both", expand=True)
        self.side_nav_canvas = tk.Canvas(nav_wrap, bg=self.clr_side, highlightthickness=0)
        self.side_nav_scroll = ttk.Scrollbar(nav_wrap, orient="vertical", command=self.side_nav_canvas.yview)
        self.side_btn_container = tk.Frame(self.side_nav_canvas, bg=self.clr_side)
        self.side_nav_canvas_window = self.side_nav_canvas.create_window((0, 0), window=self.side_btn_container, anchor="nw")
        self.side_nav_canvas.configure(yscrollcommand=self.side_nav_scroll.set)
        self._side_nav_last_width = -1

        self.side_nav_canvas.pack(side="left", fill="both", expand=True)
        self.side_nav_scroll.pack(side="right", fill="y")

        def update_side_nav_region(_event=None):
            self.side_nav_canvas.configure(scrollregion=self.side_nav_canvas.bbox("all"))
            current_w = self.side_nav_canvas.winfo_width()
            if current_w != self._side_nav_last_width:
                self._side_nav_last_width = current_w
                self.side_nav_canvas.itemconfigure(self.side_nav_canvas_window, width=current_w)

        self.side_btn_container.bind("<Configure>", update_side_nav_region)
        self.side_nav_canvas.bind("<Configure>", update_side_nav_region)
        
        self.side_btns = []
        btns_info = [
            ("📖 教材啟動", self.show_launch), 
            ("📅 智慧課表", self.show_sch), 
            ("🗂️ 編輯課表", self.show_schedule_editor),
            ("📆 行事曆", self.show_calendar),
            ("🎲 隨機點名", self.show_luck), 
            ("📝 作業看板", self.show_memo), 
            ("⏱️ 課堂計時", self.show_timer),
            ("⚡ 一鍵上課", self.activate_smart_lesson_mode),
            ("🧪 指令中控", self.open_command_console),
            ("🏆 競賽計分", self.show_scoreboard),
            ("👥 隨機分組", self.show_grouper),
            ("� 學生座位", self.show_seating_chart),
            ("🎯 班級目標", self.show_class_goals),
            ("🔔 快速提醒", self.show_quick_reminder),
            ("📚 常用連結", self.show_quick_links),
            ("🛠️ 教室工具", self.show_tools),
            ("🌌 專注模式", self.enter_focus_mode),
            ("👁️ 護眼模式", self.toggle_eye_protection)
        ]
        
        # 統一創建所有按鈕，確保完全對齊
        for t, c in btns_info:
            btn = self.create_round_button(
                self.side_btn_container,
                text=t,
                command=c,
                variant="secondary",
                size="m",
                text_anchor="w",  # 左對齊
                text_pad=22,      # 統一左側間距
            )
            btn.pack(fill="x", padx=10, pady=3, anchor="w")  # 確保左對齊
            self.side_btns.append(btn)

        # 快速搜尋列
        search_f = tk.Frame(self.sidebar, bg=self.clr_side, padx=10, pady=10)
        search_f.pack(side="bottom", fill="x")
        self.search_ent = tk.Entry(search_f, bg="#0f172a", fg="white", insertbackground="white", font=("Arial", 10))
        self.search_ent.pack(fill="x", pady=(0, 5))
        self.search_ent.bind("<Return>", lambda e: self.quick_search())
        tk.Label(search_f, text="回車鍵搜尋 Google", fg="#64748b", bg=self.clr_side, font=("Arial", 8)).pack()

        # 主顯示區 (含捲動與拖曳功能)
        self.main_frame = tk.Frame(self.root, bg=self.clr_bg)
        self.main_frame.pack(side="right", expand=True, fill="both")
        
        self.canvas = tk.Canvas(self.main_frame, bg=self.clr_bg, highlightthickness=0)
        self.scrollbar = ttk.Scrollbar(self.main_frame, orient="vertical", command=self.canvas.yview)
        self.main_container = tk.Frame(self.canvas, bg=self.clr_bg)
        
        self.canvas_window = self.canvas.create_window((0, 0), window=self.main_container, anchor="nw", tags="inner")
        self.canvas.configure(yscrollcommand=self.scrollbar.set)
        
        self.canvas.pack(side="left", fill="both", expand=True)
        self.scrollbar.pack(side="right", fill="y")
        self.canvas.bind("<Configure>", self.on_canvas_resize)
        
        # 拖曳捲動綁定
        self.canvas.bind("<Button-1>", self.on_drag_start)
        self.canvas.bind("<B1-Motion>", self.on_drag_motion)
        self.main_container.bind("<Button-1>", self.on_drag_start)
        self.main_container.bind("<B1-Motion>", self.on_drag_motion)
        self.main_container.bind("<Configure>", lambda e: self.canvas.configure(scrollregion=self.canvas.bbox("all")))
        self.bind_mouse_wheel()

        # 套用全域 UI 強化（觸覺回饋 + 柔和視覺）
        self.setup_global_ui_enhancements()

        # 黑科技快捷鍵
        self.root.bind("<F9>", lambda _e: self.activate_smart_lesson_mode())
        self.root.bind("<F10>", lambda _e: self.open_command_console())
        
        # 啟動遠端遙控伺服器
        self.start_remote_server()
        # 啟動雲端中繼監聽
        self.start_cloud_relay()
        
        self.show_sch()

    def update_loop(self):
        try:
            now = datetime.now()
            cur_w = now.isoweekday()
            self.tick += 1
            self.time_label.config(text=now.strftime("%H:%M:%S"))
            
            # 最近事件倒數（顯示最近的 3 個事件）
            try:
                upcoming_events = []
                for event in self.events:
                    try:
                        event_date = datetime.strptime(event['date'], "%Y-%m-%d")
                        days_left = (event_date - now).days + 1
                        if days_left >= 0:
                            upcoming_events.append((days_left, event['name'], event.get('category', '')))
                    except:
                        continue
                
                upcoming_events.sort(key=lambda x: x[0])
                
                if upcoming_events:
                    display_text = ""
                    for i, (days, name, cat) in enumerate(upcoming_events[:3]):
                        icon = "📝" if cat == "作業" else ("📚" if cat == "考試" else "📌")
                        if days == 0:
                            display_text += f"{icon} 今天：{name}\n"
                        else:
                            display_text += f"{icon} {days}天後：{name}\n"
                    self.exam_label.config(text=display_text.strip())
                else:
                    self.exam_label.config(text="暫無近期事件")
            except: pass

            # 智慧課表邏輯
            sidebar_msg = "休息時間"
            active_cell_key = None
            upcoming_cell_key = None
            nearest_upcoming_secs = 999999
            nearest_upcoming_course = None
            
            if 1 <= cur_w <= 5:
                for row in self.schedule_data:
                    st = datetime.strptime(row[1], "%H:%M").replace(year=now.year, month=now.month, day=now.day)
                    et = st + timedelta(minutes=45)
                    
                    # 判斷當前課程
                    if st <= now <= et:
                        rem = et - now
                        sidebar_msg = f"正在上：{row[cur_w+1]}\n剩餘 {rem.seconds//60} 分鐘"
                        active_cell_key = (cur_w, row[1])
                    
                    # 判斷即將到來的課程 (距離上課 <= 7 分鐘)
                    time_to_start = (st - now).total_seconds()
                    if 0 < time_to_start <= 420 and time_to_start < nearest_upcoming_secs:
                        nearest_upcoming_secs = time_to_start
                        upcoming_cell_key = (cur_w, row[1])
                        nearest_upcoming_course = row[cur_w+1]

            # 只保留「當天當節單一一格」視覺重點：有上課中就不顯示準備上課
            if active_cell_key:
                upcoming_cell_key = None

            # 處理活躍課程視覺
            if active_cell_key != self.last_active_cell:
                if self.last_active_cell:
                    self.update_cell_visual(self.last_active_cell[0], self.last_active_cell[1], self.clr_card, "", self.clr_text, animate=True)
                if active_cell_key:
                    self.update_cell_visual(active_cell_key[0], active_cell_key[1], self.clr_active, "上課中", "white", animate=True)
                self.last_active_cell = active_cell_key

            # 清掉上一個橘色呼吸燈，避免多格殘留
            if upcoming_cell_key != self.last_upcoming_cell:
                if self.last_upcoming_cell and self.last_upcoming_cell != active_cell_key:
                    self.update_cell_visual(self.last_upcoming_cell[0], self.last_upcoming_cell[1], self.clr_card, "", self.clr_text, animate=True)
                self.last_upcoming_cell = upcoming_cell_key

            # 處理即將上課的呼吸燈 (橘色)
            if upcoming_cell_key:
                # 極順暢呼吸效果：使用正弦波
                alpha = (math.sin(self.tick * 0.12) + 1) / 2
                breath_color = self.interpolate_color(self.clr_card, self.clr_warn, alpha)
                self.update_cell_visual(upcoming_cell_key[0], upcoming_cell_key[1], breath_color, "準備上課", "white")

                # 黑科技：上課前 7 分鐘智慧提醒，一鍵進入上課模式
                if (
                    self.auto_lesson_prompt_enabled
                    and not self.lesson_prompt_showing
                    and nearest_upcoming_course
                    and nearest_upcoming_secs <= 420
                ):
                    prompt_key = (now.strftime("%Y-%m-%d"), upcoming_cell_key[1])
                    if prompt_key != self.last_lesson_prompt_key:
                        self.lesson_prompt_showing = True
                        self.last_lesson_prompt_key = prompt_key
                        mins = max(1, math.ceil(nearest_upcoming_secs / 60))
                        self.root.after(0, lambda c=nearest_upcoming_course, m=mins: self.show_preclass_prompt(c, m))

            self.countdown_label.config(text=sidebar_msg)
            
            # 計時器邏輯
            if self.timer_running and self.timer_seconds > 0:
                if self.tick % 20 == 0: # 每秒更新一次
                    self.timer_seconds -= 1
                    if self.timer_seconds == 0:
                        self.timer_running = False
                        self.speak("計時結束。")
                        self.play_bell()
                    self.update_timer_display()

        except: pass
        self.root.after(50, self.update_loop)

    def show_preclass_prompt(self, course_name, minutes_left):
        try:
            msg = (
                f"下一節：{course_name}\n"
                f"約 {minutes_left} 分鐘後上課。\n\n"
                "是否立即啟動「一鍵上課模式」？"
            )
            yes = messagebox.askyesno("⚡ 課前智慧提醒", msg)
            if yes:
                self.activate_smart_lesson_mode()
        finally:
            self.lesson_prompt_showing = False

    def update_cell_visual(self, d, t, bg, txt, fg, animate=False):
        if (d, t) in self.cell_widgets:
            c, l, cd = self.cell_widgets[(d, t)]
            if animate:
                self.animate_color(c, c.cget("bg"), bg)
                l.config(fg=fg)
                cd.config(text=txt, fg=fg, bg=bg)
            else:
                c.config(bg=bg)
                l.config(bg=bg, fg=fg)
                cd.config(text=txt, bg=bg, fg=fg)

            # 次標籤用 overlay，不佔據格子高度
            if txt:
                cd.place(relx=0.5, rely=1.0, anchor="s", y=-2)
            else:
                cd.place_forget()

    def animate_color(self, widget, start_hex, end_hex, steps=15, dt=30):
        def step(n):
            if n > steps: return
            color = self.interpolate_color(start_hex, end_hex, n/steps)
            try:
                widget.config(bg=color)
                for child in widget.winfo_children():
                    try: child.config(bg=color)
                    except: pass
            except: return
            self.root.after(dt, lambda: step(n + 1))
        step(0)

    def interpolate_color(self, c1, c2, t):
        try:
            r1, g1, b1 = self.hex_to_rgb(c1)
            r2, g2, b2 = self.hex_to_rgb(c2)
            r = int(r1 + (r2 - r1) * t)
            g = int(g1 + (g2 - g1) * t)
            b = int(b1 + (b2 - b1) * t)
            return self.rgb_to_hex((r, g, b))
        except: return c2

    def hex_to_rgb(self, hex_color):
        hex_color = hex_color.lstrip('#')
        if len(hex_color) == 3:
            hex_color = "".join([c*2 for c in hex_color])
        return tuple(int(hex_color[i:i+2], 16) for i in (0, 2, 4))

    def rgb_to_hex(self, rgb_color):
        return '#{:02x}{:02x}{:02x}'.format(*rgb_color)

    # --- 拖曳捲動邏輯 ---
    def on_drag_start(self, event):
        self.canvas.scan_mark(event.x, event.y)

    def on_drag_motion(self, event):
        self.canvas.scan_dragto(event.x, event.y, gain=1)

    def on_canvas_resize(self, event):
        # 讓主內容自動貼齊右側面板寬度
        try:
            self.canvas.itemconfigure(self.canvas_window, width=event.width)
        except:
            pass

        # 課表頁面額外做滿版縮放
        if self.current_view == "schedule" and self.schedule_grid and self.schedule_grid.winfo_exists():
            rows = len(self.schedule_data) + 1
            cols = 7
            col_w = max(62, int(event.width / cols))
            # 課表優先完整顯示，必要時允許更緊湊的列高
            row_h = max(24, int((event.height - 6) / rows))
            for c in range(cols):
                self.schedule_grid.grid_columnconfigure(c, minsize=col_w)
            for r in range(rows):
                self.schedule_grid.grid_rowconfigure(r, minsize=row_h)
            self.resize_schedule_fonts(event.width, event.height)

    def refresh_canvas_layout(self):
        class _CanvasEvent:
            def __init__(self, width, height):
                self.width = width
                self.height = height

        w = self.canvas.winfo_width()
        h = self.canvas.winfo_height()

        # 某些機器初次切頁時高度會暫時回傳 1，這裡做容錯避免錯誤縮放
        if h <= 5:
            h = self.main_frame.winfo_height()
        if w <= 5:
            w = self.main_frame.winfo_width()

        self.on_canvas_resize(_CanvasEvent(w, h))

    def bind_mouse_wheel(self):
        # Windows / Mac
        self.root.bind_all("<MouseWheel>", self.on_mouse_wheel, add="+")
        # Linux fallback
        self.root.bind_all("<Button-4>", self.on_mouse_wheel, add="+")
        self.root.bind_all("<Button-5>", self.on_mouse_wheel, add="+")

    def _flush_main_wheel(self):
        self._main_wheel_job = None
        units = self._pending_main_wheel_units
        self._pending_main_wheel_units = 0
        if units and hasattr(self, "canvas") and self.canvas.winfo_exists():
            self.canvas.yview_scroll(units, "units")

    def _flush_side_wheel(self):
        self._side_wheel_job = None
        units = self._pending_side_wheel_units
        self._pending_side_wheel_units = 0
        if units and hasattr(self, "side_nav_canvas") and self.side_nav_canvas.winfo_exists():
            self.side_nav_canvas.yview_scroll(units, "units")

    def _queue_wheel_scroll(self, target, units):
        if units == 0:
            return

        if target == "side":
            self._pending_side_wheel_units += units
            # 夾住一次最大位移，避免短時間事件爆量造成瞬移
            self._pending_side_wheel_units = max(-12, min(12, self._pending_side_wheel_units))
            if self._side_wheel_job is None:
                self._side_wheel_job = self.root.after_idle(self._flush_side_wheel)
        else:
            self._pending_main_wheel_units += units
            self._pending_main_wheel_units = max(-12, min(12, self._pending_main_wheel_units))
            if self._main_wheel_job is None:
                self._main_wheel_job = self.root.after_idle(self._flush_main_wheel)

    def on_mouse_wheel(self, event):
        # 文字編輯區保留原生捲動手感
        if isinstance(event.widget, tk.Text):
            return

        def is_descendant(widget, ancestor):
            cur = widget
            while cur is not None:
                if cur == ancestor:
                    return True
                cur = getattr(cur, "master", None)
            return False

        try:
            if hasattr(event, "delta") and event.delta:
                units = int(-event.delta / 120)
                if units == 0:
                    units = -1 if event.delta > 0 else 1
            else:
                units = -1 if getattr(event, "num", 0) == 4 else 1

            # 左側欄位只捲左側，避免和主區搶事件造成卡頓
            if hasattr(self, "sidebar") and is_descendant(event.widget, self.sidebar):
                self._queue_wheel_scroll("side", units)
                return "break"

            # 其他區域捲主顯示區
            self._queue_wheel_scroll("main", units)
            return "break"
        except:
            return

    def build_remote_urls(self):
        urls = []
        seen = set()

        def add_url(u):
            if u and u not in seen:
                seen.add(u)
                urls.append(u)

        add_url(f"http://localhost:{self.remote_port}")

        try:
            host = socket.gethostname()
            add_url(f"http://{host}:{self.remote_port}")
        except:
            pass

        try:
            addr_info = socket.getaddrinfo(socket.gethostname(), None)
            for item in addr_info:
                ip = item[4][0]
                if "." in ip and not ip.startswith("127."):
                    add_url(f"http://{ip}:{self.remote_port}")
        except:
            pass

        self.remote_urls = urls
        return urls

    def resize_schedule_fonts(self, width, height):
        if not self.schedule_main_labels:
            return

        total_rows = len(self.schedule_data) + 1
        cell_w = max(56, int(width / 7))
        cell_h = max(22, int(height / total_rows))

        header_size = max(8, min(22, int(min(cell_w * 0.18, cell_h * 0.34))))
        main_size = max(8, min(24, int(min(cell_w * 0.16, cell_h * 0.30))))
        sub_size = max(7, min(13, int(main_size * 0.55)))

        for lbl in self.schedule_header_labels:
            try:
                lbl.config(font=("Microsoft JhengHei", header_size, "bold"))
            except:
                pass

        for lbl in self.schedule_main_labels:
            try:
                lbl.config(font=("Microsoft JhengHei", main_size, "bold"))
            except:
                pass

        for lbl in self.schedule_sub_labels:
            try:
                lbl.config(font=("Arial", sub_size, "bold"))
            except:
                pass

    def show_launch(self):
        self.clear_main()
        header = tk.Frame(self.main_container, bg=self.clr_bg)
        header.pack(fill="x", padx=30, pady=(20, 0))
        tk.Label(header, text="📖 教材啟動中心", fg=self.clr_accent, bg=self.clr_bg, font=("Microsoft JhengHei", 24, "bold")).pack(side="left")
        self.create_round_button(
            header,
            text="⚙️ 編輯科目",
            command=self.show_subject_editor,
            variant="secondary",
            size="s",
            width=130,
        ).pack(side="right", padx=10)

        cont = tk.Frame(self.main_container, bg=self.clr_bg); cont.pack(padx=30, pady=20, fill="both", expand=True)
        for i in range(3): cont.grid_columnconfigure(i, weight=1)
        r, c = 0, 0
        for sub, items in self.subjects.items():
            card = tk.Frame(cont, bg=self.clr_card, padx=20, pady=20, highlightthickness=1, highlightbackground="#334155")
            card.grid(row=r, column=c, padx=10, pady=10, sticky="nsew")
            
            title_f = tk.Frame(card, bg=self.clr_card)
            title_f.pack(fill="x", pady=(0, 10))
            tk.Label(title_f, text=sub, fg=self.clr_accent, bg=self.clr_card, font=("Microsoft JhengHei", 18, "bold")).pack(side="left")
            
            for item in items:
                self.create_round_button(
                    card,
                    text=f"📖 {item['name']}",
                    command=lambda p=item['path']: os.startfile(p),
                    variant="secondary",
                    size="s",
                ).pack(fill="x", pady=2)
            
            if items:
                self.create_round_button(
                    card,
                    text="🚀 一鍵開啟全部教材",
                    command=lambda s=sub: self.open_all_subject_files(s),
                    variant="success",
                    size="m",
                ).pack(fill="x", pady=(10, 0))
            c += 1
            if c > 2: c=0; r+=1

    def open_all_subject_files(self, subject):
        if subject in self.subjects:
            for item in self.subjects[subject]:
                try: os.startfile(item['path'])
                except: pass
            self.speak(f"已開啟{subject}所有教材")

    def resolve_subject_name(self, course_name):
        """將課表課程名稱映射到教材科目名稱。"""
        if not course_name:
            return None

        name = str(course_name).strip()
        if name in self.subjects:
            return name

        alias_map = {
            "理化": "自然",
            "地理": "社會",
            "公民": "社會",
            "本土語言": "國文",
            "英語輔導": "英語",
            "數學輔導": "數學",
            "國文輔導": "國文",
            "社會輔導": "社會",
            "健康教育": "自然",
        }
        if name in alias_map and alias_map[name] in self.subjects:
            return alias_map[name]

        # 模糊匹配：課名含科目關鍵字
        for sub in self.subjects.keys():
            if sub in name:
                return sub
        return None

    def activate_smart_lesson_mode(self):
        """黑科技：一鍵完成上課前準備。"""
        now = datetime.now()
        cur_w = now.isoweekday()

        if not (1 <= cur_w <= 5):
            messagebox.showinfo("一鍵上課", "今天不是上課日，已切換到課表頁面。")
            self.show_sch()
            return

        current_row = None
        next_row = None
        next_start_dt = None

        for row in self.schedule_data:
            st = datetime.strptime(row[1], "%H:%M").replace(year=now.year, month=now.month, day=now.day)
            et = st + timedelta(minutes=45)
            if st <= now <= et:
                current_row = row
                break
            if now < st and next_row is None:
                next_row = row
                next_start_dt = st

        target_row = current_row if current_row else next_row
        if not target_row:
            self.show_sch()
            messagebox.showinfo("一鍵上課", "今天課程已結束。")
            return

        course_name = target_row[cur_w + 1]
        subject = self.resolve_subject_name(course_name)

        self.show_sch()
        action_logs = []

        # 開教材
        if subject and subject in self.subjects:
            self.open_all_subject_files(subject)
            action_logs.append(f"已開啟教材：{subject}")
        else:
            action_logs.append(f"未找到對應教材：{course_name}")

        # 智慧計時
        if current_row:
            st = datetime.strptime(current_row[1], "%H:%M").replace(year=now.year, month=now.month, day=now.day)
            et = st + timedelta(minutes=45)
            remaining_min = max(1, math.ceil((et - now).total_seconds() / 60))
            self.set_timer(remaining_min)
            action_logs.append(f"已啟動剩餘計時：{remaining_min} 分鐘")
            status = f"目前上課中：{course_name}"
        else:
            until_min = max(1, math.ceil((next_start_dt - now).total_seconds() / 60)) if next_start_dt else 1
            self.set_timer(until_min)
            action_logs.append(f"已啟動上課倒數：{until_min} 分鐘")
            status = f"下一節：{course_name}"

        self.speak("一鍵上課模式已啟動")
        messagebox.showinfo("⚡ 一鍵上課模式", status + "\n\n" + "\n".join(action_logs))

    def show_subject_editor(self):
        self.clear_main()
        tk.Label(self.main_container, text="⚙️ 編輯科目與檔案路徑", fg=self.clr_accent, bg=self.clr_bg, font=("Microsoft JhengHei", 20, "bold")).pack(pady=20)
        
        list_f = tk.Frame(self.main_container, bg=self.clr_bg)
        list_f.pack(fill="both", expand=True, padx=50)
        
        def refresh_editor():
            for w in list_f.winfo_children(): w.destroy()
            for sub, items in self.subjects.items():
                sf = tk.Frame(list_f, bg=self.clr_card, pady=5, padx=10)
                sf.pack(fill="x", pady=2)
                tk.Label(sf, text=sub, fg="white", bg=self.clr_card, width=10, anchor="w").pack(side="left")
                
                paths_str = ", ".join([i['name'] for i in items])
                tk.Label(sf, text=paths_str, fg="#94a3b8", bg=self.clr_card, anchor="w").pack(side="left", fill="x", expand=True)
                
                self.create_round_button(sf, text="🗑️", command=lambda s=sub: delete_sub(s), variant="danger", size="s", width=44).pack(side="right", padx=5)
                self.create_round_button(sf, text="➕ 檔案", command=lambda s=sub: add_file(s), variant="primary", size="s", width=92).pack(side="right")

        def delete_sub(s):
            if messagebox.askyesno("確認", f"確定要刪除 {s} 嗎？"):
                del self.subjects[s]
                self.save_subjects()
                refresh_editor()

        def add_file(s):
            name = simpledialog.askstring("新增檔案", f"請輸入檔案名稱 (例如: {s}課本):")
            if name:
                path = filedialog.askopenfilename(title=f"選擇 {name} 的檔案")
                if path:
                    self.subjects[s].append({"name": name, "path": path})
                    self.save_subjects()
                    refresh_editor()

        def add_new_subject():
            name = simpledialog.askstring("新增科目", "請輸入新科目名稱:")
            if name and name not in self.subjects:
                self.subjects[name] = []
                self.save_subjects()
                refresh_editor()

        self.create_round_button(self.main_container, text="➕ 新增科目", command=add_new_subject, variant="success", size="l", width=220).pack(pady=10)
        self.create_round_button(self.main_container, text="⬅️ 返回教材中心", command=self.show_launch, variant="secondary", size="m", width=200).pack(pady=5)
        refresh_editor()

    def save_subjects(self):
        with open(self.config_file, "w", encoding="utf-8") as f:
            json.dump(self.subjects, f, indent=4, ensure_ascii=False)

    def normalize_schedule_rows(self, rows):
        normalized = []
        for row in rows or []:
            if not isinstance(row, (list, tuple)):
                continue
            data = list(row[:7])
            while len(data) < 7:
                data.append("")
            normalized.append(tuple(str(v).strip() for v in data))
        return normalized

    def save_schedule_data(self, rows):
        normalized = self.normalize_schedule_rows(rows)
        if not normalized:
            raise ValueError("課表不可為空")

        for idx, row in enumerate(normalized, start=1):
            if not row[0]:
                raise ValueError(f"第 {idx} 列缺少節次")
            if not row[1]:
                raise ValueError(f"第 {idx} 列缺少時間")
            try:
                datetime.strptime(row[1], "%H:%M")
            except:
                raise ValueError(f"第 {idx} 列時間格式錯誤，請使用 HH:MM")

        self.schedule_data = normalized
        with open(self.schedule_file, "w", encoding="utf-8") as f:
            json.dump([list(r) for r in normalized], f, indent=4, ensure_ascii=False)

    def show_schedule_editor(self):
        self.clear_main()
        tk.Label(self.main_container, text="🗂️ 編輯課表", fg=self.clr_accent, bg=self.clr_bg, font=("Microsoft JhengHei", 22, "bold")).pack(pady=(18, 8))
        tk.Label(self.main_container, text="可直接修改各節次、時間與週一到週五課程，時間格式請輸入 HH:MM", fg="#94a3b8", bg=self.clr_bg, font=("Microsoft JhengHei", 10)).pack(pady=(0, 10))

        wrap = tk.Frame(self.main_container, bg=self.clr_bg)
        wrap.pack(fill="both", expand=True, padx=18, pady=8)

        canvas = tk.Canvas(wrap, bg=self.clr_bg, highlightthickness=0)
        scroll = ttk.Scrollbar(wrap, orient="vertical", command=canvas.yview)
        inner = tk.Frame(canvas, bg=self.clr_bg)
        canvas_window = canvas.create_window((0, 0), window=inner, anchor="nw")
        canvas.configure(yscrollcommand=scroll.set)

        canvas.pack(side="left", fill="both", expand=True)
        scroll.pack(side="right", fill="y")

        def sync_editor_region(_event=None):
            canvas.configure(scrollregion=canvas.bbox("all"))
            try:
                canvas.itemconfigure(canvas_window, width=canvas.winfo_width())
            except:
                pass

        inner.bind("<Configure>", sync_editor_region)
        canvas.bind("<Configure>", sync_editor_region)

        table = tk.Frame(inner, bg=self.clr_bg)
        table.pack(fill="x", padx=4, pady=4)

        headers = ["節", "時間", "週一", "週二", "週三", "週四", "週五"]
        col_widths = [5, 6, 13, 13, 13, 13, 13]
        for c_idx, h in enumerate(headers):
            tk.Label(
                table,
                text=h,
                fg=self.clr_accent,
                bg=self.clr_side,
                font=("Microsoft JhengHei", 11, "bold"),
                padx=6,
                pady=6,
            ).grid(row=0, column=c_idx, padx=1, pady=1, sticky="nsew")

        row_entries = []
        for r_idx, row in enumerate(self.schedule_data, start=1):
            row_box = []
            for c_idx in range(7):
                ent = tk.Entry(
                    table,
                    width=col_widths[c_idx],
                    bg="#0f172a",
                    fg="white",
                    insertbackground="white",
                    relief="flat",
                    font=("Microsoft JhengHei", 11),
                    justify="center",
                )
                ent.grid(row=r_idx, column=c_idx, padx=1, pady=1, sticky="nsew", ipady=7)
                ent.insert(0, row[c_idx] if c_idx < len(row) else "")
                row_box.append(ent)
            row_entries.append(row_box)

        for c_idx in range(7):
            table.grid_columnconfigure(c_idx, weight=1)

        def collect_rows():
            rows = []
            for row_box in row_entries:
                values = [ent.get().strip() for ent in row_box]
                if not any(values):
                    continue
                rows.append(tuple(values))
            return rows

        def save_schedule():
            try:
                rows = collect_rows()
                self.save_schedule_data(rows)
                messagebox.showinfo("成功", "課表已儲存")
                self.show_sch()
            except Exception as e:
                messagebox.showerror("錯誤", str(e))

        def reset_to_default():
            if not messagebox.askyesno("確認", "確定要重置成預設課表嗎？"):
                return
            default_rows = [
                ("自", "07:30", "早自習", "早自習", "早自習", "早自習", "早自習"),
                ("1", "08:30", "數學", "英語", "理化", "數學", "數學"),
                ("2", "09:25", "視覺藝術", "公民", "國文", "體育", "國文"),
                ("3", "10:25", "生活科技", "英閱會", "數學", "英語", "理化"),
                ("4", "11:20", "理化", "風光大校", "家政", "國文", "資訊"),
                ("午", "12:05", "午餐午休", "午餐午休", "午餐午休", "午餐午休", "午餐午休"),
                ("5", "13:15", "國文", "體育", "領導在我", "歷史", "童軍"),
                ("6", "14:15", "地理", "本土語言", "自主學習", "表演藝術", "輔導"),
                ("7", "15:15", "健康教育", "國文", "社團活動", "音樂", "英語"),
                ("8", "16:15", "數學輔導", "英語輔導", "社團活動", "國文輔導", "社會輔導"),
            ]
            self.schedule_data = default_rows
            try:
                with open(self.schedule_file, "w", encoding="utf-8") as f:
                    json.dump([list(r) for r in default_rows], f, indent=4, ensure_ascii=False)
            except:
                pass
            self.show_schedule_editor()

        btn_f = tk.Frame(self.main_container, bg=self.clr_bg)
        btn_f.pack(pady=10)
        self.create_round_button(btn_f, text="💾 儲存課表", command=save_schedule, variant="success", size="m", width=170, auto_loading=True, loading_text="儲存中...").pack(side="left", padx=6)
        self.create_round_button(btn_f, text="🔄 重置預設", command=reset_to_default, variant="danger", size="m", width=170).pack(side="left", padx=6)
        self.create_round_button(btn_f, text="⬅️ 回到課表", command=self.show_sch, variant="secondary", size="m", width=170).pack(side="left", padx=6)

        self.apply_ui_polish(self.main_container)

    def show_sch(self):
        self.clear_main()
        self.current_view = "schedule"
        self.canvas.yview_moveto(0)
        self.last_active_cell = None
        self.last_upcoming_cell = None
        self.schedule_header_labels = []
        self.schedule_main_labels = []
        self.schedule_sub_labels = []

        grid = tk.Frame(self.main_container, bg=self.clr_bg)
        grid.pack(fill="both", expand=True, padx=4, pady=4)
        self.schedule_grid = grid

        for i in range(7):
            grid.grid_columnconfigure(i, weight=1, uniform="schedule_col")
        for r in range(len(self.schedule_data) + 1):
            grid.grid_rowconfigure(r, weight=1, uniform="schedule_row")

        headers = ["節", "時間", "週一", "週二", "週三", "週四", "週五"]
        for idx, text in enumerate(headers):
            h = tk.Label(grid, text=text, fg=self.clr_accent, bg=self.clr_side, font=("Microsoft JhengHei", 12, "bold"))
            h.grid(row=0, column=idx, sticky="nsew", padx=1, pady=1)
            self.schedule_header_labels.append(h)

        for r_idx, row in enumerate(self.schedule_data):
            for c_idx, val in enumerate(row):
                cell = tk.Frame(grid, bg=self.clr_card, highlightthickness=1, highlightbackground="#334155")
                cell.grid(row=r_idx + 1, column=c_idx, sticky="nsew", padx=1, pady=1)
                lbl = tk.Label(cell, text=val, fg=self.clr_text, bg=self.clr_card, font=("Microsoft JhengHei", 13, "bold"))
                lbl.pack(expand=True, fill="both")
                cd_lbl = tk.Label(cell, text="", fg=self.clr_accent, bg=self.clr_card, font=("Arial", 8, "bold"))
                # 先不顯示，避免預設就佔據每列高度
                cd_lbl.place_forget()

                self.schedule_main_labels.append(lbl)
                self.schedule_sub_labels.append(cd_lbl)

                if c_idx >= 2:
                    self.cell_widgets[(c_idx - 1, row[1])] = (cell, lbl, cd_lbl)

        grid.bind("<Configure>", lambda e: self.resize_schedule_fonts(e.width, e.height))
        self.resize_schedule_fonts(1000, 700)

        # 立即依目前右側面板尺寸重排，確保一進頁面就看完整節數
        self.root.after(20, self.refresh_canvas_layout)
        self.root.after(120, self.refresh_canvas_layout)
        self.root.after(300, self.refresh_canvas_layout)

    def show_luck(self):
        self.clear_main()
        box = tk.Frame(self.main_container, bg=self.clr_bg)
        box.pack(expand=True, fill="both")

        self.is_rolling = False
        self.spin_state = "idle"
        self.guided_remaining = 0.0
        self.forced_roll_result = None
        
        # 轉盤畫布
        self.wheel_canvas = tk.Canvas(box, width=400, height=400, bg=self.clr_bg, highlightthickness=0)
        self.wheel_canvas.pack(pady=10)
        
        self.wheel_angle = 0
        self.draw_wheel()
        
        # 結果顯示
        self.num_display = tk.Label(box, text="??", font=("Arial", 60, "bold"), fg=self.clr_accent, bg=self.clr_bg)
        self.num_display.pack()
        
        btn_f = tk.Frame(box, bg=self.clr_bg)
        btn_f.pack(pady=10)
        self.roll_btn = self.create_round_button(
            btn_f,
            text="🎡 開始轉動",
            command=self.toggle_roll,
            variant="primary",
            size="xl",
            width=300,
        )
        self.roll_btn.pack(side="left", padx=10)
        self.roll_setting_btn = self.create_round_button(
            btn_f,
            text="⚙️ 設定",
            command=self.show_roll_settings,
            variant="secondary",
            size="l",
            width=130,
        )
        self.roll_setting_btn.pack(side="left", padx=10)
        self.apply_ui_polish(self.main_container)

    def draw_wheel(self):
        self.wheel_canvas.delete("all")
        cx, cy, r = 200, 200, 180
        num_students = 29
        arc_step = 360 / num_students
        
        for i in range(num_students):
            start_angle = self.wheel_angle + i * arc_step
            color = "#1e293b" if i % 2 == 0 else "#334155"
            self.wheel_canvas.create_arc(cx-r, cy-r, cx+r, cy+r, start=start_angle, extent=arc_step, fill=color, outline="#475569")
            
            # 繪製號碼
            mid_angle = math.radians(start_angle + arc_step / 2)
            tx = cx + (r - 25) * math.cos(mid_angle)
            ty = cy - (r - 25) * math.sin(mid_angle)
            self.wheel_canvas.create_text(tx, ty, text=str(i+1), fill="white", font=("Arial", 9, "bold"))
            
        # 繪製指針 (固定在右側 0 度位置)
        self.wheel_canvas.create_polygon(cx+r+5, cy, cx+r+25, cy-15, cx+r+25, cy+15, fill=self.clr_accent)

    def get_eligible_students(self):
        exclude_list = set(self.picked_history[-self.exclude_n:]) if self.exclude_n > 0 else set()
        absent_set = set(self.absent_list)
        eligible = [i for i in range(1, 30) if i not in absent_set and i not in exclude_list]
        if not eligible:
            eligible = [i for i in range(1, 30) if i not in absent_set]
        return eligible

    def pick_weighted_student(self, eligible):
        if not eligible:
            return None
        weights = [max(0.0, float(self.students_weights.get(str(i), 1))) for i in eligible]
        if sum(weights) > 0:
            return random.choices(eligible, weights=weights, k=1)[0]
        return random.choice(eligible)

    def begin_guided_stop(self):
        eligible = self.get_eligible_students()
        if not eligible:
            self.is_rolling = False
            self.spin_state = "idle"
            self.finalize_roll()
            return

        target = self.pick_weighted_student(eligible)
        arc_step = 360 / 29
        target_angle = (360 - (target - 0.5) * arc_step) % 360
        extra_turns = random.randint(4, 6) * 360
        delta = (target_angle - self.wheel_angle) % 360

        self.guided_remaining = extra_turns + delta
        self.target_wheel_angle = target_angle
        self.forced_roll_result = target
        self.spin_state = "guided_stop"
        self.set_button_text(self.roll_btn, "🎯 鎖定中...")

    def toggle_roll(self):
        if not self.is_rolling:
            self.is_rolling = True
            self.spin_speed = random.uniform(22, 30)
            self.start_time = time.time()
            self.spin_state = "free_spin"
            self.forced_roll_result = None
            self.guided_remaining = 0.0
            self.set_button_text(self.roll_btn, "🛑 停止" if self.stop_mode == "manual" else "🎡 轉動中...")
            self.set_round_button_state(self.roll_setting_btn, "disabled")
            self.animate_roll()
        else:
            if self.stop_mode == "manual":
                if self.spin_state != "guided_stop":
                    self.begin_guided_stop()

    def animate_roll(self):
        if not self.is_rolling:
            return

        if self.spin_state == "free_spin":
            self.wheel_angle = (self.wheel_angle + self.spin_speed) % 360
            if self.stop_mode == "auto":
                elapsed = time.time() - self.start_time
                if elapsed >= max(0.8, float(self.spin_duration)):
                    self.begin_guided_stop()

        elif self.spin_state == "guided_stop":
            step = max(1.0, min(18.0, self.guided_remaining * 0.12 + 0.8))
            self.wheel_angle = (self.wheel_angle + step) % 360
            self.guided_remaining -= step

            if self.guided_remaining <= 0:
                self.wheel_angle = self.target_wheel_angle
                self.draw_wheel()
                self.is_rolling = False
                self.spin_state = "idle"
                self.finalize_roll(forced_result=self.forced_roll_result)
                return

        self.draw_wheel()

        # 轉盤音效節流，避免阻塞 UI
        if not self.is_muted:
            now = time.time()
            if now - self.last_spin_sound_time >= 0.08:
                self.last_spin_sound_time = now
                freq = 800 if self.spin_state == "free_spin" else 640
                threading.Thread(target=lambda: self.play_sound(freq, 8), daemon=True).start()

        self.root.after(16, self.animate_roll)

    def finalize_roll(self, forced_result=None):
        eligible = self.get_eligible_students()

        if not eligible:
            self.num_display.config(text="無可抽學生", fg="#ef4444", font=("Arial", 24, "bold"))
            self.set_button_text(self.roll_btn, "🎡 開始轉動")
            self.set_round_button_state(self.roll_setting_btn, "normal")
            messagebox.showwarning("提示", "目前所有學生都在缺席名單，請先調整設定。")
            return

        if forced_result in eligible:
            res_idx = forced_result
        else:
            # 權重優先：無論手動/自動，都由權重決定最終結果
            res_idx = self.pick_weighted_student(eligible)
        
        res = res_idx
        self.picked_history.append(res)
        if len(self.picked_history) > 100: self.picked_history = self.picked_history[-100:]

        self.forced_roll_result = None
        self.guided_remaining = 0.0
        self.spin_state = "idle"
        
        name = self.student_names.get(str(res), f"{res} 號")
        self.num_display.config(text=f"{res:02d}\n{name}", fg=self.clr_active, font=("Arial", 40, "bold"))
        self.set_button_text(self.roll_btn, "🎡 開始轉動")
        self.set_round_button_state(self.roll_setting_btn, "normal")
        self.speak(f"恭喜第 {res} 號 {name} 同學。")

    def show_roll_settings(self):
        self.clear_main()
        tk.Label(self.main_container, text="⚙️ 點名進階設定", fg=self.clr_accent, bg=self.clr_bg, font=("Microsoft JhengHei", 20, "bold")).pack(pady=20)
        
        # 停止模式與時間
        f_mode = tk.Frame(self.main_container, bg=self.clr_card, padx=20, pady=10)
        f_mode.pack(fill="x", padx=50, pady=5)
        tk.Label(f_mode, text="停止模式:", fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 11)).pack(side="left")
        
        mode_var = tk.StringVar(value=self.stop_mode)
        tk.Radiobutton(f_mode, text="自動停止", variable=mode_var, value="auto", bg=self.clr_card, fg="white", selectcolor="#1e293b").pack(side="left", padx=10)
        tk.Radiobutton(f_mode, text="手動停止", variable=mode_var, value="manual", bg=self.clr_card, fg="white", selectcolor="#1e293b").pack(side="left", padx=10)
        
        tk.Label(f_mode, text="自動停止秒數:", fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 11)).pack(side="left", padx=(20, 0))
        ent_dur = tk.Entry(f_mode, width=5, font=("Arial", 11))
        ent_dur.pack(side="left", padx=10)
        ent_dur.insert(0, str(self.spin_duration))

        f_ex = tk.Frame(self.main_container, bg=self.clr_card, padx=20, pady=10)
        f_ex.pack(fill="x", padx=50, pady=5)
        tk.Label(f_ex, text="排除最近被選中的人數 (N):", fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 11)).pack(side="left")
        ent_ex = tk.Entry(f_ex, width=5, font=("Arial", 11))
        ent_ex.pack(side="left", padx=10)
        ent_ex.insert(0, str(self.exclude_n))
        
        # 禁音模式
        f_mute = tk.Frame(self.main_container, bg=self.clr_card, padx=20, pady=10)
        f_mute.pack(fill="x", padx=50, pady=5)
        mute_var = tk.BooleanVar(value=self.is_muted)
        tk.Checkbutton(f_mute, text="🔇 全域禁音模式 (關閉所有語音與音效)", variable=mute_var, bg=self.clr_card, fg=self.clr_accent, selectcolor="#1e293b", font=("bold", 12)).pack(side="left")

        def save_basic():
            try:
                self.stop_mode = mode_var.get()
                self.spin_duration = float(ent_dur.get())
                self.exclude_n = int(ent_ex.get())
                self.is_muted = mute_var.get()
                self.save_students_data()
                messagebox.showinfo("成功", "設定已更新")
            except: messagebox.showerror("錯誤", "請輸入正確的數字")
        
        self.create_round_button(
            f_ex,
            text="💾 儲存基本設定",
            command=save_basic,
            variant="primary",
            size="s",
            width=150,
            auto_loading=True,
            loading_text="儲存中...",
        ).pack(side="right")

        tk.Label(self.main_container, text="學生名單與權重設定:", fg="white", bg=self.clr_bg, font=("Microsoft JhengHei", 12)).pack(pady=(10, 5))
        
        weight_f = tk.Frame(self.main_container, bg=self.clr_bg)
        weight_f.pack(fill="both", expand=True, padx=50)
        
        canvas = tk.Canvas(weight_f, bg=self.clr_bg, highlightthickness=0, height=200)
        scroll = ttk.Scrollbar(weight_f, orient="vertical", command=canvas.yview)
        inner = tk.Frame(canvas, bg=self.clr_bg)
        canvas.create_window((0,0), window=inner, anchor="nw")
        canvas.configure(yscrollcommand=scroll.set)
        canvas.pack(side="left", fill="both", expand=True)
        scroll.pack(side="right", fill="y")
        
        entries_w = {}
        entries_n = {}
        for i in range(1, 30):
            row = tk.Frame(inner, bg=self.clr_card, pady=2)
            row.pack(fill="x", pady=1)
            tk.Label(row, text=f"{i:02d} 號:", fg="white", bg=self.clr_card, width=5, font=("Consolas", 11)).pack(side="left")
            
            ent_n = tk.Entry(row, width=10, font=("Microsoft JhengHei", 11))
            ent_n.pack(side="left", padx=5)
            ent_n.insert(0, self.student_names.get(str(i), ""))
            entries_n[str(i)] = ent_n
            
            tk.Label(row, text="權重:", fg="#94a3b8", bg=self.clr_card, font=("Consolas", 9)).pack(side="left")
            ent_w = tk.Entry(row, width=5, font=("Arial", 11))
            ent_w.pack(side="left", padx=5)
            ent_w.insert(0, str(self.students_weights.get(str(i), 1)))
            entries_w[str(i)] = ent_w
            
        def save_all():
            try:
                for k in entries_w.keys():
                    self.students_weights[k] = float(entries_w[k].get())
                    self.student_names[k] = entries_n[k].get()
                self.save_students_data()
                messagebox.showinfo("成功", "學生資料已儲存")
            except: messagebox.showerror("錯誤", "權重必須是數字")

        def reset_history():
            self.picked_history = []
            messagebox.showinfo("成功", "點名歷史已重置")

        btn_box = tk.Frame(self.main_container, bg=self.clr_bg)
        btn_box.pack(pady=10)
        self.create_round_button(btn_box, text="💾 儲存所有資料", command=save_all, variant="success", size="m", width=190, auto_loading=True, loading_text="儲存中...").pack(side="left", padx=10)
        self.create_round_button(btn_box, text="🔄 重置歷史", command=reset_history, variant="danger", size="m", width=160).pack(side="left", padx=10)
        self.create_round_button(self.main_container, text="⬅️ 返回轉盤頁面", command=self.show_luck, variant="secondary", size="m", width=210).pack(pady=5)
        
        inner.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))

    def save_students_data(self):
        with open(self.students_file, "w", encoding="utf-8") as f:
            json.dump({
                "weights": self.students_weights, 
                "names": self.student_names,
                "absent_list": self.absent_list,
                "exclude_n": self.exclude_n,
                "spin_duration": self.spin_duration,
                "stop_mode": self.stop_mode,
                "is_muted": self.is_muted
            }, f, indent=4, ensure_ascii=False)

    def show_memo(self):
        self.clear_main()
        tk.Label(self.main_container, text="📝 今日作業與提醒 (自動儲存)", fg=self.clr_accent, bg=self.clr_bg, font=("bold", 15)).pack(pady=10)
        txt = tk.Text(self.main_container, bg="#000000", fg=self.clr_active, font=("Microsoft JhengHei", 40, "bold"), padx=20, pady=20, insertbackground="white")
        txt.pack(fill="both", expand=True, padx=20, pady=20)
        if os.path.exists(self.memo_file):
            with open(self.memo_file, "r", encoding="utf-8") as f: txt.insert("1.0", f.read())

        def save_memo(_event=None):
            with open(self.memo_file, "w", encoding="utf-8") as f:
                f.write(txt.get("1.0", "end-1c"))

        txt.bind("<KeyRelease>", save_memo)

    def show_timer(self):
        self.clear_main()
        box = tk.Frame(self.main_container, bg=self.clr_bg); box.pack(expand=True)
        self.timer_lbl = tk.Label(box, text="00:00", font=("Arial", 150, "bold"), fg=self.clr_warn, bg=self.clr_bg)
        self.timer_lbl.pack()
        btn_f = tk.Frame(box, bg=self.clr_bg)
        btn_f.pack(pady=20)
        self.create_round_button(btn_f, text="25 分鐘", command=lambda: self.set_timer(25), variant="secondary", size="l", width=140).pack(side="left", padx=10)
        self.create_round_button(btn_f, text="50 分鐘", command=lambda: self.set_timer(50), variant="secondary", size="l", width=140).pack(side="left", padx=10)
        self.create_round_button(btn_f, text="停止/重設", command=self.stop_timer, variant="danger", size="l", width=160).pack(side="left", padx=10)

    def set_timer(self, m):
        self.timer_seconds = m * 60
        self.timer_running = True
        self.update_timer_display()
        self.speak(f"計時開始。")

    def stop_timer(self):
        self.timer_running = False
        self.timer_seconds = 0
        self.update_timer_display()

    def update_timer_display(self):
        m, s = divmod(self.timer_seconds, 60)
        self.timer_lbl.config(text=f"{m:02d}:{s:02d}")

    def show_scoreboard(self):
        self.clear_main()
        self.scoreboard_labels = {}
        tk.Label(self.main_container, text="🏆 班級競賽計分板", fg=self.clr_accent, bg=self.clr_bg, font=("bold", 25)).pack(pady=20)
        cont = tk.Frame(self.main_container, bg=self.clr_bg)
        cont.pack(expand=True)
        
        for i, (group, score) in enumerate(self.scores.items()):
            f = tk.Frame(cont, bg=self.clr_card, padx=20, pady=20, highlightthickness=1, highlightbackground="#334155")
            f.grid(row=i//3, column=i%3, padx=15, pady=15, sticky="nsew")
            
            tk.Label(f, text=group, fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 18, "bold")).pack()
            s_lbl = tk.Label(f, text=str(score), fg=self.clr_accent, bg=self.clr_card, font=("Arial", 40, "bold"))
            s_lbl.pack(pady=10)
            self.scoreboard_labels[group] = s_lbl
            
            btn_f = tk.Frame(f, bg=self.clr_card)
            btn_f.pack()
            self.create_round_button(btn_f, text="-", command=lambda g=group, l=s_lbl: self.update_score(g, -1, l), variant="danger", size="s", font=("Arial", 18, "bold"), width=44).pack(side="left", padx=5)
            self.create_round_button(btn_f, text="+", command=lambda g=group, l=s_lbl: self.update_score(g, 1, l), variant="success", size="s", font=("Arial", 18, "bold"), width=44).pack(side="left", padx=5)

    def update_score(self, group, delta, label):
        self.scores[group] += delta
        label.config(text=str(self.scores[group]))
        if delta > 0: self.play_sound(1200, 50)
        else: self.play_sound(600, 50)
        with open(self.score_file, "w", encoding="utf-8") as f:
            json.dump(self.scores, f, indent=4, ensure_ascii=False)

    def adjust_score(self, group, delta):
        """不依賴畫面元件的計分調整，供指令模式與其他自動流程使用。"""
        if group not in self.scores:
            return False
        self.scores[group] += delta
        with open(self.score_file, "w", encoding="utf-8") as f:
            json.dump(self.scores, f, indent=4, ensure_ascii=False)

        if hasattr(self, "scoreboard_labels") and group in self.scoreboard_labels:
            self.scoreboard_labels[group].config(text=str(self.scores[group]))

        if delta > 0:
            self.play_sound(1200, 50)
        elif delta < 0:
            self.play_sound(600, 50)
        return True

    def open_command_console(self):
        """黑科技：用文字指令快速控制教室終端。"""
        hint = (
            "範例:\n"
            "加分 第1組 2\n"
            "扣分 第2組 1\n"
            "計時 25\n"
            "切換 課表\n"
            "點名\n"
            "上課"
        )

        cmd = simpledialog.askstring("🧪 指令中控台", f"請輸入指令:\n\n{hint}")
        if not cmd:
            return

        ok, msg = self.execute_command(cmd)
        if ok:
            self.speak("指令完成")
            messagebox.showinfo("指令結果", msg)
        else:
            messagebox.showwarning("指令無法執行", msg)

    def execute_command(self, command):
        raw = str(command).strip()
        if not raw:
            return False, "指令為空。"

        compact = raw.replace(" ", "")

        # --- 計分指令 ---
        if raw.startswith("加分") or compact.startswith("加分"):
            return self._parse_score_command(raw, delta_sign=1)
        if raw.startswith("扣分") or compact.startswith("扣分"):
            return self._parse_score_command(raw, delta_sign=-1)

        # --- 計時指令 ---
        if raw.startswith("計時"):
            parts = raw.split()
            if len(parts) < 2:
                return False, "請輸入分鐘數，例如：計時 25"
            try:
                mins = int(parts[1])
                if mins <= 0:
                    return False, "分鐘數必須大於 0。"
                self.set_timer(mins)
                self.show_timer()
                return True, f"已啟動計時 {mins} 分鐘。"
            except:
                return False, "分鐘數格式錯誤。"

        # --- 快速功能指令 ---
        if "點名" in raw:
            self.show_luck()
            return True, "已切換到隨機點名。"
        if "上課" in raw:
            self.activate_smart_lesson_mode()
            return True, "已啟動一鍵上課模式。"

        if raw.startswith("切換"):
            target = raw.replace("切換", "", 1).strip()
            view_map = {
                "課表": self.show_sch,
                "教材": self.show_launch,
                "作業": self.show_memo,
                "計時": self.show_timer,
                "計分": self.show_scoreboard,
                "分組": self.show_grouper,
                "工具": self.show_tools,
                "轉盤": self.show_luck,
                "點名": self.show_luck,
                "遠端": self.show_qr_generator,
            }
            if target in view_map:
                view_map[target]()
                return True, f"已切換到 {target}。"
            return False, f"不支援切換目標：{target}"

        return False, "無法識別指令，請改用範例格式。"

    def _parse_score_command(self, command, delta_sign):
        parts = command.split()
        if len(parts) < 2:
            return False, "請輸入組別，例如：加分 第1組 2"

        group = parts[1]
        amount = 1
        if len(parts) >= 3:
            try:
                amount = abs(int(parts[2]))
            except:
                return False, "分數格式錯誤，請輸入整數。"

        delta = delta_sign * amount
        if self.adjust_score(group, delta):
            action = "加" if delta > 0 else "扣"
            return True, f"{group} 已{action} {amount} 分，現在 {self.scores[group]} 分。"
        return False, f"找不到組別：{group}"

    def show_grouper(self):
        self.clear_main()
        tk.Label(self.main_container, text="👥 隨機分組工具", fg=self.clr_accent, bg=self.clr_bg, font=("bold", 25)).pack(pady=20)
        
        f_top = tk.Frame(self.main_container, bg=self.clr_bg)
        f_top.pack(pady=5)
        
        tk.Label(f_top, text="總人數:", fg="white", bg=self.clr_bg, font=("bold", 12)).pack(side="left")
        ent_count = tk.Entry(f_top, width=5, font=("Arial", 12))
        ent_count.pack(side="left", padx=5)
        ent_count.insert(0, "29")
        
        tk.Label(f_top, text="組數:", fg="white", bg=self.clr_bg, font=("bold", 12)).pack(side="left", padx=(10, 0))
        ent_groups = tk.Entry(f_top, width=5, font=("Arial", 12))
        ent_groups.pack(side="left", padx=5)
        ent_groups.insert(0, "6")
        
        f_absent = tk.Frame(self.main_container, bg=self.clr_card, padx=10, pady=5)
        f_absent.pack(fill="x", padx=40, pady=5)
        tk.Label(f_absent, text="缺席座號 (用逗號隔開):", fg="white", bg=self.clr_card, font=("bold", 10)).pack(side="left")
        ent_absent = tk.Entry(f_absent, bg="#0f172a", fg="white", font=("Arial", 10))
        ent_absent.pack(side="left", fill="x", expand=True, padx=10)
        ent_absent.insert(0, ",".join(map(str, self.absent_list)))

        res_txt = tk.Text(self.main_container, bg="black", fg=self.clr_active, font=("Microsoft JhengHei", 14), padx=20, pady=20)
        res_txt.pack(fill="both", expand=True, padx=40, pady=10)
        
        def do_group():
            try:
                n = int(ent_count.get())
                g = int(ent_groups.get())
                absent_str = ent_absent.get()
                self.absent_list = [int(x.strip()) for x in absent_str.split(",") if x.strip().isdigit()]
                
                students = [i for i in range(1, n + 1) if i not in self.absent_list]
                random.shuffle(students)
                
                res_txt.delete("1.0", "end")
                res_txt.insert("end", f"--- 分組結果 (排除缺席: {', '.join(map(str, self.absent_list))}) ---\n\n")
                
                group_names = ["勇者隊", "智者隊", "猛龍隊", "鳳凰隊", "閃電隊", "星辰隊", "極光隊", "泰坦隊", "幻影隊", "神盾隊"]
                random.shuffle(group_names)

                for i in range(g):
                    g_name = group_names[i] if i < len(group_names) else f"第 {i+1} 組"
                    group_members = students[i::g]
                    group_members.sort()
                    names = [self.student_names.get(str(m), f"{m}號") for m in group_members]
                    res_txt.insert("end", f"【{g_name}】\n{', '.join(names)}\n\n")
                
                self.speak("分組完成。")
            except Exception as e: 
                messagebox.showerror("錯誤", f"分組失敗: {e}")
            
        def copy_res():
            self.root.clipboard_clear()
            self.root.clipboard_append(res_txt.get("1.0", "end"))
            messagebox.showinfo("成功", "結果已複製到剪貼簿")

        btn_f = tk.Frame(self.main_container, bg=self.clr_bg)
        btn_f.pack(pady=10)
        self.create_round_button(btn_f, text="🎲 開始分組", command=do_group, variant="primary", size="l", width=190, auto_loading=True, loading_text="分組中...").pack(side="left", padx=10)
        self.create_round_button(btn_f, text="📋 複製結果", command=copy_res, variant="secondary", size="m", width=160).pack(side="left", padx=10)

    def quick_search(self):
        q = self.search_ent.get()
        if q:
            import webbrowser
            webbrowser.open(f"https://www.google.com/search?q={q}")
            self.search_ent.delete(0, "end")

    def toggle_eye_protection(self):
        self.eye_protection = not self.eye_protection
        if self.eye_protection:
            self.root.attributes("-alpha", 0.8)
            self.speak("護眼模式已開啟")
        else:
            self.root.attributes("-alpha", 1.0)
            self.speak("護眼模式已關閉")

    def show_tools(self):
        self.clear_main()
        tk.Label(self.main_container, text="🛠️ 智慧教室工具箱", fg=self.clr_accent, bg=self.clr_bg, font=("Microsoft JhengHei", 25, "bold")).pack(pady=20)
        
        cont = tk.Frame(self.main_container, bg=self.clr_bg)
        cont.pack(fill="both", expand=True, padx=40)
        
        # 噪音監測模擬
        noise_f = tk.Frame(cont, bg=self.clr_card, padx=20, pady=20, highlightthickness=1, highlightbackground="#334155")
        noise_f.pack(fill="x", pady=10)
        tk.Label(noise_f, text="🔊 課堂噪音監測 (模擬)", fg="white", bg=self.clr_card, font=("bold", 14)).pack(side="left")
        
        self.noise_bar = tk.Canvas(noise_f, width=400, height=30, bg="#0f172a", highlightthickness=0)
        self.noise_bar.pack(side="right", padx=20)
        
        def update_noise():
            if not hasattr(self, "noise_bar") or not self.noise_bar.winfo_exists(): return
            self.noise_bar.delete("all")
            val = random.randint(20, 380)
            color = "#10b981" if val < 200 else ("#f59e0b" if val < 300 else "#ef4444")
            self.noise_bar.create_rectangle(0, 0, val, 30, fill=color, outline="")
            self.root.after(200, update_noise)
        update_noise()

        # 隨機小知識
        fact_f = tk.Frame(cont, bg=self.clr_card, padx=20, pady=20, highlightthickness=1, highlightbackground="#334155")
        fact_f.pack(fill="x", pady=10)
        tk.Label(fact_f, text="💡 學習小撇步", fg="white", bg=self.clr_card, font=("bold", 14)).pack(pady=(0, 10))
        self.fact_lbl = tk.Label(fact_f, text="點擊按鈕獲取靈感...", fg=self.clr_text, bg=self.clr_card, font=("Microsoft JhengHei", 12), wraplength=600)
        self.fact_lbl.pack(pady=10)
        
        def show_fact():
            facts = [
                "番茄工作法：專注 25 分鐘，休息 5 分鐘。",
                "多喝水可以提高大腦反應速度！",
                "適當的伸展運動能減少學習疲勞。",
                "教別人是最好的學習方式 (費曼學習法)。",
                "充足的睡眠是記憶鞏固的關鍵。",
                "保持桌面整潔，心情也會變好喔！"
            ]
            self.fact_lbl.config(text=random.choice(facts))
            self.speak("獲取學習建議")
            
        self.create_round_button(fact_f, text="🎲 換一個", command=show_fact, variant="primary", size="s", width=130).pack()

        # 隨機提問生成器
        quest_f = tk.Frame(cont, bg=self.clr_card, padx=20, pady=20, highlightthickness=1, highlightbackground="#334155")
        quest_f.pack(fill="x", pady=10)
        tk.Label(quest_f, text="❓ 隨機課堂提問", fg="white", bg=self.clr_card, font=("bold", 14)).pack(pady=(0, 10))
        self.quest_lbl = tk.Label(quest_f, text="準備好接受挑戰了嗎？", fg=self.clr_warn, bg=self.clr_card, font=("Microsoft JhengHei", 14, "bold"), wraplength=600)
        self.quest_lbl.pack(pady=10)
        
        def show_quest():
            questions = [
                "請用一句話總結剛才講的內容。",
                "如果你是作者，你會如何改寫這個結局？",
                "這個概念在日常生活中可以怎麼應用？",
                "你覺得這堂課最難的部分在哪裡？",
                "請舉出一個與今天主題相關的反例。",
                "如果你要考別人，你會出什麼題目？",
                "這跟我們上週學的內容有什麼關聯？"
            ]
            q = random.choice(questions)
            self.quest_lbl.config(text=q)
            self.speak(q)
            
        self.create_round_button(quest_f, text="🎲 抽一個問題", command=show_quest, variant="success", size="s", width=170).pack()

        # 課堂音效板
        sound_f = tk.Frame(cont, bg=self.clr_card, padx=20, pady=20, highlightthickness=1, highlightbackground="#334155")
        sound_f.pack(fill="x", pady=10)
        tk.Label(sound_f, text="🎵 課堂音效板", fg="white", bg=self.clr_card, font=("bold", 14)).pack(pady=(0, 10))
        
        btn_s = tk.Frame(sound_f, bg=self.clr_card)
        btn_s.pack()
        
        sounds = [
            ("👏 掌聲", 1000, 500),
            ("🔔 叮咚", 800, 300),
            ("❌ 錯誤", 300, 600),
            ("🎺 號角", 1200, 400)
        ]
        
        for name, freq, dur in sounds:
            self.create_round_button(
                btn_s,
                text=name,
                command=lambda f=freq, d=dur: winsound.Beep(f, d) if not self.is_muted else None,
                variant="secondary",
                size="s",
                width=110,
            ).pack(side="left", padx=5)

        # 課堂跑馬燈
        msg_f = tk.Frame(cont, bg=self.clr_card, padx=20, pady=20, highlightthickness=1, highlightbackground="#334155")
        msg_f.pack(fill="x", pady=10)
        tk.Label(msg_f, text="📣 班級公告欄 (跑馬燈)", fg="white", bg=self.clr_card, font=("bold", 14)).pack(pady=(0, 10))
        
        marquee_canvas = tk.Canvas(msg_f, height=50, bg="#000000", highlightthickness=0)
        marquee_canvas.pack(fill="x", pady=5)
        
        self.marquee_text = "歡迎來到 803 智慧教室！請保持專注，快樂學習。"
        self.marquee_item = marquee_canvas.create_text(800, 25, text=self.marquee_text, fill=self.clr_active, font=("Microsoft JhengHei", 18, "bold"), anchor="w")
        
        def animate_marquee():
            if not marquee_canvas.winfo_exists(): return
            marquee_canvas.move(self.marquee_item, -2, 0)
            pos = marquee_canvas.coords(self.marquee_item)
            if pos[0] < -len(self.marquee_text) * 20:
                marquee_canvas.coords(self.marquee_item, marquee_canvas.winfo_width(), 25)
            self.root.after(30, animate_marquee)
            
        animate_marquee()
        
        self.msg_ent = tk.Entry(msg_f, bg="#0f172a", fg="white", font=("Microsoft JhengHei", 12))
        self.msg_ent.pack(fill="x", pady=5)
        self.msg_ent.insert(0, self.marquee_text)
        
        def update_marquee():
            self.marquee_text = self.msg_ent.get()
            marquee_canvas.itemconfig(self.marquee_item, text=self.marquee_text)
            self.speak("公告已更新")
            
        self.create_round_button(msg_f, text="✅ 更新公告", command=update_marquee, variant="secondary", size="s", width=150).pack()

    # --- 黑科技：雲端中繼遙控 (免連線版) ---
    def start_cloud_relay(self):
        def poll():
            while True:
                try:
                    # 使用 ntfy.sh 的 raw 監聽模式
                    url = f"https://ntfy.sh/{self.cloud_room}/raw"
                    with urllib.request.urlopen(url, timeout=30) as response:
                        for line in response:
                            if line:
                                cmd = line.decode('utf-8').strip()
                                self.root.after(0, lambda c=cmd: self.process_cloud_cmd(c))
                except:
                    import time
                    time.sleep(5) # 斷線重連

        self.cloud_relay_thread = threading.Thread(target=poll, daemon=True)
        self.cloud_relay_thread.start()

    def process_cloud_cmd(self, cmd):
        try:
            parts = cmd.split(":")
            action = parts[0]
            if action == "add_score":
                self.remote_add_score(parts[1])
            elif action == "switch_view":
                view_map = {
                    "launch": self.show_launch, "sch": self.show_sch, "luck": self.show_luck,
                    "memo": self.show_memo, "timer": self.show_timer, "score": self.show_scoreboard,
                    "group": self.show_grouper, "qr": self.show_qr_generator, "tools": self.show_tools
                }
                if parts[1] in view_map: self.root.after(0, view_map[parts[1]])
            elif action == "roll_luck":
                self.toggle_roll()
            elif action == "enter_focus":
                self.enter_focus_mode()
            elif action == "open_subject":
                s = parts[1]
                if s in self.subjects:
                    for item in self.subjects[s]: os.startfile(item['path'])
                    self.speak(f"雲端開啟{s}教材")
        except: pass

    # --- 黑科技：手機遠端遙控 (全功能版) ---
    def start_remote_server(self):
        # 自動找可用 port，避免 8080 被占用後遙控失效
        for p in range(8080, 8101):
            try:
                with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
                    s.bind(("", p))
                self.remote_port = p
                break
            except:
                continue

        class RemoteHandler(http.server.SimpleHTTPRequestHandler):
            outer = self
            def do_GET(self):
                if "/cmd" in self.path:
                    try:
                        parsed = urllib.parse.urlparse(self.path)
                        query = urllib.parse.parse_qs(parsed.query)
                        action = query.get("action", [None])[0]
                        
                        # 核心控制邏輯
                        if action == "add_score":
                            g = query.get("group", [""])[0]
                            self.outer.root.after(0, lambda: self.outer.remote_add_score(g))
                        elif action == "start_timer":
                            m = int(query.get("min", ["0"])[0])
                            self.outer.root.after(0, lambda: self.outer.set_timer(m))
                        elif action == "switch_view":
                            v = query.get("view", [""])[0]
                            view_map = {
                                "launch": self.outer.show_launch,
                                "sch": self.outer.show_sch,
                                "luck": self.outer.show_luck,
                                "memo": self.outer.show_memo,
                                "timer": self.outer.show_timer,
                                "score": self.outer.show_scoreboard,
                                "group": self.outer.show_grouper,
                                "qr": self.outer.show_qr_generator,
                                "tools": self.outer.show_tools
                            }
                            if v in view_map: self.outer.root.after(0, view_map[v])
                        elif action == "roll_luck":
                            self.outer.root.after(0, self.outer.toggle_roll)
                        elif action == "toggle_eye":
                            self.outer.root.after(0, self.outer.toggle_eye_protection)
                        elif action == "enter_focus":
                            self.outer.root.after(0, self.outer.enter_focus_mode)
                        elif action == "open_subject":
                            s = query.get("subject", [""])[0]
                            if s in self.outer.subjects:
                                self.outer.root.after(0, lambda: self.outer.open_all_subject_files(s))
                        
                        self.send_response(200)
                        self.end_headers()
                        self.wfile.write(b"OK")
                    except:
                        self.send_response(400)
                        self.end_headers()
                else:
                    self.send_response(200)
                    self.send_header("Content-type", "text/html")
                    self.end_headers()
                    # 動態生成教材按鈕
                    subject_btns = ""
                    for s in self.outer.subjects.keys():
                        subject_btns += f"<button class='btn-subject' onclick=\"fetch('/cmd?action=open_subject&subject={urllib.parse.quote(s)}')\">📖 {s}</button>"

                    html = f"""
                    <html><head><meta charset='utf-8'><meta name='viewport' content='width=device-width, initial-scale=1'>
                    <style>
                        body {{ font-family: 'Microsoft JhengHei', sans-serif; background: #0f172a; color: white; text-align: center; padding: 10px; }}
                        .section {{ background: #1e293b; border-radius: 15px; padding: 15px; margin-bottom: 15px; border: 1px solid #334155; box-shadow: 0 4px 6px rgba(0,0,0,0.3); }}
                        h2 {{ color: #38bdf8; font-size: 18px; margin-top: 0; border-bottom: 1px solid #334155; padding-bottom: 10px; }}
                        .hint {{ color: #94a3b8; font-size: 12px; margin-bottom: 10px; }}
                        .grid {{ display: grid; grid-template-columns: 1fr 1fr; gap: 10px; }}
                        button {{ padding: 16px 8px; font-size: 16px; border-radius: 999px; border: none; background: #334155; color: white; cursor: pointer; transition: 0.2s; box-shadow: 0 3px 6px rgba(0,0,0,0.25); font-weight: bold; }}
                        button:active {{ transform: scale(0.92); background: #38bdf8; color: #0f172a; }}
                        .btn-primary {{ background: #10b981; color: #ffffff; font-weight: bold; }}
                        .btn-success {{ background: #10b981; }}
                        .btn-warn {{ background: #f59e0b; }}
                        .btn-subject {{ background: #475569; border: 1px solid #38bdf8; }}
                        .full {{ grid-column: span 2; }}
                        .footer {{ font-size: 10px; color: #64748b; margin-top: 20px; }}
                    </style></head><body>
                        <h1 style='color: #38bdf8; margin-bottom: 20px;'>803 智慧終端遙控</h1>
                        <div class='hint'>目前連線埠: {self.outer.remote_port}</div>
                        
                        <div class='section'>
                            <h2>📖 一鍵開啟教材</h2>
                            <div class='grid'>
                                {subject_btns}
                            </div>
                        </div>

                        <div class='section'>
                            <h2>📅 視窗切換</h2>
                            <div class='grid'>
                                <button onclick="fetch('/cmd?action=switch_view&view=sch')">📅 課表</button>
                                <button onclick="fetch('/cmd?action=switch_view&view=luck')">🎲 點名</button>
                                <button onclick="fetch('/cmd?action=switch_view&view=memo')">📝 作業</button>
                                <button onclick="fetch('/cmd?action=switch_view&view=score')">🏆 計分</button>
                                <button onclick="fetch('/cmd?action=switch_view&view=timer')">⏱️ 計時</button>
                                <button onclick="fetch('/cmd?action=switch_view&view=launch')">📖 教材</button>
                                <button class='full' onclick="fetch('/cmd?action=switch_view&view=tools')">🛠️ 教室工具</button>
                            </div>
                        </div>

                        <div class='section'>
                            <h2>⚡ 快速操作</h2>
                            <div class='grid'>
                                <button class='btn-primary full' onclick="fetch('/cmd?action=roll_luck')">🎲 隨機抽號 (開始/停止)</button>
                                <button class='btn-warn' onclick="fetch('/cmd?action=toggle_eye')">👁️ 護眼模式</button>
                                <button class='btn-warn' onclick="fetch('/cmd?action=enter_focus')">🌌 專注模式</button>
                            </div>
                        </div>

                        <div class='section'>
                            <h2>🏆 競賽加分</h2>
                            <div class='grid'>
                                <button class='btn-success' onclick="fetch('/cmd?action=add_score&group=第1組')">第1組 +1</button>
                                <button class='btn-success' onclick="fetch('/cmd?action=add_score&group=第2組')">第2組 +1</button>
                                <button class='btn-success' onclick="fetch('/cmd?action=add_score&group=第3組')">第3組 +1</button>
                                <button class='btn-success' onclick="fetch('/cmd?action=add_score&group=第4組')">第4組 +1</button>
                                <button class='btn-success' onclick="fetch('/cmd?action=add_score&group=第5組')">第5組 +1</button>
                                <button class='btn-success' onclick="fetch('/cmd?action=add_score&group=第6組')">第6組 +1</button>
                            </div>
                        </div>

                        <div class='footer'>803 Smart Classroom Terminal v64.0 PRO</div>
                    </body></html>
                    """
                    self.wfile.write(html.encode())

        def run_server():
            port = self.remote_port
            class ReusableTCPServer(socketserver.TCPServer):
                allow_reuse_address = True

            with ReusableTCPServer(("", port), RemoteHandler) as httpd:
                httpd.serve_forever()

        self.remote_server_thread = threading.Thread(target=run_server, daemon=True)
        self.remote_server_thread.start()

    def remote_add_score(self, group):
        if group in self.scores:
            self.scores[group] += 1
            self.speak(f"{group}加一分")
            with open(self.score_file, "w", encoding="utf-8") as f:
                json.dump(self.scores, f, indent=4, ensure_ascii=False)
            # 如果目前正在顯示計分板，更新它
            if hasattr(self, "scoreboard_labels") and group in self.scoreboard_labels:
                self.scoreboard_labels[group].config(text=str(self.scores[group]))

    # --- 黑科技：量子專注模式 ---
    def enter_focus_mode(self):
        self.focus_win = tk.Toplevel(self.root)
        self.focus_win.attributes("-fullscreen", True)
        self.focus_win.configure(bg="black")
        
        canvas = tk.Canvas(self.focus_win, bg="black", highlightthickness=0)
        canvas.pack(fill="both", expand=True)
        
        clock_lbl = tk.Label(self.focus_win, text="00:00:00", fg="white", bg="black", font=("Arial", 120, "bold"))
        clock_lbl.place(relx=0.5, rely=0.5, anchor="center")
        
        self.create_round_button(self.focus_win, text="✕ 退出模式", command=self.focus_win.destroy, variant="secondary", size="s", width=130).place(x=20, y=20)
        
        particles = []
        for _ in range(50):
            particles.append([random.randint(0, 1920), random.randint(0, 1080), random.randint(1, 3)])
            
        def anim():
            if not self.focus_win.winfo_exists(): return
            canvas.delete("all")
            now = datetime.now().strftime("%H:%M:%S")
            clock_lbl.config(text=now)
            for p in particles:
                p[1] += p[2]
                if p[1] > 1080: p[1] = -10; p[0] = random.randint(0, 1920)
                canvas.create_oval(p[0], p[1], p[0]+4, p[1]+4, fill="#1e293b", outline="")
            self.focus_win.after(50, anim)
        
        anim()
        self.speak("進入量子專注模式")

    # --- 黑科技：QR Code 產生器 ---
    def show_qr_generator(self):
        self.clear_main()
        tk.Label(self.main_container, text="🔗 遠端連線中心", fg=self.clr_accent, bg=self.clr_bg, font=("bold", 25)).pack(pady=20)

        remote_urls = self.build_remote_urls()
        preferred_remote_url = next((u for u in remote_urls if "localhost" not in u), remote_urls[0] if remote_urls else f"http://localhost:{self.remote_port}")
        
        f = tk.Frame(self.main_container, bg=self.clr_bg)
        f.pack(pady=10)
        tk.Label(f, text="連線網址:", fg="white", bg=self.clr_bg, font=("bold", 12)).pack(side="left")
        url_ent = tk.Entry(f, width=40, font=("Arial", 12))
        url_ent.pack(side="left", padx=10)
        url_ent.insert(0, preferred_remote_url)
        
        ip_frame = tk.Frame(self.main_container, bg=self.clr_card, padx=20, pady=15, highlightthickness=1, highlightbackground="#334155")
        ip_frame.pack(pady=10)
        tk.Label(ip_frame, text="📱 手機遙控快速連線 (已自動帶入正確連線埠):", fg=self.clr_accent, bg=self.clr_card, font=("bold", 12)).pack()
        tk.Label(ip_frame, text=f"目前連線埠: {self.remote_port}", fg="#94a3b8", bg=self.clr_card, font=("Consolas", 10)).pack(pady=(0, 8))

        quick_f = tk.Frame(ip_frame, bg=self.clr_card)
        quick_f.pack(fill="x", pady=(0, 8))

        def copy_url(u):
            self.root.clipboard_clear()
            self.root.clipboard_append(u)
            messagebox.showinfo("已複製", f"已複製連結:\n{u}")

        self.create_round_button(quick_f, text="🟢 一鍵開啟遙控頁", command=lambda: self.quick_search_url(preferred_remote_url), variant="success", size="m", width=220).pack(side="left", padx=6)
        self.create_round_button(quick_f, text="📋 複製首選連結", command=lambda: copy_url(preferred_remote_url), variant="secondary", size="m", width=180).pack(side="left", padx=6)

        for url in remote_urls:
            btn = self.create_round_button(ip_frame, text=url, command=lambda u=url: self.quick_search_url(u), variant="secondary", size="s", font=("Consolas", 11, "bold"))
            btn.pack(pady=2, fill="x")
        
        tk.Label(self.main_container, text="💡 提示：若連不上，請嘗試以下「黑科技」：", fg="#64748b", bg=self.clr_bg, font=("Arial", 9, "bold")).pack(pady=(10, 0))
        
        # 雲端遙控專區
        cloud_f = tk.Frame(self.main_container, bg="#1e1b4b", padx=15, pady=10, highlightthickness=1, highlightbackground=self.clr_accent)
        cloud_f.pack(pady=10, fill="x", padx=40)
        tk.Label(cloud_f, text="🌌 終極黑科技：雲端免連線遙控", fg=self.clr_accent, bg="#1e1b4b", font=("bold", 12)).pack()
        tk.Label(cloud_f, text=f"房間代碼: {self.cloud_room}", fg="white", bg="#1e1b4b").pack()
        
        def open_cloud_remote():
            import webbrowser
            # 這是一個預設的雲端遙控網頁，我將其邏輯嵌入 QR 中
            # 為了方便，我們直接生成一個指向 ntfy UI 的連結，或者您可以自己架設一個簡單的 HTML
            remote_url = f"https://ntfy.sh/{self.cloud_room}"
            webbrowser.open(remote_url)
            self.speak("已開啟雲端監控頁面")

        self.create_round_button(cloud_f, text="📱 手機掃碼進入雲端遙控 (免 Wi-Fi)", command=open_cloud_remote, variant="primary", size="m", width=280).pack(pady=5)
        
        tips_f = tk.Frame(self.main_container, bg=self.clr_card, padx=15, pady=10)
        tips_f.pack(pady=5)
        
        tips = [
            "1.【最穩】用 USB 線連接手機與電腦，手機開啟「USB 數據共用」",
            "2.【無線】手機開啟「熱點」，讓電腦連上手機的 Wi-Fi",
            "3.【校園】確保手機連的是學校 Wi-Fi，且與電腦同網段"
        ]
        for t in tips:
            tk.Label(tips_f, text=t, fg="#94a3b8", bg=self.clr_card, font=("Microsoft JhengHei", 9)).pack(anchor="w")

        def gen_qr():
            url = url_ent.get()
            self.quick_search_url(url)

        self.create_round_button(self.main_container, text="🚀 直接開啟遠端頁面", command=gen_qr, variant="primary", size="l", width=280, auto_loading=True, loading_text="開啟中...").pack(pady=10)

    def quick_search_url(self, url):
        import webbrowser
        try:
            webbrowser.open(url)
        except:
            pass

    def open_qr_in_browser(self, url):
        try:
            self.quick_search_url(url)
            self.speak("已開啟遠端連線頁")
        except: pass

    def show_seating_chart(self):
        """顯示並編輯學生座位圖"""
        self.clear_main()
        tk.Label(self.main_container, text="📊 學生座位圖", fg=self.clr_accent, bg=self.clr_bg, font=("Microsoft JhengHei", 24, "bold")).pack(pady=(20, 10))
        tk.Label(self.main_container, text="點擊座位修改學生，空白座位顯示 '--'", fg="#94a3b8", bg=self.clr_bg, font=("Microsoft JhengHei", 11)).pack(pady=(0, 20))

        # 座位區域（6x5 = 30 個座位）
        seat_frame = tk.Frame(self.main_container, bg=self.clr_bg)
        seat_frame.pack(pady=20)

        rows, cols = 5, 6
        for r in range(rows):
            for c in range(cols):
                seat_num = r * cols + c + 1
                if seat_num > 29:  # 只有 29 個學生
                    break
                
                seat_key = str(seat_num)
                student_name = self.seating_chart.get(seat_key, self.student_names.get(seat_key, f"{seat_num}號"))
                
                seat_btn = tk.Frame(seat_frame, bg=self.clr_card, padx=15, pady=15, highlightthickness=2, highlightbackground="#334155")
                seat_btn.grid(row=r, column=c, padx=5, pady=5, sticky="nsew")
                
                tk.Label(seat_btn, text=f"座位 {seat_num}", fg="#64748b", bg=self.clr_card, font=("Arial", 9)).pack()
                name_lbl = tk.Label(seat_btn, text=student_name if student_name != f"{seat_num}號" else "--", fg=self.clr_accent, bg=self.clr_card, font=("Microsoft JhengHei", 13, "bold"))
                name_lbl.pack(pady=5)
                
                def make_click_handler(sn):
                    def handler(e):
                        new_name = simpledialog.askstring("修改座位", f"請輸入座位 {sn} 的學生姓名：")
                        if new_name:
                            self.seating_chart[str(sn)] = new_name
                            self.save_seating()
                            self.show_seating_chart()
                    return handler
                
                seat_btn.bind("<Button-1>", make_click_handler(seat_num))
                for child in seat_btn.winfo_children():
                    child.bind("<Button-1>", make_click_handler(seat_num))

        # 底部按鈕
        btn_f = tk.Frame(self.main_container, bg=self.clr_bg)
        btn_f.pack(pady=20)
        
        def reset_seating():
            if messagebox.askyesno("確認", "確定要清空所有座位設定嗎？"):
                self.seating_chart = {}
                self.save_seating()
                self.show_seating_chart()
        
        self.create_round_button(btn_f, text="🔄 重置座位", command=reset_seating, variant="danger", size="m", width=150).pack(side="left", padx=10)
        self.create_round_button(btn_f, text="⬅️ 返回", command=self.show_sch, variant="secondary", size="m", width=120).pack(side="left", padx=10)

    def save_seating(self):
        try:
            with open(self.seating_file, "w", encoding="utf-8") as f:
                json.dump(self.seating_chart, f, indent=4, ensure_ascii=False)
        except: pass

    def show_class_goals(self):
        """顯示並管理班級目標"""
        self.clear_main()
        tk.Label(self.main_container, text="🎯 班級目標追蹤", fg=self.clr_accent, bg=self.clr_bg, font=("Microsoft JhengHei", 24, "bold")).pack(pady=(20, 10))

        # 目標列表
        list_wrap = tk.Frame(self.main_container, bg=self.clr_bg)
        list_wrap.pack(fill="both", expand=True, padx=40, pady=10)

        canvas = tk.Canvas(list_wrap, bg=self.clr_bg, highlightthickness=0)
        scroll = ttk.Scrollbar(list_wrap, orient="vertical", command=canvas.yview)
        inner = tk.Frame(canvas, bg=self.clr_bg)
        canvas_window = canvas.create_window((0, 0), window=inner, anchor="nw")
        canvas.configure(yscrollcommand=scroll.set)

        canvas.pack(side="left", fill="both", expand=True)
        scroll.pack(side="right", fill="y")

        def update_canvas(_e=None):
            canvas.configure(scrollregion=canvas.bbox("all"))
            try:
                canvas.itemconfigure(canvas_window, width=canvas.winfo_width())
            except: pass

        inner.bind("<Configure>", update_canvas)
        canvas.bind("<Configure>", update_canvas)

        for idx, goal in enumerate(self.goals):
            goal_f = tk.Frame(inner, bg=self.clr_card, padx=20, pady=15, highlightthickness=1, highlightbackground="#334155")
            goal_f.pack(fill="x", pady=5)

            status_icon = "✅" if goal.get("completed", False) else "⏳"
            tk.Label(goal_f, text=f"{status_icon} {goal['name']}", fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 14, "bold")).pack(anchor="w")
            tk.Label(goal_f, text=goal.get('description', ''), fg="#94a3b8", bg=self.clr_card, font=("Microsoft JhengHei", 11), wraplength=600).pack(anchor="w", pady=5)

            btn_row = tk.Frame(goal_f, bg=self.clr_card)
            btn_row.pack(fill="x", pady=(10, 0))

            def toggle_status(i):
                self.goals[i]['completed'] = not self.goals[i].get('completed', False)
                self.save_goals()
                self.show_class_goals()

            def delete_goal(i):
                if messagebox.askyesno("確認", "確定要刪除此目標嗎？"):
                    del self.goals[i]
                    self.save_goals()
                    self.show_class_goals()

            status_text = "標記未完成" if goal.get("completed", False) else "標記已完成"
            self.create_round_button(btn_row, text=status_text, command=lambda i=idx: toggle_status(i), variant="success" if not goal.get("completed") else "secondary", size="s", width=130).pack(side="left", padx=5)
            self.create_round_button(btn_row, text="🗑️ 刪除", command=lambda i=idx: delete_goal(i), variant="danger", size="s", width=100).pack(side="left", padx=5)

        # 底部操作
        def add_goal():
            add_win = tk.Toplevel(self.root)
            add_win.title("新增目標")
            add_win.geometry("500x300")
            add_win.configure(bg=self.clr_bg)
            add_win.transient(self.root)
            add_win.grab_set()

            tk.Label(add_win, text="🎯 新增班級目標", fg=self.clr_accent, bg=self.clr_bg, font=("Microsoft JhengHei", 18, "bold")).pack(pady=20)

            form_f = tk.Frame(add_win, bg=self.clr_card, padx=30, pady=20)
            form_f.pack(fill="both", expand=True, padx=20, pady=10)

            tk.Label(form_f, text="目標名稱", fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 11)).pack(anchor="w", pady=(0, 5))
            name_ent = tk.Entry(form_f, bg="#0f172a", fg="white", font=("Microsoft JhengHei", 12), insertbackground="white")
            name_ent.pack(fill="x", pady=(0, 15))

            tk.Label(form_f, text="目標描述", fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 11)).pack(anchor="w", pady=(0, 5))
            desc_ent = tk.Entry(form_f, bg="#0f172a", fg="white", font=("Microsoft JhengHei", 12), insertbackground="white")
            desc_ent.pack(fill="x", pady=(0, 15))

            def save_new():
                name = name_ent.get().strip()
                desc = desc_ent.get().strip()
                if not name:
                    messagebox.showwarning("提示", "請輸入目標名稱")
                    return
                self.goals.append({"name": name, "description": desc, "completed": False})
                self.save_goals()
                add_win.destroy()
                self.show_class_goals()

            btn_f = tk.Frame(add_win, bg=self.clr_bg)
            btn_f.pack(pady=10)
            self.create_round_button(btn_f, text="✅ 確認新增", command=save_new, variant="success", size="m", width=150).pack(side="left", padx=10)
            self.create_round_button(btn_f, text="❌ 取消", command=add_win.destroy, variant="secondary", size="m", width=150).pack(side="left", padx=10)

        bottom_f = tk.Frame(self.main_container, bg=self.clr_bg)
        bottom_f.pack(pady=20)
        self.create_round_button(bottom_f, text="➕ 新增目標", command=add_goal, variant="success", size="l", width=180).pack(side="left", padx=10)
        self.create_round_button(bottom_f, text="⬅️ 返回", command=self.show_sch, variant="secondary", size="m", width=120).pack(side="left", padx=10)

    def save_goals(self):
        try:
            with open(self.goals_file, "w", encoding="utf-8") as f:
                json.dump(self.goals, f, indent=4, ensure_ascii=False)
        except: pass

    def show_quick_reminder(self):
        """快速提醒功能"""
        self.clear_main()
        tk.Label(self.main_container, text="🔔 快速提醒", fg=self.clr_accent, bg=self.clr_bg, font=("Microsoft JhengHei", 24, "bold")).pack(pady=(20, 10))

        # 預設提醒模板
        reminders = [
            "請保持安靜，專心上課！",
            "記得交作業！",
            "下課記得去廁所！",
            "準備下一節課的課本！",
            "整理桌面，保持整潔！",
            "注意聽講，做好筆記！"
        ]

        tk.Label(self.main_container, text="快速提醒範本（點擊立即播報）", fg="white", bg=self.clr_bg, font=("Microsoft JhengHei", 14)).pack(pady=10)

        btn_grid = tk.Frame(self.main_container, bg=self.clr_bg)
        btn_grid.pack(pady=20)

        for i, msg in enumerate(reminders):
            btn = self.create_round_button(
                btn_grid,
                text=msg,
                command=lambda m=msg: self.speak(m),
                variant="primary",
                size="l",
                width=280
            )
            btn.grid(row=i//2, column=i%2, padx=10, pady=10)

        # 自訂提醒
        custom_f = tk.Frame(self.main_container, bg=self.clr_card, padx=30, pady=20)
        custom_f.pack(fill="x", padx=40, pady=20)

        tk.Label(custom_f, text="自訂提醒內容", fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 13, "bold")).pack(anchor="w", pady=(0, 10))
        custom_ent = tk.Entry(custom_f, bg="#0f172a", fg="white", font=("Microsoft JhengHei", 14), insertbackground="white")
        custom_ent.pack(fill="x", pady=(0, 15))

        def speak_custom():
            msg = custom_ent.get().strip()
            if msg:
                self.speak(msg)
                custom_ent.delete(0, "end")

        self.create_round_button(custom_f, text="📢 播報自訂內容", command=speak_custom, variant="success", size="l", width=200).pack()

        self.create_round_button(self.main_container, text="⬅️ 返回", command=self.show_sch, variant="secondary", size="m", width=120).pack(pady=20)

    def show_quick_links(self):
        """常用連結管理"""
        self.clear_main()
        tk.Label(self.main_container, text="📚 常用連結庫", fg=self.clr_accent, bg=self.clr_bg, font=("Microsoft JhengHei", 24, "bold")).pack(pady=(20, 10))

        # 連結列表
        list_f = tk.Frame(self.main_container, bg=self.clr_bg)
        list_f.pack(fill="both", expand=True, padx=40, pady=10)

        for idx, link in enumerate(self.links):
            link_f = tk.Frame(list_f, bg=self.clr_card, padx=20, pady=12, highlightthickness=1, highlightbackground="#334155")
            link_f.pack(fill="x", pady=5)

            left_f = tk.Frame(link_f, bg=self.clr_card)
            left_f.pack(side="left", fill="both", expand=True)

            tk.Label(left_f, text=link['name'], fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 13, "bold")).pack(anchor="w")
            tk.Label(left_f, text=link['url'], fg="#64748b", bg=self.clr_card, font=("Consolas", 10)).pack(anchor="w")

            btn_f = tk.Frame(link_f, bg=self.clr_card)
            btn_f.pack(side="right")

            def open_link(url):
                import webbrowser
                webbrowser.open(url)

            def delete_link(i):
                if messagebox.askyesno("確認", "確定要刪除此連結嗎？"):
                    del self.links[i]
                    self.save_links()
                    self.show_quick_links()

            self.create_round_button(btn_f, text="🌐 開啟", command=lambda u=link['url']: open_link(u), variant="primary", size="s", width=100).pack(side="left", padx=5)
            self.create_round_button(btn_f, text="🗑️", command=lambda i=idx: delete_link(i), variant="danger", size="s", width=50).pack(side="left", padx=5)

        # 新增連結
        def add_link():
            add_win = tk.Toplevel(self.root)
            add_win.title("新增連結")
            add_win.geometry("500x280")
            add_win.configure(bg=self.clr_bg)
            add_win.transient(self.root)
            add_win.grab_set()

            tk.Label(add_win, text="📚 新增常用連結", fg=self.clr_accent, bg=self.clr_bg, font=("Microsoft JhengHei", 18, "bold")).pack(pady=20)

            form_f = tk.Frame(add_win, bg=self.clr_card, padx=30, pady=20)
            form_f.pack(fill="both", expand=True, padx=20, pady=10)

            tk.Label(form_f, text="連結名稱", fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 11)).pack(anchor="w", pady=(0, 5))
            name_ent = tk.Entry(form_f, bg="#0f172a", fg="white", font=("Microsoft JhengHei", 12), insertbackground="white")
            name_ent.pack(fill="x", pady=(0, 15))

            tk.Label(form_f, text="網址 (https://...)", fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 11)).pack(anchor="w", pady=(0, 5))
            url_ent = tk.Entry(form_f, bg="#0f172a", fg="white", font=("Consolas", 12), insertbackground="white")
            url_ent.pack(fill="x", pady=(0, 15))

            def save_new():
                name = name_ent.get().strip()
                url = url_ent.get().strip()
                if not name or not url:
                    messagebox.showwarning("提示", "請填寫完整資訊")
                    return
                self.links.append({"name": name, "url": url})
                self.save_links()
                add_win.destroy()
                self.show_quick_links()

            btn_f = tk.Frame(add_win, bg=self.clr_bg)
            btn_f.pack(pady=10)
            self.create_round_button(btn_f, text="✅ 確認新增", command=save_new, variant="success", size="m", width=150).pack(side="left", padx=10)
            self.create_round_button(btn_f, text="❌ 取消", command=add_win.destroy, variant="secondary", size="m", width=150).pack(side="left", padx=10)

        bottom_f = tk.Frame(self.main_container, bg=self.clr_bg)
        bottom_f.pack(pady=20)
        self.create_round_button(bottom_f, text="➕ 新增連結", command=add_link, variant="success", size="l", width=180).pack(side="left", padx=10)
        self.create_round_button(bottom_f, text="⬅️ 返回", command=self.show_sch, variant="secondary", size="m", width=120).pack(side="left", padx=10)

    def save_links(self):
        try:
            with open(self.links_file, "w", encoding="utf-8") as f:
                json.dump(self.links, f, indent=4, ensure_ascii=False)
        except: pass

    def show_calendar(self):
        """顯示並管理行事曆事件"""
        self.clear_main()
        tk.Label(self.main_container, text="📆 行事曆管理中心", fg=self.clr_accent, bg=self.clr_bg, font=("Microsoft JhengHei", 24, "bold")).pack(pady=(20, 10))
        
        # 頂部統計區
        stats_f = tk.Frame(self.main_container, bg=self.clr_card, padx=20, pady=15, highlightthickness=1, highlightbackground="#334155")
        stats_f.pack(fill="x", padx=40, pady=(0, 20))
        
        now = datetime.now()
        today_events = [e for e in self.events if e['date'] == now.strftime("%Y-%m-%d")]
        upcoming_7days = [e for e in self.events if 0 <= (datetime.strptime(e['date'], "%Y-%m-%d") - now).days <= 7]
        
        tk.Label(stats_f, text=f"📌 今日事件：{len(today_events)} 項", fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 12)).pack(side="left", padx=20)
        tk.Label(stats_f, text=f"📅 未來 7 天：{len(upcoming_7days)} 項", fg=self.clr_accent, bg=self.clr_card, font=("Microsoft JhengHei", 12)).pack(side="left", padx=20)
        tk.Label(stats_f, text=f"📚 總事件數：{len(self.events)} 項", fg="#94a3b8", bg=self.clr_card, font=("Microsoft JhengHei", 12)).pack(side="left", padx=20)
        
        # 事件列表區（可捲動）
        list_wrap = tk.Frame(self.main_container, bg=self.clr_bg)
        list_wrap.pack(fill="both", expand=True, padx=40)
        
        canvas = tk.Canvas(list_wrap, bg=self.clr_bg, highlightthickness=0)
        scroll = ttk.Scrollbar(list_wrap, orient="vertical", command=canvas.yview)
        inner = tk.Frame(canvas, bg=self.clr_bg)
        canvas_window = canvas.create_window((0, 0), window=inner, anchor="nw")
        canvas.configure(yscrollcommand=scroll.set)
        
        canvas.pack(side="left", fill="both", expand=True)
        scroll.pack(side="right", fill="y")
        
        def update_canvas_region(_e=None):
            canvas.configure(scrollregion=canvas.bbox("all"))
            try:
                canvas.itemconfigure(canvas_window, width=canvas.winfo_width())
            except:
                pass
        
        inner.bind("<Configure>", update_canvas_region)
        canvas.bind("<Configure>", update_canvas_region)
        
        # 依日期排序顯示事件
        sorted_events = sorted(self.events, key=lambda x: x['date'])
        
        for idx, event in enumerate(sorted_events):
            event_date = datetime.strptime(event['date'], "%Y-%m-%d")
            days_diff = (event_date - now).days
            
            # 顏色標記
            if days_diff < 0:
                bg_color = "#1e293b"  # 已過期
                status_text = "已過期"
                status_color = "#64748b"
            elif days_diff == 0:
                bg_color = "#1e3a1e"  # 今天（綠色調）
                status_text = "今天"
                status_color = self.clr_active
            elif days_diff <= 3:
                bg_color = "#3a2e1e"  # 即將到來（橘色調）
                status_text = f"{days_diff} 天後"
                status_color = self.clr_warn
            else:
                bg_color = self.clr_card
                status_text = f"{days_diff} 天後"
                status_color = "#94a3b8"
            
            event_f = tk.Frame(inner, bg=bg_color, padx=15, pady=12, highlightthickness=1, highlightbackground="#334155")
            event_f.pack(fill="x", pady=3)
            
            # 左側：日期與類別
            left_f = tk.Frame(event_f, bg=bg_color)
            left_f.pack(side="left", fill="y")
            
            category_icon = {"考試": "📚", "作業": "📝", "活動": "📌"}.get(event.get('category', ''), "📌")
            tk.Label(left_f, text=event['date'], fg=self.clr_accent, bg=bg_color, font=("Consolas", 11, "bold")).pack(anchor="w")
            tk.Label(left_f, text=f"{category_icon} {event.get('category', '其他')}", fg="#94a3b8", bg=bg_color, font=("Microsoft JhengHei", 9)).pack(anchor="w")
            
            # 中間：事件名稱與狀態
            mid_f = tk.Frame(event_f, bg=bg_color)
            mid_f.pack(side="left", fill="both", expand=True, padx=20)
            
            tk.Label(mid_f, text=event['name'], fg="white", bg=bg_color, font=("Microsoft JhengHei", 13, "bold"), anchor="w").pack(anchor="w")
            tk.Label(mid_f, text=status_text, fg=status_color, bg=bg_color, font=("Microsoft JhengHei", 10, "bold")).pack(anchor="w")
            
            # 右側：操作按鈕
            btn_f = tk.Frame(event_f, bg=bg_color)
            btn_f.pack(side="right")
            
            self.create_round_button(
                btn_f,
                text="🗑️",
                command=lambda i=idx: self.delete_event(i),
                variant="danger",
                size="s",
                width=50
            ).pack(side="left", padx=3)
        
        # 底部操作區
        bottom_f = tk.Frame(self.main_container, bg=self.clr_bg, pady=15)
        bottom_f.pack(fill="x", padx=40)
        
        def add_new_event():
            add_win = tk.Toplevel(self.root)
            add_win.title("新增事件")
            add_win.geometry("500x350")
            add_win.configure(bg=self.clr_bg)
            add_win.transient(self.root)
            add_win.grab_set()
            
            tk.Label(add_win, text="📆 新增行事曆事件", fg=self.clr_accent, bg=self.clr_bg, font=("Microsoft JhengHei", 18, "bold")).pack(pady=20)
            
            form_f = tk.Frame(add_win, bg=self.clr_card, padx=30, pady=20)
            form_f.pack(fill="both", expand=True, padx=20, pady=10)
            
            tk.Label(form_f, text="日期 (格式：2026-03-15)", fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 11)).pack(anchor="w", pady=(0, 5))
            date_ent = tk.Entry(form_f, bg="#0f172a", fg="white", font=("Arial", 12), insertbackground="white")
            date_ent.pack(fill="x", pady=(0, 15))
            date_ent.insert(0, datetime.now().strftime("%Y-%m-%d"))
            
            tk.Label(form_f, text="事件名稱", fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 11)).pack(anchor="w", pady=(0, 5))
            name_ent = tk.Entry(form_f, bg="#0f172a", fg="white", font=("Microsoft JhengHei", 12), insertbackground="white")
            name_ent.pack(fill="x", pady=(0, 15))
            
            tk.Label(form_f, text="類別", fg="white", bg=self.clr_card, font=("Microsoft JhengHei", 11)).pack(anchor="w", pady=(0, 5))
            cat_var = tk.StringVar(value="活動")
            cat_f = tk.Frame(form_f, bg=self.clr_card)
            cat_f.pack(anchor="w", pady=(0, 15))
            for cat in ["考試", "作業", "活動"]:
                tk.Radiobutton(cat_f, text=cat, variable=cat_var, value=cat, bg=self.clr_card, fg="white", selectcolor="#1e293b", font=("Microsoft JhengHei", 10)).pack(side="left", padx=10)
            
            def save_new():
                date_str = date_ent.get().strip()
                name_str = name_ent.get().strip()
                
                if not date_str or not name_str:
                    messagebox.showwarning("提示", "請填寫完整資訊")
                    return
                
                try:
                    datetime.strptime(date_str, "%Y-%m-%d")
                except:
                    messagebox.showerror("錯誤", "日期格式錯誤，請使用 YYYY-MM-DD")
                    return
                
                self.events.append({
                    "date": date_str,
                    "name": name_str,
                    "category": cat_var.get()
                })
                self.save_events()
                add_win.destroy()
                self.show_calendar()
                self.speak("事件已新增")
            
            btn_f = tk.Frame(add_win, bg=self.clr_bg)
            btn_f.pack(pady=10)
            self.create_round_button(btn_f, text="✅ 確認新增", command=save_new, variant="success", size="m", width=150).pack(side="left", padx=10)
            self.create_round_button(btn_f, text="❌ 取消", command=add_win.destroy, variant="secondary", size="m", width=150).pack(side="left", padx=10)
        
        def clear_past_events():
            if not messagebox.askyesno("確認", "確定要清除所有已過期事件嗎？"):
                return
            now = datetime.now()
            self.events = [e for e in self.events if datetime.strptime(e['date'], "%Y-%m-%d") >= now.replace(hour=0, minute=0, second=0, microsecond=0)]
            self.save_events()
            self.show_calendar()
            self.speak("已清除過期事件")
        
        self.create_round_button(bottom_f, text="➕ 新增事件", command=add_new_event, variant="success", size="l", width=180).pack(side="left", padx=10)
        self.create_round_button(bottom_f, text="🗑️ 清除過期事件", command=clear_past_events, variant="danger", size="m", width=180).pack(side="left", padx=10)
        self.create_round_button(bottom_f, text="⬅️ 返回課表", command=self.show_sch, variant="secondary", size="m", width=160).pack(side="left", padx=10)

    def delete_event(self, index):
        """刪除指定事件"""
        try:
            event = self.events[index]
            if messagebox.askyesno("確認刪除", f"確定要刪除事件：\n{event['name']} ({event['date']})？"):
                del self.events[index]
                self.save_events()
                self.show_calendar()
                self.speak("事件已刪除")
        except:
            pass

    def save_events(self):
        """儲存事件到檔案"""
        try:
            with open(self.events_file, "w", encoding="utf-8") as f:
                json.dump(self.events, f, indent=4, ensure_ascii=False)
        except:
            pass

    def clear_main(self):
        for w in self.main_container.winfo_children(): w.destroy()
        self.canvas.yview_moveto(0)
        self.current_view = None
        self.schedule_grid = None
        self.cell_widgets = {}
        self.last_active_cell = None
        self.last_upcoming_cell = None
        self.schedule_header_labels = []
        self.schedule_main_labels = []
        self.schedule_sub_labels = []

if __name__ == "__main__":
    try:
        root = tk.Tk()
        app = SmartClassroomTerminal(root)
        root.mainloop()
    except Exception as e:
        fallback_dir = os.path.join(os.environ.get('LOCALAPPDATA', os.path.expanduser("~")), "803_Smart_Classroom")
        try:
            os.makedirs(fallback_dir, exist_ok=True)
            fallback_log = os.path.join(fallback_dir, "startup_error.log")
            with open(fallback_log, "a", encoding="utf-8") as f:
                f.write(f"\n[{datetime.now().strftime('%Y-%m-%d %H:%M:%S')}] Startup exception\n")
                f.write(traceback.format_exc())
                f.write("\n" + ("-" * 60) + "\n")
            messagebox.showerror("啟動失敗", f"程式啟動失敗，錯誤已記錄到:\n{fallback_log}\n\n{e}")
        except:
            raise
