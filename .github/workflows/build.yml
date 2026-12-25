# -*- coding: utf-8 -*-
"""
Multi Browser Tool
------------------
Left side : command panel (URL, browser count, steps, TXT file, Run / Stop / Log)
Right side: browsers (Chromium engine) running INSIDE this window, in a grid.

Every browser job uses a brand-new, off-the-record session (no cookies/data kept).
"""
import sys
import os
import json
import time
import random
import math
from collections import deque
from datetime import datetime
from pathlib import Path
import shutil

# Make sites prefer English regardless of VPN country
os.environ.setdefault("QTWEBENGINE_CHROMIUM_FLAGS", "--lang=en-US")

from PyQt6.QtCore import Qt, QTimer, QUrl
from PyQt6.QtGui import QColor, QBrush
from PyQt6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout, QGridLayout,
    QLabel, QLineEdit, QSpinBox, QPushButton, QComboBox, QGroupBox, QScrollArea,
    QSplitter, QFileDialog, QMessageBox, QDialog, QTableWidget, QTableWidgetItem,
    QHeaderView, QFrame, QAbstractItemView,
)
from PyQt6.QtWebEngineWidgets import QWebEngineView
from PyQt6.QtWebEngineCore import QWebEnginePage, QWebEngineProfile

if getattr(sys, "frozen", False):
    BASE = Path(sys.executable).parent
else:
    BASE = Path(__file__).resolve().parent
SETTINGS_FILE = BASE / "settings.json"
LOG_FILE = BASE / "log.txt"

DEFAULT_COOKIE_TEXTS = (
    "accept all cookies, allow all cookies, accept all, allow all, "
    "all cookies accept, accept cookies, allow cookies, cookies accept, accept & close"
)

# colours
C_RUN = "#3b82f6"
C_OK = "#22c55e"
C_FAIL = "#ef4444"
C_STOP = "#f59e0b"
C_IDLE = "#9ca3af"


class JobFail(Exception):
    pass


class JobStop(Exception):
    pass


# --------------------------------------------------------------------------
# JavaScript helpers injected into the pages
# --------------------------------------------------------------------------
PRE = r"""
(function(){
if (window.__fc) return;
var fc = window.__fc = {};
fc.norm = function(s){ return (s||'').toString().toLowerCase().replace(/\s+/g,' ').trim(); };
fc.vis = function(e){
  try{
    var r=e.getBoundingClientRect(); var s=getComputedStyle(e);
    return r.width>1 && r.height>1 && s.visibility!=='hidden' && s.display!=='none';
  }catch(x){ return false; }
};
fc.isCE = function(e){ return e.isContentEditable && e.tagName!=='INPUT' && e.tagName!=='TEXTAREA'; };
fc.val = function(e){ return fc.isCE(e) ? e.textContent : (e.value||''); };
fc.cursor = function(x,y){
  var c=document.getElementById('__fc_cursor');
  if(!c){
    c=document.createElement('div'); c.id='__fc_cursor';
    c.style.cssText='position:fixed;left:30px;top:30px;width:22px;height:22px;z-index:2147483647;pointer-events:none;transition:left .7s ease-in-out, top .7s ease-in-out;';
    c.innerHTML='<svg width="22" height="22" viewBox="0 0 22 22"><path d="M2 2 L2 17 L6 13 L9 20 L12 19 L9 12 L15 12 Z" fill="#fff" stroke="#000" stroke-width="1.5"/></svg>';
    (document.body||document.documentElement).appendChild(c);
    void c.offsetWidth;
  }
  c.style.left=x+'px'; c.style.top=y+'px';
};
fc.find = function(kind, target){
  var raw=target, t=fc.norm(target), i, e, list;
  if (raw.indexOf('css:')===0){
    e=null; try{ e=document.querySelector(raw.slice(4).trim()); }catch(x){}
    return (e && fc.vis(e)) ? e : null;
  }
  if (kind==='input'){
    list=document.querySelectorAll('textarea, input, [contenteditable=""], [contenteditable="true"]');
    for(i=0;i<list.length;i++){
      e=list[i];
      var ty=(e.getAttribute('type')||'text').toLowerCase();
      if (e.tagName==='INPUT' && ['hidden','checkbox','radio','submit','button','image','file','reset'].indexOf(ty)>=0) continue;
      if(!fc.vis(e) || e.disabled || e.readOnly) continue;
      if(t==='*') return e;
      var lab=''; try{ if(e.labels){ for(var j=0;j<e.labels.length;j++) lab+=' '+e.labels[j].innerText; } }catch(x){}
      var hay=fc.norm([e.placeholder,e.name,e.id,e.getAttribute('aria-label'),e.title,lab].join(' '));
      if(hay.indexOf(t)>=0) return e;
    }
    return null;
  }
  if (kind==='text'){
    var best=null, bestLen=1e9;
    list=document.querySelectorAll('a, button, span, div, p, li, label, td, th, h1, h2, h3, h4, h5, h6, strong, b, em, [role=button], [role=link], [onclick]');
    for(i=0;i<list.length;i++){
      e=list[i];
      if(!fc.vis(e)) continue;
      var txt=fc.norm(e.innerText||e.textContent||e.value||e.getAttribute('aria-label')||e.title);
      if(!txt || txt.length>120) continue;
      if(txt===t) return e;
      if(txt.indexOf(t)>=0 && txt.length<bestLen){ best=e; bestLen=txt.length; }
    }
    return best;
  }
  var best=null, bestLen=1e9;
  list=document.querySelectorAll('button, a, input[type=submit], input[type=button], [role=button], [onclick]');
  for(i=0;i<list.length;i++){
    e=list[i];
    if(!fc.vis(e)) continue;
    var txt=fc.norm(e.innerText||e.value||e.getAttribute('aria-label')||e.title);
    if(!txt) continue;
    if(txt===t) return e;
    if(txt.indexOf(t)>=0 && txt.length<bestLen){ best=e; bestLen=txt.length; }
  }
  return best;
};
fc.prepare = function(kind, target){
  var e=fc.find(kind,target);
  if(!e) return null;
  try{ e.scrollIntoView({block:'center',behavior:'instant'}); }catch(x){ e.scrollIntoView(); }
  var r=e.getBoundingClientRect();
  var x=r.left+r.width*0.5, y=r.top+r.height*0.5;
  fc.cursor(x,y);
  window.__fcEl=e;
  return {x:x,y:y};
};
fc.setVal = function(e, v, d){
  if(fc.isCE(e)){ e.textContent=v; }
  else{
    var pr=Object.getPrototypeOf(e); var ds=Object.getOwnPropertyDescriptor(pr,'value');
    if(ds && ds.set) ds.set.call(e,v); else e.value=v;
  }
  try{
    e.dispatchEvent(new InputEvent('input',{bubbles:true,inputType:d?'insertText':'deleteContent',data:d||null}));
  }catch(x){
    e.dispatchEvent(new Event('input',{bubbles:true}));
  }
};
fc.focusClear = function(){
  var e=window.__fcEl; if(!e) return false;
  e.focus(); fc.setVal(e,'',null); return true;
};
fc.typeChar = function(ch){
  var e=window.__fcEl; if(!e) return false;
  e.focus();
  var kd=function(n){ e.dispatchEvent(new KeyboardEvent(n,{key:ch,bubbles:true,cancelable:true})); };
  kd('keydown'); kd('keypress');
  fc.setVal(e, fc.val(e)+ch, ch);
  kd('keyup');
  return true;
};
fc.check = function(t){ var e=window.__fcEl; return !!e && fc.val(e)===t; };
fc.fill = function(t){ var e=window.__fcEl; if(!e) return false; fc.setVal(e,t,t); return true; };
fc.finish = function(){
  var e=window.__fcEl;
  if(e){ e.dispatchEvent(new Event('change',{bubbles:true})); }
  return true;
};
fc.clickIt = function(){
  var e=window.__fcEl; if(!e) return false;
  try{ e.focus(); }catch(x){}
  e.click(); return true;
};
fc.cookies = function(phrases){
  var list=document.querySelectorAll('button, a, input[type=button], input[type=submit], [role=button], div[onclick], span[onclick]');
  var cand=null, candLen=1e9, i, k;
  for(i=0;i<list.length;i++){
    var e=list[i];
    if(!fc.vis(e)) continue;
    var txt=fc.norm(e.innerText||e.value||e.getAttribute('aria-label'));
    if(!txt || txt.length>60) continue;
    for(k=0;k<phrases.length;k++){
      var p=phrases[k]; if(!p) continue;
      if(txt===p || txt.indexOf(p)>=0){
        if(txt.length<candLen){ cand=e; candLen=txt.length; }
        break;
      }
    }
  }
  if(cand){ var name=fc.norm(cand.innerText||cand.value)||'clicked'; cand.click(); return name; }
  return '';
};
fc.hasText = function(arr){
  var s=((document.body && document.body.innerText)||'')+' '+document.title;
  s=s.toLowerCase();
  for(var i=0;i<arr.length;i++){ if(arr[i] && s.indexOf(arr[i])>=0) return arr[i]; }
  return '';
};
})();
"""


def js(expr):
    return PRE + "\n" + expr


# --------------------------------------------------------------------------
# helpers
# --------------------------------------------------------------------------
def now():
    return datetime.now().strftime("%H:%M:%S")


def read_lines(path):
    txt = Path(path).read_text(encoding="utf-8-sig", errors="replace")
    return [l.strip() for l in txt.splitlines() if l.strip()]


def split_list(text, seps=(",", "\n")):
    for s in seps[1:]:
        text = text.replace(s, seps[0])
    return [p.strip().lower() for p in text.split(seps[0]) if p.strip()]


# --------------------------------------------------------------------------
# Web page with new-window handling
# --------------------------------------------------------------------------
class Page(QWebEnginePage):
    def createWindow(self, _type):
        tmp = QWebEnginePage(self.profile(), self)

        def go(u, t=tmp):
            if u.isEmpty() or u.toString() == "about:blank":
                return
            self.load(u)
            t.deleteLater()

        tmp.urlChanged.connect(go)
        return tmp

    def javaScriptConsoleMessage(self, level, message, line, source):
        pass


# --------------------------------------------------------------------------
# One browser cell (one "thread")
# --------------------------------------------------------------------------
class BrowserCell(QFrame):
    def __init__(self, mgr, index):
        super().__init__()
        self.setObjectName("cell")
        self.mgr = mgr
        self.index = index
        self.running = False
        self.tok = 0
        self.gen = None
        self.view = None
        self.page = None
        self.profile = None
        self.loading = False
        self.last_ok = True
        self.waiting_load = False
        self.last_progress = time.time()
        self.job_line = None
        self.job_no = 0
        self.row = -1
        self.consumed = False
        self.page_no = 0

        lay = QVBoxLayout(self)
        lay.setContentsMargins(4, 4, 4, 4)
        self.title = QLabel("Thread %d - idle" % index)
        self.title.setStyleSheet("font-weight:bold;")
        lay.addWidget(self.title)
        self.body = QVBoxLayout()
        lay.addLayout(self.body, 1)
        self.placeholder = QLabel("")
        self.placeholder.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self.placeholder.setStyleSheet("color:#6b7280;")
        self.body.addWidget(self.placeholder, 1)
        self.setMinimumSize(340, 280)
        self.set_color(C_IDLE)

        self.watch = QTimer(self)
        self.watch.setInterval(1000)
        self.watch.timeout.connect(self._watchdog)
        self.watch.start()

    # ---- ui helpers
    def set_color(self, color):
        self.setStyleSheet("QFrame#cell{border:3px solid %s;border-radius:4px;}" % color)

    def set_state(self, text):
        self.title.setText("Thread %d - %s" % (self.index, text))

    # ---- session
    def new_session(self):
        cfg = self.mgr.cfg
        self.profile = QWebEngineProfile(self)  # off-the-record: nothing is saved
        self.profile.setPersistentCookiesPolicy(
            QWebEngineProfile.PersistentCookiesPolicy.NoPersistentCookies)
        self.profile.setHttpAcceptLanguage("en-US,en;q=0.9")
        ua_list = cfg.get("ua_list") or []
        if ua_list:
            ua = random.choice(ua_list)
            self.profile.setHttpUserAgent(ua)
        self.page = Page(self.profile, self)
        self.page.setAudioMuted(True)
        self.view = QWebEngineView(self)
        self.view.setPage(self.page)
        self.placeholder.hide()
        self.body.addWidget(self.view, 1)
        self.page.loadStarted.connect(self._on_load_started)
        self.page.loadFinished.connect(self._on_load_finished)
        self.page.loadProgress.connect(self._on_progress)

    def teardown(self, text=""):
        if self.view is not None:
            v, p, pr = self.view, self.page, self.profile
            self.view = self.page = self.profile = None
            try:
                v.stop()
            except Exception:
                pass
            self.body.removeWidget(v)
            v.hide()
            p.destroyed.connect(pr.deleteLater)
            v.deleteLater()
            p.deleteLater()
        self.placeholder.setText(text)
        self.placeholder.show()

    # ---- load tracking
    def _on_load_started(self):
        self.loading = True
        self.last_progress = time.time()

    def _on_progress(self, _p):
        self.last_progress = time.time()

    def _on_load_finished(self, ok):
        self.loading = False
        self.last_ok = bool(ok)
        self.last_progress = time.time()
        if self.waiting_load:
            self.waiting_load = False
            self._drive(self.last_ok, self.tok)

    def _load_timeout(self, tok):
        if tok == self.tok and self.waiting_load:
            self.waiting_load = False
            self._drive(False, tok)

    # ---- job control
    def start_job(self, line, job_no):
        self.cfg = self.mgr.cfg
        self.job_line = line
        self.job_no = job_no
        self.consumed = False
        self.page_no = 0
        self.tok += 1
        self.running = True
        self.waiting_load = False
        self.last_progress = time.time()
        self.row = self.mgr.log_dlg.add_row(self.index, job_no, line)
        self.set_color(C_RUN)
        self.set_state("job %d - starting" % job_no)
        self.new_session()
        self.loading = True
        self.last_ok = True
        self.view.load(QUrl(self.cfg["url"]))
        self.gen = self.flow()
        QTimer.singleShot(0, lambda t=self.tok: self._drive(None, t))

    def abort(self, msg):
        if not self.running:
            return
        self._finish("stop", msg, color=C_STOP, notify=False)

    def _finish(self, status, msg, color=None, notify=True):
        self.running = False
        self.waiting_load = False
        self.tok += 1
        self.gen = None
        if color is None:
            color = {"ok": C_OK, "fail": C_FAIL, "stop": C_STOP}.get(status, C_IDLE)
        self.set_color(color)
        self.set_state("%s: %s" % ({"ok": "DONE", "fail": "FAILED", "stop": "STOPPED"}[status], msg))
        self.teardown(msg)
        self.mgr.log_dlg.update_row(self.row, page="%d/%d" % (self.page_no, len(self.cfg["steps"])),
                                    status={"ok": "Success", "fail": "Failed", "stop": "Stopped"}[status],
                                    details=msg, color=color)
        self.mgr.file_log("Thread %d job %d [%s] page %d: %s | %s" % (
            self.index, self.job_no, status, self.page_no, msg, self.job_line or ""))
        if notify:
            self.mgr.cell_finished(self, status)

    def _watchdog(self):
        if self.running and (time.time() - self.last_progress) > self.mgr.cfg.get("stuck", 45):
            self._finish("fail", "stuck for more than %ds" % self.mgr.cfg.get("stuck", 45))

    # ---- generator driver
    def _drive(self, value=None, tok=None):
        if tok is not None and tok != self.tok:
            return
        if not self.running or self.gen is None:
            return
        self.last_progress = time.time()
        try:
            req = self.gen.send(value)
        except StopIteration:
            self._finish("ok", "completed")
            return
        except JobStop as e:
            self._finish("stop", str(e), color=C_STOP)
            return
        except JobFail as e:
            self._finish("fail", str(e))
            return
        except Exception as e:  # unexpected
            self._finish("fail", "error: %s" % e)
            return
        t = self.tok
        kind = req[0]
        if kind == "sleep":
            QTimer.singleShot(int(req[1]), lambda: self._drive(None, t))
        elif kind == "js":
            if self.page is None:
                return
            self.page.runJavaScript(req[1], lambda r: self._drive(r, t))
        elif kind == "load":
            if not self.loading:
                QTimer.singleShot(0, lambda: self._drive(self.last_ok, t))
            else:
                self.waiting_load = True
                QTimer.singleShot(int(req[1]), lambda: self._load_timeout(t))

    # ---- the actual flow of one job
    def flow(self):
        cfg = self.cfg
        steps = cfg["steps"]
        total = len(steps)
        phrases = split_list(cfg.get("cookies", DEFAULT_COOKIE_TEXTS))
        stops = [s.lower() for s in cfg.get("stop_list", [])]
        load_ms = int(cfg.get("stuck", 45)) * 1000

        for idx, step in enumerate(steps):
            self.page_no = idx + 1
            self.set_state("page %d/%d - loading" % (self.page_no, total))
            self.mgr.log_dlg.update_row(self.row, page="%d/%d" % (self.page_no, total),
                                        status="Running", details="loading", color=C_RUN)
            ok = yield ("load", load_ms)
            if not ok:
                raise JobFail("page %d did not load" % self.page_no)
            yield ("sleep", 900)

            # cookie / allow-all popups
            for _ in range(3):
                r = yield ("js", js("window.__fc.cookies(%s)" % json.dumps(phrases)))
                if r:
                    self.mgr.file_log("Thread %d: clicked cookie button '%s'" % (self.index, r))
                    yield ("sleep", 900)
                    break
                yield ("sleep", 600)

            # stop text
            if stops:
                hit = yield ("js", js("window.__fc.hasText(%s)" % json.dumps(stops)))
                if hit:
                    raise JobStop("stop text found: %s" % hit)

            for act in step:
                mode = act.get("mode", "skip")
                target = act.get("target", "").strip()
                if mode == "skip" or not target:
                    continue
                if mode in ("txt", "fixed"):
                    state = "typing"
                elif mode == "clicktext":
                    state = "click text"
                else:
                    state = "click"
                self.set_state("page %d/%d - %s" % (self.page_no, total, state))
                if mode in ("txt", "fixed"):
                    text = self.job_line if mode == "txt" else act.get("value", "")
                    if not text:
                        raise JobFail("no text to type for '%s'" % target)
                    yield from self.do_type(text, target)
                    if mode == "txt" and not self.consumed:
                        self.consumed = True
                        self.mgr.consume_line(self.job_line)
                elif mode == "clicktext":
                    yield from self.do_click_text(target)
                else:
                    yield from self.do_click(target)
                yield ("sleep", random.randint(400, 900))

        # last page
        self.page_no = total
        ok = yield ("load", load_ms)
        if not ok:
            raise JobFail("last page did not load")
        yield ("sleep", 900)
        if stops:
            hit = yield ("js", js("window.__fc.hasText(%s)" % json.dumps(stops)))
            if hit:
                raise JobStop("stop text found: %s" % hit)
        wait = int(cfg.get("final_wait", 5))
        for left in range(wait, 0, -1):
            self.set_state("last page - closing in %ds" % left)
            yield ("sleep", 1000)

    def do_type(self, text, target):
        prep = None
        for _ in range(6):
            prep = yield ("js", js("window.__fc.prepare('input', %s)" % json.dumps(target)))
            if prep:
                break
            yield ("sleep", 700)
        if not prep:
            raise JobFail("field not found: %s" % target)
        yield ("sleep", 800)  # cursor travel time
        yield ("js", js("window.__fc.focusClear()"))
        for ch in text:
            r = yield ("js", js("window.__fc.typeChar(%s)" % json.dumps(ch)))
            if r is False:
                raise JobFail("field disappeared while typing")
            delay = random.randint(45, 150)
            if ch in " ,.!?" and random.random() < 0.2:
                delay += random.randint(150, 350)
            yield ("sleep", delay)
        good = yield ("js", js("window.__fc.check(%s)" % json.dumps(text)))
        if not good:
            r = yield ("js", js("window.__fc.fill(%s)" % json.dumps(text)))
            if r is False:
                raise JobFail("could not fill field: %s" % target)
        yield ("js", js("window.__fc.finish()"))

    def do_click(self, target):
        prep = None
        for _ in range(8):
            prep = yield ("js", js("window.__fc.prepare('click', %s)" % json.dumps(target)))
            if prep:
                break
            yield ("sleep", 700)
        if not prep:
            raise JobFail("button not found: %s" % target)
        yield ("sleep", random.randint(800, 1200))  # cursor travel + small pause
        r = yield ("js", js("window.__fc.clickIt()"))
        if r is False:
            raise JobFail("button disappeared: %s" % target)
        yield ("sleep", 1500)

    def do_click_text(self, target):
        prep = None
        for _ in range(8):
            prep = yield ("js", js("window.__fc.prepare('text', %s)" % json.dumps(target)))
            if prep:
                break
            yield ("sleep", 700)
        if not prep:
            raise JobFail("text not found: %s" % target)
        yield ("sleep", random.randint(800, 1200))
        r = yield ("js", js("window.__fc.clickIt()"))
        if r is False:
            raise JobFail("text disappeared: %s" % target)
        yield ("sleep", 1500)


# --------------------------------------------------------------------------
# Log window
# --------------------------------------------------------------------------
class LogDialog(QDialog):
    COLS = ["Thread", "Job", "Page", "Status", "Line", "Details", "Time"]

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Log - one row per browser job")
        self.resize(900, 500)
        lay = QVBoxLayout(self)
        self.table = QTableWidget(0, len(self.COLS))
        self.table.setHorizontalHeaderLabels(self.COLS)
        self.table.setEditTriggers(QAbstractItemView.EditTrigger.NoEditTriggers)
        self.table.horizontalHeader().setSectionResizeMode(4, QHeaderView.ResizeMode.Stretch)
        self.table.horizontalHeader().setSectionResizeMode(5, QHeaderView.ResizeMode.Stretch)
        lay.addWidget(self.table)
        row = QHBoxLayout()
        b = QPushButton("Clear")
        b.clicked.connect(lambda: self.table.setRowCount(0))
        row.addStretch(1)
        row.addWidget(b)
        lay.addLayout(row)

    def _set(self, r, c, text, color=None):
        it = self.table.item(r, c)
        if it is None:
            it = QTableWidgetItem()
            self.table.setItem(r, c, it)
        it.setText(text)
        if color:
            it.setBackground(QBrush(QColor(color)))
            it.setForeground(QBrush(QColor("#000000")))

    def add_row(self, thread, job, line):
        r = self.table.rowCount()
        self.table.insertRow(r)
        short = (line or "")
        if len(short) > 60:
            short = short[:57] + "..."
        vals = [str(thread), str(job), "", "Running", short, "", now()]
        for c, v in enumerate(vals):
            self._set(r, c, v, C_RUN)
        self.table.scrollToBottom()
        return r

    def update_row(self, r, page=None, status=None, details=None, color=None):
        if r < 0 or r >= self.table.rowCount():
            return
        if page is not None:
            self._set(r, 2, page)
        if status is not None:
            self._set(r, 3, status)
        if details is not None:
            self._set(r, 5, details)
        self._set(r, 6, now())
        if color:
            for c in range(len(self.COLS)):
                self._set(r, c, self.table.item(r, c).text(), color)


# --------------------------------------------------------------------------
# One step (page) in the command panel
# --------------------------------------------------------------------------
MODES = [("- skip -", "skip"), ("Type: TXT line", "txt"), ("Type: fixed text", "fixed"), ("Click", "click"), ("Click text", "clicktext")]


class StepBox(QGroupBox):
    def __init__(self, n):
        super().__init__("Step %d  (page %d)" % (n, n))
        lay = QVBoxLayout(self)
        self.rows = []
        for i in range(3):
            box = QWidget()
            v = QVBoxLayout(box)
            v.setContentsMargins(0, 0, 0, 0)
            h = QHBoxLayout()
            combo = QComboBox()
            for label, key in MODES:
                combo.addItem(label, key)
            target = QLineEdit()
            target.setPlaceholderText("field name  /  button text")
            h.addWidget(combo, 1)
            h.addWidget(target, 2)
            value = QLineEdit()
            value.setPlaceholderText("text to type")
            value.setVisible(False)
            combo.currentIndexChanged.connect(lambda _i, c=combo, val=value: val.setVisible(c.currentData() == "fixed"))
            v.addLayout(h)
            v.addWidget(value)
            lay.addWidget(box)
            self.rows.append((combo, target, value))

    def gather(self):
        out = []
        for combo, target, value in self.rows:
            out.append({"mode": combo.currentData(), "target": target.text().strip(), "value": value.text()})
        return out

    def apply(self, acts):
        for (combo, target, value), a in zip(self.rows, acts):
            idx = combo.findData(a.get("mode", "skip"))
            combo.setCurrentIndex(max(0, idx))
            target.setText(a.get("target", ""))
            value.setText(a.get("value", ""))


# --------------------------------------------------------------------------
# Main window / manager
# --------------------------------------------------------------------------
class MainWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("Multi Browser Tool")
        self.resize(1450, 860)
        self.cells = []
        self.queue = deque()
        self.running = False
        self.stopping = False
        self.pending = 0
        self.job_counter = 0
        self.job_total = 0
        self.counts = {"ok": 0, "fail": 0, "stop": 0}
        self.cfg = {}
        self.steps = []
        self.log_dlg = LogDialog(self)

        splitter = QSplitter()
        splitter.addWidget(self._build_left())
        self.grid_host = QWidget()
        self.grid = QGridLayout(self.grid_host)
        self.grid.setContentsMargins(4, 4, 4, 4)
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setWidget(self.grid_host)
        splitter.addWidget(scroll)
        splitter.setStretchFactor(0, 0)
        splitter.setStretchFactor(1, 1)
        splitter.setSizes([450, 1000])
        self.setCentralWidget(splitter)
        self.load_settings()

    # ---- left panel
    def _build_left(self):
        host = QWidget()
        v = QVBoxLayout(host)

        def row(label, widget):
            h = QHBoxLayout()
            lab = QLabel(label)
            lab.setMinimumWidth(110)
            h.addWidget(lab)
            h.addWidget(widget, 1)
            v.addLayout(h)

        self.url = QLineEdit()
        self.url.setPlaceholderText("https://example.com")
        row("Website link", self.url)

        self.count = QSpinBox()
        self.count.setRange(1, 40)
        self.count.setValue(4)
        row("Browsers", self.count)

        self.maxlines = QSpinBox()
        self.maxlines.setRange(0, 1000000)
        self.maxlines.setSpecialValueText("all")
        row("Lines to use", self.maxlines)

        h = QHBoxLayout()
        self.txt = QLineEdit()
        self.txt.setPlaceholderText("TXT file: one line = one comment")
        self.txt.editingFinished.connect(self.refresh_lines_left)
        b = QPushButton("Browse")
        b.clicked.connect(self.pick_txt)
        h.addWidget(QLabel("TXT file"))
        h.addWidget(self.txt, 1)
        h.addWidget(b)
        v.addLayout(h)
        self.lines_left = QLabel("")
        v.addWidget(self.lines_left)

        h = QHBoxLayout()
        self.ua_txt = QLineEdit()
        self.ua_txt.setPlaceholderText("optional TXT file: one User-Agent per line")
        self.ua_txt.editingFinished.connect(self.refresh_ua_left)
        b_ua = QPushButton("Browse")
        b_ua.clicked.connect(self.pick_ua_txt)
        h.addWidget(QLabel("User Agent TXT"))
        h.addWidget(self.ua_txt, 1)
        h.addWidget(b_ua)
        v.addLayout(h)
        self.ua_left = QLabel("")
        v.addWidget(self.ua_left)

        self.cookies = QLineEdit()
        self.cookies.setText(DEFAULT_COOKIE_TEXTS)
        row("Cookie buttons", self.cookies)

        self.stop_text = QLineEdit()
        self.stop_text.setPlaceholderText("e.g. no account found | not found   (use | between texts)")
        row("Stop text", self.stop_text)

        self.final_wait = QSpinBox()
        self.final_wait.setRange(0, 3600)
        self.final_wait.setValue(5)
        self.final_wait.setSuffix(" sec")
        row("Last page wait", self.final_wait)

        self.stuck = QSpinBox()
        self.stuck.setRange(10, 600)
        self.stuck.setValue(45)
        self.stuck.setSuffix(" sec")
        row("Close if stuck", self.stuck)

        hint = QLabel("Field name = placeholder / name / id / label text of the input.\n"
                      "Click = button text (e.g. Continue).  Click text = any text on page.\n"
                      "Advanced: write  css:#my-id  to use a CSS selector.")
        hint.setStyleSheet("color:#6b7280;font-size:11px;")
        v.addWidget(hint)

        h = QHBoxLayout()
        b1 = QPushButton("+ Add step")
        b2 = QPushButton("- Remove step")
        b1.clicked.connect(lambda: self.add_step())
        b2.clicked.connect(self.remove_step)
        h.addWidget(b1)
        h.addWidget(b2)
        v.addLayout(h)
        self.steps_lay = QVBoxLayout()
        v.addLayout(self.steps_lay)

        h = QHBoxLayout()
        self.btn_run = QPushButton("RUN")
        self.btn_run.setStyleSheet("background:#16a34a;color:white;font-weight:bold;padding:8px;")
        self.btn_stop = QPushButton("STOP")
        self.btn_stop.setStyleSheet("background:#dc2626;color:white;font-weight:bold;padding:8px;")
        self.btn_stop.setEnabled(False)
        self.btn_log = QPushButton("LOG")
        self.btn_log.setStyleSheet("padding:8px;")
        self.btn_reset = QPushButton("RESET")
        self.btn_reset.setStyleSheet("background:#6b7280;color:white;font-weight:bold;padding:8px;")
        self.btn_run.clicked.connect(self.on_run)
        self.btn_stop.clicked.connect(self.on_stop)
        self.btn_log.clicked.connect(self.show_log)
        self.btn_reset.clicked.connect(self.on_reset)
        h.addWidget(self.btn_run)
        h.addWidget(self.btn_stop)
        h.addWidget(self.btn_log)
        h.addWidget(self.btn_reset)
        v.addLayout(h)
        self.status = QLabel("Ready")
        v.addWidget(self.status)
        v.addStretch(1)

        sa = QScrollArea()
        sa.setWidgetResizable(True)
        sa.setWidget(host)
        sa.setMinimumWidth(430)
        return sa

    def add_step(self, acts=None):
        box = StepBox(len(self.steps) + 1)
        self.steps.append(box)
        self.steps_lay.addWidget(box)
        if acts:
            box.apply(acts)
        return box

    def remove_step(self):
        if len(self.steps) <= 1:
            return
        box = self.steps.pop()
        self.steps_lay.removeWidget(box)
        box.deleteLater()

    def pick_txt(self):
        p, _ = QFileDialog.getOpenFileName(self, "Choose TXT file", "", "Text files (*.txt);;All files (*)")
        if p:
            self.txt.setText(p)
            self.refresh_lines_left()

    def refresh_lines_left(self):
        p = self.txt.text().strip()
        if p and Path(p).exists():
            try:
                self.lines_left.setText("Lines left in file: %d" % len(read_lines(p)))
                return
            except Exception:
                pass
        self.lines_left.setText("")

    def pick_ua_txt(self):
        p, _ = QFileDialog.getOpenFileName(self, "Choose User Agent TXT file", "", "Text files (*.txt);;All files (*)")
        if p:
            self.ua_txt.setText(p)
            self.refresh_ua_left()

    def refresh_ua_left(self):
        p = self.ua_txt.text().strip()
        if p and Path(p).exists():
            try:
                n = len(read_lines(p))
                self.ua_left.setText("User Agents loaded: %d" % n)
                return
            except Exception:
                pass
        self.ua_left.setText("")

    # ---- settings
    def gather(self):
        return {
            "url": self.url.text().strip(),
            "count": self.count.value(),
            "maxlines": self.maxlines.value(),
            "txt": self.txt.text().strip(),
            "ua_txt": self.ua_txt.text().strip(),
            "cookies": self.cookies.text(),
            "stop": self.stop_text.text(),
            "final_wait": self.final_wait.value(),
            "stuck": self.stuck.value(),
            "steps": [s.gather() for s in self.steps],
        }

    def save_settings(self, cfg=None):
        try:
            SETTINGS_FILE.write_text(json.dumps(cfg or self.gather(), ensure_ascii=False, indent=2), encoding="utf-8")
        except Exception:
            pass

    def load_settings(self):
        data = {}
        try:
            data = json.loads(SETTINGS_FILE.read_text(encoding="utf-8"))
        except Exception:
            pass
        self.url.setText(data.get("url", ""))
        self.count.setValue(int(data.get("count", 4)))
        self.maxlines.setValue(int(data.get("maxlines", 0)))
        self.txt.setText(data.get("txt", ""))
        self.ua_txt.setText(data.get("ua_txt", data.get("ua", "")))
        self.cookies.setText(data.get("cookies", DEFAULT_COOKIE_TEXTS))
        self.stop_text.setText(data.get("stop", ""))
        self.final_wait.setValue(int(data.get("final_wait", 5)))
        self.stuck.setValue(int(data.get("stuck", 45)))
        steps = data.get("steps")
        if not steps:
            steps = [
                [{"mode": "txt", "target": "comment"}, {"mode": "click", "target": "Continue"}, {"mode": "skip"}],
                [{"mode": "skip"}, {"mode": "skip"}, {"mode": "skip"}],
            ]
        for acts in steps:
            self.add_step(acts)
        self.refresh_lines_left()
        self.refresh_ua_left()

    # ---- logging
    def file_log(self, text):
        try:
            with open(LOG_FILE, "a", encoding="utf-8") as f:
                f.write("[%s %s] %s\n" % (datetime.now().strftime("%Y-%m-%d"), now(), text))
        except Exception:
            pass

    def show_log(self):
        self.log_dlg.show()
        self.log_dlg.raise_()

    # ---- txt consumption
    def consume_line(self, line):
        path = self.cfg.get("txt")
        if not path or line is None:
            return
        try:
            p = Path(path)
            raw = p.read_text(encoding="utf-8-sig", errors="replace").splitlines()
            for i, l in enumerate(raw):
                if l.strip() == line:
                    del raw[i]
                    break
            p.write_text("\n".join(raw) + ("\n" if raw else ""), encoding="utf-8")
        except Exception as e:
            self.file_log("could not update TXT: %s" % e)
        self.refresh_lines_left()

    # ---- run control
    def on_run(self):
        if self.running:
            return
        cfg = self.gather()
        self.save_settings(cfg)
        url = cfg["url"]
        if not url:
            QMessageBox.warning(self, "Missing", "Please write the website link.")
            return
        if "://" not in url:
            url = "https://" + url
        cfg["url"] = url
        cfg["stop_list"] = split_list(cfg["stop"], seps=("|", "\n"))

        uses_txt = any(a["mode"] == "txt" and a["target"] for s in cfg["steps"] for a in s)
        if uses_txt:
            p = cfg["txt"]
            if not p or not Path(p).exists():
                QMessageBox.warning(self, "TXT file", "A step uses 'Type: TXT line' - please choose the TXT file.")
                return
            lines = read_lines(p)
            if cfg["maxlines"] > 0:
                lines = lines[:cfg["maxlines"]]
            if not lines:
                QMessageBox.warning(self, "TXT file", "The TXT file has no lines left.")
                return
            jobs = lines
        else:
            jobs = [None] * cfg["count"]

        # load user agents from TXT (if given)
        ua_list = []
        ua_path = cfg.get("ua_txt", "").strip()
        if ua_path and Path(ua_path).exists():
            try:
                ua_list = read_lines(ua_path)
            except Exception as e:
                self.file_log("could not read UA TXT: %s" % e)
        cfg["ua_list"] = ua_list

        self.cfg = cfg
        self.queue = deque(jobs)
        self.job_total = len(jobs)
        self.job_counter = 0
        self.counts = {"ok": 0, "fail": 0, "stop": 0}
        self.running = True
        self.stopping = False
        self.pending = 0
        self.btn_run.setEnabled(False)
        self.btn_stop.setEnabled(True)
        ua_info = ("%d user-agents" % len(ua_list)) if ua_list else "default UA"
        self.file_log("=== RUN start: %d jobs, %d browsers, url=%s, %s" % (self.job_total, cfg["count"], url, ua_info))

        self.clear_cells()
        n = min(cfg["count"], len(jobs))
        cols = max(1, math.ceil(math.sqrt(n)))
        for i in range(n):
            cell = BrowserCell(self, i + 1)
            self.cells.append(cell)
            self.grid.addWidget(cell, i // cols, i % cols)
        for i, cell in enumerate(self.cells):
            self.schedule_next(cell, i * 400)
        self.update_status()

    def clear_cells(self):
        for c in self.cells:
            c.running = False
            c.tok += 1
            c.teardown()
            self.grid.removeWidget(c)
            c.deleteLater()
        self.cells = []

    def schedule_next(self, cell, delay):
        self.pending += 1
        QTimer.singleShot(delay, lambda: self._do_next(cell))

    def _do_next(self, cell):
        self.pending -= 1
        if not self.running:
            return
        if self.stopping or not self.queue:
            if not cell.running:
                cell.set_state("idle")
            self.check_done()
            return
        line = self.queue.popleft()
        self.job_counter += 1
        cell.start_job(line, self.job_counter)

    def cell_finished(self, cell, status):
        self.counts[status] = self.counts.get(status, 0) + 1
        self.update_status()
        self.schedule_next(cell, 600)

    def update_status(self):
        done = sum(self.counts.values())
        self.status.setText("Jobs: %d / %d   |   success %d   failed %d   stop-text %d" % (
            done, self.job_total, self.counts["ok"], self.counts["fail"], self.counts["stop"]))

    def check_done(self):
        if self.running and self.pending == 0 and all(not c.running for c in self.cells):
            self.finish_run()

    def finish_run(self):
        self.running = False
        self.stopping = False
        self.btn_run.setEnabled(True)
        self.btn_stop.setEnabled(False)
        self.update_status()
        self.file_log("=== RUN finished: %s" % self.status.text())

    def on_stop(self):
        if not self.running:
            return
        self.stopping = True
        self.queue.clear()
        for c in self.cells:
            if c.running:
                c.abort("stopped by user (line kept in TXT file)")
        self.status.setText("Stopped. Lines that were not finished stay in the TXT file.")
        self.running = False
        self.btn_run.setEnabled(True)
        self.btn_stop.setEnabled(False)
        self.file_log("=== RUN stopped by user")

    def on_reset(self):
        reply = QMessageBox.question(
            self,
            "Reset everything?",
            "This will clear ALL app data:\n"
            "- settings\n"
            "- log\n"
            "- browser cache / cookies (if any)\n\n"
            "The tool will look like a fresh install.\n"
            "Your TXT comment file and User-Agent file on disk will NOT be deleted.\n\n"
            "Continue?",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No,
            QMessageBox.StandardButton.No,
        )
        if reply != QMessageBox.StandardButton.Yes:
            return

        # stop any running jobs
        if self.running:
            self.stopping = True
            self.queue.clear()
            for c in self.cells:
                if c.running:
                    c.abort("reset")
            self.running = False
            self.stopping = False

        self.clear_cells()
        self.queue.clear()
        self.job_counter = 0
        self.job_total = 0
        self.counts = {"ok": 0, "fail": 0, "stop": 0}
        self.cfg = {}
        self.pending = 0

        # clear log dialog
        try:
            self.log_dlg.table.setRowCount(0)
        except Exception:
            pass

        # delete app data files next to the EXE / script
        for f in (SETTINGS_FILE, LOG_FILE):
            try:
                if f.exists():
                    f.unlink()
            except Exception:
                pass

        # clear common Chromium / QtWebEngine cache folders next to the app
        cache_names = (
            "cache", "Cache", "GPUCache", "Code Cache", "ShaderCache",
            "Service Worker", "Session Storage", "Local Storage",
            "IndexedDB", "databases", "File System", "blob_storage",
            "Network Persistent State", "Cookies", "Cookies-journal",
            "QtWebEngine", "webengine", ".QtWebEngine",
        )
        for name in cache_names:
            p = BASE / name
            try:
                if p.is_file():
                    p.unlink()
                elif p.is_dir():
                    shutil.rmtree(p, ignore_errors=True)
            except Exception:
                pass

        # also clear any profile-* style folders
        try:
            for p in BASE.iterdir():
                if p.is_dir() and (p.name.lower().startswith("profile") or p.name.lower().endswith("cache")):
                    shutil.rmtree(p, ignore_errors=True)
        except Exception:
            pass

        # reset UI fields to defaults
        self.url.clear()
        self.count.setValue(4)
        self.maxlines.setValue(0)
        self.txt.clear()
        self.ua_txt.clear()
        self.cookies.setText(DEFAULT_COOKIE_TEXTS)
        self.stop_text.clear()
        self.final_wait.setValue(5)
        self.stuck.setValue(45)
        self.lines_left.setText("")
        self.ua_left.setText("")

        # remove all steps and add default two steps
        while self.steps:
            box = self.steps.pop()
            self.steps_lay.removeWidget(box)
            box.deleteLater()
        default_steps = [
            [{"mode": "txt", "target": "comment"}, {"mode": "click", "target": "Continue"}, {"mode": "skip"}],
            [{"mode": "skip"}, {"mode": "skip"}, {"mode": "skip"}],
        ]
        for acts in default_steps:
            self.add_step(acts)

        self.btn_run.setEnabled(True)
        self.btn_stop.setEnabled(False)
        self.status.setText("Reset done — fresh start")
        QMessageBox.information(self, "Reset complete", "All app data cleared.\nThe tool is ready like a new install.")

    def closeEvent(self, ev):
        self.save_settings()
        self.running = False
        self.clear_cells()
        super().closeEvent(ev)


def main():
    app = QApplication(sys.argv)
    app.setStyle("Fusion")
    w = MainWindow()
    w.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
