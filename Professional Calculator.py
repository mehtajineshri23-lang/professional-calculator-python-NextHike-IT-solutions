"""
Professional Calculator
=======================
A desktop calculator built with Tkinter (Python's built-in GUI toolkit),
single-file and dependency-free — everything, including the app icon, is
embedded directly in this script.

Feature overview
----------------
- Normal mode: standard four-function calculator with memory buttons
  (MS / MC / MR / M+, M- via the Edit menu) and a live clock.
- Scientific mode (🔬 toggle): adds x², √, 1/x, xʸ, sin/cos/tan, log/ln,
  factorial, π/e, and a DEG↔RAD switch — laid out beside the main pad so
  toggling it only changes window *width*, never height.
- Statistics window (📊): mean / median / mode / std-dev / variance for a
  list of numbers, plus an nPr / nCr calculator.
- Unit Converter window (💱): length, weight, temperature, and currency
  (tries a live exchange-rate API first, falls back to a static table
  offline).
- EMI & Amortization (💰 toolbar icon / Tools menu): loan EMI, total
  interest, and a full month-by-month amortization schedule, exportable
  to CSV.
- Date Calculator (📅 toolbar icon / Tools menu): difference between two
  dates, and add/subtract days from a date.
- History sidebar (📜): every calculation is logged, click an entry to
  reload it, and it can be exported to a .txt file.
- Light/Dark theme switch (🌓), full keyboard shortcuts, hover effects on
  every button, input validation (rejects letters / malformed expressions
  with a clear error instead of crashing), a splash screen on startup, and
  a proper About window.
"""

from tkinter import *
from tkinter import filedialog, messagebox, ttk
import math
import random
import time
import threading
import traceback
import sys
import datetime
import calendar
import csv
import statistics
import platform
import subprocess
import urllib.request
import json


# ---------------------------------------------------------------------------
# PURE LOGIC (safe eval, unit conversion, stats, nPr/nCr, color math)
# No Tkinter usage in this section — kept separate on purpose so it's easy
# to eyeball as self-contained, testable logic.
# ---------------------------------------------------------------------------
# ---------------------------------------------------------------------------
# UNIT CONVERTER — reference data
# ---------------------------------------------------------------------------
LENGTH_UNITS = {  # conversion factor to meters
    "Millimeter": 0.001, "Centimeter": 0.01, "Meter": 1.0, "Kilometer": 1000.0,
    "Inch": 0.0254, "Foot": 0.3048, "Yard": 0.9144, "Mile": 1609.34,
}

WEIGHT_UNITS = {  # conversion factor to kilograms
    "Milligram": 1e-6, "Gram": 0.001, "Kilogram": 1.0,
    "Ounce": 0.0283495, "Pound": 0.453592, "Metric Ton": 1000.0,
}

TEMPERATURE_UNITS = ["Celsius", "Fahrenheit", "Kelvin"]

# Fallback rates (approximate, base = USD) used only if a live fetch isn't possible.
CURRENCY_STATIC_RATES = {
    "USD": 1.0, "EUR": 0.92, "GBP": 0.79, "INR": 83.0,
    "JPY": 149.0, "AUD": 1.52, "CAD": 1.36, "CNY": 7.24,
}


def fetch_live_currency_rates(timeout=3):
    """Try to get live rates from a free, no-key API. Returns None on any
    failure (no internet, timeout, bad response, etc.) so callers can fall
    back to the static table. Safe to call from a background thread — it
    touches no GUI state."""
    try:
        with urllib.request.urlopen("https://open.er-api.com/v6/latest/USD", timeout=timeout) as resp:
            data = json.loads(resp.read().decode())
            if data.get("result") == "success":
                return data["rates"]
    except Exception:
        pass
    return None


def convert_length(value, frm, to):
    meters = value * LENGTH_UNITS[frm]
    return meters / LENGTH_UNITS[to]


def convert_weight(value, frm, to):
    kg = value * WEIGHT_UNITS[frm]
    return kg / WEIGHT_UNITS[to]


def convert_temperature(value, frm, to):
    if frm == "Celsius":
        celsius = value
    elif frm == "Fahrenheit":
        celsius = (value - 32) * 5 / 9
    elif frm == "Kelvin":
        celsius = value - 273.15
    else:
        raise KeyError(f"Unsupported temperature unit: {frm}")

    if to == "Celsius":
        return celsius
    elif to == "Fahrenheit":
        return celsius * 9 / 5 + 32
    elif to == "Kelvin":
        return celsius + 273.15
    else:
        raise KeyError(f"Unsupported temperature unit: {to}")


def convert_currency(value, frm, to, rates):
    if frm not in rates or to not in rates:
        raise KeyError(f"Unsupported currency: {frm} or {to}")
    usd = value / rates[frm]
    return usd * rates[to]


# ---------------------------------------------------------------------------
# SAFE EVALUATION / INPUT VALIDATION
# ---------------------------------------------------------------------------
ALLOWED_CHARS = set("0123456789.+-*/() ")


def safe_eval(expression):
    """Returns (result, error_message). Exactly one of the two is not None."""
    if not expression or not expression.strip():
        return None, "Empty expression"
    if not all(ch in ALLOWED_CHARS for ch in expression):
        return None, "Invalid characters in expression"
    if expression.count("(") != expression.count(")"):
        return None, "Unmatched parentheses"
    try:
        result = eval(expression, {"__builtins__": {}}, {})
    except ZeroDivisionError:
        return None, "Cannot divide by zero"
    except SyntaxError:
        return None, "Incomplete expression"
    except Exception:
        return None, "Invalid expression"
    return result, None


# ---------------------------------------------------------------------------
# STATISTICS
# ---------------------------------------------------------------------------
def compute_stats(nums):
    """Returns a dict of descriptive statistics for a non-empty list of
    numbers. Caller is responsible for validating nums is non-empty."""
    if not nums:
        raise ValueError("compute_stats requires at least one number")

    # statistics.mode() stopped raising on ties in Python 3.8+ (it just
    # picks one), so a true "no unique mode" check has to go through
    # multimode() and look at how many values are tied for most-frequent.
    modes = statistics.multimode(nums)
    mode = modes[0] if len(modes) == 1 else "No unique mode"

    if len(nums) > 1:
        stdev = round(statistics.stdev(nums), 6)
        variance = round(statistics.variance(nums), 6)
    else:
        stdev = "need 2+ numbers"
        variance = "need 2+ numbers"

    return {
        "count": len(nums),
        "sum": sum(nums),
        "mean": statistics.mean(nums),
        "median": statistics.median(nums),
        "mode": mode,
        "stdev": stdev,
        "variance": variance,
    }


def npr(n, r):
    """Permutations: number of ways to arrange r items out of n."""
    if n < 0 or r < 0 or r > n:
        raise ValueError("Require 0 <= r <= n")
    return math.factorial(n) // math.factorial(n - r)


def ncr(n, r):
    """Combinations: number of ways to choose r items out of n."""
    if n < 0 or r < 0 or r > n:
        raise ValueError("Require 0 <= r <= n")
    return math.factorial(n) // (math.factorial(r) * math.factorial(n - r))


# ---------------------------------------------------------------------------
# EMI & AMORTIZATION
# ---------------------------------------------------------------------------
def calculate_emi(principal, annual_rate_percent, tenure_months):
    """Standard reducing-balance EMI formula. Returns (emi, total_interest,
    total_payment). annual_rate_percent may be 0 (interest-free loan)."""
    if principal <= 0:
        raise ValueError("Loan amount must be greater than 0")
    if tenure_months <= 0:
        raise ValueError("Tenure must be at least 1 month")
    if annual_rate_percent < 0:
        raise ValueError("Interest rate cannot be negative")

    monthly_rate = annual_rate_percent / 12 / 100
    if monthly_rate == 0:
        emi = principal / tenure_months
    else:
        factor = (1 + monthly_rate) ** tenure_months
        emi = principal * monthly_rate * factor / (factor - 1)

    total_payment = emi * tenure_months
    total_interest = total_payment - principal
    return emi, total_interest, total_payment


def generate_amortization_schedule(principal, annual_rate_percent, tenure_months):
    """Returns a list of (month, emi, principal_component, interest_component,
    remaining_balance) tuples, one row per month."""
    emi, _, _ = calculate_emi(principal, annual_rate_percent, tenure_months)
    monthly_rate = annual_rate_percent / 12 / 100
    balance = principal
    schedule = []
    for month in range(1, tenure_months + 1):
        interest_component = balance * monthly_rate
        principal_component = emi - interest_component
        balance -= principal_component
        if month == tenure_months or balance < 0:
            balance = 0.0  # absorb any floating-point drift on the last row
        schedule.append((month, emi, principal_component, interest_component, balance))
    return schedule


# ---------------------------------------------------------------------------
# SIP & COMPOUND INTEREST
# ---------------------------------------------------------------------------
def calculate_sip_future_value(monthly_investment, annual_rate_percent, years):
    """Standard SIP (annuity-due) future value formula. Returns
    (future_value, total_invested, estimated_gains)."""
    if monthly_investment <= 0:
        raise ValueError("Monthly investment must be greater than 0")
    if years <= 0:
        raise ValueError("Duration must be at least 1 year")
    if annual_rate_percent < 0:
        raise ValueError("Expected return cannot be negative")

    months = years * 12
    monthly_rate = annual_rate_percent / 12 / 100
    if monthly_rate == 0:
        future_value = monthly_investment * months
    else:
        future_value = (
            monthly_investment
            * (((1 + monthly_rate) ** months - 1) / monthly_rate)
            * (1 + monthly_rate)
        )
    total_invested = monthly_investment * months
    estimated_gains = future_value - total_invested
    return future_value, total_invested, estimated_gains


def calculate_compound_interest(principal, annual_rate_percent, years, compounds_per_year=1):
    """Lump-sum compound interest. Returns (maturity_amount, total_interest)."""
    if principal <= 0:
        raise ValueError("Principal must be greater than 0")
    if years <= 0:
        raise ValueError("Duration must be at least 1 year")
    if annual_rate_percent < 0:
        raise ValueError("Interest rate cannot be negative")
    if compounds_per_year <= 0:
        raise ValueError("Compounding frequency must be at least 1 per year")

    rate = annual_rate_percent / 100
    maturity_amount = principal * (1 + rate / compounds_per_year) ** (compounds_per_year * years)
    total_interest = maturity_amount - principal
    return maturity_amount, total_interest


# ---------------------------------------------------------------------------
# PERCENTAGE / DISCOUNT CALCULATOR
# ---------------------------------------------------------------------------
def percent_of(percent, base):
    """percent% of base — e.g. 8.5% of 500000."""
    return (percent / 100) * base


def what_percent(part, base):
    """part is what % of base."""
    if base == 0:
        raise ValueError("Base value cannot be zero")
    return (part / base) * 100


def percent_change(value, percent, increase=True):
    """Increase or decrease value by percent. Returns (new_value, difference)."""
    if increase:
        new_value = value * (1 + percent / 100)
    else:
        new_value = value * (1 - percent / 100)
    return new_value, new_value - value


# ---------------------------------------------------------------------------
# DATE CALCULATOR
# ---------------------------------------------------------------------------
DATE_FORMAT = "%Y-%m-%d"


def parse_date(date_str):
    """Raises ValueError with a clear message if the format is wrong."""
    try:
        return datetime.datetime.strptime(date_str.strip(), DATE_FORMAT).date()
    except ValueError:
        raise ValueError(f"Invalid date '{date_str}' — use YYYY-MM-DD (e.g. 2026-08-19)")


def human_date_diff(date1, date2):
    """Returns (years, months, days, total_days) between two dates, order-
    independent (always returns a non-negative breakdown)."""
    if date1 > date2:
        date1, date2 = date2, date1

    years = date2.year - date1.year
    months = date2.month - date1.month
    days = date2.day - date1.day

    if days < 0:
        months -= 1
        prev_month = date2.month - 1 or 12
        prev_year = date2.year if date2.month != 1 else date2.year - 1
        days += calendar.monthrange(prev_year, prev_month)[1]

    if months < 0:
        years -= 1
        months += 12

    total_days = (date2 - date1).days
    return years, months, days, total_days


def add_days_to_date(base_date, num_days):
    return base_date + datetime.timedelta(days=num_days)


# ---------------------------------------------------------------------------
# COLOR MATH (hover effects)
# ---------------------------------------------------------------------------
def adjust_color(hex_color, amount):
    """Lighten (amount>0) or darken (amount<0) a hex color for hover effects."""
    hex_color = hex_color.lstrip("#")
    r, g, b = (int(hex_color[i:i + 2], 16) for i in (0, 2, 4))
    r = max(0, min(255, r + amount))
    g = max(0, min(255, g + amount))
    b = max(0, min(255, b + amount))
    return f"#{r:02x}{g:02x}{b:02x}"


# ---------------------------------------------------------------------------
# CROSS-PLATFORM "OPEN FILE" HELPER
# ---------------------------------------------------------------------------
def open_file_externally(path):
    """Opens a file in the OS default application: Explorer/Notepad-assoc on
    Windows, `open` on macOS, `xdg-open` on Linux. Silently does nothing if
    none of these are available (e.g. a headless server) — this is a nice-to
    -have, not something that should ever crash the app."""
    system = platform.system()
    try:
        if system == "Windows":
            os_startfile = getattr(__import__("os"), "startfile", None)
            if os_startfile:
                os_startfile(path)
        elif system == "Darwin":
            subprocess.Popen(["open", path])
        else:
            subprocess.Popen(["xdg-open", path])
    except Exception:
        pass  # best-effort only


# ---------------------------------------------------------------------------
# THEME PALETTE
# ---------------------------------------------------------------------------
THEMES = {
    "dark": {
        "bg": "#0F172A",
        "entry_bg": "#1E293B", "entry_fg": "#F8FAFC",
        "func_bg": "#1D3557", "func_fg": "#7FB3FF",
        "op_fg": "#FF9F1C",
        "digit_bg": "#243B55", "digit_fg": "#FFFFFF",
        "eq_bg": "#F77F00", "eq_fg": "#FFFFFF",
        "sci_bg": "#152238", "sci_fg": "#94A3B8",
        "mem_bg": "#1D3557", "mem_fg": "#7FB3FF",
        "bar_bg": "#0F172A", "bar_fg": "#94A3B8",
        "panel_bg": "#111C33", "panel_header": "#7FB3FF",
        "hist_bg": "#1E293B", "hist_fg": "#E2E8F0", "hist_sel": "#334155",
        "tooltip_bg": "#111827", "tooltip_fg": "#F8FAFC",
    },
    "light": {
        "bg": "#F1F5F9",
        "entry_bg": "#FFFFFF", "entry_fg": "#0F172A",
        "func_bg": "#CBD5E1", "func_fg": "#1D4ED8",
        "op_fg": "#EA580C",
        "digit_bg": "#E2E8F0", "digit_fg": "#0F172A",
        "eq_bg": "#F97316", "eq_fg": "#FFFFFF",
        "sci_bg": "#DCE3EC", "sci_fg": "#475569",
        "mem_bg": "#CBD5E1", "mem_fg": "#1D4ED8",
        "bar_bg": "#F1F5F9", "bar_fg": "#475569",
        "panel_bg": "#E7ECF3", "panel_header": "#1D4ED8",
        "hist_bg": "#FFFFFF", "hist_fg": "#1E293B", "hist_sel": "#CBD5E1",
        "tooltip_bg": "#1E293B", "tooltip_fg": "#F8FAFC",
    },
}
current_theme = "dark"

# ---------------------------------------------------------------------------
# APP METADATA
# ---------------------------------------------------------------------------
APP_NAME = "Professional Calculator"
APP_VERSION = "1"
APP_AUTHOR = "Jineshri Mehta"
APP_TAGLINE = "Built for NextHikes IT Solutions"

APP_ICON_BASE64 = (
    "iVBORw0KGgoAAAANSUhEUgAAAIAAAACACAYAAADDPmHLAAADDElEQVR4nO2dQW4UMRBFA2If"
    "gYTCAViFi3EkLpasOEAQEigngA1IUaan23ZVt9t+7+2nauL/2m1Ppj03NyIiIkLkzV6Fb+/u"
    "/+xVm8rzj8f0vFILGvpxZMkQLmLo/YnI8DbS2PDPQSSHJnMM/rzUzgbVM4Dhn5vafKoEMPwx"
    "qMmpWADDH4vSvIoEMPwxKcltUwDDH5ut/ELbQBmfVQG8+udgLcere8bW8G8/vG95mVTw/Ot3"
    "2+sWPiNIvQUY/jFkjnOaAIZ/LFnjvShA7fRv+H2oHfelXMMzgOH3JTr+bgPhXAjg1m9uXufr"
    "DABHAeAoABwFgKMAcBQAjgLAUQA4CgBHAeAoABwFgKMAcBQATliA1i8oSg7R8U+ZAZSgDxnj"
    "nnYLUIJjyRrv1DWAEhxD5ji/S6v0DyUYC3cBcBQAjgLAUQA4CgBHAeAoABwFgKMAcBQATupH"
    "wR8/f0mr9fP7g/0PIG0GyPzjW+rR+7eSIsBeb7a0Lr1/hLAAe7/Jrfr0/lFcBMJRADgKAEcB"
    "4CgAHAWAowBwFACOAsBRADgKAEcB4CgAHAWAowBwFACOAsBRADhhAfb+9upWfXr/KCkzwF5v"
    "srQuvX+EtFtA9putrUfv38rFjwn7s3Hz8/JHpF0EwlEAOAoARwHgKAAcBYDj+QAT9W/B8wEm"
    "6d+K5wNM0D+C5wMM3j+Ki0A4CgBHAeAoABwFgKMAcBQAjgLAUQA4CgBHAeAoABwFgKMAcBQA"
    "jgLAUQA4CgDH8wEG7x/lQoCXT46W0vv5eHr/Gl7n6/kAk/RvZfFq94yAeSmaAVpuA3J+lnJ1"
    "FwBHAeBcFcDbwFxcy3N1BlCCOVjL0VsAnKIrvHRb2Pv5+N79n74+pvX/9O0+pc7WLF40A5Tc"
    "Cno/H9+7f2b4WfVKciu+BawV6/18fO/+2eFn1C1dv1WtAZaK9n4+vnf/vcKP1K9ZvFcvAt0Z"
    "nJvafJoOifrfxP8ZnIfWCzO0DXQ2OAeRHFKPiZPjyLr4FGAg9phxhxBgYwu6+zpkY+B79w/h"
    "R8FwFADOX7pQNfil2spmAAAAAElFTkSuQmCC"
)

def load_app_icon():
    try:
        return PhotoImage(data=APP_ICON_BASE64)
    except Exception:
        return None

# ---------------------------------------------------------------------------
# STATE
# ---------------------------------------------------------------------------
expr = ""
history = []
memory = 0.0
buttons = []
sci_widgets = []
themed_widgets = []
angle_mode = "DEG"
scientific_visible = False
history_visible = False

root = Tk()
root.title(f"{APP_NAME} v{APP_VERSION}")
root.resizable(False, False)

app_icon = load_app_icon()
if app_icon is not None:
    root.iconphoto(True, app_icon)

root.withdraw()

display = StringVar()

# ---------------------------------------------------------------------------
# TOOLTIP
# ---------------------------------------------------------------------------
class ToolTip:
    def __init__(self, widget, text):
        self.widget = widget
        self.text = text
        self.tip = None
        widget.bind("<Enter>", self.show, add="+")
        widget.bind("<Leave>", self.hide, add="+")

    def show(self, event=None):
        if self.tip or not self.text:
            return
        x = self.widget.winfo_rootx() + 6
        y = self.widget.winfo_rooty() + self.widget.winfo_height() + 6
        self.tip = Toplevel(self.widget)
        self.tip.wm_overrideredirect(True)
        self.tip.wm_geometry(f"+{x}+{y}")
        t = THEMES[current_theme]
        Label(self.tip, text=self.text, font=("Segoe UI", 9), bg=t["tooltip_bg"],
              fg=t["tooltip_fg"], padx=8, pady=4).pack()

    def hide(self, event=None):
        if self.tip:
            self.tip.destroy()
            self.tip = None

def show_error(message):
    global expr
    display.set(message)
    expr = ""

# ---------------------------------------------------------------------------
# CALCULATOR LOGIC
# ---------------------------------------------------------------------------
def press(key):
    global expr
    expr += str(key)
    display.set(expr)

def clear():
    global expr
    expr = ""
    display.set("")

def backspace():
    global expr
    expr = expr[:-1]
    display.set(expr)

def add_to_history(calc, result):
    entry_text = f"{calc} = {result}"
    history.append(entry_text)
    if len(history) > 200:
        history.pop(0)
    history_list.insert(END, entry_text)
    history_list.see(END)

def equal(event=None):
    global expr
    if not expr:
        return
    original = expr
    result, error = safe_eval(expr)
    if error:
        show_error(error)
        return
    expr = str(result)
    display.set(expr)
    add_to_history(original, result)

def square():
    global expr
    result, error = safe_eval(expr)
    if error:
        show_error(error)
        return
    original = expr
    expr = str(result ** 2)
    display.set(expr)
    add_to_history(f"({original})²", expr)

def sqrt():
    global expr
    result, error = safe_eval(expr)
    if error:
        show_error(error)
        return
    if result < 0:
        show_error("Cannot take √ of negative number")
        return
    original = expr
    expr = str(math.sqrt(result))
    display.set(expr)
    add_to_history(f"√({original})", expr)

def percent():
    global expr
    result, error = safe_eval(expr)
    if error:
        show_error(error)
        return
    expr = str(result / 100)
    display.set(expr)

def plus_minus():
    global expr
    result, error = safe_eval(expr)
    if error:
        show_error(error)
        return
    expr = str(-result)
    display.set(expr)

def reciprocal():
    global expr
    result, error = safe_eval(expr)
    if error:
        show_error(error)
        return
    if result == 0:
        show_error("Cannot divide by zero")
        return
    original = expr
    expr = str(1 / result)
    display.set(expr)
    add_to_history(f"1/({original})", expr)

def power():
    global expr
    expr += "**"
    display.set(expr)

def insert_pi():
    global expr
    expr += str(math.pi)
    display.set(expr)

def insert_e():
    global expr
    expr += str(math.e)
    display.set(expr)

def to_radians(x):
    return math.radians(x) if angle_mode == "DEG" else x

def apply_trig(func, symbol):
    global expr
    result, error = safe_eval(expr)
    if error:
        show_error(error)
        return
    original = expr
    value = round(func(to_radians(result)), 10)
    expr = str(value)
    display.set(expr)
    add_to_history(f"{symbol}({original})", expr)

def sin_fn():
    apply_trig(math.sin, "sin")

def cos_fn():
    apply_trig(math.cos, "cos")

def tan_fn():
    apply_trig(math.tan, "tan")

def log_fn():
    global expr
    result, error = safe_eval(expr)
    if error:
        show_error(error)
        return
    if result <= 0:
        show_error("log requires a value > 0")
        return
    original = expr
    expr = str(math.log10(result))
    display.set(expr)
    add_to_history(f"log({original})", expr)

def ln_fn():
    global expr
    result, error = safe_eval(expr)
    if error:
        show_error(error)
        return
    if result <= 0:
        show_error("ln requires a value > 0")
        return
    original = expr
    expr = str(math.log(result))
    display.set(expr)
    add_to_history(f"ln({original})", expr)

def factorial_fn():
    global expr
    result, error = safe_eval(expr)
    if error:
        show_error(error)
        return
    if result < 0 or result != int(result):
        show_error("n! needs a non-negative whole number")
        return
    original = expr
    expr = str(math.factorial(int(result)))
    display.set(expr)
    add_to_history(f"({original})!", expr)

def random_fn():
    global expr
    expr += str(random.randint(0, 100))
    display.set(expr)

def toggle_angle_mode():
    global angle_mode
    angle_mode = "RAD" if angle_mode == "DEG" else "DEG"
    angle_btn.configure(text=angle_mode)

def mem_clear():
    global memory
    memory = 0.0

def mem_recall():
    global expr
    expr = str(memory)
    display.set(expr)

def mem_add():
    global memory, expr
    result, error = safe_eval(expr)
    if error:
        show_error(error)
        return
    memory += result

def mem_subtract():
    global memory, expr
    result, error = safe_eval(expr)
    if error:
        show_error(error)
        return
    memory -= result

def mem_store():
    global memory, expr
    result, error = safe_eval(expr)
    if error:
        show_error(error)
        return
    memory = result

# ---------------------------------------------------------------------------
# COPY RESULT
# ---------------------------------------------------------------------------
def copy_result():
    value = display.get()
    if not value:
        return
    root.clipboard_clear()
    root.clipboard_append(value)
    root.update()
    t = THEMES[current_theme]
    copy_btn.configure(bg=t["eq_bg"])
    root.after(400, lambda: copy_btn.configure(bg=copy_btn.base_bg))

# ---------------------------------------------------------------------------
# LIVE CLOCK
# ---------------------------------------------------------------------------
def update_clock():
    time_status_var.set(f"🕐 {time.strftime('%I:%M %p')}")
    date_status_var.set(f"📅 {time.strftime('%d %b %Y')}")
    root.after(1000, update_clock)

# ---------------------------------------------------------------------------
# HISTORY (right sidebar, toggled)
# ---------------------------------------------------------------------------
def clear_history():
    history.clear()
    history_list.delete(0, END)

def load_from_history(event=None):
    global expr
    selection = history_list.curselection()
    if not selection:
        return
    text = history_list.get(selection[0])
    result = text.split(" = ")[-1]
    expr = result
    display.set(expr)

def export_history():
    if not history:
        messagebox.showinfo("Export History", "History is empty — nothing to export.")
        return
    path = filedialog.asksaveasfilename(
        defaultextension=".txt",
        filetypes=[("Text file", "*.txt")],
        initialfile="calculator_history.txt",
        title="Export History"
    )
    if not path:
        return
    try:
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n".join(history))
        messagebox.showinfo("Export History", f"History exported to:\n{path}")
        open_file_externally(path)  # cross-platform: Notepad / TextEdit / xdg-open
    except Exception as e:
        messagebox.showerror("Export History", f"Could not export history:\n{e}")

def set_scientific_column_weights(visible):
    for i in range(3):
        left_frame.grid_columnconfigure(i, weight=(1 if visible else 0), minsize=0)

def update_window_size():
    root.update_idletasks()
    root.geometry("")

def toggle_history():
    global history_visible
    history_visible = not history_visible
    if history_visible:
        right_frame.grid(row=0, column=1, sticky="ns", padx=(0, 12), pady=15)
    else:
        right_frame.grid_remove()
    set_icon_active(hist_btn, history_visible)
    update_window_size()

def update_status_bar():
    """Keeps the bottom status bar text in sync with actual app state —
    called whenever scientific mode or theme changes. Icons instead of full
    words keep this strip slim."""
    sci_status_var.set(f"🔬 {'ON' if scientific_visible else 'OFF'}")
    theme_status_var.set("🌙 Dark" if current_theme == "dark" else "☀ Light")

def set_calculator_mode(mode):
    """mode is 'normal' or 'scientific'. Single source of truth for switching
    modes — called by the Calculator dropdown's radiobuttons, and by the
    View menu's Toggle Scientific Mode (via toggle_scientific below), so
    both stay in sync no matter which one triggered the change."""
    global scientific_visible
    want_scientific = (mode == "scientific")
    calc_mode_var.set(mode)  # keeps the dropdown's checkmark in sync regardless of trigger
    update_calculator_tab_label()
    if want_scientific == scientific_visible:
        update_status_bar()
        return
    scientific_visible = want_scientific
    for w in sci_widgets:
        if scientific_visible:
            w.grid()
        else:
            w.grid_remove()
    set_scientific_column_weights(scientific_visible)
    update_window_size()
    update_status_bar()

def toggle_scientific():
    set_calculator_mode("normal" if scientific_visible else "scientific")

def update_calculator_tab_label():
    """The Calculator tab doubles as its own status indicator — it shows
    '🧮 Calculator' in the default (muted) look for Normal mode, and swaps to
    '🔬 Scientific' in the highlighted (active) look when Scientific mode is
    on, so the current mode is visible without opening the dropdown."""
    tab = TAB_REFS.get("calculator")
    if tab is None:
        return
    if scientific_visible:
        tab["widget"].configure(text="🔬 Scientific")
    else:
        tab["widget"].configure(text="🧮 Calculator")
    set_tab_active(tab, scientific_visible)

# ---------------------------------------------------------------------------
# SINGLETON WINDOWS — prevents opening two Statistics windows etc., and lets
# the matching toolbar tab stay visually "active" for as long as its window
# is open, resetting automatically when the window is closed.
# ---------------------------------------------------------------------------
open_windows = {}   # key -> Toplevel or None
TAB_REFS = {}        # key -> tab dict built by make_tab()

def check_singleton_window(key):
    """Call at the top of an open_*_window() function. Returns True (having
    focused the existing window) if one is already open, so the caller can
    `return` immediately instead of creating a duplicate."""
    existing = open_windows.get(key)
    if existing is not None and existing.winfo_exists():
        existing.lift()
        existing.focus_force()
        return True
    return False

def register_singleton_window(key, win, tab_key=None, on_refresh=None):
    """Call right after creating `win` for tool `key`. Highlights the tab
    (directly via tab_key, or indirectly via on_refresh() for tools that
    share one tab, like the Utilities dropdown's four windows) while `win`
    stays open, and un-highlights it automatically when the window closes."""
    open_windows[key] = win

    def _activate(active):
        if on_refresh:
            on_refresh()
        elif tab_key is not None and tab_key in TAB_REFS:
            set_tab_active(TAB_REFS[tab_key], active)

    _activate(True)

    def _on_close():
        open_windows[key] = None
        _activate(False)
        win.destroy()

    win.protocol("WM_DELETE_WINDOW", _on_close)

def refresh_utilities_tab():
    """Utilities is one tab covering four windows (EMI, SIP, Percentage,
    Date) — it stays highlighted as long as any one of them is open."""
    any_open = any(
        open_windows.get(k) is not None and open_windows[k].winfo_exists()
        for k in ("emi", "sip", "percentage", "date")
    )
    if "utilities" in TAB_REFS:
        set_tab_active(TAB_REFS["utilities"], any_open)

# ---------------------------------------------------------------------------
# STATISTICS MODE (separate window)
# ---------------------------------------------------------------------------
def open_statistics_window():
    if check_singleton_window("statistics"):
        return
    t = THEMES[current_theme]
    win = Toplevel(root)
    register_singleton_window("statistics", win, tab_key="statistics")
    win.title("Statistics Mode")
    win.configure(bg=t["bg"])
    win.resizable(False, False)

    Label(win, text="Enter numbers separated by commas or spaces:",
          bg=t["bg"], fg=t["entry_fg"], font=("Segoe UI", 10, "bold")).pack(
        padx=15, pady=(15, 4), anchor="w")

    stats_entry = Entry(win, font=("Segoe UI", 12), bg=t["entry_bg"], fg=t["entry_fg"],
                         relief="flat")
    stats_entry.pack(fill="x", padx=15, ipady=8)

    result_text = Text(win, height=8, width=42, font=("Segoe UI", 10),
                        bg=t["hist_bg"], fg=t["hist_fg"], relief="flat", state="disabled")
    result_text.pack(padx=15, pady=10, fill="both")

    def calculate_stats():
        raw = stats_entry.get()
        parts = [p.strip() for p in raw.replace(",", " ").split() if p.strip()]
        try:
            nums = [float(p) for p in parts]
        except ValueError:
            messagebox.showerror("Statistics", "Please enter valid numbers only, "
                                  "separated by commas or spaces.")
            return
        if not nums:
            messagebox.showerror("Statistics", "Please enter at least one number.")
            return

        stats = compute_stats(nums)
        lines = [
            f"Count    : {stats['count']}",
            f"Sum      : {stats['sum']}",
            f"Mean     : {stats['mean']}",
            f"Median   : {stats['median']}",
            f"Mode     : {stats['mode']}",
            f"Std Dev  : {stats['stdev']}",
            f"Variance : {stats['variance']}",
        ]

        result_text.configure(state="normal")
        result_text.delete("1.0", END)
        result_text.insert("1.0", "\n".join(lines))
        result_text.configure(state="disabled")

    calc_btn = Button(win, text="Calculate", font=("Segoe UI", 10, "bold"),
                       command=calculate_stats, bg=t["eq_bg"], fg=t["eq_fg"],
                       relief="flat", cursor="hand2")
    calc_btn.pack(padx=15, pady=(0, 15), fill="x", ipady=8)

    Frame(win, height=1, bg=t["sci_bg"]).pack(fill="x", padx=15, pady=(0, 10))

    Label(win, text="Permutations (nPr) & Combinations (nCr)", bg=t["bg"],
          fg=t["entry_fg"], font=("Segoe UI", 10, "bold")).pack(padx=15, anchor="w")

    npr_frame = Frame(win, bg=t["bg"])
    npr_frame.pack(padx=15, pady=8, fill="x")

    Label(npr_frame, text="n:", bg=t["bg"], fg=t["entry_fg"]).grid(row=0, column=0)
    n_entry = Entry(npr_frame, width=6, bg=t["entry_bg"], fg=t["entry_fg"], relief="flat")
    n_entry.grid(row=0, column=1, padx=(4, 12), ipady=4)

    Label(npr_frame, text="r:", bg=t["bg"], fg=t["entry_fg"]).grid(row=0, column=2)
    r_entry = Entry(npr_frame, width=6, bg=t["entry_bg"], fg=t["entry_fg"], relief="flat")
    r_entry.grid(row=0, column=3, padx=(4, 12), ipady=4)

    npr_result = Label(win, text="", bg=t["bg"], fg=t["entry_fg"], font=("Segoe UI", 11, "bold"))
    npr_result.pack(padx=15, pady=(0, 15), anchor="w")

    def calc_npr_ncr(kind):
        try:
            n = int(n_entry.get())
            r = int(r_entry.get())
            if n < 0 or r < 0 or r > n:
                raise ValueError
        except ValueError:
            messagebox.showerror("nPr / nCr", "Enter valid whole numbers with 0 ≤ r ≤ n.")
            return
        if kind == "P":
            npr_result.configure(text=f"P({n}, {r}) = {npr(n, r)}")
        else:
            npr_result.configure(text=f"C({n}, {r}) = {ncr(n, r)}")

    btn_frame = Frame(npr_frame, bg=t["bg"])
    btn_frame.grid(row=0, column=4, padx=(6, 0))
    Button(btn_frame, text="nPr", command=lambda: calc_npr_ncr("P"), bg=t["func_bg"],
           fg=t["func_fg"], relief="flat", cursor="hand2").pack(side="left", padx=2, ipadx=6, ipady=4)
    Button(btn_frame, text="nCr", command=lambda: calc_npr_ncr("C"), bg=t["func_bg"],
           fg=t["func_fg"], relief="flat", cursor="hand2").pack(side="left", padx=2, ipadx=6, ipady=4)

# ---------------------------------------------------------------------------
# UNIT CONVERTER (separate window)
# ---------------------------------------------------------------------------
def open_converter_window():
    """Currency rates are fetched on a background thread so a slow/unreachable
    network never freezes the UI. The window opens immediately using the
    static offline table, then silently swaps in live rates if/when they
    arrive (only matters if the user picks Currency)."""
    if check_singleton_window("converter"):
        return
    t = THEMES[current_theme]
    win = Toplevel(root)
    register_singleton_window("converter", win, tab_key="converter")
    win.title("Unit Converter")
    win.configure(bg=t["bg"])
    win.resizable(False, False)

    rates_holder = {"rates": CURRENCY_STATIC_RATES, "live": False}

    category_var = StringVar(value="Length")
    from_var = StringVar()
    to_var = StringVar()

    Label(win, text="Category:", bg=t["bg"], fg=t["entry_fg"], font=("Segoe UI", 10, "bold")
          ).grid(row=0, column=0, columnspan=2, padx=15, pady=(15, 4), sticky="w")

    cat_menu = OptionMenu(win, category_var, "Length", "Weight", "Temperature", "Currency")
    cat_menu.configure(bg=t["func_bg"], fg=t["func_fg"], relief="flat", highlightthickness=0)
    cat_menu.grid(row=1, column=0, columnspan=2, padx=15, sticky="ew")

    Label(win, text="From:", bg=t["bg"], fg=t["entry_fg"], font=("Segoe UI", 9)
          ).grid(row=2, column=0, padx=(15, 4), pady=(10, 2), sticky="w")
    Label(win, text="To:", bg=t["bg"], fg=t["entry_fg"], font=("Segoe UI", 9)
          ).grid(row=2, column=1, padx=(4, 15), pady=(10, 2), sticky="w")

    from_menu_frame = Frame(win, bg=t["bg"])
    from_menu_frame.grid(row=3, column=0, padx=(15, 4), sticky="ew")
    to_menu_frame = Frame(win, bg=t["bg"])
    to_menu_frame.grid(row=3, column=1, padx=(4, 15), sticky="ew")

    def get_units_for(cat):
        if cat == "Length":
            return list(LENGTH_UNITS.keys())
        if cat == "Weight":
            return list(WEIGHT_UNITS.keys())
        if cat == "Temperature":
            return TEMPERATURE_UNITS
        if cat == "Currency":
            return sorted(rates_holder["rates"].keys())
        return []

    def rebuild_unit_menus(*args):
        for w in from_menu_frame.winfo_children():
            w.destroy()
        for w in to_menu_frame.winfo_children():
            w.destroy()
        units = get_units_for(category_var.get())
        if not units:
            return
        from_var.set(units[0])
        to_var.set(units[1] if len(units) > 1 else units[0])

        fm = OptionMenu(from_menu_frame, from_var, *units)
        fm.configure(bg=t["func_bg"], fg=t["func_fg"], relief="flat", highlightthickness=0)
        fm.pack(fill="x")

        tm = OptionMenu(to_menu_frame, to_var, *units)
        tm.configure(bg=t["func_bg"], fg=t["func_fg"], relief="flat", highlightthickness=0)
        tm.pack(fill="x")

    category_var.trace_add("write", rebuild_unit_menus)
    rebuild_unit_menus()

    Label(win, text="Value:", bg=t["bg"], fg=t["entry_fg"], font=("Segoe UI", 9)
          ).grid(row=4, column=0, columnspan=2, padx=15, pady=(12, 2), sticky="w")
    value_entry = Entry(win, font=("Segoe UI", 12), bg=t["entry_bg"], fg=t["entry_fg"], relief="flat")
    value_entry.grid(row=5, column=0, columnspan=2, padx=15, sticky="ew", ipady=8)

    result_label = Label(win, text="", bg=t["bg"], fg=t["eq_bg"], font=("Segoe UI", 13, "bold"))
    result_label.grid(row=7, column=0, columnspan=2, padx=15, pady=15, sticky="w")

    rates_note_var = StringVar(value="Fetching live exchange rates…")
    Label(win, textvariable=rates_note_var, bg=t["bg"], fg=t["sci_fg"], font=("Segoe UI", 8)
          ).grid(row=8, column=0, columnspan=2, padx=15, pady=(0, 15), sticky="w")

    def on_rates_fetched(rates):
        # Runs back on the Tk main thread via root.after — never touch widgets
        # directly from the background thread itself.
        if not win.winfo_exists():
            return
        if rates:
            rates_holder["rates"] = rates
            rates_holder["live"] = True
            rates_note_var.set("Using live exchange rates")
        else:
            rates_note_var.set("Offline — using approximate rates (no internet)")
        if category_var.get() == "Currency":
            rebuild_unit_menus()

    def fetch_in_background():
        rates = fetch_live_currency_rates()
        root.after(0, lambda: on_rates_fetched(rates))

    threading.Thread(target=fetch_in_background, daemon=True).start()

    def do_convert():
        raw = value_entry.get().strip()
        try:
            value = float(raw)
        except ValueError:
            messagebox.showerror("Unit Converter", "Please enter a valid number.")
            return
        cat = category_var.get()
        frm, to = from_var.get(), to_var.get()
        try:
            if cat == "Length":
                result = convert_length(value, frm, to)
            elif cat == "Weight":
                result = convert_weight(value, frm, to)
            elif cat == "Temperature":
                result = convert_temperature(value, frm, to)
            elif cat == "Currency":
                result = convert_currency(value, frm, to, rates_holder["rates"])
            else:
                return
        except Exception:
            messagebox.showerror("Unit Converter", "Could not perform that conversion.")
            return
        result_label.configure(text=f"{value} {frm} = {round(result, 6)} {to}")

    convert_btn = Button(win, text="Convert", font=("Segoe UI", 10, "bold"), command=do_convert,
                          bg=t["eq_bg"], fg=t["eq_fg"], relief="flat", cursor="hand2")
    convert_btn.grid(row=6, column=0, columnspan=2, padx=15, pady=(10, 0), sticky="ew", ipady=8)

    win.grid_columnconfigure(0, weight=1)
    win.grid_columnconfigure(1, weight=1)

# ---------------------------------------------------------------------------
# ABOUT WINDOW
# ---------------------------------------------------------------------------
def show_about():
    t = THEMES[current_theme]
    win = Toplevel(root)
    win.title(f"About {APP_NAME}")
    win.configure(bg=t["bg"])
    win.resizable(False, False)
    if app_icon is not None:
        win.iconphoto(True, app_icon)

    if app_icon is not None:
        Label(win, image=app_icon, bg=t["bg"]).pack(pady=(20, 8))

    Label(win, text=APP_NAME, font=("Segoe UI", 15, "bold"),
          bg=t["bg"], fg=t["entry_fg"]).pack()
    Label(win, text=f"Version {APP_VERSION}", font=("Segoe UI", 10),
          bg=t["bg"], fg=t["sci_fg"]).pack(pady=(2, 10))
    Label(win, text=APP_TAGLINE, font=("Segoe UI", 9, "italic"),
          bg=t["bg"], fg=t["sci_fg"]).pack()
    Label(win, text=f"Developed by: {APP_AUTHOR}", font=("Segoe UI", 10, "bold"),
          bg=t["bg"], fg=t["func_fg"]).pack(pady=(10, 4))

    Label(win, text="Normal + Scientific modes  •  Statistics  •  Unit Converter\n"
                     "EMI & Amortization  •  Date Calculator\n"
                     "Memory functions  •  History with export  •  Live clock\n"
                     "Light/Dark themes  •  Full keyboard support",
          font=("Segoe UI", 9), bg=t["bg"], fg=t["entry_fg"], justify="center"
          ).pack(padx=20, pady=(4, 16))

    Button(win, text="OK", font=("Segoe UI", 10, "bold"), command=win.destroy,
           bg=t["eq_bg"], fg=t["eq_fg"], relief="flat", cursor="hand2"
           ).pack(pady=(0, 18), ipadx=30, ipady=6)

def show_shortcuts():
    messagebox.showinfo(
        "Keyboard Shortcuts",
        "Enter = Calculate\n"
        "Backspace = Delete last digit\n"
        "Escape = Clear\n"
        "Q = Square root      S = Square\n"
        "R = Reciprocal (1/x)  P = Insert π\n"
        "Shift+E = Insert e\n"
        "Ctrl+C = Copy result"
    )

# ---------------------------------------------------------------------------
# SPLASH SCREEN
# ---------------------------------------------------------------------------
def show_splash_then_reveal():
    t = THEMES[current_theme]
    splash = Toplevel(root)
    splash.overrideredirect(True)
    splash.configure(bg=t["bg"])

    width, height = 320, 220
    screen_w = splash.winfo_screenwidth()
    screen_h = splash.winfo_screenheight()
    x = (screen_w - width) // 2
    y = (screen_h - height) // 2
    splash.geometry(f"{width}x{height}+{x}+{y}")

    border = Frame(splash, bg=t["eq_bg"])
    border.pack(fill="both", expand=True, padx=2, pady=2)
    inner = Frame(border, bg=t["bg"])
    inner.pack(fill="both", expand=True, padx=1, pady=1)

    if app_icon is not None:
        Label(inner, image=app_icon, bg=t["bg"]).pack(pady=(28, 10))

    Label(inner, text=APP_NAME, font=("Segoe UI", 14, "bold"),
          bg=t["bg"], fg=t["entry_fg"]).pack()
    Label(inner, text=f"Version {APP_VERSION}", font=("Segoe UI", 9),
          bg=t["bg"], fg=t["sci_fg"]).pack(pady=(2, 12))
    Label(inner, text="Loading...", font=("Segoe UI", 9, "italic"),
          bg=t["bg"], fg=t["sci_fg"]).pack()

    def reveal_main_window():
        splash.destroy()
        root.deiconify()
        root.lift()
        root.focus_force()

    root.after(1500, reveal_main_window)

# ---------------------------------------------------------------------------
# THEME
# ---------------------------------------------------------------------------
def apply_theme(name):
    global current_theme
    current_theme = name
    t = THEMES[name]

    root.configure(bg=t["bg"])

    for widget, kind in themed_widgets:
        if kind == "frame":
            widget.configure(bg=t["bg"])
        elif kind == "panel":
            widget.configure(bg=t["panel_bg"])
        elif kind == "panel_header":
            widget.configure(bg=t["panel_bg"], fg=t["panel_header"])
        elif kind == "bar_label":
            widget.configure(bg=t["bar_bg"], fg=t["bar_fg"])

    top_bar.configure(bg=t["bar_bg"])
    theme_btn.configure(bg=t["bar_bg"], fg=t["bar_fg"],
                         activebackground=t["bar_bg"], activeforeground=t["bar_fg"])
    theme_btn.base_bg = t["bar_bg"]
    copy_btn.configure(bg=t["bar_bg"], fg=t["bar_fg"],
                        activebackground=t["bar_bg"], activeforeground=t["bar_fg"])
    copy_btn.base_bg = t["bar_bg"]

    hist_bg = t["func_bg"] if history_visible else t["bar_bg"]
    hist_btn.configure(bg=hist_bg, fg=t["bar_fg"], activebackground=hist_bg, activeforeground=t["bar_fg"])
    hist_btn.base_bg = hist_bg

    # Tabs (Calculator, Statistics, Converter, Utilities) are flat — bg always
    # matches the toolbar. Re-apply each tab's stored active/inactive state so
    # switching themes doesn't accidentally reset which tool looks "current".
    for tab in TAB_REFS.values():
        tab["container"].configure(bg=t["bar_bg"])
        tab["widget"].configure(bg=t["bar_bg"], activebackground=t["bar_bg"])
        set_tab_active(tab, tab["active"])

    entry.configure(bg=t["entry_bg"], fg=t["entry_fg"], insertbackground=t["entry_fg"])

    angle_btn.configure(bg=t["sci_bg"], fg=t["sci_fg"],
                         activebackground=t["sci_bg"], activeforeground=t["sci_fg"])
    angle_btn.base_bg = t["sci_bg"]

    history_panel.configure(bg=t["panel_bg"])
    history_list.configure(bg=t["hist_bg"], fg=t["hist_fg"],
                            selectbackground=t["hist_sel"], highlightthickness=0)
    clear_hist_btn.configure(bg=t["func_bg"], fg=t["func_fg"],
                              activebackground=t["func_bg"], activeforeground=t["func_fg"])
    clear_hist_btn.base_bg = t["func_bg"]
    export_hist_btn.configure(bg=t["func_bg"], fg=t["func_fg"],
                               activebackground=t["func_bg"], activeforeground=t["func_fg"])
    export_hist_btn.base_bg = t["func_bg"]

    status_bar.configure(bg=t["bar_bg"])
    for lbl in status_labels:
        lbl.configure(bg=t["bar_bg"], fg=t["bar_fg"])

    for widget, role in buttons:
        if role == "digit":
            bg, fg = t["digit_bg"], t["digit_fg"]
        elif role == "func":
            bg, fg = t["func_bg"], t["func_fg"]
        elif role == "op":
            bg, fg = t["func_bg"], t["op_fg"]
        elif role == "eq":
            bg, fg = t["eq_bg"], t["eq_fg"]
        elif role == "sci":
            bg, fg = t["sci_bg"], t["sci_fg"]
        elif role == "mem":
            bg, fg = t["mem_bg"], t["mem_fg"]
        widget.configure(bg=bg, fg=fg, activebackground=bg, activeforeground=fg)
        widget.base_bg = bg

    style_treeview()
    update_status_bar()

def toggle_theme():
    apply_theme("light" if current_theme == "dark" else "dark")

def set_icon_active(btn, active):
    t = THEMES[current_theme]
    bg = t["func_bg"] if active else t["bar_bg"]
    btn.configure(bg=bg)
    btn.base_bg = bg

def style_treeview():
    """ttk widgets use a global style registry, not per-widget bg/fg options,
    so every Treeview in the app (EMI schedule, CSV preview) re-themes
    automatically whenever this runs — no need to touch each window."""
    t = THEMES[current_theme]
    style = ttk.Style()
    try:
        style.theme_use("clam")  # 'clam' is the theme that actually respects color overrides cross-platform
    except Exception:
        pass
    style.configure("Custom.Treeview",
                     background=t["hist_bg"], fieldbackground=t["hist_bg"],
                     foreground=t["hist_fg"], rowheight=24, borderwidth=0)
    style.configure("Custom.Treeview.Heading",
                     background=t["func_bg"], foreground=t["func_fg"],
                     font=("Segoe UI", 9, "bold"), relief="flat")
    style.map("Custom.Treeview", background=[("selected", t["hist_sel"])])
    style.map("Custom.Treeview.Heading", background=[("active", t["func_bg"])])

# ---------------------------------------------------------------------------
# HOVER EFFECTS
# ---------------------------------------------------------------------------
def on_enter(event):
    btn = event.widget
    base = getattr(btn, "base_bg", None)
    if base is None or not (base.startswith("#") and len(base) == 7):
        return
    shift = 25 if current_theme == "dark" else -20
    btn.configure(bg=adjust_color(base, shift))

def on_leave(event):
    btn = event.widget
    base = getattr(btn, "base_bg", None)
    if base is None or not (base.startswith("#") and len(base) == 7):
        return
    btn.configure(bg=base)

def set_tab_active(tab, active):
    """Tabs are flat (background always matches the toolbar) — 'active' is
    shown purely through text color + a thin colored underline, so only the
    tool currently in use stands out and everything else stays quiet."""
    t = THEMES[current_theme]
    tab["active"] = active
    if active:
        tab["widget"].configure(fg=tab["accent"], font=tab["font_bold"])
        tab["underline"].configure(bg=tab["accent"])
    else:
        tab["widget"].configure(fg=t["bar_fg"], font=tab["font_normal"])
        tab["underline"].configure(bg=t["bar_bg"])

# ---------------------------------------------------------------------------
# EMI & AMORTIZATION (separate window)
# ---------------------------------------------------------------------------
def open_emi_window():
    if check_singleton_window("emi"):
        return
    t = THEMES[current_theme]
    win = Toplevel(root)
    register_singleton_window("emi", win, on_refresh=refresh_utilities_tab)
    win.title("EMI & Amortization Calculator")
    win.configure(bg=t["bg"])
    win.resizable(False, False)

    form = Frame(win, bg=t["bg"])
    form.pack(padx=15, pady=15, fill="x")

    def labeled_entry(parent, label_text, row):
        Label(parent, text=label_text, bg=t["bg"], fg=t["entry_fg"],
              font=("Segoe UI", 10)).grid(row=row, column=0, sticky="w", pady=6)
        e = Entry(parent, font=("Segoe UI", 11), bg=t["entry_bg"], fg=t["entry_fg"], relief="flat")
        e.grid(row=row, column=1, sticky="ew", padx=(10, 0), ipady=6, pady=6)
        return e

    form.grid_columnconfigure(1, weight=1)
    principal_entry = labeled_entry(form, "Loan Amount", 0)
    rate_entry = labeled_entry(form, "Annual Interest Rate (%)", 1)
    tenure_entry = labeled_entry(form, "Tenure (months)", 2)

    result_frame = Frame(win, bg=t["panel_bg"])
    result_frame.pack(padx=15, fill="x", pady=(0, 10))
    emi_label = Label(result_frame, text="EMI: —", font=("Segoe UI", 18, "bold"),
                       bg=t["panel_bg"], fg=t["eq_bg"])
    emi_label.pack(pady=(12, 2))
    summary_label = Label(result_frame, text="Total Interest: —      Total Payment: —",
                           font=("Segoe UI", 10), bg=t["panel_bg"], fg=t["entry_fg"])
    summary_label.pack(pady=(0, 12))

    columns = ("month", "emi", "principal", "interest", "balance")
    tree = ttk.Treeview(win, columns=columns, show="headings", height=10, style="Custom.Treeview")
    headings = {"month": "Month", "emi": "EMI", "principal": "Principal",
                "interest": "Interest", "balance": "Balance"}
    for col in columns:
        tree.heading(col, text=headings[col])
        tree.column(col, width=110, anchor="center")
    tree.pack(padx=15, fill="both", expand=True)
    scrollbar = ttk.Scrollbar(win, orient="vertical", command=tree.yview)
    tree.configure(yscrollcommand=scrollbar.set)

    schedule_holder = {"rows": []}

    def calculate():
        try:
            principal = float(principal_entry.get())
            rate = float(rate_entry.get())
            tenure = int(tenure_entry.get())
        except ValueError:
            messagebox.showerror("EMI Calculator", "Please enter valid numbers in every field.")
            return
        try:
            emi, total_interest, total_payment = calculate_emi(principal, rate, tenure)
            schedule = generate_amortization_schedule(principal, rate, tenure)
        except ValueError as e:
            messagebox.showerror("EMI Calculator", str(e))
            return

        emi_label.configure(text=f"EMI: {emi:,.2f}")
        summary_label.configure(
            text=f"Total Interest: {total_interest:,.2f}      Total Payment: {total_payment:,.2f}"
        )

        for row in tree.get_children():
            tree.delete(row)
        for month, m_emi, m_principal, m_interest, m_balance in schedule:
            tree.insert("", "end", values=(
                month, f"{m_emi:,.2f}", f"{m_principal:,.2f}", f"{m_interest:,.2f}", f"{m_balance:,.2f}"
            ))
        schedule_holder["rows"] = schedule

        tenure_label = f"{tenure // 12} Years" if tenure % 12 == 0 else f"{tenure} months"
        add_to_history(f"EMI: {principal:,.0f} @ {rate}% for {tenure_label}", f"{emi:,.2f}")

    def export_schedule():
        if not schedule_holder["rows"]:
            messagebox.showinfo("Export Schedule", "Calculate a schedule first.")
            return
        path = filedialog.asksaveasfilename(
            defaultextension=".csv", filetypes=[("CSV file", "*.csv")],
            initialfile="amortization_schedule.csv", title="Export Amortization Schedule"
        )
        if not path:
            return
        try:
            with open(path, "w", newline="", encoding="utf-8") as f:
                writer = csv.writer(f)
                writer.writerow(["Month", "EMI", "Principal", "Interest", "Balance"])
                for month, m_emi, m_principal, m_interest, m_balance in schedule_holder["rows"]:
                    writer.writerow([month, f"{m_emi:.2f}", f"{m_principal:.2f}",
                                      f"{m_interest:.2f}", f"{m_balance:.2f}"])
            messagebox.showinfo("Export Schedule", f"Schedule exported to:\n{path}")
            open_file_externally(path)
        except Exception as e:
            messagebox.showerror("Export Schedule", f"Could not export:\n{e}")

    btn_row = Frame(win, bg=t["bg"])
    btn_row.pack(padx=15, pady=12, fill="x")
    calc_btn = Button(btn_row, text="Calculate EMI", font=("Segoe UI", 10, "bold"),
                       command=calculate, bg=t["eq_bg"], fg=t["eq_fg"],
                       relief="flat", cursor="hand2")
    calc_btn.pack(side="left", fill="x", expand=True, ipady=8, padx=(0, 6))
    export_btn = Button(btn_row, text="Export Schedule (CSV)", font=("Segoe UI", 10, "bold"),
                         command=export_schedule, bg=t["func_bg"], fg=t["func_fg"],
                         relief="flat", cursor="hand2")
    export_btn.pack(side="left", fill="x", expand=True, ipady=8, padx=(6, 0))

# ---------------------------------------------------------------------------
# DATE CALCULATOR (separate window)
# ---------------------------------------------------------------------------
def open_date_calculator_window():
    if check_singleton_window("date"):
        return
    t = THEMES[current_theme]
    win = Toplevel(root)
    register_singleton_window("date", win, on_refresh=refresh_utilities_tab)
    win.title("Date Calculator")
    win.configure(bg=t["bg"])
    win.resizable(False, False)

    # --- Section 1: Difference between two dates ---
    Label(win, text="Date Difference", font=("Segoe UI", 12, "bold"),
          bg=t["bg"], fg=t["entry_fg"]).pack(padx=15, pady=(15, 6), anchor="w")

    diff_frame = Frame(win, bg=t["bg"])
    diff_frame.pack(padx=15, fill="x")
    diff_frame.grid_columnconfigure(1, weight=1)

    Label(diff_frame, text="Start Date (YYYY-MM-DD)", bg=t["bg"], fg=t["entry_fg"],
          font=("Segoe UI", 9)).grid(row=0, column=0, sticky="w", pady=4)
    start_entry = Entry(diff_frame, font=("Segoe UI", 11), bg=t["entry_bg"],
                         fg=t["entry_fg"], relief="flat")
    start_entry.grid(row=0, column=1, sticky="ew", padx=(10, 0), ipady=6, pady=4)

    Label(diff_frame, text="End Date (YYYY-MM-DD)", bg=t["bg"], fg=t["entry_fg"],
          font=("Segoe UI", 9)).grid(row=1, column=0, sticky="w", pady=4)
    end_entry = Entry(diff_frame, font=("Segoe UI", 11), bg=t["entry_bg"],
                       fg=t["entry_fg"], relief="flat")
    end_entry.grid(row=1, column=1, sticky="ew", padx=(10, 0), ipady=6, pady=4)

    diff_result = Label(win, text="", font=("Segoe UI", 11, "bold"),
                         bg=t["bg"], fg=t["eq_bg"], justify="left")
    diff_result.pack(padx=15, pady=(8, 4), anchor="w")

    def calculate_difference():
        try:
            d1 = parse_date(start_entry.get())
            d2 = parse_date(end_entry.get())
        except ValueError as e:
            messagebox.showerror("Date Calculator", str(e))
            return
        years, months, days, total_days = human_date_diff(d1, d2)
        diff_result.configure(
            text=f"{years} years, {months} months, {days} days\n(Total: {total_days:,} days)"
        )
        add_to_history(f"Date Diff: {d2.strftime(DATE_FORMAT)} - {d1.strftime(DATE_FORMAT)}",
                        f"{total_days} Days")

    Button(win, text="Calculate Difference", font=("Segoe UI", 10, "bold"),
           command=calculate_difference, bg=t["eq_bg"], fg=t["eq_fg"],
           relief="flat", cursor="hand2").pack(padx=15, fill="x", ipady=7, pady=(0, 15))

    Frame(win, height=1, bg=t["sci_bg"]).pack(fill="x", padx=15, pady=(0, 10))

    # --- Section 2: Add / subtract days ---
    Label(win, text="Add / Subtract Days", font=("Segoe UI", 12, "bold"),
          bg=t["bg"], fg=t["entry_fg"]).pack(padx=15, pady=(0, 6), anchor="w")

    add_frame = Frame(win, bg=t["bg"])
    add_frame.pack(padx=15, fill="x")
    add_frame.grid_columnconfigure(1, weight=1)

    Label(add_frame, text="Base Date (YYYY-MM-DD)", bg=t["bg"], fg=t["entry_fg"],
          font=("Segoe UI", 9)).grid(row=0, column=0, sticky="w", pady=4)
    base_entry = Entry(add_frame, font=("Segoe UI", 11), bg=t["entry_bg"],
                        fg=t["entry_fg"], relief="flat")
    base_entry.grid(row=0, column=1, sticky="ew", padx=(10, 0), ipady=6, pady=4)

    Label(add_frame, text="Days (negative to subtract)", bg=t["bg"], fg=t["entry_fg"],
          font=("Segoe UI", 9)).grid(row=1, column=0, sticky="w", pady=4)
    days_entry = Entry(add_frame, font=("Segoe UI", 11), bg=t["entry_bg"],
                        fg=t["entry_fg"], relief="flat")
    days_entry.grid(row=1, column=1, sticky="ew", padx=(10, 0), ipady=6, pady=4)

    add_result = Label(win, text="", font=("Segoe UI", 11, "bold"),
                        bg=t["bg"], fg=t["eq_bg"])
    add_result.pack(padx=15, pady=(8, 4), anchor="w")

    def calculate_add():
        try:
            base = parse_date(base_entry.get())
            num_days = int(days_entry.get())
        except ValueError as e:
            messagebox.showerror("Date Calculator", str(e) if "Invalid date" in str(e)
                                  else "Days must be a whole number.")
            return
        result_date = add_days_to_date(base, num_days)
        add_result.configure(text=f"Result: {result_date.strftime(DATE_FORMAT)} "
                                   f"({result_date.strftime('%A')})")
        sign = "+" if num_days >= 0 else "-"
        add_to_history(f"{base.strftime(DATE_FORMAT)} {sign} {abs(num_days)} days",
                        result_date.strftime(DATE_FORMAT))

    Button(win, text="Calculate Date", font=("Segoe UI", 10, "bold"),
           command=calculate_add, bg=t["func_bg"], fg=t["func_fg"],
           relief="flat", cursor="hand2").pack(padx=15, fill="x", ipady=7, pady=(0, 15))


# ---------------------------------------------------------------------------
# PERCENTAGE / DISCOUNT CALCULATOR (separate window)
# ---------------------------------------------------------------------------
def open_percentage_window():
    if check_singleton_window("percentage"):
        return
    t = THEMES[current_theme]
    win = Toplevel(root)
    register_singleton_window("percentage", win, on_refresh=refresh_utilities_tab)
    win.title("Percentage Calculator")
    win.configure(bg=t["bg"])
    win.resizable(False, False)

    def section_title(text):
        Label(win, text=text, font=("Segoe UI", 12, "bold"),
              bg=t["bg"], fg=t["entry_fg"]).pack(padx=15, pady=(15, 6), anchor="w")

    def divider():
        Frame(win, height=1, bg=t["sci_bg"]).pack(fill="x", padx=15, pady=(10, 0))

    def two_entry_row(parent, label1, label2):
        row = Frame(parent, bg=t["bg"])
        row.pack(padx=15, fill="x")
        row.grid_columnconfigure(1, weight=1)
        row.grid_columnconfigure(3, weight=1)
        Label(row, text=label1, bg=t["bg"], fg=t["entry_fg"], font=("Segoe UI", 9)
              ).grid(row=0, column=0, sticky="w")
        e1 = Entry(row, font=("Segoe UI", 11), bg=t["entry_bg"], fg=t["entry_fg"],
                   relief="flat", width=10)
        e1.grid(row=0, column=1, sticky="ew", padx=(6, 14), ipady=6)
        Label(row, text=label2, bg=t["bg"], fg=t["entry_fg"], font=("Segoe UI", 9)
              ).grid(row=0, column=2, sticky="w")
        e2 = Entry(row, font=("Segoe UI", 11), bg=t["entry_bg"], fg=t["entry_fg"],
                   relief="flat", width=10)
        e2.grid(row=0, column=3, sticky="ew", padx=(6, 0), ipady=6)
        return e1, e2

    # --- Section 1: X% of Y ---
    section_title("X% of Y")
    pct_entry, base_entry = two_entry_row(win, "Percent (%)", "Of value")
    result1 = Label(win, text="", font=("Segoe UI", 12, "bold"), bg=t["bg"], fg=t["eq_bg"])
    result1.pack(padx=15, pady=(8, 4), anchor="w")

    def calc_percent_of():
        try:
            pct = float(pct_entry.get())
            base = float(base_entry.get())
        except ValueError:
            messagebox.showerror("Percentage Calculator", "Enter valid numbers in both fields.")
            return
        result = percent_of(pct, base)
        result1.configure(text=f"{pct}% of {base:,.2f} = {result:,.2f}")
        add_to_history(f"{base:,.0f} × {pct}%", f"{result:,.2f}")

    Button(win, text="Calculate", font=("Segoe UI", 10, "bold"), command=calc_percent_of,
           bg=t["eq_bg"], fg=t["eq_fg"], relief="flat", cursor="hand2"
           ).pack(padx=15, fill="x", ipady=7, pady=(0, 12))
    divider()

    # --- Section 2: X is what % of Y ---
    section_title("X is what % of Y")
    part_entry, of_entry = two_entry_row(win, "Value (X)", "Of value (Y)")
    result2 = Label(win, text="", font=("Segoe UI", 12, "bold"), bg=t["bg"], fg=t["eq_bg"])
    result2.pack(padx=15, pady=(8, 4), anchor="w")

    def calc_what_percent():
        try:
            part = float(part_entry.get())
            of_value = float(of_entry.get())
        except ValueError:
            messagebox.showerror("Percentage Calculator", "Enter valid numbers in both fields.")
            return
        try:
            result = what_percent(part, of_value)
        except ValueError as e:
            messagebox.showerror("Percentage Calculator", str(e))
            return
        result2.configure(text=f"{part:,.2f} is {result:,.4f}% of {of_value:,.2f}")
        add_to_history(f"{part:,.0f} is what % of {of_value:,.0f}", f"{result:,.4f}%")

    Button(win, text="Calculate", font=("Segoe UI", 10, "bold"), command=calc_what_percent,
           bg=t["eq_bg"], fg=t["eq_fg"], relief="flat", cursor="hand2"
           ).pack(padx=15, fill="x", ipady=7, pady=(0, 12))
    divider()

    # --- Section 3: Increase / Decrease by % (discount / markup) ---
    section_title("Increase / Decrease by %  (e.g. discount, markup, tax)")
    value_entry, change_pct_entry = two_entry_row(win, "Value", "Percent (%)")

    direction_var = StringVar(value="increase")
    direction_row = Frame(win, bg=t["bg"])
    direction_row.pack(padx=15, pady=(8, 0), fill="x")
    Radiobutton(direction_row, text="Increase (markup / tax)", variable=direction_var,
                value="increase", bg=t["bg"], fg=t["entry_fg"], selectcolor=t["entry_bg"],
                activebackground=t["bg"], font=("Segoe UI", 9)).pack(side="left")
    Radiobutton(direction_row, text="Decrease (discount)", variable=direction_var,
                value="decrease", bg=t["bg"], fg=t["entry_fg"], selectcolor=t["entry_bg"],
                activebackground=t["bg"], font=("Segoe UI", 9)).pack(side="left", padx=(16, 0))

    result3 = Label(win, text="", font=("Segoe UI", 12, "bold"), bg=t["bg"], fg=t["eq_bg"])
    result3.pack(padx=15, pady=(8, 4), anchor="w")

    def calc_percent_change():
        try:
            value = float(value_entry.get())
            pct = float(change_pct_entry.get())
        except ValueError:
            messagebox.showerror("Percentage Calculator", "Enter valid numbers in both fields.")
            return
        increase = direction_var.get() == "increase"
        new_value, difference = percent_change(value, pct, increase=increase)
        verb = "increased" if increase else "decreased"
        result3.configure(text=f"{value:,.2f} {verb} by {pct}% = {new_value:,.2f} "
                                f"({'+' if difference >= 0 else ''}{difference:,.2f})")
        sign = "+" if increase else "-"
        add_to_history(f"{value:,.0f} {sign} {pct}%", f"{new_value:,.2f}")

    Button(win, text="Calculate", font=("Segoe UI", 10, "bold"), command=calc_percent_change,
           bg=t["func_bg"], fg=t["func_fg"], relief="flat", cursor="hand2"
           ).pack(padx=15, fill="x", ipady=7, pady=(0, 15))


# ---------------------------------------------------------------------------
# SIP & COMPOUND INTEREST CALCULATOR (separate window)
# ---------------------------------------------------------------------------
def open_sip_window():
    if check_singleton_window("sip"):
        return
    t = THEMES[current_theme]
    win = Toplevel(root)
    register_singleton_window("sip", win, on_refresh=refresh_utilities_tab)
    win.title("SIP & Compound Interest Calculator")
    win.configure(bg=t["bg"])
    win.resizable(False, False)

    def labeled_entry(parent, label_text, row, default=""):
        Label(parent, text=label_text, bg=t["bg"], fg=t["entry_fg"],
              font=("Segoe UI", 10)).grid(row=row, column=0, sticky="w", pady=6)
        e = Entry(parent, font=("Segoe UI", 11), bg=t["entry_bg"], fg=t["entry_fg"], relief="flat")
        e.grid(row=row, column=1, sticky="ew", padx=(10, 0), ipady=6, pady=6)
        if default:
            e.insert(0, default)
        return e

    # --- Section 1: SIP (monthly investment) ---
    Label(win, text="SIP — Monthly Investment", font=("Segoe UI", 12, "bold"),
          bg=t["bg"], fg=t["entry_fg"]).pack(padx=15, pady=(15, 6), anchor="w")

    sip_form = Frame(win, bg=t["bg"])
    sip_form.pack(padx=15, fill="x")
    sip_form.grid_columnconfigure(1, weight=1)
    sip_monthly_entry = labeled_entry(sip_form, "Monthly Investment", 0)
    sip_rate_entry = labeled_entry(sip_form, "Expected Annual Return (%)", 1)
    sip_years_entry = labeled_entry(sip_form, "Duration (years)", 2)

    sip_result = Label(win, text="", font=("Segoe UI", 11, "bold"),
                        bg=t["bg"], fg=t["eq_bg"], justify="left")
    sip_result.pack(padx=15, pady=(8, 4), anchor="w")

    def calculate_sip():
        try:
            monthly = float(sip_monthly_entry.get())
            rate = float(sip_rate_entry.get())
            years = float(sip_years_entry.get())
        except ValueError:
            messagebox.showerror("SIP Calculator", "Please enter valid numbers in every field.")
            return
        try:
            future_value, invested, gains = calculate_sip_future_value(monthly, rate, years)
        except ValueError as e:
            messagebox.showerror("SIP Calculator", str(e))
            return
        sip_result.configure(
            text=f"Future Value: {future_value:,.2f}\n"
                 f"Total Invested: {invested:,.2f}      Est. Returns: {gains:,.2f}"
        )
        add_to_history(f"SIP: {monthly:,.0f}/mo @ {rate}% for {years:g}y", f"{future_value:,.2f}")

    Button(win, text="Calculate SIP", font=("Segoe UI", 10, "bold"), command=calculate_sip,
           bg=t["eq_bg"], fg=t["eq_fg"], relief="flat", cursor="hand2"
           ).pack(padx=15, fill="x", ipady=7, pady=(0, 15))

    Frame(win, height=1, bg=t["sci_bg"]).pack(fill="x", padx=15, pady=(0, 10))

    # --- Section 2: Lump Sum (compound interest) ---
    Label(win, text="Lump Sum — Compound Interest", font=("Segoe UI", 12, "bold"),
          bg=t["bg"], fg=t["entry_fg"]).pack(padx=15, pady=(0, 6), anchor="w")

    ci_form = Frame(win, bg=t["bg"])
    ci_form.pack(padx=15, fill="x")
    ci_form.grid_columnconfigure(1, weight=1)
    ci_principal_entry = labeled_entry(ci_form, "Principal Amount", 0)
    ci_rate_entry = labeled_entry(ci_form, "Annual Interest Rate (%)", 1)
    ci_years_entry = labeled_entry(ci_form, "Duration (years)", 2)
    ci_compounds_entry = labeled_entry(ci_form, "Compounds per Year", 3, default="1")

    ci_result = Label(win, text="", font=("Segoe UI", 11, "bold"),
                       bg=t["bg"], fg=t["eq_bg"], justify="left")
    ci_result.pack(padx=15, pady=(8, 4), anchor="w")

    def calculate_ci():
        try:
            principal = float(ci_principal_entry.get())
            rate = float(ci_rate_entry.get())
            years = float(ci_years_entry.get())
            compounds = int(ci_compounds_entry.get())
        except ValueError:
            messagebox.showerror("Compound Interest", "Please enter valid numbers in every field.")
            return
        try:
            amount, interest = calculate_compound_interest(principal, rate, years, compounds)
        except ValueError as e:
            messagebox.showerror("Compound Interest", str(e))
            return
        ci_result.configure(
            text=f"Maturity Amount: {amount:,.2f}\nTotal Interest: {interest:,.2f}"
        )
        add_to_history(f"Compound: {principal:,.0f} @ {rate}% for {years:g}y", f"{amount:,.2f}")

    Button(win, text="Calculate Compound Interest", font=("Segoe UI", 10, "bold"),
           command=calculate_ci, bg=t["func_bg"], fg=t["func_fg"],
           relief="flat", cursor="hand2").pack(padx=15, fill="x", ipady=7, pady=(0, 15))


# ---------------------------------------------------------------------------
# MENU BAR
# ---------------------------------------------------------------------------
menubar = Menu(root)

file_menu = Menu(menubar, tearoff=0)
file_menu.add_command(label="Export History...", command=export_history)
file_menu.add_separator()
file_menu.add_command(label="Exit", command=root.quit)
menubar.add_cascade(label="File", menu=file_menu)

edit_menu = Menu(menubar, tearoff=0)
edit_menu.add_command(label="Clear", command=clear)
edit_menu.add_command(label="Copy Result", command=copy_result)
edit_menu.add_command(label="Clear History", command=clear_history)
edit_menu.add_separator()
edit_menu.add_command(label="Memory Subtract (M-)", command=mem_subtract)
menubar.add_cascade(label="Edit", menu=edit_menu)

view_menu = Menu(menubar, tearoff=0)
view_menu.add_command(label="Toggle Theme", command=toggle_theme)
view_menu.add_command(label="Toggle Scientific Mode", command=toggle_scientific)
view_menu.add_command(label="Toggle History Panel", command=toggle_history)
menubar.add_cascade(label="View", menu=view_menu)

tools_menu = Menu(menubar, tearoff=0)
tools_menu.add_command(label="Statistics Mode", command=open_statistics_window)
tools_menu.add_command(label="Unit Converter", command=open_converter_window)
tools_menu.add_separator()
tools_menu.add_command(label="EMI & Amortization", command=open_emi_window)
tools_menu.add_command(label="SIP & Compound Interest", command=open_sip_window)
tools_menu.add_command(label="Percentage Calculator", command=open_percentage_window)
tools_menu.add_command(label="Date Calculator", command=open_date_calculator_window)
menubar.add_cascade(label="Tools", menu=tools_menu)

help_menu = Menu(menubar, tearoff=0)
help_menu.add_command(label="Keyboard Shortcuts", command=show_shortcuts)
help_menu.add_command(label="About", command=show_about)
menubar.add_cascade(label="Help", menu=help_menu)

root.config(menu=menubar)

# ---------------------------------------------------------------------------
# UI CONSTRUCTION
# ---------------------------------------------------------------------------
root.grid_columnconfigure(0, weight=0)
root.grid_columnconfigure(1, weight=0)
root.grid_rowconfigure(0, weight=1)
root.grid_rowconfigure(1, weight=0)  # status bar row — fixed height, never stretches

left_frame = Frame(root)
left_frame.grid(row=0, column=0, sticky="n")
themed_widgets.append((left_frame, "frame"))

for i in range(3, 7):
    left_frame.grid_columnconfigure(i, weight=1)
for i in range(3):
    left_frame.grid_columnconfigure(i, weight=0, minsize=0)

top_bar = Frame(left_frame)
top_bar.grid(row=0, column=0, columnspan=7, sticky="ew", padx=10, pady=(8, 0))

icon_font = ("Segoe UI", 10)
tab_font_normal = ("Segoe UI", 8)
tab_font_bold = ("Segoe UI", 8, "bold")

# Category accent colors — used only for the active-state text + underline,
# never as a solid button background, so the toolbar stays flat and quiet
# until a tool is actually in use.
CAT_CALC_BG = "#2563EB"
CAT_STATS_BG = "#16A34A"
CAT_CONV_BG = "#D97706"
CAT_UTIL_BG = "#7C3AED"

def make_tab(parent, key, text, accent_color, is_menubutton=False):
    """A flat tab: an icon+label widget with a thin underline beneath it.
    Muted/grey by default; set_tab_active() switches it to the accent color
    (text + underline) when this tool is the one currently in use."""
    t = THEMES[current_theme]
    container = Frame(parent, bg=t["bar_bg"])
    container.pack(side="left", padx=(0, 1))

    if is_menubutton:
        widget = Menubutton(container, text=text, font=tab_font_normal,
                             bg=t["bar_bg"], fg=t["bar_fg"],
                             activebackground=t["bar_bg"], activeforeground=accent_color,
                             relief="flat", cursor="hand2", padx=7, pady=2, bd=0)
    else:
        widget = Button(container, text=text, font=tab_font_normal,
                         bg=t["bar_bg"], fg=t["bar_fg"],
                         activebackground=t["bar_bg"], activeforeground=accent_color,
                         relief="flat", cursor="hand2", padx=7, pady=2, bd=0)
    widget.pack(side="top")

    underline = Frame(container, height=2, bg=t["bar_bg"])
    underline.pack(side="bottom", fill="x")

    tab = {
        "widget": widget, "underline": underline, "container": container,
        "accent": accent_color, "font_normal": tab_font_normal, "font_bold": tab_font_bold,
        "active": False,
    }
    TAB_REFS[key] = tab
    themed_widgets.append((container, "frame"))
    return tab

def make_icon_btn(parent, icon, cmd, tooltip_text):
    b = Button(parent, text=icon, font=icon_font, relief="flat", cursor="hand2",
               command=cmd, width=2, bd=0)
    b.pack(side="right", padx=(2, 0))
    b.bind("<Enter>", on_enter)
    b.bind("<Leave>", on_leave)
    ToolTip(b, tooltip_text)
    return b

# --- Icon-only controls, right-aligned (Settings removed — its contents are
# already reachable via View > Toggle Theme and Help > Shortcuts/About) ---
theme_btn = make_icon_btn(top_bar, "🌓", toggle_theme, "Switch light / dark theme")
copy_btn = make_icon_btn(top_bar, "📋", copy_result, "Copy result to clipboard")
hist_btn = make_icon_btn(top_bar, "📜", toggle_history, "Show / hide history panel")

# --- Calculator (Normal / Scientific) — a tab, not a colored block. Its own
# label switches between "🧮 Calculator" and "🔬 Scientific" to double as a
# mode indicator (see update_calculator_tab_label). ---
calc_mode_var = StringVar(value="normal")
calc_tab = make_tab(top_bar, "calculator", "🧮 Calculator", CAT_CALC_BG, is_menubutton=True)
calc_menu = Menu(calc_tab["widget"], tearoff=0)
calc_tab["widget"].configure(menu=calc_menu)
calc_menu.add_radiobutton(label="Normal Calculator", variable=calc_mode_var, value="normal",
                           command=lambda: set_calculator_mode("normal"))
calc_menu.add_radiobutton(label="Scientific Calculator", variable=calc_mode_var, value="scientific",
                           command=lambda: set_calculator_mode("scientific"))

# --- Statistics (direct action) — highlighted while its window is open ---
stats_tab = make_tab(top_bar, "statistics", "📊 Statistics", CAT_STATS_BG)
stats_tab["widget"].configure(command=open_statistics_window)

# --- Unit Converter (direct action) — highlighted while its window is open ---
converter_tab = make_tab(top_bar, "converter", "📏 Converter", CAT_CONV_BG)
converter_tab["widget"].configure(command=open_converter_window)

# --- Utilities dropdown: EMI, SIP, Percentage, Date — highlighted while any
# one of the four is open (see refresh_utilities_tab) ---
util_tab = make_tab(top_bar, "utilities", "🛠 Utilities", CAT_UTIL_BG, is_menubutton=True)
util_menu = Menu(util_tab["widget"], tearoff=0)
util_tab["widget"].configure(menu=util_menu)
util_menu.add_command(label="EMI Calculator", command=open_emi_window)
util_menu.add_command(label="SIP Calculator", command=open_sip_window)
util_menu.add_command(label="Percentage Calculator", command=open_percentage_window)
util_menu.add_command(label="Date Calculator", command=open_date_calculator_window)

entry = Entry(left_frame, textvariable=display, font=("Segoe UI", 20, "bold"),
              borderwidth=0, justify="right", relief="flat")
entry.grid(row=1, column=0, columnspan=7, padx=12, pady=(8, 6), ipady=8, sticky="ew")

btn_font = ("Segoe UI", 13, "bold")
sci_font = ("Segoe UI", 10, "bold")
mem_font = ("Segoe UI", 9, "bold")

def make(parent, txt, r, c, cmd, role, font=btn_font, scientific_only=False):
    b = Button(parent, text=txt, font=font, relief="flat", cursor="hand2", command=cmd)
    b.grid(row=r, column=c, padx=4, pady=3, ipadx=3, ipady=6, sticky="nsew")
    b.bind("<Enter>", on_enter)
    b.bind("<Leave>", on_leave)
    buttons.append((b, role))
    if scientific_only:
        sci_widgets.append(b)
        b.grid_remove()
    return b

make(left_frame, "Rand", 2, 0, random_fn, "sci", font=sci_font, scientific_only=True)
make(left_frame, "MS", 2, 3, mem_store, "mem", font=mem_font)
make(left_frame, "MC", 2, 4, mem_clear, "mem", font=mem_font)
make(left_frame, "MR", 2, 5, mem_recall, "mem", font=mem_font)
make(left_frame, "M+", 2, 6, mem_add, "mem", font=mem_font)

angle_btn = Button(left_frame, text=angle_mode, font=sci_font, relief="flat",
                    cursor="hand2", command=toggle_angle_mode)
angle_btn.grid(row=3, column=0, padx=4, pady=3, ipadx=3, ipady=6, sticky="nsew")
angle_btn.bind("<Enter>", on_enter)
angle_btn.bind("<Leave>", on_leave)
ToolTip(angle_btn, "Toggle angle mode for sin/cos/tan")
sci_widgets.append(angle_btn)
angle_btn.grid_remove()

make(left_frame, "x!", 3, 1, factorial_fn, "sci", font=sci_font, scientific_only=True)
make(left_frame, "(", 3, 2, lambda: press("("), "sci", font=sci_font, scientific_only=True)
make(left_frame, "C", 3, 3, clear, "func")
make(left_frame, "⌫", 3, 4, backspace, "func")
make(left_frame, "%", 3, 5, percent, "op")
make(left_frame, "÷", 3, 6, lambda: press("/"), "op")

make(left_frame, "sin", 4, 0, sin_fn, "sci", font=sci_font, scientific_only=True)
make(left_frame, "cos", 4, 1, cos_fn, "sci", font=sci_font, scientific_only=True)
make(left_frame, "tan", 4, 2, tan_fn, "sci", font=sci_font, scientific_only=True)
make(left_frame, "7", 4, 3, lambda: press(7), "digit")
make(left_frame, "8", 4, 4, lambda: press(8), "digit")
make(left_frame, "9", 4, 5, lambda: press(9), "digit")
make(left_frame, "×", 4, 6, lambda: press("*"), "op")

make(left_frame, "log", 5, 0, log_fn, "sci", font=sci_font, scientific_only=True)
make(left_frame, "ln", 5, 1, ln_fn, "sci", font=sci_font, scientific_only=True)
make(left_frame, ")", 5, 2, lambda: press(")"), "sci", font=sci_font, scientific_only=True)
make(left_frame, "4", 5, 3, lambda: press(4), "digit")
make(left_frame, "5", 5, 4, lambda: press(5), "digit")
make(left_frame, "6", 5, 5, lambda: press(6), "digit")
make(left_frame, "-", 5, 6, lambda: press("-"), "op")

make(left_frame, "x²", 6, 0, square, "sci", font=sci_font, scientific_only=True)
make(left_frame, "√", 6, 1, sqrt, "sci", font=sci_font, scientific_only=True)
make(left_frame, "1/x", 6, 2, reciprocal, "sci", font=sci_font, scientific_only=True)
make(left_frame, "1", 6, 3, lambda: press(1), "digit")
make(left_frame, "2", 6, 4, lambda: press(2), "digit")
make(left_frame, "3", 6, 5, lambda: press(3), "digit")
make(left_frame, "+", 6, 6, lambda: press("+"), "op")

make(left_frame, "xʸ", 7, 0, power, "sci", font=sci_font, scientific_only=True)
make(left_frame, "π", 7, 1, insert_pi, "sci", font=sci_font, scientific_only=True)
make(left_frame, "e", 7, 2, insert_e, "sci", font=sci_font, scientific_only=True)
make(left_frame, "±", 7, 3, plus_minus, "op")
make(left_frame, "0", 7, 4, lambda: press(0), "digit")
make(left_frame, ".", 7, 5, lambda: press("."), "digit")
make(left_frame, "=", 7, 6, equal, "eq")

# ---------------------------------------------------------------------------
# RIGHT SIDEBAR — History
# ---------------------------------------------------------------------------
right_frame = Frame(root)
themed_widgets.append((right_frame, "frame"))

history_panel = Frame(right_frame, width=220)
history_panel.pack(fill="both", expand=True)
history_panel.pack_propagate(False)
themed_widgets.append((history_panel, "panel"))

history_header = Label(history_panel, text="History", font=("Segoe UI", 13, "bold"), anchor="w")
history_header.pack(fill="x", padx=12, pady=(12, 6))
themed_widgets.append((history_header, "panel_header"))

history_list = Listbox(history_panel, font=("Segoe UI", 10), borderwidth=0, highlightthickness=0)
history_list.pack(side="top", fill="both", expand=True, padx=12, pady=(0, 8))
history_list.bind("<<ListboxSelect>>", load_from_history)

export_hist_btn = Button(history_panel, text="Export History", font=("Segoe UI", 9, "bold"),
                          relief="flat", cursor="hand2", command=export_history)
export_hist_btn.pack(side="bottom", fill="x", padx=12, pady=(0, 6), ipady=6)
export_hist_btn.bind("<Enter>", on_enter)
export_hist_btn.bind("<Leave>", on_leave)

clear_hist_btn = Button(history_panel, text="Clear History", font=("Segoe UI", 9, "bold"),
                         relief="flat", cursor="hand2", command=clear_history)
clear_hist_btn.pack(side="bottom", fill="x", padx=12, pady=(0, 6), ipady=6)
clear_hist_btn.bind("<Enter>", on_enter)
clear_hist_btn.bind("<Leave>", on_leave)

right_frame.grid_remove()

# ---------------------------------------------------------------------------
# STATUS BAR — always-visible strip along the bottom of the window
# ---------------------------------------------------------------------------
status_bar = Frame(root)
status_bar.grid(row=1, column=0, columnspan=2, sticky="ew")
status_labels = []

time_status_var = StringVar(value="")
sci_status_var = StringVar(value="🔬 OFF")
theme_status_var = StringVar(value="🌙 Dark")
date_status_var = StringVar(value="")

def status_label(text_or_var, is_var=False):
    lbl = Label(status_bar, textvariable=text_or_var if is_var else None,
                text="" if is_var else text_or_var,
                font=("Segoe UI", 8))
    lbl.pack(side="left", padx=8, pady=3)
    status_labels.append(lbl)
    return lbl

status_label(time_status_var, is_var=True)
status_label(date_status_var, is_var=True)
status_label("⌨ Enabled")
status_label(sci_status_var, is_var=True)
status_label(theme_status_var, is_var=True)

# ---------------------------------------------------------------------------
# KEYBOARD SUPPORT (with alphabet validation)
# ---------------------------------------------------------------------------
def on_key(event):
    ch = event.char
    ctrl_held = bool(event.state & 0x4)
    shift_held = bool(event.state & 0x1)

    if ch.isdigit():
        press(int(ch))
    elif ch in "+-*/.()":
        press(ch)
    elif ch == "%":
        percent()
    elif ch == "^":
        power()
    elif event.keysym in ("Return", "KP_Enter"):
        equal()
    elif event.keysym == "BackSpace":
        backspace()
    elif event.keysym == "Escape":
        clear()
    elif event.keysym.lower() == "c" and ctrl_held:
        copy_result()
    elif event.keysym.lower() == "e" and shift_held:
        insert_e()
    elif ch.lower() == "q":
        sqrt()
    elif ch.lower() == "s":
        square()
    elif ch.lower() == "r":
        reciprocal()
    elif ch.lower() == "p":
        insert_pi()
    elif ch.isalpha():
        show_error("Letters are not allowed — numbers and operators only")

root.bind("<Key>", on_key)

# ---------------------------------------------------------------------------
# CRASH SAFETY
# ---------------------------------------------------------------------------
def report_crash(exc_type, exc_value, exc_tb):
    """Last line of defense: instead of dying silently to the console (which a
    non-technical user will never see), write a timestamped crash log next to
    the script and show a message box, so a bug report is actually possible."""
    text = "".join(traceback.format_exception(exc_type, exc_value, exc_tb))
    try:
        log_name = f"calculator_crash_{datetime.datetime.now():%Y%m%d_%H%M%S}.log"
        with open(log_name, "w", encoding="utf-8") as f:
            f.write(text)
    except Exception:
        log_name = None
    try:
        messagebox.showerror(
            "Unexpected Error",
            "Something went wrong and the app needs to close.\n"
            + (f"Details were saved to {log_name}" if log_name else text[:500])
        )
    except Exception:
        pass  # if Tk itself is broken, fall through to stderr
    sys.__stderr__.write(text)

root.report_callback_exception = report_crash

# ---------------------------------------------------------------------------
# INITIALIZE
# ---------------------------------------------------------------------------
def main():
    update_calculator_tab_label()
    apply_theme("dark")
    update_clock()
    update_window_size()
    show_splash_then_reveal()
    try:
        root.mainloop()
    except Exception:
        report_crash(*sys.exc_info())

if __name__ == "__main__":
    main()