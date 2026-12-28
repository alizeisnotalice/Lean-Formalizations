"""Run preserved original finite integer-switch checks."""
from pathlib import Path
import runpy
runpy.run_path(str(Path(__file__).with_name("switches.py")), run_name="__main__")
