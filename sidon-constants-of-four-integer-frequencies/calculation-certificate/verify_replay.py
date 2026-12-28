"""Check the original finite certificate source and exact reproduced output."""
import hashlib
from pathlib import Path
import subprocess
import sys
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
root=Path(__file__).resolve().parent
for line in (root/'SOURCE-SHA256SUMS').read_text().splitlines():
    expected, name=line.split('  ',1)
    assert Path(name).name==name, name
    actual=hashlib.sha256((root/name).read_bytes()).hexdigest()
    assert actual==expected, name
result=subprocess.run([sys.executable,'-B','replay.py'],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
assert not result.stderr, result.stderr
expected=(root/'replay.out').read_bytes()
assert result.stdout==expected, "Output differs from exact archived replay"
sys.stdout.buffer.write(result.stdout)
print("Verified all original input hashes and exact complete finite replay.")
