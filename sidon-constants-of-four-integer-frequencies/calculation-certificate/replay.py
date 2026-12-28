"""All finite theorem certificates, using the Python standard library only."""
import subprocess,sys
if not __debug__:
    raise RuntimeError('Assertions must be enabled')
for script in ['screen.py','quartic.py','angles.py','separation.py','proof_audit.py']:
    print('===',script,'===',flush=True)
    subprocess.run([sys.executable,'-B',script],check=True)
