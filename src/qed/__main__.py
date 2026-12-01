import sys

if sys.platform == "win32":
    print("qed: QED supports macOS and Linux. On Windows, run inside WSL2.", file=sys.stderr)
    sys.exit(2)

if sys.version_info < (3, 9):
    print("qed: Python >= 3.9 is required (found %d.%d.%d)." % sys.version_info[:3], file=sys.stderr)
    sys.exit(2)

from .cli import main

sys.exit(main())
