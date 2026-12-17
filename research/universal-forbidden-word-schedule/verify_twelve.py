"""Standard-library-only exhaustive checker for 12 fixed read slots."""
import base64,gzip,json
from itertools import combinations
from pathlib import Path
from certificate12 import check
path=Path(__file__).with_name('CERTIFICATE_TWELVE.json.gz.b64')
check(json.loads(gzip.decompress(base64.b64decode(path.read_bytes()))))
