import hashlib
import json
from pathlib import Path

data = Path(__file__).with_name("wjs_frontier.json").read_bytes()
data_hash = hashlib.sha256(data).hexdigest()
if data_hash != "2a6855bc82ff67c5c7f5d9730abf9d32ea1a28ee1f126a627e5d85d0bafa670f":
    raise ValueError("Published catalogue checksum mismatch")
print("source SHA256", data_hash)
widths = {}
for p in json.loads(data)["protocols"]:
    if p["d_Z"] < 4:
        continue
    rows = [int(s, 2) for s in p["generator_matrix_rows"][p["k"]:]]
    words = [0]
    for row in rows:
        words.extend([row ^ w for w in words])
    pivots = {}
    weights = []
    for word in sorted(words, key=int.bit_count):
        v = word
        while v:
            i = v.bit_length() - 1
            if i not in pivots:
                pivots[i] = v
                weights.append(word.bit_count())
                break
            v ^= pivots[i]
        if len(pivots) == len(rows):
            break
    print("index,n,k,r,dZ,optimal_max_row_weight,basis_weights", p["index"],
          p["n"], p["k"], len(rows), p["d_Z"], max(weights), weights)
    widths[p["index"]] = max(weights)
if widths != {1: 26, 2: 24, 3: 26, 4: 24, 8: 24, 17: 24, 47: 24}:
    raise ValueError(f"Unexpected frontier screen: {widths}")
