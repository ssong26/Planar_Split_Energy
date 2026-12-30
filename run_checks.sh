#!/usr/bin/env bash
# Exact identities and numerical experiments of Section 13. Output goes to outputs/.
set -euo pipefail
cd "$(dirname "$0")/checks"; O=../outputs; mkdir -p "$O"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
pids=()
run(){ local n=$1; shift; python3 "$@" > "$O/$n.txt" & pids+=($!); }
run section3_identities section3_identities.py
run homogeneous_identities homogeneous_identities.py
run section3_supports section3_supports.py
run criterion criterion.py
run jacobian_examples jacobian_examples.py
for m in hom homfine signs signsfine aff; do run "supports_$m" supports.py $m; done
FINE=4 run supports_signs_radial_x4 supports.py signs
for p in "${pids[@]}"; do wait "$p"; done
echo "all checks finished"
