#!/bin/sh
# P4 research-loop comparison: baselines vs hypothesis variants, equal sweep budget, blind starts.
# Usage: NS=19,20,... SEEDS=10 SWEEPS=20000 OUT=results/p4_xxx ./benchmarks/run_p4.sh
set -e
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
NS=${NS:?set NS}
METHODS=${METHODS:-lse,slsqp,riesz,bh,lse_cont,riesz_cont,lse_short,bh_rr,bh_patch,bh_mixed,pop}
.venv/bin/tammes benchmark --ns "$NS" --methods "$METHODS" --seeds "${SEEDS:-10}" \
  --max-sweeps "${SWEEPS:-20000}" --workers "${WORKERS:-12}" --out "${OUT:?set OUT}.json" > "${OUT}.log"
