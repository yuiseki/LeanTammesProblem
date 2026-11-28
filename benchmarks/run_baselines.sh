#!/bin/sh
# P3 baseline benchmarks.  Blind starts only (no known coordinates are read).
# Equal budget per run: 20000 pair sweeps (value, gradient or LP count one each).
set -e
cd "$(dirname "$0")/.."
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
W=${WORKERS:-12}
.venv/bin/tammes benchmark --n-min 2 --n-max 32 --methods lse,rgd,riesz,slsqp,bh,sa \
  --seeds 10 --max-sweeps 20000 --workers $W --out results/bench_small_N2-32.json > results/bench_small_N2-32.log
# scalability: fewer seeds, per-run time cap 600 s
.venv/bin/tammes benchmark --ns 64,128,256 --methods lse,riesz,bh \
  --seeds 3 --max-sweeps 20000 --max-time 600 --workers $W --out results/bench_large_N64-256.json > results/bench_large_N64-256.log
.venv/bin/tammes benchmark --ns 512,1024 --methods lse,riesz \
  --seeds 2 --max-sweeps 5000 --max-time 900 --workers $W --out results/bench_large_N512-1024.json > results/bench_large_N512-1024.log
