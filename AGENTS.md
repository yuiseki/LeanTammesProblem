# AGENTS.md

Rules for humans and coding agents working in this repository.

- Objective everywhere: minimise `max_{i<j} <x_i, x_j>` with `|x_i| = 1`; report
  `theta = acos(max_dot)` over **all** pairs of the final configuration.
- Never hard-code N-specific configurations into an optimiser. Known values in
  `src/tammes/known.py` are for comparison only. Runs that start from known
  coordinates must be labelled `provenance: warm_start:<source>` and reported
  separately from blind runs.
- Distinguish numerical observation from theorem, local from global optimum,
  loading coordinates from finding them.
- Never fabricate or hide results. Every experiment, including failures, goes
  into `docs/RESEARCH_LOG.md`.
- `src/tammes/certificates/verify.py` is the trust boundary: standard library
  only, exact arithmetic only, no imports from the solver.
- CPU first; add no dependency beyond NumPy and SciPy without a reason in the log.
- Run `pytest` before every commit; commit messages in English.
- Methods that do not help move to `experiments/` with a note, not deleted.
