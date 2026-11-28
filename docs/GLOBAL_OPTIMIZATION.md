# Guaranteed global optimisation for Tammes: what is possible (P7)

This is a study note, not an implementation. It separates three levels:
**decidable in principle**, **done in the literature**, and **feasible for us
on a CPU**. Citation keys refer to `REFERENCES.md`. Nothing here claims a fast
exact method for arbitrary N; none is known.

## 0. What a guarantee needs

`T(N) ≤ θ₀` is a statement about *all* configurations: a universally
quantified semialgebraic statement in `3N` real variables,

`∀ x_1..x_N ∈ S²  ∃ i<j : ⟨x_i, x_j⟩ > cos θ₀`.

A lower bound needs only one witness (solved: `CERTIFICATION.md`). Optimality
needs both, with the bounds meeting.

## 1. Quantifier elimination (CAD)

* **In theory**: the first-order theory of real closed fields is decidable
  (Tarski); Collins' CAD [CO75] decides the statement above for every N.
* **In practice**: CAD is doubly exponential in the number of variables. With
  `3N − 3` variables after fixing rotation (N = 5 already gives 12), it is out
  of reach beyond toy cases. Useful only for tiny sub-lemmas (e.g. a single
  spherical triangle or quadrilateral inequality in 2–4 variables).

## 2. Polynomial optimisation: Lasserre / SOS

* **In theory**: `min t s.t. ⟨x_i,x_j⟩ ≤ t, ‖x_i‖² = 1` is a polynomial
  program; the moment–SOS hierarchy [LA01, PA03] converges to the optimum, and
  finite convergence is generic.
* **In practice**: level-d relaxation has moment matrices of size
  `C(3N + d, d)`; at N = 18 and d = 2 that is `C(56, 2) = 1540`, at d = 3
  already ≈ 2.9·10⁴ — beyond dense SDP solvers; symmetry reduction (O(3) ×
  S_N) helps but no published Tammes optimality proof uses this route.
* **What works instead**: the *invariant* SDP bounds (Delsarte LP [DGS77],
  Bachoc–Vallentin three-point SDP [BV08], k-point [dLMOV22]) work in the
  space of inner-product distributions, independent of N. They give upper
  bounds, generally not tight for S² (N = 18: LeanGeodesy's degree-8 BV bound
  50.654° vs record 49.557°). Exact rounding to rational certificates is the
  hard part and is what LeanGeodesy does.

## 3. Interval branch and bound

* **In theory**: subdivide the configuration space (after fixing symmetry)
  into boxes, discard boxes where interval arithmetic proves some pair is
  closer than the current best; a complete search proves optimality.
* **In practice**: [KS26] (spatial B&B, deterministic global optimisation)
  certifies small N. The box count grows exponentially with `3N`, so the
  method alone stops at small N; combined with combinatorial pruning
  (contact-graph structure) it is the strategy behind the N = 13, 14 proofs.

## 4. Contact-graph enumeration

* **Done**: Musin–Tarasov [MT12, MT14, MT15] proved N = 13, 14 by enumerating
  all planar graphs that could be the contact graph of an optimal
  configuration (degree bounds, face-size bounds from spherical geometry),
  then eliminating each with geometric/LP arguments; the claimed N = 15 proof
  [T15] uses plantri and interval arithmetic.
* **Cost**: the number of candidate planar graphs grows super-exponentially
  with N, and each elimination needs a geometric argument. The step from 13 to
  14 took three years; N = 18 would need a large expansion of both the
  enumeration and the elimination arguments.
* **What we can do numerically** (and do, in `RESEARCH_LOG.md`): record the
  contact graphs of the local optima we find (vertex count, edges, degree
  sequence, rattlers). This is a census of *observed* graphs, not an
  enumeration of possible ones.

## 5. Local optimality certificates (feasible)

Between "a lower bound" and "global optimality" lies **strict local
optimality** of a configuration: no small perturbation increases the minimum
distance. For max-min problems it can be certified by a first-order condition
(the origin is in the interior of the convex hull of active constraint
gradients modulo rotations — an LP/Farkas certificate, exactly checkable with
rational data) plus, if degenerate, second-order conditions (rigidity /
prestress stability in the sense of Connelly; Tarnai–Gáspár [TG83] discuss
rigidity of the N = 18 graph). LeanGeodesy's `research/NINE_POINT_LOCAL.md`
does this for a covering problem. For N = 18 this is a realistic next step:
the LP polish already computes the active set and multipliers.

## 6. Summary

| Approach | Solves in theory | Literature reach (dim 3) | Feasible here |
| --- | --- | --- | --- |
| CAD / quantifier elimination | everything | toy sub-lemmas | sub-lemmas only |
| Lasserre moment–SOS on coordinates | yes (limit of hierarchy) | none for Tammes optimality | no |
| Invariant LP/SDP (Delsarte, BV) | upper bounds only | N = 13..17 (BV), 18 (LeanGeodesy) | via LeanGeodesy |
| Interval B&B | yes | small N [KS26] | small N only |
| Contact-graph enumeration + elimination | yes | N ≤ 14 (15 claimed) | census of observed graphs only |
| Exact witness | lower bounds | any N | **done** (`CERTIFICATION.md`) |
| Strict local optimality (LP/Farkas + rigidity) | local optimality | individual configurations | yes, next step |
