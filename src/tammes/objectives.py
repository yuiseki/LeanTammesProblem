"""Objective functions with analytic gradients and evaluation counting.

Every function returns values on the *inner-product* scale: smaller is better,
and the true objective is ``max_dot`` (see :mod:`tammes.geometry`).
Gradients are with respect to the ambient coordinates ``X`` (shape ``(n,3)``);
use :func:`tammes.geometry.tangent_project` for the Riemannian gradient.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field

import numpy as np

from .geometry import normalize


class BudgetExhausted(Exception):
    pass


@dataclass
class Counter:
    """Counts O(n^2) pair sweeps.  ``nfev`` value-only, ``ngev`` value+gradient,
    ``nlp`` linear programs (polish).  ``max_sweeps`` optionally bounds
    ``nfev + ngev + nlp``; exceeding it raises :class:`BudgetExhausted`."""

    nfev: int = 0
    ngev: int = 0
    nlp: int = 0
    max_sweeps: int | None = None
    max_time: float | None = None
    t0: float = field(default_factory=time.perf_counter)

    @property
    def sweeps(self) -> int:
        return self.nfev + self.ngev + self.nlp

    def elapsed(self) -> float:
        return time.perf_counter() - self.t0

    def check(self) -> None:
        if self.max_sweeps is not None and self.sweeps >= self.max_sweeps:
            raise BudgetExhausted("sweep budget exhausted")
        if self.max_time is not None and self.elapsed() >= self.max_time:
            raise BudgetExhausted("time budget exhausted")

    def as_dict(self) -> dict:
        return {"nfev": self.nfev, "ngev": self.ngev, "nlp": self.nlp, "sweeps": self.sweeps}


def max_dot_counted(X: np.ndarray, counter: Counter | None = None) -> float:
    if counter is not None:
        counter.check()
        counter.nfev += 1
    G = X @ X.T
    np.fill_diagonal(G, -np.inf)
    return float(G.max())


def _softmax_weights(Z: np.ndarray) -> tuple[float, np.ndarray]:
    """For a symmetric matrix ``Z`` with ``-inf`` diagonal, return
    ``log sum_{i<j} exp(Z_ij)`` and the weights ``W_ij = d/dZ_ij`` (symmetric,
    each unordered pair counted once, so ``W.sum() == 2``)."""
    zmax = np.max(Z)
    E = np.exp(Z - zmax)
    s = E.sum() / 2.0
    return zmax + float(np.log(s)), E / (2.0 * s)


def lse_value_grad(X: np.ndarray, t: float, counter: Counter | None = None):
    """LogSumExp smoothing of the max inner product.

    ``F_t(X) = t log sum_{i<j} exp(<x_i,x_j>/t)``; it satisfies
    ``max_dot <= F_t <= max_dot + t log(n(n-1)/2)``.
    Gradient: ``dF/dx_i = sum_j w_ij x_j`` with softmax weights ``w``.
    """
    if counter is not None:
        counter.check()
        counter.ngev += 1
    G = X @ X.T
    np.fill_diagonal(G, -np.inf)
    lse, W = _softmax_weights(G / t)
    # pair weight p_ij = 2 W_ij; d<x_i,x_j>/dx_i = x_j
    return t * lse, 2.0 * (W @ X)


def riesz_log_energy_value_grad(X: np.ndarray, s: float, counter: Counter | None = None):
    """``log E_s`` with ``E_s = sum_{i<j} |x_i - x_j|^{-s}`` (computed in the log
    domain, so large ``s`` does not overflow).

    For unit vectors ``|x_i - x_j|^2 = 2 - 2<x_i,x_j>``.  As ``s -> infinity``
    minimisers of ``E_s`` approach best packings (Hardin--Saff), but for finite
    ``s`` they are generally *not* Tammes optima; this function is only a
    surrogate.  Gradient: ``d log E / dx_i = sum_j w_ij * s/(2-2d_ij) * x_j``.
    """
    if counter is not None:
        counter.check()
        counter.ngev += 1
    G = X @ X.T
    np.fill_diagonal(G, 0.0)
    r2 = np.maximum(2.0 - 2.0 * G, 1e-300)
    Z = -0.5 * s * np.log(r2)
    np.fill_diagonal(Z, -np.inf)
    val, W = _softmax_weights(Z)
    C = 2.0 * W * (s / r2)
    np.fill_diagonal(C, 0.0)
    return val, C @ X


def check_gradient(f, X: np.ndarray, eps: float = 1e-6) -> float:
    """Max abs difference between analytic and central-difference gradient."""
    _, g = f(X)
    num = np.zeros_like(X)
    for a in range(X.shape[0]):
        for b in range(3):
            E = np.zeros_like(X)
            E[a, b] = eps
            num[a, b] = (f(X + E)[0] - f(X - E)[0]) / (2 * eps)
    return float(np.max(np.abs(num - g)))


__all__ = [
    "BudgetExhausted",
    "Counter",
    "max_dot_counted",
    "lse_value_grad",
    "riesz_log_energy_value_grad",
    "check_gradient",
    "normalize",
]
