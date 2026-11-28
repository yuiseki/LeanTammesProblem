"""Numerical search and exact certificates for the Tammes problem on S^2.

The common objective of every algorithm in this package is

    minimise  max_{i<j} <x_i, x_j>   subject to  ||x_i|| = 1,

and every reported angle is ``theta = acos(max_pairwise_dot)`` evaluated over
*all* pairs of the final configuration.
"""

__version__ = "0.1.0"
