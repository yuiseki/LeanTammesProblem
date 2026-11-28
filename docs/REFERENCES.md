# References

Retrieved and checked on 2026-11-28 unless marked. "Checked" means the
bibliographic data was read from the URL or DOI given (DOIs resolved through
Crossref); **(memory)** marks items not checked in this project. Survey context
is in `SURVEY.md`.

## Tables, databases and sibling projects

- [COHN] H. Cohn, *Table of spherical codes*, https://spherical-codes.org/ ; data set at MIT DSpace https://dspace.mit.edu/handle/1721.1/153543 (cite the data set). Plain list `https://spherical-codes.org/plain` (`dim,N,cos,minpoly`), coordinates `https://spherical-codes.org/coordinates/3/N`. Cosines are "rigorous upper bounds rounded up to twelve decimal places". Dimension 3 covers N = 7..1024. Copied into `src/tammes/data/best_known_dim3.csv`.
- [SLOANE] N. J. A. Sloane, with R. H. Hardin, W. D. Smith and others, *Tables of Spherical Codes*, https://neilsloane.com/packings/ ; dimension 3, N = 4..130, files `dim3/pack.3.N.txt` (one coordinate per line).
- [LIB] *Leaps in Bounds*, https://leapsinbounds.org/ ; T(18) page https://leapsinbounds.org/constants/tammes-18/ ; repository https://github.com/daniel-munro/leaps-in-bounds (MIT). Tammes N = 2..30; literature bounds in `literature/bounds/tammes.csv`; YAML certificates `certificates/tammes/tammes-N-lower-<value>.yml` with `format: vectors` (rational, non-unit) checked exactly by `scripts/certificates/families/tammes.py`; Lean statements in `formal/LeapsInBounds/Statements/Tammes.lean`.
- [LG] LeanGeodesy (local sibling, `../_lean/LeanGeodesy`): `LeanGeodesy/Spherical/Tammes18BV8.lean` (theorem `tammes_18_strict_upper_317_500`: every 18-point configuration has minimum separation `< arccos(317/500) ≈ 50.65414°`, by a degree-8 Bachoc–Vallentin three-point SDP certificate checked by `decide`); `docs/TAMMES18_NOTE.md`; `docs/COVERING.md` (rational-direction certificates `q i / ‖q i‖`, `ratConfig`, exact checker with soundness proof); `LeanGeodesy/Spherical/Packing.lean` (`UnitSphere`, `IsSphericalCode p t`, `IsSeparated p θ`).

## Proven cases of the Tammes problem

- [FT43] L. Fejes Tóth, Über eine Abschätzung des kürzesten Abstandes zweier Punkte eines auf einer Kugelfläche liegenden Punktsystems, *Jber. DMV* 53 (1943) 66–68. Bound `T(n) ≤ arccos((cot²ω − 1)/2)`, `ω = πn/(6n − 12)`; sharp for n = 3, 4, 6, 12.
- [SW51] K. Schütte, B. L. van der Waerden, Auf welcher Kugel haben 5, 6, 7, 8 oder 9 Punkte mit Mindestabstand Eins Platz?, *Math. Ann.* 123 (1951) 96–124, doi:10.1007/BF02054944.
- [DA86] L. Danzer, Finite point-sets on S² with minimum distance as large as possible, *Discrete Math.* 60 (1986) 3–66, doi:10.1016/0012-365X(86)90002-6 (Habilitation 1963; N = 10, 11).
- [RO61] R. M. Robinson, Arrangement of 24 points on a sphere, *Math. Ann.* 144 (1961) 17–48, doi:10.1007/BF01396539. Also the area bound used for N = 18..30.
- [MT12] O. R. Musin, A. S. Tarasov, The strong thirteen spheres problem, *Discrete Comput. Geom.* 48 (2012) 128–141, doi:10.1007/s00454-011-9392-2, arXiv:1002.1439.
- [MT15] O. R. Musin, A. S. Tarasov, The Tammes problem for N = 14, *Exp. Math.* 24 (2015) 460–468, doi:10.1080/10586458.2015.1022842, arXiv:1410.2536.
- [MT14] O. R. Musin, A. S. Tarasov, Enumeration of irreducible contact graphs on the sphere, *J. Math. Sci.* 203 (2014) 837–850, doi:10.1007/s10958-014-2174-7.
- [T15] "mt0-svg", The Tammes problem for fifteen points (2026), Zenodo doi:10.5281/zenodo.23058956, https://github.com/mt0-svg/tammes-15. Self-described AI-generated, plantri enumeration plus interval arithmetic, Lean with hypotheses; accepted by [COHN] and [LIB]; **not checked by us**.
- [T16] https://github.com/Plrlr/tammes-problem (Nov 2026): claimed N = 16 optimality, Lean proof conditional on five named hypotheses (README). **Unrefereed claim, not checked.**
- [BO83] K. Böröczky, The problem of Tammes for n = 11, *Studia Sci. Math. Hungar.* 18 (1983) 165–171. **(memory)**

## Constructions and best known configurations

- [TA30] P. M. L. Tammes, On the origin of number and arrangement of the places of exit on the surface of pollen-grains, *Recueil trav. bot. néerl.* 27 (1930) 1–84.
- [TG83] T. Tarnai, Zs. Gáspár, Improved packing of equal circles on a sphere and rigidity of its graph, *Math. Proc. Camb. Phil. Soc.* 93 (1983) 191–218, doi:10.1017/S0305004100060485. Source of the N = 18 record; [COHN] gives its cosine as the root 0.648695832223116529… of `216x¹¹+108x¹⁰+118x⁹+209x⁸−100x⁷−160x⁶+40x⁵+46x⁴−20x³−12x²+2x+1`.
- [TG91] T. Tarnai, Zs. Gáspár, Arrangement of 23 points on a sphere, *Proc. R. Soc. Lond. A* 433 (1991) 257–267, doi:10.1098/rspa.1991.0046.
- [CK86] B. W. Clare, D. L. Kepert, The closest packing of equal circles on a sphere, *Proc. R. Soc. Lond. A* 405 (1986) 329–344, doi:10.1098/rspa.1986.0056.
- [KO91] D. A. Kottwitz, The densest packing of equal circles on a sphere, *Acta Cryst.* A47 (1991) 158–165, doi:10.1107/S0108767390011370.
- [HS96] R. H. Hardin, N. J. A. Sloane, McLaren's improved snub cube and other new spherical designs in three dimensions, *DCG* 15 (1996) 429–441, doi:10.1007/BF02711518.
- [CHS96] J. H. Conway, R. H. Hardin, N. J. A. Sloane, Packing lines, planes, etc., *Exp. Math.* 5 (1996) 139–159, doi:10.1080/10586458.1996.10504585.

## Numerical methods for Tammes

- [HA20] L. Hars, *Numerical Solutions of the Tammes Problem for up to 60 Points*, draft 07 (2020), https://www.hars.us/Papers/Numerical_Tammes.pdf. Epigraph formulation, random restarts, NLopt SLSQP/MMA/CCSAQ (SLSQP best), several encodings; public-domain code.
- [LAI23] X. Lai, D. Yue, J.-K. Hao, F. Glover, Z. Lü, Iterated dynamic neighborhood search for packing equal circles on a sphere, *Comput. Oper. Res.* 151 (2023) 106121, doi:10.1016/j.cor.2022.106121; code/solutions https://github.com/XiangjingLai/Tammes-problem. 205 instances: 42 improved, 116 matched, 5 missed.
- [KS26] A. Kuznetsov, N. V. Sahinidis, A deterministic global optimization algorithm for the Thomson and Tammes problems, *Discrete Appl. Math.* 391 (2026) 464–478, doi:10.1016/j.dam.2026.05.015; code https://github.com/anatoliy-kuznetsov/thomson-tammes.

## Energy minimisation (Thomson, Riesz)

- [SK97] E. B. Saff, A. B. J. Kuijlaars, Distributing many points on a sphere, *Math. Intelligencer* 19 (1997) 5–11, doi:10.1007/BF03024331.
- [RSZ94] E. A. Rakhmanov, E. B. Saff, Y. M. Zhou, Minimal discrete energy on the sphere, *Math. Res. Lett.* 1 (1994) 647–662, doi:10.4310/MRL.1994.v1.n6.a3.
- [HSa04] D. P. Hardin, E. B. Saff, Discretizing manifolds via minimum energy points, *Notices AMS* 51(10) (2004) 1186–1194 (pages **(memory)**); companion arXiv:math-ph/0311024.
- [BHS19] S. V. Borodachov, D. P. Hardin, E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer 2019 (s → ∞ limit of Riesz energy is best packing; exact theorem number **(memory)**).
- [DLT02] P. D. Dragnev, D. A. Legg, D. W. Townsend, Discrete logarithmic energy on the sphere, *Pacific J. Math.* 207 (2002) 345–358, doi:10.2140/pjm.2002.207.345.
- [EH91] T. Erber, G. M. Hockney, Equilibrium configurations of N equal charges on a sphere, *J. Phys. A* 24 (1991) L1369, doi:10.1088/0305-4470/24/23/008.
- [WU06] D. J. Wales, S. Ulker, Structure and dynamics of spherical crystals characterized for the Thomson problem, *Phys. Rev. B* 74 (2006) 212101, doi:10.1103/PhysRevB.74.212101.
- [WMA09] D. J. Wales, H. McKay, E. L. Altschuler, Defect motifs for spherical topologies, *Phys. Rev. B* 79 (2009) 224115, doi:10.1103/PhysRevB.79.224115.
- [CKu07] H. Cohn, A. Kumar, Universally optimal distribution of points on spheres, *JAMS* 20 (2007) 99–148, doi:10.1090/S0894-0347-06-00546-7.
- [WIKI-T] Wikipedia, *Thomson problem*, https://en.wikipedia.org/wiki/Thomson_problem (table of Thomson optima; N = 5 optimum is the triangular bipyramid).

## Generic optimisation

- [KGV83] S. Kirkpatrick, C. D. Gelatt, M. P. Vecchi, Optimization by simulated annealing, *Science* 220 (1983) 671–680, doi:10.1126/science.220.4598.671.
- [WD97] D. J. Wales, J. P. K. Doye, Global optimization by basin-hopping…, *J. Phys. Chem. A* 101 (1997) 5111–5116, doi:10.1021/jp970984n.
- [KR88] D. Kraft, *A software package for sequential quadratic programming*, DFVLR-FB 88-28 (1988) (SciPy SLSQP).
- [AMS08] P.-A. Absil, R. Mahony, R. Sepulchre, *Optimization Algorithms on Matrix Manifolds*, Princeton UP 2008, doi:10.1515/9781400830244.
- [PYMANOPT] J. Townsend, N. Koep, S. Weichwald, Pymanopt, *JMLR* 17(137) (2016), arXiv:1603.03236.
- [SCIPY] SciPy `optimize.basinhopping`, `optimize.dual_annealing` (Tsallis–Stariolo generalised SA; Xiang et al. 1997 apply it to Thomson), `minimize(method="SLSQP")`, `linprog(method="highs")`; https://docs.scipy.org/doc/scipy/reference/optimize.html.
- [NES05] Yu. Nesterov, Smooth minimization of non-smooth functions, *Math. Program.* 103 (2005) 127–152, doi:10.1007/s10107-004-0552-5 (smoothing of max by log-sum-exp / prox functions). **(memory)**

## Upper bounds, SDP, exact methods

- [DGS77] P. Delsarte, J.-M. Goethals, J. J. Seidel, Spherical codes and designs, *Geom. Dedicata* 6 (1977) 363–388, doi:10.1007/BF03187604.
- [BDB96] P. G. Boyvalenkov, D. P. Danev, S. P. Bumova, Upper bounds on the minimum distance of spherical codes, *IEEE Trans. IT* 42 (1996) 1576–1581, doi:10.1109/18.532903.
- [BV08] C. Bachoc, F. Vallentin, New upper bounds for kissing numbers from semidefinite programming, *JAMS* 21 (2008) 909–924, doi:10.1090/S0894-0347-07-00589-9, arXiv:math/0608426 (Tammes table for N = 13..17 in v2).
- [BS03] K. Böröczky, L. Szabó, Arrangements of 13 points on a sphere (2003), and further upper bounds for N = 13..17 as recorded by [LIB]. **(bibliographic details: memory)**
- [LA01] J. B. Lasserre, Global optimization with polynomials and the problem of moments, *SIAM J. Optim.* 11 (2001) 796–817, doi:10.1137/S1052623400366802.
- [dLMOV22] D. de Laat, F. C. Machado, F. M. de Oliveira Filho, F. Vallentin, k-point semidefinite programming bounds for equiangular lines, *Math. Program.* 194 (2022) 533–567, doi:10.1007/s10107-021-01638-x.
- [DdLM20] M. Dostert, D. de Laat, P. Moustrou, Exact semidefinite programming bounds for packing problems, arXiv:2001.00256.
- [CdLL24] H. Cohn, D. de Laat, N. Leijenhorst, Optimality of spherical codes via exact semidefinite programming bounds, arXiv:2403.16874.
- [MU19] O. R. Musin, An extension of the semidefinite programming bound for spherical codes, arXiv:1903.05767.
- [LMX24] Y. Lian, Q. Mo, Y. Xia, The Tammes problem in Rⁿ and linear programming method, arXiv:2411.16038.
- [MO66] R. E. Moore, *Interval Analysis*, Prentice-Hall 1966. **(memory)**
- [CO75] G. E. Collins, Quantifier elimination for real closed fields by cylindrical algebraic decomposition, LNCS 33 (1975) 134–183. **(memory)**
- [PA03] P. A. Parrilo, Semidefinite programming relaxations for semialgebraic problems, *Math. Program.* 96 (2003) 293–320. **(memory)**

## Public implementations

- https://github.com/XiangjingLai/Tammes-problem ([LAI23], executable and solutions N ≤ 200, no licence listed)
- https://github.com/anatoliy-kuznetsov/thomson-tammes ([KS26])
- https://github.com/BSoft2024/tammes-maximizer (Python multi-start, Unlicense)
- https://github.com/arpruss/tammes (approximate solver, MIT)
- https://github.com/arhancanli/quantavane-spherical-codes (codes uploaded to [COHN] with an independent checker)
- https://github.com/MathieuDutSik/spherical_codes
- https://github.com/thoppe/tf_thomson_charges (Thomson, TensorFlow)
- Pymanopt, NLopt (LD_SLSQP, LD_MMA, LD_CCSAQ), SciPy (above)
