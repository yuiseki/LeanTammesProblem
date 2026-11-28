# Reference coordinates (loaded, not found)

Coordinates of best known configurations are published by third parties and are
**not redistributed in this repository**. To compare a result with a published
configuration, download it locally into this folder; downloaded files are
ignored by git (`results/reference/*.txt`).

They are used only to compare configurations (e.g. "is our blind N = 18 result
the same configuration as the record?") and are never used as starting points
in blind benchmarks. Any run that starts from them is labelled
`provenance: warm_start:<file>`.

| file | source |
| --- | --- |
| `cohn_3_18.txt` | https://spherical-codes.org/coordinates/3/18 (H. Cohn's table; Tarnai–Gáspár 1983 configuration) |

Only the best known *values* (minimum angles), with their sources, are kept in
`src/tammes/data/best_known_dim3.csv`.
