# A formalized polygonal proof of centered-segment instability for Gaussian average distance

**Peiwei Wu and Qian Peng**

Jamar Johnson proved instability of every positive-length straight segment for the planar Gaussian average-distance problem and derived the short-length optimum through second order. We give a polygonal proof of the centered case and formalize the strict Gaussian cost comparison in Lean 4. The four-segment competitor has the same length as the original segment and can lie arbitrarily close in Hausdorff distance. [Johnson’s prior paper, 30 November 2026](https://doi.org/10.5281/zenodo.24691356).

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof](GaussianNetwork.lean) · [Original question](https://mathoverflow.net/q/510391)

### Checking the proof

With [Elan](https://lean-lang.org/install/) installed, run these commands from this directory:

```sh
lake exe cache get
lake build
```

The project pins Lean 4.33.1 and the Mathlib revision in `lake-manifest.json`. The main formal theorem, `MO510391.shorter_gaussian_cost`, constructs a compact connected competitor of one-dimensional Hausdorff measure at most the prescribed length, with strictly lower cost for every positive length. The paper computes the polygon's exact length by adding its four segment lengths and bounds its Hausdorff displacement explicitly. The source prints the axiom dependencies of the comparison theorem and the disproof of short-segment optimality. [Local kernel output](verification/kernel.txt).

The original formal problem and its Gaussian definitions were contributed to [Left to Solve](https://lefttosolve.com/p/mo-510391) by Sudharsan Rajendiran. The standalone file incorporates these definitions and our proof. The original submission's checker result and file hashes are preserved in [verification](verification/).

### Building the paper

The single-file LaTeX source includes the construction diagram and references. Compile with `tectonic paper.tex` or run `pdflatex paper.tex` twice.

### Author contributions and use of AI

Peiwei Wu and Qian Peng present this polygonal proof and formalization jointly. They used OpenAI Codex to develop the piecewise linear comparison and its Gaussian estimates, write and check the Lean proof, compare it with Johnson's earlier result, and draft and revise the manuscript.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The formalization is licensed under [Apache 2.0](LICENSE-CODE).
