# Exact Edge, Vertex, and Region Quasipolynomials for Four-Source Radial Ray Arrangements (OEIS A338423)

Unconditional Lean 4 resolution of Lars Blomberg's conjectured mod-48 quadratic quasipolynomial
formulas for [OEIS A338423](https://oeis.org/A338423) (edges), together with companion sequences
[OEIS A338422](https://oeis.org/A338422) (vertices) and [OEIS A338421](https://oeis.org/A338421)
(Euler regions), posed on October 26, 2020, accompanied by a standalone 17-page AMS LaTeX paper.

## Main Results

Place four starting points $s_0 = 1$, $s_1 = i$, $s_2 = -1$, $s_3 = -i$ on the unit circle in
$\mathbb{C}$. From each $s_j$ emit $n$ equally spaced rays in directions
$s_j e^{2\pi i k / n}$ ($0 \le k < n$), stopping each ray at the first other starting point it
meets, and close the unbounded ray edges by a sufficiently large outer clipping polygon. We prove:

1. **`OeisA338423.oeis_a338423_all`** and **`OeisA338423.oeis_a338423`**: Blomberg's ten-branch
   mod-48 quadratic quasipolynomial formula for the total edge count `edgeCount n` (OEIS A338423,
   originally conjectured for $3 \le n \le 642$) holds unconditionally for every integer $n \ge 3$.
2. **`OeisA338423.oeis_a338422_all`** and **`OeisA338423.oeis_a338421_euler_all`**: Blomberg's
   companion mod-48 quadratic quasipolynomial formulas hold for the total vertex count
   `clippedVertexCount n` (OEIS A338422) and the Euler region count
   `eulerRegionCount n = 1 + edgeCount n - clippedVertexCount n` (OEIS A338421) for every $n \ge 3$.
3. **`OeisA338423.unboundedEdgeCount_eq`** and **`OeisA338423.crossing_multiplicity_counts`**:
   Exact closed forms for the unbounded ray-edge count $E_\infty(n)$ ($4n$, $4n - 4$, or $4n - 12$)
   and the interior crossing counts $(V_2(n), V_3(n), V_4(n))$ for all $n \ge 3$, capturing the
   sporadic arithmetic jumps at $16 \mid n$, $24 \mid n$, and $48 \mid n$.
4. **`OeisA338423.sin_add_sin_add_sqrt_two_mul_sin_eq_zero_iff`**: Complete self-contained
   cyclotomic classification (`FourSineClass`) of all $(x, y, z) \in \mathbb{Q}^3$ satisfying
   $\sin(\pi x) + \sin(\pi y) + \sqrt{2}\,\sin(\pi z) = 0$.

All seven exported theorems require only five fine-grained Mathlib imports and use strictly the
standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero custom axioms, zero
`decide` or `native_decide`, zero `set_option` or `maxHeartbeats` overrides).

## Repository Layout

- `Challenge.lean` -- concise statement module (16 public definitions, 7 theorem signatures; 208 lines).
- `Solution.lean` -- re-exports `OeisA338423` for mechanical verification by `lake comparator`.
- `OeisA338423.lean` -- complete self-contained Lean 4 formalization (8,272 lines).
- `paper/oeis_a338423.tex`, `paper/oeis_a338423.pdf` -- standalone 17-page AMS LaTeX paper and compiled PDF.
- `comparator.json` -- `lake comparator` verification specification (7 exported theorems).
- `formalization.yaml` -- structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` -- Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py OeisA338423.lean Challenge.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
lake exe cache get
lake build
./scripts/verify-comparator.sh
```
