module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic

namespace OeisA338423

open scoped Real

/-- Two rational multiples `π u` and `π v` have opposite sines: `sin(π u) + sin(π v) = 0`,
encoded arithmetically as `u + v ∈ 2ℤ` or `u - v ∈ 1 + 2ℤ`. -/
@[expose] public def SinOpp (u v : ℚ) : Prop :=
  (∃ k : ℤ, u + v = 2 * k) ∨ (∃ k : ℤ, u - v = 2 * k + 1)

/-- The five-branch classification predicate for `sin(π x) + sin(π y) + √2 sin(π z) = 0`. -/
@[expose] public def FourSineClass (x y z : ℚ) : Prop :=
  ((∃ k : ℤ, z = k) ∧ SinOpp x y) ∨
  (SinOpp x (z + 1 / 4) ∧ SinOpp y (z - 1 / 4)) ∨
  (SinOpp x (z - 1 / 4) ∧ SinOpp y (z + 1 / 4)) ∨
  (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Real.sin (π * z) = ε / 2 ∧
    ((Real.sin (π * x) = 0 ∧ Real.sin (π * y) = -(ε * (√2 / 2))) ∨
      (Real.sin (π * y) = 0 ∧ Real.sin (π * x) = -(ε * (√2 / 2))))) ∨
  (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Real.sin (π * z) = ε * (√2 / 2) ∧
    Real.sin (π * x) = -(ε / 2) ∧ Real.sin (π * y) = -(ε / 2))

/-- Complete cyclotomic Diophantine classification of all rational solutions to
`sin(π x) + sin(π y) + √2 sin(π z) = 0`. -/
public theorem sin_add_sin_add_sqrt_two_mul_sin_eq_zero_iff (x y z : ℚ) :
    Real.sin (π * x) + Real.sin (π * y) + √2 * Real.sin (π * z) = 0 ↔ FourSineClass x y z := by
  sorry

/-- The four starting points `1, i, -1, -i` on the unit circle in counterclockwise order. -/
@[expose] public def source (j : Fin 4) : ℂ :=
  match j.val with
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | _ => -Complex.I

/-- The unit outward direction at `source j` rotated counterclockwise by `2π k / n`. -/
@[expose] public noncomputable def direction {n : ℕ} (j : Fin 4) (k : Fin n) : ℂ :=
  let θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (n : ℝ)
  source j * Complex.exp (Complex.I * (θ : ℂ))

/-- The ray trace from `source j` in direction `direction j k`, stopped at the first other
starting point it meets (inclusive). -/
@[expose] public def trace {n : ℕ} (j : Fin 4) (k : Fin n) : Set ℂ :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ z = source j + (t : ℂ) * direction j k ∧
    ∀ (i : Fin 4) (u : ℝ), i ≠ j → 0 < u → u < t →
      source j + (u : ℂ) * direction j k ≠ source i}

/-- The planar drawing formed by all `4 n` stopped ray traces. -/
@[expose] public def drawing (n : ℕ) : Set ℂ :=
  {z | ∃ (j : Fin 4) (k : Fin n), z ∈ trace j k}

/-- Vertices of the drawing: the four starting points together with all intersection points of
nonparallel traces. -/
@[expose] public def vertices (n : ℕ) : Set ℂ :=
  Set.range source ∪
    {z | ∃ (i j : Fin 4) (k l : Fin n), z ∈ trace i k ∧ z ∈ trace j l ∧
      let u := direction i k
      let v := direction j l
      u.re * v.im - u.im * v.re ≠ 0}

/-- Geometric ray edges: connected components of `drawing n \ vertices n`. -/
@[expose] public def rayEdges (n : ℕ) : Set (Set ℂ) :=
  let s := drawing n \ vertices n
  connectedComponentIn s '' s

/-- Number of unbounded ray edges (equivalently, sides of the outer clipping polygon). -/
@[expose] public noncomputable def unboundedEdgeCount (n : ℕ) : ℕ :=
  {e ∈ rayEdges n | ¬ Bornology.IsBounded e}.ncard

/-- Total edge count of the clipped drawing (OEIS A338423): ray edges plus one outer polygon
side for each unbounded ray edge. -/
@[expose] public noncomputable def edgeCount (n : ℕ) : ℕ :=
  let sides := {e ∈ rayEdges n | ¬ Bornology.IsBounded e}
  (Sum.inl '' rayEdges n ∪ Sum.inr '' sides).ncard

/-- Total vertex count of the clipped drawing (OEIS A338422): vertices of `drawing n` plus one
outer polygon vertex on each unbounded ray edge. -/
@[expose] public noncomputable def clippedVertexCount (n : ℕ) : ℕ :=
  (vertices n).ncard + unboundedEdgeCount n

/-- Euler region count `1 + E - V` of the clipped planar drawing (OEIS A338421). -/
@[expose] public noncomputable def eulerRegionCount (n : ℕ) : ℤ :=
  1 + (edgeCount n : ℤ) - (clippedVertexCount n : ℤ)

/-- Numerator and denominator of Blomberg's 10-row mod-`48` edge formula (OEIS A338423). -/
@[expose] public def conjecturedEdgeFormula (n : ℕ) : ℤ × ℤ :=
  let x : ℤ := n
  if n % 4 = 2 then (3 * x ^ 2 - 5 * x + 10, 1)
  else if n % 8 = 1 then (6 * x ^ 2 + 13 * x - 3, 2)
  else if n % 8 = 3 then (6 * x ^ 2 + 13 * x - 5, 2)
  else if n % 8 = 4 then (3 * x ^ 2 - 9 * x + 24, 1)
  else if n % 8 = 5 then (6 * x ^ 2 + 13 * x + 25, 2)
  else if n % 8 = 7 then (6 * x ^ 2 + 13 * x - 9, 2)
  else
    match n % 48 with
    | 0 => (3 * x ^ 2 - 35 * x - 72, 1)
    | 8 | 40 => (3 * x ^ 2 - 35 * x + 160, 1)
    | 16 | 32 => (3 * x ^ 2 - 35 * x + 184, 1)
    | _ => (3 * x ^ 2 - 35 * x + 96, 1)

/-- Numerator and denominator of Blomberg's 9-row mod-`48` vertex formula (OEIS A338422). -/
@[expose] public def conjecturedVertexFormula (n : ℕ) : ℤ × ℤ :=
  let x : ℤ := n
  if n % 4 = 2 then (3 * x ^ 2 - 6 * x + 18, 2)
  else if n % 4 = 3 then (3 * x ^ 2 + 6 * x + 3, 2)
  else if n % 8 = 1 then (3 * x ^ 2 + 6 * x + 7, 2)
  else if n % 8 = 4 then (3 * x ^ 2 - 10 * x + 34, 2)
  else if n % 8 = 5 then (3 * x ^ 2 + 6 * x + 23, 2)
  else
    match n % 48 with
    | 0 => (3 * x ^ 2 - 39 * x - 110, 2)
    | 8 | 40 => (3 * x ^ 2 - 39 * x + 194, 2)
    | 16 | 32 => (3 * x ^ 2 - 39 * x + 226, 2)
    | _ => (3 * x ^ 2 - 39 * x + 114, 2)

/-- Numerator and denominator of Blomberg's 10-row mod-`48` region formula (OEIS A338421). -/
@[expose] public def conjecturedRegionFormula (n : ℕ) : ℤ × ℤ :=
  let x : ℤ := n
  if n % 4 = 2 then (3 * x ^ 2 - 4 * x + 4, 2)
  else if n % 8 = 1 then (3 * x ^ 2 + 7 * x - 8, 2)
  else if n % 8 = 3 then (3 * x ^ 2 + 7 * x - 6, 2)
  else if n % 8 = 4 then (3 * x ^ 2 - 8 * x + 16, 2)
  else if n % 8 = 5 then (3 * x ^ 2 + 7 * x + 4, 2)
  else if n % 8 = 7 then (3 * x ^ 2 + 7 * x - 10, 2)
  else
    match n % 48 with
    | 0 => (3 * x ^ 2 - 31 * x - 32, 2)
    | 8 | 40 => (3 * x ^ 2 - 31 * x + 128, 2)
    | 16 | 32 => (3 * x ^ 2 - 31 * x + 144, 2)
    | _ => (3 * x ^ 2 - 31 * x + 80, 2)

/-- Number of non-source vertices of multiplicity `m` (`m ∈ {2, 3, 4}`). -/
@[expose] public noncomputable def crossingMultCount (n m : ℕ) : ℕ :=
  {z ∈ vertices n \ Set.range source |
    {p : Fin 4 × Fin n | ¬ (2 * p.2.val = n ∧ 2 ≤ p.1.val) ∧ 8 * p.2.val ≠ 5 * n ∧
      z ∈ trace p.1 p.2 \ Set.range source}.ncard = m}.ncard

/-- Exact number of unbounded ray edges (outer clipping polygon sides) for every `n ≥ 3`:
`4 n` if `n` is odd, `4 n - 4` if `n` is even and `8 ∤ n`, and `4 n - 12` if `8 ∣ n`. -/
public theorem unboundedEdgeCount_eq (n : ℕ) (hn : 3 ≤ n) :
    unboundedEdgeCount n =
      if n % 2 = 1 then 4 * n else if n % 8 = 0 then 4 * n - 12 else 4 * n - 4 := by
  sorry

/-- Exact crossing-multiplicity spectrum `(V₂(n), V₃(n), V₄(n))` for every `n ≥ 3`
(`2 * V₂(n)` is given over `ℤ`, avoiding division). -/
public theorem crossing_multiplicity_counts (n : ℕ) (hn : 3 ≤ n) :
    crossingMultCount n 4 =
      (if n % 8 = 0 then n / 2 - 4 + (if n % 24 = 0 then 8 else 0) else 0) ∧
    crossingMultCount n 3 =
      (if n % 8 = 1 then (n - 1) / 2
       else if n % 8 = 3 then (n + 5) / 2
       else if n % 8 = 5 then (n - 5) / 2
       else if n % 8 = 7 then (n + 1) / 2
       else if n % 4 = 2 then n - 2
       else if n % 8 = 4 then n - 4
       else 3 * n - 24 - (if n % 16 = 0 then 8 else 0) + (if n % 48 = 0 then 64 else 0)) ∧
    2 * (crossingMultCount n 2 : ℤ) =
      (let x : ℤ := n
       if n % 8 = 1 then 3 * x ^ 2 - 3 * x
       else if n % 8 = 3 then 3 * x ^ 2 - 3 * x - 10
       else if n % 8 = 5 then 3 * x ^ 2 - 3 * x + 20
       else if n % 8 = 7 then 3 * x ^ 2 - 3 * x - 6
       else if n % 4 = 2 then 3 * x ^ 2 - 16 * x + 22
       else if n % 8 = 4 then 3 * x ^ 2 - 20 * x + 42
       else 3 * x ^ 2 - 54 * x + 266 + (if n % 16 = 0 then 48 else 0) -
         (if n % 24 = 0 then 96 else 0) - (if n % 48 = 0 then 384 else 0)) := by
  sorry

/-- **Unconditional Resolution of OEIS A338423 (all `n ≥ 3`)**: Blomberg's mod-`48`
quasipolynomial edge formula holds for every integer `n ≥ 3`. -/
public theorem oeis_a338423_all :
    ∀ n : ℕ, 3 ≤ n →
      let (numerator, denominator) := conjecturedEdgeFormula n
      denominator * (edgeCount n : ℤ) = numerator := by
  sorry

/-- **OEIS A338423 (conjectured range `3 ≤ n ≤ 642`)**: immediate specialization of
`oeis_a338423_all`. -/
public theorem oeis_a338423 :
    ∀ n : ℕ, 3 ≤ n → n ≤ 642 →
      let (numerator, denominator) := conjecturedEdgeFormula n
      denominator * (edgeCount n : ℤ) = numerator := by
  sorry

/-- **Unconditional Resolution of OEIS A338422 (all `n ≥ 3`)**: Blomberg's mod-`48`
quasipolynomial vertex formula holds for every integer `n ≥ 3`. -/
public theorem oeis_a338422_all :
    ∀ n : ℕ, 3 ≤ n →
      let (numerator, denominator) := conjecturedVertexFormula n
      denominator * (clippedVertexCount n : ℤ) = numerator := by
  sorry

/-- **Unconditional Euler-Characteristic Resolution of OEIS A338421 (all `n ≥ 3`)**: Blomberg's
mod-`48` quasipolynomial region formula equals `1 + edgeCount n - clippedVertexCount n` for every
integer `n ≥ 3`. -/
public theorem oeis_a338421_euler_all :
    ∀ n : ℕ, 3 ≤ n →
      let (numerator, denominator) := conjecturedRegionFormula n
      denominator * eulerRegionCount n = numerator := by
  sorry

end OeisA338423
