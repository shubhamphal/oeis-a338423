module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Exact Edge, Vertex, and Crossing Counts for Four-Source Radial Ray Arrangements
# (OEIS A338423, A338422, and A338421)

Place four sources at `1, i, -1, -i` in `ℂ`, emit `n` equally spaced rays from each (starting
radially outward, stopped at the first other source hit), and adjoin the enclosing polygon joining
unbounded ray ends in circular order. We prove Lars Blomberg's (2020) conjectured period-`48`
degree-`2` quasipolynomial formulas for the edge, vertex, and region counts (OEIS A338423, A338422,
A338421) unconditionally for every integer `n ≥ 3`, with zero finite case-checking:

1. Self-contained cyclotomic classification (`sin_add_sin_add_sqrt_two_mul_sin_eq_zero_iff`) of all
   `(x, y, z) ∈ ℚ³` with `sin(π x) + sin(π y) + √2 sin(π z) = 0` via prime-power Fourier buckets.
2. Exact three-source concurrence decomposition into coordinate axes, the unit circle (`8 ∣ n`),
   four radius-`√2` vertex circles (`8 ∣ n`, with `16 ∣ n` and `24 ∣ n` collisions), `16`
   tangent-line triples (`24 ∣ n`), and `64` sporadic triples (`48 ∣ n`).
3. Clopen decomposition of `drawing n \ vertices n` and exact pairwise crossing enumeration.
-/

namespace OeisA338423

open scoped Real

private lemma sq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num only)
private lemma s2p : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num only)
private lemma s2n : (√2 : ℝ) ≠ 0 := s2p.ne'
private lemma emd {n k : ℕ} (h : n % k = 0) : n = k * (n / k) :=
  (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)).symm
private lemma dvp {n k : ℕ} (hn : 0 < n) (h : n % k = 0) : 0 < n / k :=
  Nat.pos_of_ne_zero fun e => by have := emd h; rw [e, mul_zero] at this; exact hn.ne' this

/-! ## Section 1. Self-contained cyclotomic classification of `sin(π x) + sin(π y) +
  √2 sin(π z) = 0` -/

/-- Two rational multiples `π u` and `π v` have opposite sines: `sin(π u) + sin(π v) = 0`,
encoded arithmetically as `u + v ∈ 2ℤ` or `u - v ∈ 1 + 2ℤ`. -/
@[expose] public def SinOpp (u v : ℚ) : Prop :=
  (∃ k : ℤ, u + v = 2 * k) ∨ (∃ k : ℤ, u - v = 2 * k + 1)
private lemma sinOpp_comm {u v : ℚ} : SinOpp u v ↔ SinOpp v u := by
  constructor <;> rintro (⟨k, hk⟩ | ⟨k, hk⟩)
  · left; exact ⟨k, by linarith⟩
  · right; exact ⟨-k - 1, by push_cast; linarith⟩
  · left; exact ⟨k, by linarith⟩
  · right; exact ⟨-k - 1, by push_cast; linarith⟩
private lemma sa_i (u v : ℚ) :
    Real.sin (π * u) + Real.sin (π * v) = 0 ↔ SinOpp u v := by
  constructor
  · intro h
    have hprod : 2 * Real.sin ((π * u - -(π * v)) / 2) *
        Real.cos ((π * u + -(π * v)) / 2) = 0 := by
      rw [← Real.sin_sub_sin, Real.sin_neg]; linarith
    rcases mul_eq_zero.mp hprod with hsc|hc
    · have hs : Real.sin ((π * u + π * v) / 2) = 0 := by
        rw [show (π * (u : ℝ) + π * v) / 2 = (π * u - -(π * v)) / 2 by ring]
        exact (mul_eq_zero.mp hsc).resolve_left two_ne_zero
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
      left; refine ⟨k, ?_⟩
      have hq : (u : ℝ) + v = 2 * (k : ℤ) :=
        mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      exact_mod_cast hq
    · have hs : Real.sin ((π * u - π * v + π) / 2) = 0 := by
        rw [show (π * (u : ℝ) - π * v + π) / 2 = (π * u + -(π * v)) / 2 + π / 2 by ring,
          Real.sin_add_pi_div_two]; exact hc
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
      right; refine ⟨k - 1, ?_⟩
      have hq : (u : ℝ) - v = 2 * ((k - 1 : ℤ) : ℝ) + 1 :=
        mul_left_cancel₀ Real.pi_ne_zero (by push_cast; linarith)
      exact_mod_cast hq
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · have hu : π * (u : ℝ) = -(π * (v : ℝ)) + (k : ℤ) * (2 * π) := by
        have hkr : (u : ℝ) + v = 2 * (k : ℤ) := by exact_mod_cast hk
        linear_combination π * hkr
      rw [hu, Real.sin_add_int_mul_two_pi, Real.sin_neg]; ring
    · have hu : π * (u : ℝ) = π * (v : ℝ) + π + (k : ℤ) * (2 * π) := by
        have hkr : (u : ℝ) - v = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
        linear_combination π * hkr
      rw [hu, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]; ring
private lemma srat0 (z : ℚ) :
    Real.sin (π * z) = 0 ↔ ∃ k : ℤ, z = k := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
    have hq : (z : ℝ) = (k : ℤ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    exact_mod_cast hq
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩
private lemma q26 {x y z : ℚ} {a b : ℂ}
    (ha : a = Complex.exp (↑(π * (x : ℝ)) * Complex.I) ∨
      a = -Complex.exp (-(↑(π * (x : ℝ)) * Complex.I)))
    (hb : b = Complex.exp (↑(π * (y : ℝ)) * Complex.I) ∨
      b = -Complex.exp (-(↑(π * (y : ℝ)) * Complex.I)))
    (hc :
      (a = -Complex.exp (↑(π * ((z + 1 / 4 : ℚ) : ℝ)) * Complex.I) ∧
        b = Complex.I * Complex.exp (↑(π * ((z + 1 / 4 : ℚ) : ℝ)) * Complex.I)) ∨
      (b = -Complex.exp (↑(π * ((z + 1 / 4 : ℚ) : ℝ)) * Complex.I) ∧
        a = Complex.I * Complex.exp (↑(π * ((z + 1 / 4 : ℚ) : ℝ)) * Complex.I))) :
    (SinOpp x (z + 1 / 4) ∧ SinOpp y (z - 1 / 4)) ∨
      (SinOpp x (z - 1 / 4) ∧ SinOpp y (z + 1 / 4)) := by
  have sin_of_eq : ∀ (u w : ℚ),
      (Complex.exp (↑(π * (u : ℝ)) * Complex.I) =
          -Complex.exp (↑(π * (w : ℝ)) * Complex.I) ∨
        -Complex.exp (-(↑(π * (u : ℝ)) * Complex.I)) =
          -Complex.exp (↑(π * (w : ℝ)) * Complex.I)) →
      SinOpp u w := by
    intro u w huw; rw [← sa_i]
    rcases huw with h|h
    · have him := congr_arg Complex.im h
      simp only [Complex.neg_im, Complex.exp_ofReal_mul_I_im] at him; linarith
    · have him := congr_arg Complex.im (neg_inj.mp h)
      rw [show -(↑(π * (u : ℝ)) * Complex.I) = ↑(-(π * (u : ℝ))) * Complex.I by push_cast; ring]
        at him
      simp only [Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him; linarith
  have hI_shift :
      Complex.I * Complex.exp (↑(π * ((z + 1 / 4 : ℚ) : ℝ)) * Complex.I) =
        -Complex.exp (↑(π * ((z - 1 / 4 : ℚ) : ℝ)) * Complex.I) := by
    have hsplit :
        ↑(π * ((z + 1 / 4 : ℚ) : ℝ)) * Complex.I =
          ↑(π * ((z - 1 / 4 : ℚ) : ℝ)) * Complex.I + ↑π / 2 * Complex.I := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    linear_combination Complex.exp (↑(π * ((z - 1 / 4 : ℚ) : ℝ)) * Complex.I) * Complex.I_sq
  rcases hc with ⟨h1, h2⟩|⟨h1, h2⟩
  · left
    refine ⟨sin_of_eq x (z + 1 / 4) ?_, sin_of_eq y (z - 1 / 4) ?_⟩
    · rcases ha with rfl|rfl <;> [exact Or.inl h1; exact Or.inr h1]
    · rw [hI_shift] at h2
      rcases hb with rfl|rfl <;> [exact Or.inl h2; exact Or.inr h2]
  · right
    refine ⟨sin_of_eq x (z - 1 / 4) ?_, sin_of_eq y (z + 1 / 4) ?_⟩
    · rw [hI_shift] at h2
      rcases ha with rfl|rfl <;> [exact Or.inl h2; exact Or.inr h2]
    · rcases hb with rfl|rfl <;> [exact Or.inl h1; exact Or.inr h1]
private lemma q24 {a b c : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h : a + b + (1 - Complex.I) * c = 0) :
    (a = -c ∧ b = Complex.I * c) ∨ (b = -c ∧ a = Complex.I * c) := by
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, norm_zero] at ha; exact one_ne_zero ha.symm
  have hab : a + b = -(1 - Complex.I) * c := by linear_combination h
  have hnorm_rhs : ‖-(1 - Complex.I) * c‖ ^ 2 = 2 := by
    rw [norm_mul, hc, mul_one, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.neg_re, Complex.sub_re, Complex.one_re, Complex.I_re,
      Complex.neg_im, Complex.sub_im, Complex.one_im, Complex.I_im]; norm_num only
  let q : ℂ := b / a
  have hq_norm : ‖q‖ = 1 := by rw [norm_div, hb, ha, div_one]
  have hq_sq : q.re ^ 2 + q.im ^ 2 = 1 := by
    have hs : ‖q‖ ^ 2 = 1 := by rw [hq_norm]; norm_num only
    rw [Complex.sq_norm, Complex.normSq_apply] at hs; linarith
  have h1q : ‖1 + q‖ ^ 2 = 2 := by
    have hmul : a * (1 + q) = a + b := by rw [mul_add, mul_one, mul_div_cancel₀ _ ha0]
    have hn : ‖a * (1 + q)‖ ^ 2 = 2 := by rw [hmul, hab, hnorm_rhs]
    rwa [norm_mul, ha, one_mul] at hn
  rw [Complex.sq_norm, Complex.normSq_apply] at h1q
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im] at h1q
  have hqre : q.re = 0 := by linarith
  have hqim : q.im = 1 ∨ q.im = -1 := by
    have : q.im ^ 2 = 1 := by rw [hqre] at h1q; linarith
    exact sq_eq_one_iff.mp this
  have h1I : (1 : ℂ) - Complex.I ≠ 0 := by
    intro h0
    have := congr_arg Complex.im h0
    simp at this
  rcases hqim with him|him
  · right
    have hqI : q = Complex.I :=
        Complex.ext (hqre.trans Complex.I_re.symm) (him.trans Complex.I_im.symm)
    have hba : b = Complex.I * a := by
      have : b / a = Complex.I := hqI
      rw [div_eq_iff ha0] at this; linear_combination this
    have hab' : (1 - Complex.I) * b = (1 - Complex.I) * (-c) := by
      calc (1 - Complex.I) * b = (1 - Complex.I) * (Complex.I * a) := by rw [hba]
        _ = a + Complex.I * a := by
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            linear_combination -a * hI2
        _ = a + b := by rw [hba]
        _ = (1 - Complex.I) * (-c) := by rw [hab]; ring
    have hbc : b = -c := mul_left_cancel₀ h1I hab'
    refine ⟨hbc, ?_⟩
    have hac : a = -Complex.I * b := by
      rw [hba]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination a * hI2
    rw [hac, hbc]; ring
  · left
    have hqI : q = -Complex.I :=
        Complex.ext (by rw [hqre, Complex.neg_re, Complex.I_re, neg_zero])
          (by rw [him, Complex.neg_im, Complex.I_im])
    have hba : b = -Complex.I * a := by
      have : b / a = -Complex.I := hqI
      rw [div_eq_iff ha0] at this; linear_combination this
    have hab' : (1 - Complex.I) * a = (1 - Complex.I) * (-c) := by
      calc (1 - Complex.I) * a = a + b := by rw [hba]; ring
        _ = (1 - Complex.I) * (-c) := by rw [hab]; ring
    have hac : a = -c := mul_left_cancel₀ h1I hab'
    exact ⟨hac, by rw [hba, hac]; ring⟩
private lemma q03 {N m : ℕ} (hN : 0 < N) (hm : m.Coprime N)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {ι : Type*} (s : Finset ι) (c : ι → ℚ) (d : ι → ℕ)
    (hsum : ∑ j ∈ s, (c j : ℂ) * ζ ^ d j = 0) :
    ∑ j ∈ s, (c j : ℂ) * (ζ ^ m) ^ d j = 0 := by
  let P : Polynomial ℚ := ∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ d j
  have haeval : ∀ z : ℂ, Polynomial.aeval z P = ∑ j ∈ s, (c j : ℂ) * z ^ d j := by
    intro z
    simp [P, map_sum, Polynomial.aeval_C]
  have hdvd : Polynomial.cyclotomic N ℚ ∣ P := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hζ hN]
    exact minpoly.dvd ℚ ζ (by rw [haeval]; exact hsum)
  rw [Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime m hm) hN] at hdvd
  rcases hdvd with ⟨Q, hQ⟩
  rw [← haeval, hQ, map_mul, minpoly.aeval, zero_mul]
private lemma q29 {p : ℕ} (hp : 1 < p) {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    (r r₀ : Fin p) :
    ∑ s ∈ Finset.range p, ω ^ (s * ((r.val + p - r₀.val) % p)) =
      if r = r₀ then (p : ℂ) else 0 := by
  by_cases hrr : r = r₀
  · subst hrr
    have h0 : (r.val + p - r.val) % p = 0 := by
      rw [Nat.add_sub_cancel_left, Nat.mod_self]
    rw [h0]; simp
  · rw [if_neg hrr]
    set δ := (r.val + p - r₀.val) % p
    have hδ0 : δ ≠ 0 := by
      intro h0
      rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
      have hrv : r.val < p := r.isLt
      have hr0v : r₀.val < p := r₀.isLt
      have hq1 : q = 1 := by
        rcases q with _|_|q'
        · omega
        · rfl
        · exfalso
          have : p * (q' + 1 + 1) = p * q' + 2 * p := by ring
          omega
      rw [hq1, mul_one] at hq; exact hrr (Fin.ext (by omega))
    have hδlt : δ < p := Nat.mod_lt _ (by omega)
    have hne1 : ω ^ δ ≠ 1 := by
      intro h1
      have hdvd := hω.dvd_of_pow_eq_one δ h1
      exact hδ0 (Nat.eq_zero_of_dvd_of_lt hdvd hδlt)
    have hrew : ∑ s ∈ Finset.range p, ω ^ (s * δ) = ∑ s ∈ Finset.range p, (ω ^ δ) ^ s :=
      Finset.sum_congr rfl fun s _ => by rw [← pow_mul, mul_comm]
    rw [hrew, geom_sum_eq hne1, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow,
      sub_self, zero_div]
private lemma q11 {N p M : ℕ} (hp : p.Prime) (hN : N = p * M) (hpM : p ∣ M)
    (hMpos : 0 < M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {ι : Type*} (s : Finset ι) (c : ι → ℚ)
    (d : ι → ℕ) (hsum : ∑ j ∈ s, (c j : ℂ) * ζ ^ d j = 0) (r₀ : ℕ) (hr₀ : r₀ < p) :
    ∑ j ∈ s with d j % p = r₀, (c j : ℂ) * ζ ^ d j = 0 := by
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos hp.pos hMpos
  let ω : ℂ := ζ ^ M
  have hω : IsPrimitiveRoot ω p := hζ.pow hNpos (mul_comm p M ▸ hN)
  have hconj : ∀ t ∈ Finset.range p,
      ∑ j ∈ s, ω ^ (t * (d j % p)) * ((c j : ℂ) * ζ ^ d j) = 0 := by
    intro t _
    have hcop : (1 + t * M).Coprime N := by
      rw [hN, Nat.coprime_mul_iff_right]
      have hcopM : (1 + t * M).Coprime M := by
        simp
      refine ⟨?_, hcopM⟩
      exact hcopM.coprime_dvd_right hpM
    have hs0 := q03 hNpos hcop hζ s c d hsum
    rw [← hs0]; refine Finset.sum_congr rfl fun j _ => ?_
    have hpow : (ζ ^ (1 + t * M)) ^ d j = ω ^ (t * (d j % p)) * ζ ^ d j := by
      rw [← pow_mul, show (1 + t * M) * d j = d j + M * (t * d j) by ring, pow_add, pow_mul]
      have hmod : ω ^ (t * d j) = ω ^ (t * (d j % p)) := by
        conv_lhs => rw [show d j = p * (d j / p) + d j % p from (Nat.div_add_mod (d j) p).symm]
        rw [mul_add, pow_add, show t * (p * (d j / p)) = p * (t * (d j / p)) by ring,
          pow_mul, hω.pow_eq_one, one_pow, one_mul]
      change ζ ^ d j * ω ^ (t * d j) = _
      rw [hmod, mul_comm]
    rw [hpow]; ring
  let r₀F : Fin p := ⟨r₀, hr₀⟩
  have htot :
      ∑ t ∈ Finset.range p, ω ^ (t * (p - r₀) % p) *
        (∑ j ∈ s, ω ^ (t * (d j % p)) * ((c j : ℂ) * ζ ^ d j)) = 0 :=
    Finset.sum_eq_zero fun t ht => by rw [hconj t ht, mul_zero]
  have hswap :
      ∑ t ∈ Finset.range p, ω ^ (t * (p - r₀) % p) *
        (∑ j ∈ s, ω ^ (t * (d j % p)) * ((c j : ℂ) * ζ ^ d j)) =
      ∑ j ∈ s, (∑ t ∈ Finset.range p, ω ^ (t * ((d j % p + p - r₀) % p))) *
        ((c j : ℂ) * ζ ^ d j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc]
    congr 1
    rw [← pow_add]
    have hmod_eq :
        (t * (p - r₀) % p + t * (d j % p)) % p = t * ((d j % p + p - r₀) % p) % p := by
      have hsub : d j % p + p - r₀ = p - r₀ + d j % p := by omega
      rw [Nat.mod_add_mod, ← Nat.mul_add, hsub]
      conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [← pow_mod_orderOf, ← hω.eq_orderOf]
    conv_rhs => rw [← pow_mod_orderOf, ← hω.eq_orderOf]
    rw [hmod_eq]
  rw [hswap] at htot
  have hdft :
      ∑ j ∈ s, (∑ t ∈ Finset.range p, ω ^ (t * ((d j % p + p - r₀) % p))) *
        ((c j : ℂ) * ζ ^ d j) =
      (p : ℂ) * ∑ j ∈ s with d j % p = r₀, (c j : ℂ) * ζ ^ d j := by
    rw [Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
    let rF : Fin p := ⟨d j % p, Nat.mod_lt _ hp.pos⟩
    have hd := q29 hp.one_lt hω rF r₀F
    have hiff : (rF = r₀F) ↔ d j % p = r₀ := Fin.ext_iff
    simp only [rF, r₀F] at hd; rw [hd]
    by_cases h : d j % p = r₀
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h, zero_mul]
  rw [hdft] at htot; exact (mul_eq_zero.mp htot).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)
private lemma q18 {N p M : ℕ} (hp : p.Prime) (hN : N = p * M)
    (hpM : ¬ p ∣ M) (hMpos : 0 < M) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {ι : Type*} (s : Finset ι) (c : ι → ℚ) (r e : ι → ℕ) (hr : ∀ j ∈ s, r j < p)
    (hsum : ∑ j ∈ s, (c j : ℂ) * ((ζ ^ M) ^ r j * (ζ ^ p) ^ e j) = 0) :
    ∀ r₁ < p, ∀ r₂ < p,
      (∑ j ∈ s with r j = r₁, (c j : ℂ) * (ζ ^ p) ^ e j) =
      (∑ j ∈ s with r j = r₂, (c j : ℂ) * (ζ ^ p) ^ e j) := by
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos hp.pos hMpos
  have hcpM : p.Coprime M := hp.coprime_iff_not_dvd.mpr hpM
  let ω : ℂ := ζ ^ M
  let η : ℂ := ζ ^ p
  have hω : IsPrimitiveRoot ω p := by
    simpa [ω] using hζ.pow hNpos (mul_comm p M ▸ hN)
  have hη_pow : η ^ M = 1 := by
    simp only [η, ← pow_mul, ← hN, hζ.pow_eq_one]
  let S : ℕ → ℂ := fun k => ∑ j ∈ s with r j = k, (c j : ℂ) * η ^ e j
  have hconj : ∀ t : ℕ, 0 < t → t < p → ∑ k ∈ Finset.range p, ω ^ (t * k) * S k = 0 := by
    intro t ht0 htp
    let cr := Nat.chineseRemainder hcpM t 1
    let m : ℕ := cr.val
    have hmp : m ≡ t [MOD p] := cr.property.1
    have hmM : m ≡ 1 [MOD M] := cr.property.2
    have hcpm : m.Coprime N := by
      rw [hN, Nat.coprime_mul_iff_right]; refine ⟨?_, ?_⟩
      · rw [Nat.Coprime, hmp.gcd_eq]
        exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht0 htp)).symm
      · rw [Nat.Coprime, hmM.gcd_eq]; exact Nat.gcd_one_left M
    let d : ι → ℕ := fun j => M * r j + p * e j
    have hsum_d : ∑ j ∈ s, (c j : ℂ) * ζ ^ d j = 0 := by
      rw [← hsum]; refine Finset.sum_congr rfl fun j _ => by simp [d, pow_add, pow_mul]
    have hcm := q03 hNpos hcpm hζ s c d hsum_d
    have hωm : ω ^ m = ω ^ t := by
      rw [← pow_mod_orderOf, ← hω.eq_orderOf, show m % p = t % p from hmp, Nat.mod_eq_of_lt htp]
    have hηm : η ^ m = η := by
      have hmod : m % M = 1 % M := hmM
      have hdiv : η ^ m = η ^ (m % M) := by
        conv_lhs => rw [show m = M * (m / M) + m % M from (Nat.div_add_mod m M).symm]
        rw [pow_add, pow_mul, hη_pow, one_pow, one_mul]
      have hdiv1 : η ^ 1 = η ^ (1 % M) := by
        conv_lhs => rw [show 1 = M * (1 / M) + 1 % M from (Nat.div_add_mod 1 M).symm]
        rw [pow_add, pow_mul, hη_pow, one_pow, one_mul]
      rw [hdiv, hmod, ← hdiv1, pow_one]
    have hcm' : ∑ j ∈ s, ω ^ (t * r j) * ((c j : ℂ) * η ^ e j) = 0 := by
      rw [← hcm]; refine Finset.sum_congr rfl fun j _ => ?_
      have : (ζ ^ m) ^ d j = ω ^ (t * r j) * η ^ e j := by
        simp only [d]; rw [← pow_mul, mul_add, pow_add,
          show m * (M * r j) = M * m * r j by ring, pow_mul, pow_mul,
          show m * (p * e j) = p * m * e j by ring, pow_mul, pow_mul]
        change (ω ^ m) ^ r j * (η ^ m) ^ e j = _
        rw [hωm, hηm, ← pow_mul]
      rw [this]; ring
    rw [← hcm']
    simp_rw [S, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := r) (fun j hj => Finset.mem_range.mpr (hr j hj))]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]
  let T : ℂ := ∑ k ∈ Finset.range p, S k
  have hall : ∀ t ∈ Finset.range p,
      ∑ k ∈ Finset.range p, ω ^ (t * k) * S k = if t = 0 then T else 0 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [T]
    · rw [if_neg ht0]; exact hconj t (Nat.pos_of_ne_zero ht0) (Finset.mem_range.mp ht)
  have hproj : ∀ r₀ < p, (p : ℂ) * S r₀ = T := by
    intro r₀ hr₀
    have lhs_eq :
        ∑ t ∈ Finset.range p, ω ^ (t * (p - r₀)) *
          (∑ k ∈ Finset.range p, ω ^ (t * k) * S k) = T := by
      have : ∀ t ∈ Finset.range p,
          ω ^ (t * (p - r₀)) * (∑ k ∈ Finset.range p, ω ^ (t * k) * S k) =
            if t = 0 then T else 0 := by
        intro t ht; rw [hall t ht]
        split_ifs with h <;> [rw [h, zero_mul, pow_zero, one_mul]; exact mul_zero _]
      rw [Finset.sum_congr rfl this]; simp [hp.pos]
    rw [← lhs_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.range p,
        ∑ t ∈ Finset.range p, ω ^ (t * (p - r₀)) * (ω ^ (t * k) * S k) =
          (if k = r₀ then (p : ℂ) else 0) * S k := by
      intro k hk
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      let kF : Fin p := ⟨k, Finset.mem_range.mp hk⟩
      let r₀F : Fin p := ⟨r₀, hr₀⟩
      have hd := q29 hp.one_lt hω kF r₀F
      have hiff : (kF = r₀F) ↔ k = r₀ := Fin.ext_iff
      rw [show (if k = r₀ then (p : ℂ) else 0) = if kF = r₀F then (p : ℂ) else 0 by
        by_cases h : k = r₀
        · rw [if_pos h, if_pos (hiff.mpr h)]
        · rw [if_neg h, if_neg (mt hiff.mp h)]]
      rw [← hd]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [← pow_add, show t * (p - r₀) + t * k = t * (k + p - r₀) by
        have : k + p - r₀ = p - r₀ + k := by omega
        rw [this, mul_add]]
      rw [← pow_mod_orderOf, ← hω.eq_orderOf]
      conv_rhs => rw [← pow_mod_orderOf, ← hω.eq_orderOf, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [Finset.sum_congr rfl hinner]
    simp [hr₀]
  intro r₁ hr₁ r₂ hr₂
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0)
  rw [hproj r₁ hr₁, hproj r₂ hr₂]
private lemma q32 (z : ℚ) : 8 * Real.sin (π * z) ^ 2 ≠ 1 := by
  intro h
  have hcos : 2 * Real.cos (2 * π * z) = 3 / 2 := by
    have hc : Real.cos (2 * (π * z)) = 1 - 2 * Real.sin (π * z) ^ 2 := by
      rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (π * z)]
    rw [show 2 * π * (z : ℝ) = 2 * (π * z) by ring, hc]; linarith
  let u : ℂ := Complex.exp (↑(2 * π * (z : ℝ)) * Complex.I)
  have hu_pow : u ^ z.den = 1 := by
    simp only [u, ← Complex.exp_nat_mul]
    have hnum : (z.den : ℝ) * (2 * π * (z : ℝ)) = (z.num : ℤ) * (2 * π) := by
      have hd : (z.den : ℝ) * (z : ℝ) = (z.num : ℤ) := by exact_mod_cast Rat.den_mul_eq_num z
      calc (z.den : ℝ) * (2 * π * (z : ℝ)) = 2 * π * ((z.den : ℝ) * z) := by ring
        _ = (z.num : ℤ) * (2 * π) := by rw [hd]; ring
    rw [show (z.den : ℂ) * (↑(2 * π * (z : ℝ)) * Complex.I) =
      (z.num : ℂ) * (2 * ↑π * Complex.I) by
        have := congr_arg (fun r : ℝ => (r : ℂ) * Complex.I) hnum
        simpa [mul_assoc, mul_comm, mul_left_comm] using this]
    exact Complex.exp_int_mul_two_pi_mul_I z.num
  have hd_pos : 0 < z.den := z.pos
  have hu_int : IsIntegral ℤ u :=
    ⟨Polynomial.X ^ z.den - 1, Polynomial.monic_X_pow_sub_C 1 hd_pos.ne', by simp [hu_pow]⟩
  have hinv : Complex.exp (↑(-(2 * π * (z : ℝ))) * Complex.I) = u⁻¹ := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
  have huinv_pow : u⁻¹ ^ z.den = 1 := by rw [inv_pow, hu_pow, inv_one]
  have huinv_int : IsIntegral ℤ u⁻¹ :=
    ⟨Polynomial.X ^ z.den - 1, Polynomial.monic_X_pow_sub_C 1 hd_pos.ne', by simp [huinv_pow]⟩
  have hsum_eq : u + u⁻¹ = ((3 / 2 : ℚ) : ℂ) := by
    have h2c : u + u⁻¹ = (2 * Real.cos (2 * π * z) : ℝ) := by
      rw [← hinv]
      apply Complex.ext
      · simp only [u, Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
          Complex.ofReal_re]; ring
      · simp only [u, Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
          Complex.ofReal_im]; ring
    rw [h2c, hcos]; push_cast; norm_num
  have hrat_int : IsIntegral ℤ (3 / 2 : ℚ) := by
    have hc_int : IsIntegral ℤ ((3 / 2 : ℚ) : ℂ) := hsum_eq ▸ hu_int.add huinv_int
    rcases hc_int with ⟨P, hPm, hP0⟩
    refine ⟨P, hPm, ?_⟩
    have hmap :
        ((Polynomial.eval₂ (Int.castRingHom ℚ) (3 / 2 : ℚ) P : ℚ) : ℂ) =
          Polynomial.eval₂ (Int.castRingHom ℂ) ((3 / 2 : ℚ) : ℂ) P := by
      have hh := Polynomial.hom_eval₂ P (Int.castRingHom ℚ) (Rat.castHom ℂ) (3 / 2 : ℚ)
      have hcomp : (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
        RingHom.ext_int _ _
      rw [hcomp] at hh; exact hh
    have h0c : ((Polynomial.eval₂ (Int.castRingHom ℚ) (3 / 2 : ℚ) P : ℚ) : ℂ) = 0 := by
      rw [hmap]; exact hP0
    exact_mod_cast h0c
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat_int
  have hk2 : (2 : ℚ) * (k : ℚ) = 3 := by
    have : (k : ℚ) = 3 / 2 := hk
    linarith
  have hkz : 2 * k = 3 := by exact_mod_cast hk2
  omega
private lemma qid (q₀ q₁ q₂ q₃ : ℚ)
    (h : (q₀ : ℝ) + q₁ * √2 + q₂ * √3 + q₃ * √6 = 0) :
    q₀ = 0 ∧ q₁ = 0 ∧ q₂ = 0 ∧ q₃ = 0 := by
  have hs6 : (√6 : ℝ) = √2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num only : (0 : ℝ) ≤ 2)]; norm_num only
  have hs2_irr : Irrational (√2) := irrational_sqrt_two
  have hs3_irr : Irrational (√3) := by
    simpa only [Nat.cast_ofNat] using Nat.Prime.irrational_sqrt Nat.prime_three
  have hsq : ((q₀ : ℝ) + q₁ * √2) ^ 2 = 3 * ((q₂ : ℝ) + q₃ * √2) ^ 2 := by
    have h1 : (q₀ : ℝ) + q₁ * √2 = -((q₂ : ℝ) + q₃ * √2) * √3 := by
      rw [hs6] at h; linarith only [h]
    rw [h1, mul_pow, Real.sq_sqrt (by norm_num only : (0 : ℝ) ≤ 3)]; ring
  have hcoeff : ((q₀ ^ 2 + 2 * q₁ ^ 2 - 3 * q₂ ^ 2 - 6 * q₃ ^ 2 : ℚ) : ℝ) +
      ((2 * q₀ * q₁ - 6 * q₂ * q₃ : ℚ) : ℝ) * √2 = 0 := by
    push_cast
    have hs2 : (√2 : ℝ) ^ 2 = 2 := sq2
    linear_combination hsq - ((q₁ : ℝ) ^ 2 - 3 * (q₃ : ℝ) ^ 2) * hs2
  have hb0 : 2 * q₀ * q₁ - 6 * q₂ * q₃ = 0 := by
    by_contra hne
    apply hs2_irr
    refine ⟨-(q₀ ^ 2 + 2 * q₁ ^ 2 - 3 * q₂ ^ 2 - 6 * q₃ ^ 2) / (2 * q₀ * q₁ - 6 * q₂ * q₃), ?_⟩
    have hner : ((2 * q₀ * q₁ - 6 * q₂ * q₃ : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne
    rw [Rat.cast_div, Rat.cast_neg, div_eq_iff hner]; linarith only [hcoeff]
  have ha0 : q₀ ^ 2 + 2 * q₁ ^ 2 - 3 * q₂ ^ 2 - 6 * q₃ ^ 2 = 0 := by
    rw [hb0, Rat.cast_zero, zero_mul, add_zero] at hcoeff; exact_mod_cast hcoeff
  have no_rat_sq : ∀ (a b : ℚ) (n : ℕ), Irrational (Real.sqrt n) →
      b ≠ 0 → a ^ 2 ≠ (n : ℚ) * b ^ 2 := by
    intro a b n hirr hb heq
    have hq : (a / b : ℚ) ^ 2 = (n : ℚ) := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]; exact heq
    have hr : ((a / b : ℚ) : ℝ) ^ 2 = (Real.sqrt n) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]; exact_mod_cast hq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with he|he
    · exact hirr ⟨a / b, he⟩
    · exact hirr ⟨-(a / b), by rw [Rat.cast_neg, he, neg_neg]⟩
  have hs6_irr : Irrational (√6) := by
    rintro ⟨s, hs⟩
    have hsz : s ^ 2 = 6 := by
      exact_mod_cast (show (s : ℝ) ^ 2 = 6 by rw [hs, Real.sq_sqrt (by norm_num only)])
    have h6 : (s.num : ℤ) ^ 2 = 6 * (s.den : ℤ) ^ 2 := by
      have hd : (s.den : ℚ) * s = s.num := Rat.den_mul_eq_num s
      exact_mod_cast (show ((s.num : ℤ) : ℚ) ^ 2 = 6 * (s.den : ℚ) ^ 2 by
        rw [← hd, mul_pow, hsz]; ring)
    have h2n : (2 : ℤ) ∣ s.num :=
      Int.Prime.dvd_pow' (k := 2) Nat.prime_two ⟨3 * (s.den : ℤ) ^ 2, by push_cast; linarith⟩
    rcases h2n with ⟨u, hu⟩
    have h2den : 2 ∣ s.den := by
      have h2d2 : (2 : ℤ) ∣ (s.den : ℤ) ^ 2 := ⟨u ^ 2 - (s.den : ℤ) ^ 2, by
        have : 4 * u ^ 2 = 6 * (s.den : ℤ) ^ 2 := by rw [hu] at h6; linarith
        omega⟩
      exact_mod_cast Int.Prime.dvd_pow' (k := 2) Nat.prime_two h2d2
    have h2num : 2 ∣ s.num.natAbs := Int.natCast_dvd.mp ⟨u, hu⟩
    exact absurd (Nat.dvd_gcd h2num h2den) (by rw [s.reduced]; omega)
  have h23 : q₂ = 0 ∧ q₃ = 0 := by
    by_contra hne
    have hcross : (q₀ ^ 2 - 2 * q₁ ^ 2) ^ 2 = (3 * (q₂ ^ 2 - 2 * q₃ ^ 2)) ^ 2 := by
      calc (q₀ ^ 2 - 2 * q₁ ^ 2) ^ 2
          = (q₀ ^ 2 + 2 * q₁ ^ 2) ^ 2 - 2 * (2 * q₀ * q₁) ^ 2 := by ring
        _ = (3 * q₂ ^ 2 + 6 * q₃ ^ 2) ^ 2 - 2 * (6 * q₂ * q₃) ^ 2 := by
            rw [show q₀ ^ 2 + 2 * q₁ ^ 2 = 3 * q₂ ^ 2 + 6 * q₃ ^ 2 by linarith only [ha0],
              show 2 * q₀ * q₁ = 6 * q₂ * q₃ by linarith only [hb0]]
        _ = (3 * (q₂ ^ 2 - 2 * q₃ ^ 2)) ^ 2 := by ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcross with hp1|hm1
    · have hq02 : q₀ ^ 2 = (3 : ℕ) * q₂ ^ 2 := by push_cast; linarith only [ha0, hp1]
      rcases eq_or_ne q₂ 0 with rfl|hq2ne
      · have hq3ne : q₃ ≠ 0 := fun h3 => hne ⟨rfl, h3⟩
        have hq12 : q₁ ^ 2 = (3 : ℕ) * q₃ ^ 2 := by push_cast; linarith only [ha0, hp1]
        exact no_rat_sq q₁ q₃ 3 (by rwa [Nat.cast_ofNat]) hq3ne hq12
      · exact no_rat_sq q₀ q₂ 3 (by rwa [Nat.cast_ofNat]) hq2ne hq02
    · have hq02 : q₀ ^ 2 = (6 : ℕ) * q₃ ^ 2 := by push_cast; linarith only [ha0, hm1]
      have hq12 : (2 * q₁) ^ 2 = (6 : ℕ) * q₂ ^ 2 := by push_cast; linarith only [ha0, hm1]
      rcases eq_or_ne q₂ 0 with rfl|hq2ne
      · have hq3ne : q₃ ≠ 0 := fun h3 => hne ⟨rfl, h3⟩
        exact no_rat_sq q₀ q₃ 6 (by rwa [Nat.cast_ofNat]) hq3ne hq02
      · exact no_rat_sq (2 * q₁) q₂ 6 (by rwa [Nat.cast_ofNat]) hq2ne hq12
  rcases h23 with ⟨rfl, rfl⟩
  have h01 : q₀ = 0 ∧ q₁ = 0 := by
    by_cases hq1 : q₁ = 0
    · exact ⟨by exact_mod_cast (by simpa [hq1] using h : (q₀ : ℝ) = 0), hq1⟩
    · exfalso; apply hs2_irr
      refine ⟨-q₀ / q₁, ?_⟩
      have h1r : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq1
      simp only [Rat.cast_zero, zero_mul, add_zero] at h
      rw [Rat.cast_div, Rat.cast_neg, div_eq_iff h1r]; linarith
  exact ⟨h01.1, h01.2, rfl, rfl⟩
private def s24N : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 | 12 => (4, 4, 4, 4) | 1 | 11 => (4, 3, 4, 5) | 2 | 10 => (6, 4, 4, 4)
  | 3 | 9 => (4, 6, 4, 4) | 4 | 8 => (4, 4, 6, 4) | 5 | 7 => (4, 5, 4, 5)
  | 6 => (8, 4, 4, 4) | 13 | 23 => (4, 5, 4, 3) | 14 | 22 => (2, 4, 4, 4)
  | 15 | 21 => (4, 2, 4, 4) | 16 | 20 => (4, 4, 2, 4) | 17 | 19 => (4, 3, 4, 3)
  | _ => (0, 4, 4, 4)
private def s24Q (u : ℕ × ℕ × ℕ × ℕ) : ℚ × ℚ × ℚ × ℚ :=
  (((u.1 : ℚ) - 4) / 4, ((u.2.1 : ℚ) - 4) / 4,
   ((u.2.2.1 : ℚ) - 4) / 4, ((u.2.2.2 : ℚ) - 4) / 4)
private def s13L : List (ℕ × ℕ × ℕ × ℕ) :=
  [(4, 4, 4, 4), (4, 3, 4, 5), (6, 4, 4, 4), (4, 6, 4, 4), (4, 4, 6, 4),
   (4, 5, 4, 5), (8, 4, 4, 4), (4, 5, 4, 3), (2, 4, 4, 4), (4, 2, 4, 4),
   (4, 4, 2, 4), (4, 3, 4, 3), (0, 4, 4, 4)]
private def s24P : ℕ → (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)
  | 0 => ((4, 3, 4, 5), (4, 4, 2, 4), (6, 4, 4, 4))
  | 1 => ((4, 5, 4, 3), (4, 4, 6, 4), (2, 4, 4, 4))
  | 2 => ((6, 4, 4, 4), (4, 3, 4, 3), (4, 3, 4, 5))
  | 3 => ((2, 4, 4, 4), (4, 5, 4, 5), (4, 5, 4, 3))
  | 4 => ((4, 6, 4, 4), (0, 4, 4, 4), (4, 4, 4, 4))
  | 5 => ((4, 2, 4, 4), (8, 4, 4, 4), (4, 4, 4, 4))
  | 6 => ((4, 4, 6, 4), (4, 3, 4, 3), (4, 5, 4, 3))
  | 7 => ((4, 4, 2, 4), (4, 5, 4, 5), (4, 3, 4, 5))
  | 8 => ((4, 5, 4, 5), (4, 4, 2, 4), (2, 4, 4, 4))
  | 9 => ((4, 3, 4, 3), (4, 4, 6, 4), (6, 4, 4, 4))
  | 10 => ((8, 4, 4, 4), (4, 2, 4, 4), (4, 2, 4, 4))
  | _ => ((0, 4, 4, 4), (4, 6, 4, 4), (4, 6, 4, 4))
private def fc12O (u v w p m : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (u == p && v == m) || (u == m && v == p) ||
  (w == (6, 4, 4, 4) &&
    ((u == (4, 4, 4, 4) && v == (4, 2, 4, 4)) || (u == (4, 2, 4, 4) && v == (4, 4, 4, 4)))) ||
  (w == (2, 4, 4, 4) &&
    ((u == (4, 4, 4, 4) && v == (4, 6, 4, 4)) || (u == (4, 6, 4, 4) && v == (4, 4, 4, 4)))) ||
  (w == (4, 6, 4, 4) && u == (2, 4, 4, 4) && v == (2, 4, 4, 4)) ||
  (w == (4, 2, 4, 4) && u == (6, 4, 4, 4) && v == (6, 4, 4, 4))
private def fc12C (u w p m : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let v := (16 - (u.1 + 2 * w.2.1), 12 - (u.2.1 + w.1),
    16 - (u.2.2.1 + 2 * w.2.2.2), 12 - (u.2.2.2 + w.2.2.1))
  !(u.1 + v.1 + 2 * w.2.1 == 16 && u.2.1 + v.2.1 + w.1 == 12 &&
    u.2.2.1 + v.2.2.1 + 2 * w.2.2.2 == 16 && u.2.2.2 + v.2.2.2 + w.2.2.1 == 12 &&
    s13L.any (· == v)) || fc12O u v w p m
private def kzB (kz : ℕ) : Bool :=
  let w := s24N kz; let p := s24N ((kz + 15) % 24); let m := s24N ((kz + 9) % 24)
  w == (4, 4, 4, 4) || (List.range 12).any fun i =>
    let t := s24P i
    w == t.1 && ((p == t.2.1 && m == t.2.2) || (p == t.2.2 && m == t.2.1))
private lemma s24N_mem {k : ℕ} (hk : k < 24) : s24N k ∈ s13L := by
  have hb := List.all_eq_true.mp
    (rfl : (List.range 24).all (fun k => s13L.any (· == s24N k)) = true) k (List.mem_range.mpr hk)
  obtain ⟨u, hu, he⟩ := List.any_eq_true.mp hb
  exact (beq_iff_eq.mp he) ▸ hu
private noncomputable def vR (u : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  let v := s24Q u; (v.1 : ℝ) + v.2.1 * √2 + v.2.2.1 * √3 + v.2.2.2 * √6
private lemma q27 (k : ℕ) (hk : k < 24) :
    Real.sin (π * ((k : ℚ) / 12)) = vR (s24N k) := by
  have hs6 : (√6 : ℝ) = √2 * √3 := by
    rw [← Real.sqrt_mul (by norm_num only : (0 : ℝ) ≤ 2)]; norm_num only
  have h1 : Real.sin (π / 12) = -1 / 4 * √2 + 1 / 4 * √6 := by
    rw [show π / 12 = π / 3 - π / 4 by ring, Real.sin_sub, Real.sin_pi_div_three,
      Real.cos_pi_div_four, Real.cos_pi_div_three, Real.sin_pi_div_four, hs6]; ring
  have h5 : Real.sin (5 * π / 12) = 1 / 4 * √2 + 1 / 4 * √6 := by
    rw [show 5 * π / 12 = π / 6 + π / 4 by ring, Real.sin_add, Real.sin_pi_div_six,
      Real.cos_pi_div_four, Real.cos_pi_div_six, Real.sin_pi_div_four, hs6]; ring
  have hl : ∀ m : ℕ, m < 12 → Real.sin (π * ((m : ℚ) / 12)) = vR (s24N m) := fun m hm => by
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
    · dsimp only [vR, s24Q, s24N]; push_cast; rw [zero_div, mul_zero, Real.sin_zero]; ring
    · dsimp only [vR, s24Q, s24N]; push_cast; rw [show π * (1 / 12) = π / 12 by ring, h1]; ring
    · dsimp only [vR, s24Q, s24N]; push_cast
      rw [show π * (2 / 12) = π / 6 by ring, Real.sin_pi_div_six]; ring
    · dsimp only [vR, s24Q, s24N]; push_cast
      rw [show π * (3 / 12) = π / 4 by ring, Real.sin_pi_div_four]; ring
    · dsimp only [vR, s24Q, s24N]; push_cast
      rw [show π * (4 / 12) = π / 3 by ring, Real.sin_pi_div_three]; ring
    · dsimp only [vR, s24Q, s24N]; push_cast
      rw [show π * (5 / 12) = 5 * π / 12 by ring, h5]; ring
    · dsimp only [vR, s24Q, s24N]; push_cast
      rw [show π * (6 / 12) = π / 2 by ring, Real.sin_pi_div_two]; ring
    · dsimp only [vR, s24Q, s24N]; push_cast
      rw [show π * (7 / 12) = π - 5 * π / 12 by ring, Real.sin_pi_sub, h5]; ring
    · dsimp only [vR, s24Q, s24N]; push_cast
      rw [show π * (8 / 12) = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]; ring
    · dsimp only [vR, s24Q, s24N]; push_cast
      rw [show π * (9 / 12) = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]; ring
    · dsimp only [vR, s24Q, s24N]; push_cast
      rw [show π * (10 / 12) = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]; ring
    · dsimp only [vR, s24Q, s24N]; push_cast
      rw [show π * (11 / 12) = π - π / 12 by ring, Real.sin_pi_sub, h1]; ring
    · exact absurd hm (by omega)
  by_cases h12 : k < 12
  · exact hl k h12
  · set m := k - 12
    have hm : m < 12 := by omega
    have hng : vR (s24N (m + 12)) = -vR (s24N m) := by
      have hb := List.all_eq_true.mp (rfl : (List.range 12).all (fun m =>
        let a := s24N (m + 12); let b := s24N m
        a.1 + b.1 == 8 && a.2.1 + b.2.1 == 8 &&
          a.2.2.1 + b.2.2.1 == 8 && a.2.2.2 + b.2.2.2 == 8) = true) m (List.mem_range.mpr hm)
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hb
      have q1 : ((s24N (m + 12)).1 : ℝ) + (s24N m).1 = 8 := by exact_mod_cast e1
      have q2 : ((s24N (m + 12)).2.1 : ℝ) + (s24N m).2.1 = 8 := by exact_mod_cast e2
      have q3 : ((s24N (m + 12)).2.2.1 : ℝ) + (s24N m).2.2.1 = 8 := by exact_mod_cast e3
      have q4 : ((s24N (m + 12)).2.2.2 : ℝ) + (s24N m).2.2.2 = 8 := by exact_mod_cast e4
      dsimp only [vR, s24Q]; push_cast
      linear_combination (q1 + q2 * √2 + q3 * √3 + q4 * √6) / 4
    rw [show k = m + 12 by omega, hng, ← hl m hm,
      show π * (((m + 12 : ℕ) : ℚ) / 12 : ℝ) = π * ((m : ℚ) / 12) + π by push_cast; ring,
      Real.sin_add_pi]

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
private lemma fc12 {x y z : ℚ}
    (ha : ∃ a : ℤ, x = a / 12) (hb : ∃ b : ℤ, y = b / 12) (hc : ∃ c : ℤ, z = c / 12)
    (h : Real.sin (π * x) + Real.sin (π * y) + √2 * Real.sin (π * z) = 0) :
    FourSineClass x y z := by
  have red24 : ∀ (q : ℚ) (a : ℤ), q = a / 12 → (a % 24).toNat < 24 ∧
      Real.sin (π * q) = vR (s24N (a % 24).toNat) := fun q a hq => by
    have h0 := Int.emod_nonneg a (by omega : (24 : ℤ) ≠ 0)
    have hlt : (a % 24).toNat < 24 := by
      have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < 24); omega
    refine ⟨hlt, ?_⟩; rw [← q27 _ hlt]
    have hkr : (((a % 24).toNat : ℕ) : ℝ) = (a % 24 : ℤ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    have hdr : (a : ℝ) = 24 * (a / 24 : ℤ) + (a % 24 : ℤ) := by
      exact_mod_cast (Int.mul_ediv_add_emod a 24).symm
    rw [show π * (q : ℝ) = π * ((((a % 24).toNat : ℕ) : ℚ) / 12 : ℝ) + (a / 24 : ℤ) * (2 * π) by
      rw [hq]; push_cast; rw [hkr, hdr]; ring, Real.sin_add_int_mul_two_pi]
  rcases ha with ⟨a, ha⟩; rcases hb with ⟨b, hb⟩; rcases hc with ⟨c, hc⟩
  set kx := (a % 24).toNat; set ky := (b % 24).toNat; set kz := (c % 24).toNat
  obtain ⟨hkx, hsx⟩ := red24 x a ha; obtain ⟨hky, hsy⟩ := red24 y b hb
  obtain ⟨hkz, hsz⟩ := red24 z c hc
  let u := s24N kx; let v := s24N ky; let w := s24N kz
  have hveq : (16 - (u.1 + 2 * w.2.1) = v.1 ∧ 12 - (u.2.1 + w.1) = v.2.1 ∧
      16 - (u.2.2.1 + 2 * w.2.2.2) = v.2.2.1 ∧ 12 - (u.2.2.2 + w.2.2.1) = v.2.2.2) ∧
      (u.1 + v.1 + 2 * w.2.1 == 16 && u.2.1 + v.2.1 + w.1 == 12 &&
        u.2.2.1 + v.2.2.1 + 2 * w.2.2.2 == 16 && u.2.2.2 + v.2.2.2 + w.2.2.1 == 12 &&
        s13L.any (· == v)) = true := by
    have hs2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num only)
    have hs6 : (√6 : ℝ) = √2 * √3 := by
      rw [← Real.sqrt_mul (by norm_num only : (0 : ℝ) ≤ 2)]; norm_num only
    set vx := s24Q u; set vy := s24Q v; set vz := s24Q w
    obtain ⟨e1, e2, e3, e4⟩ := qid (vx.1 + vy.1 + 2 * vz.2.1) (vx.2.1 + vy.2.1 + vz.1)
      (vx.2.2.1 + vy.2.2.1 + 2 * vz.2.2.2) (vx.2.2.2 + vy.2.2.2 + vz.2.2.1) (by
        rw [hsx, hsy, hsz] at h; dsimp only [vR] at h; push_cast; rw [hs6] at h ⊢
        linear_combination h - ((vz.2.1 : ℝ) + (vz.2.2.2 : ℝ) * √3) * hs2)
    dsimp only [vx, vy, vz, s24Q] at e1 e2 e3 e4
    have f1 : u.1 + v.1 + 2 * w.2.1 = 16 := by
      exact_mod_cast (show (u.1 : ℚ) + v.1 + 2 * w.2.1 = 16 by linarith only [e1])
    have f2 : u.2.1 + v.2.1 + w.1 = 12 := by
      exact_mod_cast (show (u.2.1 : ℚ) + v.2.1 + w.1 = 12 by linarith only [e2])
    have f3 : u.2.2.1 + v.2.2.1 + 2 * w.2.2.2 = 16 := by
      exact_mod_cast (show (u.2.2.1 : ℚ) + v.2.2.1 + 2 * w.2.2.2 = 16 by linarith only [e3])
    have f4 : u.2.2.2 + v.2.2.2 + w.2.2.1 = 12 := by
      exact_mod_cast (show (u.2.2.2 : ℚ) + v.2.2.2 + w.2.2.1 = 12 by linarith only [e4])
    refine ⟨⟨by clear * - f1; omega, by clear * - f2; omega,
      by clear * - f3; omega, by clear * - f4; omega⟩, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, List.any_eq_true.mpr ⟨v, s24N_mem hky, beq_self_eq_true v⟩⟩
  have sh : ∀ (d : ℤ) (dn : ℕ), (dn : ℤ) = d + 12 →
      Real.sin (π * ((z + (d : ℚ) / 12 : ℚ) : ℝ)) = -vR (s24N ((kz + dn) % 24)) :=
    fun d dn hdn => by
      have hk := (red24 (z + ((d + 12 : ℤ) : ℚ) / 12) (c + d + 12) (by rw [hc]; push_cast; ring)).2
      have hkm : ((c + d + 12) % 24).toNat = (kz + dn) % 24 := by
        have hkz' : (kz : ℤ) = c % 24 := Int.toNat_of_nonneg (Int.emod_nonneg c (by omega))
        exact_mod_cast (show (((c + d + 12) % 24).toNat : ℤ) = (((kz + dn) % 24 : ℕ) : ℤ) by
          rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
            show c + d + 12 = c + (d + 12) by omega, Int.add_emod, ← hkz', ← hdn]
          clear * -; omega)
      rw [show π * ((z + (d : ℚ) / 12 : ℚ) : ℝ) =
        π * ((z + ((d + 12 : ℤ) : ℚ) / 12 : ℚ) : ℝ) - π by push_cast; ring,
        Real.sin_sub_pi, hk, hkm]
  have hp : Real.sin (π * ((z + 1 / 4 : ℚ) : ℝ)) = -vR (s24N ((kz + 15) % 24)) := by
    simpa only [show ((3 : ℤ) : ℚ) / 12 = 1 / 4 by norm_num only] using sh 3 15 (by omega)
  have hm : Real.sin (π * ((z - 1 / 4 : ℚ) : ℝ)) = -vR (s24N ((kz + 9) % 24)) := by
    simpa only [sub_eq_add_neg, show ((-3 : ℤ) : ℚ) / 12 = -(1 / 4) by norm_num only] using
      sh (-3) 9 (by omega)
  have v0 : vR (4, 4, 4, 4) = 0 := by dsimp only [vR, s24Q]; push_cast; ring
  have vp1 : vR (6, 4, 4, 4) = 1 / 2 := by dsimp only [vR, s24Q]; push_cast; ring
  have vn1 : vR (2, 4, 4, 4) = -1 / 2 := by dsimp only [vR, s24Q]; push_cast; ring
  have vp2 : vR (4, 6, 4, 4) = √2 / 2 := by dsimp only [vR, s24Q]; push_cast; ring
  have vn2 : vR (4, 2, 4, 4) = -(√2 / 2) := by dsimp only [vR, s24Q]; push_cast; ring
  have hkzB := List.all_eq_true.mp (rfl : (List.range 24).all kzB = true) kz
    (List.mem_range.mpr hkz)
  simp only [kzB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hkzB
  rcases hkzB with hw0 | ⟨i, hi, hw, hpm⟩
  · have hz0 : Real.sin (π * z) = 0 := by rw [hsz, hw0, v0]
    exact Or.inl ⟨(srat0 z).mp hz0, (sa_i x y).mp (by rw [hz0, mul_zero, add_zero] at h; exact h)⟩
  · have hok := List.all_eq_true.mp (List.all_eq_true.mp
      (rfl : (List.range 12).all (fun i => s13L.all (fun u =>
        fc12C u (s24P i).1 (s24P i).2.1 (s24P i).2.2)) = true) i hi) u (s24N_mem hkx)
    obtain ⟨⟨g1, g2, g3, g4⟩, g5⟩ := hveq; change w = _ at hw
    dsimp only [fc12C] at hok; rw [← hw, g1, g2, g3, g4] at hok
    have eta : (v.1, v.2.1, v.2.2.1, v.2.2.2) = v := rfl; rw [eta, g5] at hok
    simp only [fc12O, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hok
    rcases hok with (((((⟨eu, ev⟩ | ⟨eu, ev⟩) | ⟨ew, ⟨eu, ev⟩ | ⟨eu, ev⟩⟩) |
        ⟨ew, ⟨eu, ev⟩ | ⟨eu, ev⟩⟩) | ⟨⟨ew, eu⟩, ev⟩) | ⟨⟨ew, eu⟩, ev⟩) <;>
      dsimp only [u, v] at eu ev
    · rcases hpm with ⟨ep, em⟩ | ⟨ep, em⟩
      · exact Or.inr (Or.inl ⟨(sa_i _ _).mp (by rw [hsx, hp, eu, ep, add_neg_cancel]),
          (sa_i _ _).mp (by rw [hsy, hm, ev, em, add_neg_cancel])⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨(sa_i _ _).mp (by rw [hsx, hm, eu, em, add_neg_cancel]),
          (sa_i _ _).mp (by rw [hsy, hp, ev, ep, add_neg_cancel])⟩))
    · rcases hpm with ⟨ep, em⟩ | ⟨ep, em⟩
      · exact Or.inr (Or.inr (Or.inl ⟨(sa_i _ _).mp (by rw [hsx, hm, eu, em, add_neg_cancel]),
          (sa_i _ _).mp (by rw [hsy, hp, ev, ep, add_neg_cancel])⟩))
      · exact Or.inr (Or.inl ⟨(sa_i _ _).mp (by rw [hsx, hp, eu, ep, add_neg_cancel]),
          (sa_i _ _).mp (by rw [hsy, hm, ev, em, add_neg_cancel])⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, Or.inl rfl,
        by dsimp only [w] at ew; rw [hsz, ew, vp1],
        Or.inl ⟨by rw [hsx, eu, v0], by rw [hsy, ev, vn2, one_mul]⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, Or.inl rfl,
        by dsimp only [w] at ew; rw [hsz, ew, vp1],
        Or.inr ⟨by rw [hsy, ev, v0], by rw [hsx, eu, vn2, one_mul]⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨-1, Or.inr rfl,
        by dsimp only [w] at ew; rw [hsz, ew, vn1],
        Or.inl ⟨by rw [hsx, eu, v0], by rw [hsy, ev, vp2]; ring⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨-1, Or.inr rfl,
        by dsimp only [w] at ew; rw [hsz, ew, vn1],
        Or.inr ⟨by rw [hsy, ev, v0], by rw [hsx, eu, vp2]; ring⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, Or.inl rfl,
        by dsimp only [w] at ew; rw [hsz, ew, vp2, one_mul],
        by rw [hsx, eu, vn1]; ring, by rw [hsy, ev, vn1]; ring⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨-1, Or.inr rfl,
        by dsimp only [w] at ew; rw [hsz, ew, vn2]; ring,
        by rw [hsx, eu, vp1]; ring, by rw [hsy, ev, vp1]; ring⟩)))
private noncomputable def uE (q : ℚ) : ℂ := Complex.exp (↑(π * (q : ℝ)) * Complex.I)
private lemma q10 (q : ℚ) : ‖uE q‖ = 1 := Complex.norm_exp_ofReal_mul_I _
private lemma uExp_re_im (q : ℚ) :
    uE q = ↑(Real.cos (π * q)) + ↑(Real.sin (π * q)) * Complex.I ∧
    (uE q)⁻¹ = ↑(Real.cos (π * q)) - ↑(Real.sin (π * q)) * Complex.I := by
  refine ⟨?_, ?_⟩
  · apply Complex.ext
    · simp only [uE, Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    · simp only [uE, Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]; ring
  · have hn : (uE q)⁻¹ = Complex.exp (↑(-(π * (q : ℝ))) * Complex.I) := by
      rw [uE, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    rw [hn]; apply Complex.ext
    · simp only [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    · simp only [Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.sub_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]; ring
private lemma q02 (q : ℚ) :
    uE q - (uE q)⁻¹ = 2 * Complex.I * ↑(Real.sin (π * q)) := by
  obtain ⟨h1, h2⟩ := uExp_re_im q
  rw [h2, h1]; ring
private lemma q35 (q : ℚ) :
    uE q + (uE q)⁻¹ = 2 * ↑(Real.cos (π * q)) := by
  obtain ⟨h1, h2⟩ := uExp_re_im q
  rw [h2, h1]; ring
private lemma uExp_z_sin (z : ℚ) :
    (1 - Complex.I) * uE (z + 1 / 4) + (-1 - Complex.I) * (uE (z + 1 / 4))⁻¹ =
      2 * Complex.I * ↑(√2 * Real.sin (π * z)) := by
  set w : ℚ := z + 1 / 4
  have hr : (1 - Complex.I) * uE w + (-1 - Complex.I) * (uE w)⁻¹ =
      (uE w - (uE w)⁻¹) - Complex.I * (uE w + (uE w)⁻¹) := by ring
  rw [hr, q02, q35]
  have hw : Real.sin (π * w) - Real.cos (π * w) = √2 * Real.sin (π * z) := by
    rw [show π * (w : ℝ) = π * z + π / 4 by dsimp only [w]; push_cast; ring,
      Real.sin_add, Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  rw [← hw]; push_cast; ring
private lemma uExp_z_cos (z : ℚ) (ε : ℝ) :
    (ε : ℂ) * Complex.I * (1 - Complex.I) * uE (z + 1 / 4) +
      (-(ε : ℂ) * Complex.I) * (-1 - Complex.I) * (uE (z + 1 / 4))⁻¹ =
      2 * Complex.I * ↑(ε * √2 * Real.cos (π * z)) := by
  set w : ℚ := z + 1 / 4
  have hr : (ε : ℂ) * Complex.I * (1 - Complex.I) * uE w +
      (-(ε : ℂ) * Complex.I) * (-1 - Complex.I) * (uE w)⁻¹ =
      (ε : ℂ) * (Complex.I * (uE w + (uE w)⁻¹) + (uE w - (uE w)⁻¹)) := by
    linear_combination -(ε : ℂ) * (uE w - (uE w)⁻¹) * Complex.I_sq
  rw [hr, q35, q02]
  have hw : Real.cos (π * w) + Real.sin (π * w) = √2 * Real.cos (π * z) := by
    rw [show π * (w : ℝ) = π * z + π / 4 by dsimp only [w]; push_cast; ring,
      Real.sin_add, Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  have hc : Complex.I * (2 * ↑(Real.cos (π * w))) + 2 * Complex.I * ↑(Real.sin (π * w)) =
      2 * Complex.I * ↑(Real.cos (π * w) + Real.sin (π * w)) := by push_cast; ring
  rw [hc, hw]; push_cast; ring
private def q00 : Fin 8 → ℚ := ![1, -1, 1, -1, 1, -1, -1, -1]
private def fsD (N a₁ a₂ a₃ : ℕ) : Fin 8 → ℕ :=
  ![a₁, (N - a₁) % N, a₂, (N - a₂) % N, a₃, a₃ + N / 4, (N - a₃) % N, (N - a₃) % N + N / 4]
private lemma fcb0 {x y z : ℚ}
    (h : Real.sin (π * x) + Real.sin (π * y) + √2 * Real.sin (π * z) = 0)
    {N p a₁ a₂ a₃ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpN : p ∣ N)
    (ha₁ : a₁ < N) (ha₂ : a₂ < N) (ha₃ : a₃ < N)
    (hnz : a₁ % p ≠ 0 ∨ a₂ % p ≠ 0 ∨ a₃ % p ≠ 0)
    (hbuck : ∀ r < p,
      (if a₁ % p = r then uE x else 0) + (if (N - a₁) % N % p = r then -(uE x)⁻¹ else 0) +
      (if a₂ % p = r then uE y else 0) + (if (N - a₂) % N % p = r then -(uE y)⁻¹ else 0) +
      (if a₃ % p = r then (1 - Complex.I) * uE (z + 1 / 4) else 0) +
      (if (N - a₃) % N % p = r then (-1 - Complex.I) * (uE (z + 1 / 4))⁻¹ else 0) = 0) :
    FourSineClass x y z := by
  have hbmod : ∀ a < N, a % p ≠ 0 → (N - a) % N % p ≠ a % p := by
    intro a ha hap heq
    have ha0 : a ≠ 0 := fun h0 => hap (by simp [h0])
    rw [Nat.mod_eq_of_lt (by omega : N - a < N)] at heq
    have hdvd : p ∣ 2 * a := Nat.dvd_of_mod_eq_zero (by
      rw [two_mul, Nat.add_mod]; nth_rw 1 [← heq]; rw [← Nat.add_mod, Nat.sub_add_cancel ha.le,
        Nat.dvd_iff_mod_eq_zero.mp hpN])
    rcases hp.dvd_mul.mp hdvd with h2|ha'
    · exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) h2) hp.two_le)
    · exact hap (Nat.dvd_iff_mod_eq_zero.mp ha')
  have h1In : ‖(1 - Complex.I) * uE (z + 1 / 4)‖ = √2 := by
    rw [norm_mul, q10, mul_one, ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      sq2, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.I_re,
      Complex.sub_im, Complex.one_im, Complex.I_im]; norm_num only
  have hs2ne1 : (√2 : ℝ) ≠ 1 := fun h1 => by
    have : (√2 : ℝ) ^ 2 = 1 := by rw [h1]; norm_num only
    rw [sq2] at this; norm_num only at this
  have hs2ne0 : (√2 : ℝ) ≠ 0 := s2n
  have pick_pair : ∀ (a : ℕ) (q : ℚ) (r : ℕ), a < N → r ≠ 0 →
      let t := (if a % p = r then uE q else 0) +
        (if (N - a) % N % p = r then -(uE q)⁻¹ else 0)
      t = 0 ∨ (‖t‖ = 1 ∧ (t = uE q ∨ t = -(uE q)⁻¹)) := by
    intro a q r ha hr0; dsimp only
    by_cases har : a % p = r
    · rw [if_pos har, if_neg (har ▸ hbmod a ha (har.symm ▸ hr0)), add_zero]
      exact Or.inr ⟨q10 q, Or.inl rfl⟩
    · rw [if_neg har, zero_add]
      by_cases hbr : (N - a) % N % p = r
      · rw [if_pos hbr]; exact Or.inr ⟨by simp [q10 q], Or.inr rfl⟩
      · rw [if_neg hbr]; exact Or.inl rfl
  by_cases ha3 : a₃ % p ≠ 0
  · set r := a₃ % p
    have hbr := hbuck r (Nat.mod_lt _ hp.pos)
    rw [if_pos rfl, if_neg (hbmod a₃ ha₃ ha3), add_zero] at hbr
    set t₁ := (if a₁ % p = r then uE x else 0) +
      (if (N - a₁) % N % p = r then -(uE x)⁻¹ else 0)
    set t₂ := (if a₂ % p = r then uE y else 0) +
      (if (N - a₂) % N % p = r then -(uE y)⁻¹ else 0)
    have hbr' : t₁ + t₂ + (1 - Complex.I) * uE (z + 1 / 4) = 0 := by linear_combination hbr
    have hp1 := pick_pair a₁ x r ha₁ ha3; change t₁ = 0 ∨ _ at hp1
    have hp2 := pick_pair a₂ y r ha₂ ha3; change t₂ = 0 ∨ _ at hp2
    rcases hp1 with ht1|⟨ht1n, ht1v⟩ <;> rcases hp2 with ht2|⟨ht2n, ht2v⟩
    · exfalso; rw [ht1, ht2, zero_add, zero_add] at hbr'
      have := congr_arg norm hbr'; rw [h1In, norm_zero] at this; exact hs2ne0 this
    · exfalso; rw [ht1, zero_add] at hbr'
      have : ‖(1 - Complex.I) * uE (z + 1 / 4)‖ = ‖-t₂‖ :=
        congr_arg norm (show (1 - Complex.I) * uE (z + 1 / 4) = -t₂ by linear_combination hbr')
      rw [h1In, norm_neg, ht2n] at this; exact hs2ne1 this
    · exfalso; rw [ht2, add_zero] at hbr'
      have : ‖(1 - Complex.I) * uE (z + 1 / 4)‖ = ‖-t₁‖ :=
        congr_arg norm (show (1 - Complex.I) * uE (z + 1 / 4) = -t₁ by linear_combination hbr')
      rw [h1In, norm_neg, ht1n] at this; exact hs2ne1 this
    · have hcc := q24 ht1n ht2n (q10 _) hbr'
      have hv1 : t₁ = Complex.exp (↑(π * (x : ℝ)) * Complex.I) ∨
          t₁ = -Complex.exp (-(↑(π * (x : ℝ)) * Complex.I)) := by
        rw [Complex.exp_neg]; exact ht1v
      have hv2 : t₂ = Complex.exp (↑(π * (y : ℝ)) * Complex.I) ∨
          t₂ = -Complex.exp (-(↑(π * (y : ℝ)) * Complex.I)) := by
        rw [Complex.exp_neg]; exact ht2v
      rcases q26 hv1 hv2 hcc with h1|h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
  · have ha30 : a₃ % p = 0 := Classical.not_not.mp ha3
    have hb30 : (N - a₃) % N % p = 0 := by
      by_cases h0 : a₃ = 0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (by omega : N - a₃ < N)]
        exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_sub hpN (Nat.dvd_of_mod_eq_zero ha30))
    have cancel_12 : ∀ r < p, r ≠ 0 →
        (if a₁ % p = r then uE x else 0) +
          (if (N - a₁) % N % p = r then -(uE x)⁻¹ else 0) ≠ 0 →
        SinOpp x y := by
      intro r hr hr0 ht1ne
      have hbr := hbuck r hr
      rw [if_neg (by omega : a₃ % p ≠ r), if_neg (by omega : (N - a₃) % N % p ≠ r),
        add_zero, add_zero] at hbr
      set t₁ := (if a₁ % p = r then uE x else 0) +
        (if (N - a₁) % N % p = r then -(uE x)⁻¹ else 0)
      set t₂ := (if a₂ % p = r then uE y else 0) +
        (if (N - a₂) % N % p = r then -(uE y)⁻¹ else 0)
      have hbr' : t₁ + t₂ = 0 := by linear_combination hbr
      rcases pick_pair a₁ x r ha₁ hr0 with ht1|⟨_, ht1v⟩
      · exact absurd ht1 ht1ne
      have hp2' := pick_pair a₂ y r ha₂ hr0; change t₂ = 0 ∨ _ at hp2'
      rcases hp2' with ht2|⟨_, ht2v⟩
      · rw [ht2, add_zero] at hbr'; exact absurd hbr' ht1ne
      have him_u : ∀ (q : ℚ) (t : ℂ), (t = uE q ∨ t = -(uE q)⁻¹) →
          t.im = Real.sin (π * q) := by
        rintro q t (rfl | rfl)
        · exact Complex.exp_ofReal_mul_I_im _
        · rw [(uExp_re_im q).2];
            simp only [Complex.neg_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
              Complex.ofReal_re, Complex.I_re, Complex.I_im]; ring
      rw [← sa_i]
      have := congr_arg Complex.im hbr'
      rwa [Complex.add_im, Complex.zero_im, him_u x t₁ ht1v, him_u y t₂ ht2v] at this
    have hxy : SinOpp x y := by
      rcases hnz with ha1|ha2|ha3'
      · refine cancel_12 (a₁ % p) (Nat.mod_lt _ hp.pos) ha1 ?_
        rw [if_pos rfl, if_neg (hbmod a₁ ha₁ ha1), add_zero]
        intro h0; have := q10 x; simp [h0] at this
      · refine cancel_12 (a₂ % p) (Nat.mod_lt _ hp.pos) ha2 ?_
        intro h0
        have hbr := hbuck (a₂ % p) (Nat.mod_lt _ hp.pos)
        rw [if_neg (by omega : a₃ % p ≠ a₂ % p),
          if_neg (by omega : (N - a₃) % N % p ≠ a₂ % p), add_zero, add_zero,
          if_pos rfl, if_neg (hbmod a₂ ha₂ ha2), add_zero] at hbr
        have hu20 : uE y = 0 := by linear_combination hbr - h0
        have := q10 y; simp [hu20] at this
      · exact absurd ha30 ha3'
    have hsz0 : Real.sin (π * z) = 0 :=
      (mul_eq_zero.mp (by linarith [(sa_i x y).mpr hxy] :
        √2 * Real.sin (π * z) = 0)).resolve_left hs2ne0
    exact Or.inl ⟨(srat0 z).mp hsz0, hxy⟩
private lemma q12 {x y z : ℚ} {N p a₁ a₂ a₃ : ℕ} {ζ : ℂ}
    (hpN4 : p ∣ N / 4) (hζI : ζ ^ (N / 4) = Complex.I)
    (hu₁ : uE x = ζ ^ a₁) (hu₂ : uE y = ζ ^ a₂) (hu₃ : uE (z + 1 / 4) = ζ ^ a₃)
    (hb₁ : ζ ^ ((N - a₁) % N) = (uE x)⁻¹) (hb₂ : ζ ^ ((N - a₂) % N) = (uE y)⁻¹)
    (hb₃ : ζ ^ ((N - a₃) % N) = (uE (z + 1 / 4))⁻¹) (r : ℕ) :
    (∑ j : Fin 8, if fsD N a₁ a₂ a₃ j % p = r then
      (q00 j : ℂ) * ζ ^ fsD N a₁ a₂ a₃ j else 0) =
    (if a₁ % p = r then uE x else 0) + (if (N - a₁) % N % p = r then -(uE x)⁻¹ else 0) +
    (if a₂ % p = r then uE y else 0) + (if (N - a₂) % N % p = r then -(uE y)⁻¹ else 0) +
    (if a₃ % p = r then (1 - Complex.I) * uE (z + 1 / 4) else 0) +
    (if (N - a₃) % N % p = r then (-1 - Complex.I) * (uE (z + 1 / 4))⁻¹ else 0) := by
  have hm3 : (a₃ + N / 4) % p = a₃ % p := by
    rcases hpN4 with ⟨t, ht⟩; rw [ht, Nat.add_mul_mod_self_left]
  have hmb3 : ((N - a₃) % N + N / 4) % p = (N - a₃) % N % p := by
    rcases hpN4 with ⟨t, ht⟩; rw [ht, Nat.add_mul_mod_self_left]
  rw [Fin.sum_univ_eight]
  simp only [q00, fsD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, hm3, hmb3, pow_add, hζI, hb₁, hb₂, hb₃, ← hu₁, ← hu₂, ← hu₃]
  push_cast
  have h5 : (if a₃ % p = r then (1 : ℂ) * uE (z + 1 / 4) else 0) +
      (if a₃ % p = r then (-1 : ℂ) * (uE (z + 1 / 4) * Complex.I) else 0) =
      if a₃ % p = r then (1 - Complex.I) * uE (z + 1 / 4) else 0 := by
    split_ifs <;> ring
  have h6 : (if (N - a₃) % N % p = r then (-1 : ℂ) * (uE (z + 1 / 4))⁻¹ else 0) +
      (if (N - a₃) % N % p = r then (-1 : ℂ) * ((uE (z + 1 / 4))⁻¹ * Complex.I) else 0) =
      if (N - a₃) % N % p = r then (-1 - Complex.I) * (uE (z + 1 / 4))⁻¹ else 0 := by
    split_ifs <;> ring
  simp only [one_mul, neg_one_mul] at h5 h6 ⊢
  linear_combination h5 + h6
private lemma q14 {x y z : ℚ}
    (h : Real.sin (π * x) + Real.sin (π * y) + √2 * Real.sin (π * z) = 0)
    {N p a₁ a₂ a₃ : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (h4N : 4 ∣ N)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpN : p ∣ N) (hnotsq : ¬ p * p ∣ N)
    (hζI : ζ ^ (N / 4) = Complex.I) (hNpos : 0 < N) (hζnorm : ‖ζ‖ = 1)
    (ha₁ : a₁ < N) (ha₂ : a₂ < N) (ha₃ : a₃ < N)
    (hu₁ : uE x = ζ ^ a₁) (hu₂ : uE y = ζ ^ a₂) (hu₃ : uE (z + 1 / 4) = ζ ^ a₃)
    (hb₁ : ζ ^ ((N - a₁) % N) = (uE x)⁻¹) (hb₂ : ζ ^ ((N - a₂) % N) = (uE y)⁻¹)
    (hb₃ : ζ ^ ((N - a₃) % N) = (uE (z + 1 / 4))⁻¹)
    (hnz : a₁ % p ≠ 0 ∨ a₂ % p ≠ 0 ∨ a₃ % p ≠ 0)
    (hsum8 : ∑ j : Fin 8, (q00 j : ℂ) * ζ ^ fsD N a₁ a₂ a₃ j = 0) :
    FourSineClass x y z := by
  have hp2 : p ≠ 2 := by omega
  let M := N / p
  have hNM : N = p * M := (Nat.mul_div_cancel' hpN).symm
  have hpM : ¬ p ∣ M := fun ⟨t, ht⟩ => hnotsq ⟨t, by rw [hNM, ht]; ring⟩
  have hMpos : 0 < M := Nat.pos_of_ne_zero fun h0 =>
        hNpos.ne' (hNM.trans (by rw [h0, mul_zero]))
  have hcop : p.Coprime M := hp.coprime_iff_not_dvd.mpr hpM
  let cr1 := Nat.chineseRemainder hcop 1 0
  let cr2 := Nat.chineseRemainder hcop 0 1
  have hM_cr1 : M ∣ cr1.val := Nat.dvd_of_mod_eq_zero cr1.property.2
  have hp_cr2 : p ∣ cr2.val := Nat.dvd_of_mod_eq_zero cr2.property.1
  let α : ℕ := cr1.val / M
  let β : ℕ := cr2.val / p
  have hMα : M * α ≡ 1 [MOD p] := (Nat.mul_div_cancel' hM_cr1).symm ▸ cr1.property.1
  have hpβ : p * β ≡ 1 [MOD M] := (Nat.mul_div_cancel' hp_cr2).symm ▸ cr2.property.2
  have hdec : ∀ d : ℕ, (M * (d * α % p) + p * (d * β % M)) % N = d % N := by
    intro d
    have hmp : M * (d * α % p) + p * (d * β % M) ≡ d [MOD p] := by
      have h1 : M * (d * α % p) + p * (d * β % M) ≡ M * (d * α) [MOD p] :=
        (((Nat.mod_modEq (d * α) p).mul_left M).add_right _).trans
          (by simp)
      exact h1.trans (by rw [show M * (d * α) = d * (M * α) by ring]; simpa using hMα.mul_left d)
    have hmM : M * (d * α % p) + p * (d * β % M) ≡ d [MOD M] := by
      have h1 : M * (d * α % p) + p * (d * β % M) ≡ p * (d * β) [MOD M] :=
        (((Nat.mod_modEq (d * β) M).mul_left p).add_left _).trans
          (by simp)
      exact h1.trans (by rw [show p * (d * β) = d * (p * β) by ring]; simpa using hpβ.mul_left d)
    rw [hNM]; exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmp, hmM⟩
  let d8 := fsD N a₁ a₂ a₃
  let r8 : Fin 8 → ℕ := fun j => d8 j * α % p
  let e8 : Fin 8 → ℕ := fun j => d8 j * β % M
  have hpow_re : ∀ j : Fin 8, (ζ ^ M) ^ r8 j * (ζ ^ p) ^ e8 j = ζ ^ d8 j := fun j => by
    simp only [← pow_mul, ← pow_add]; rw [← pow_mod_orderOf, ← hζ.eq_orderOf, hdec]
    conv_rhs => rw [← pow_mod_orderOf, ← hζ.eq_orderOf]
  have hsum_re : ∑ j : Fin 8, (q00 j : ℂ) * ((ζ ^ M) ^ r8 j * (ζ ^ p) ^ e8 j) = 0 := by
    simp_rw [hpow_re]; exact hsum8
  have hbeq := q18 hp hNM hpM hMpos hζ Finset.univ q00 r8 e8
    (fun j _ => Nat.mod_lt _ hp.pos) hsum_re
  have hpN4 : p ∣ N / 4 := by
    have h4 : 4 * (N / 4) = N := Nat.mul_div_cancel' h4N
    have hcop4 : p.Coprime 4 := hp.coprime_iff_not_dvd.mpr fun hd =>
      hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) ((hp.dvd_mul.mp (show p ∣ 2 * 2 from
        hd)).elim id id)) hp.two_le)
    exact hcop4.dvd_of_dvd_mul_left (h4.symm ▸ hpN)
  let S : ℕ → ℂ := fun k => ∑ j : Fin 8 with r8 j = k, (q00 j : ℂ) * (ζ ^ p) ^ e8 j
  have hiff_km : ∀ d k, k < p → (d * α % p = k ↔ d % p = k * M % p) := by
    intro d k hk
    constructor
    · intro hdk
      have h1 : d * (M * α) ≡ k * M [MOD p] := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (show d * α ≡ k [MOD p] by rw [Nat.ModEq, hdk, Nat.mod_eq_of_lt hk]).mul_right M
      have h2 := (hMα.mul_left d).symm.trans h1; rwa [mul_one] at h2
    · intro hdk
      have h1 : d * α ≡ k * (M * α) [MOD p] := by
        simpa [mul_assoc] using (show d ≡ k * M [MOD p] from hdk).mul_right α
      have h2 := h1.trans (hMα.mul_left k)
      rw [mul_one] at h2; simpa [Nat.ModEq, Nat.mod_eq_of_lt hk] using h2
  have hbuck_S : ∀ k < p, (ζ ^ M) ^ k * S k =
      (if a₁ % p = k * M % p then uE x else 0) +
      (if (N - a₁) % N % p = k * M % p then -(uE x)⁻¹ else 0) +
      (if a₂ % p = k * M % p then uE y else 0) +
      (if (N - a₂) % N % p = k * M % p then -(uE y)⁻¹ else 0) +
      (if a₃ % p = k * M % p then (1 - Complex.I) * uE (z + 1 / 4) else 0) +
      (if (N - a₃) % N % p = k * M % p then (-1 - Complex.I) * (uE (z + 1 / 4))⁻¹ else 0) := by
    intro k hk; rw [← q12 hpN4 hζI hu₁ hu₂ hu₃ hb₁ hb₂ hb₃ (k * M % p)]
    simp only [S, Finset.mul_sum, Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : r8 j = k
    · rw [if_pos hj, if_pos ((hiff_km (d8 j) k hk).mp hj), ← hj, mul_left_comm, hpow_re]
    · rw [if_neg hj, mul_zero, if_neg (mt (hiff_km (d8 j) k hk).mpr hj)]
  by_cases hS0 : S 0 = 0
  · refine fcb0 h hp hp2 hpN ha₁ ha₂ ha₃ hnz fun r hr => ?_
    let k := r * α % p
    have hk : k < p := Nat.mod_lt _ hp.pos
    have hkM : k * M % p = r := by
      have h1 : r * α % p * M ≡ r * (M * α) [MOD p] := by
        rw [show r * (M * α) = r * α * M by ring]; exact (Nat.mod_modEq (r * α) p).mul_right M
      have h2 := h1.trans (hMα.mul_left r)
      rw [mul_one] at h2; change k * M % p = r % p at h2; rwa [Nat.mod_eq_of_lt hr] at h2
    have hb := hbuck_S k hk
    have hSk : S k = S 0 := hbeq k hk 0 hp.pos
    rw [hkM, hSk, hS0, mul_zero] at hb; exact hb.symm
  · exfalso
    have hr5 : r8 5 = r8 4 := by
      simp only [r8, d8, fsD, Matrix.cons_val, Fin.isValue]
      rcases hpN4 with ⟨t, ht⟩
      rw [ht, add_mul, show p * t * α = p * (t * α) by ring, Nat.add_mul_mod_self_left]
    have hr7 : r8 7 = r8 6 := by
      simp only [r8, d8, fsD, Matrix.cons_val, Fin.isValue]
      rcases hpN4 with ⟨t, ht⟩
      rw [ht, add_mul, show p * t * α = p * (t * α) by ring, Nat.add_mul_mod_self_left]
    let vals : Finset ℕ := {r8 0, r8 1, r8 2, r8 3, r8 4, r8 6}
    have hsub : Finset.range p ⊆ vals := by
      intro k hk; by_contra hkn
      have hSk : S k = 0 := Finset.sum_eq_zero fun j hj => by
        exfalso; apply hkn; rw [← (Finset.mem_filter.mp hj).2]
        simp only [vals, Finset.mem_insert, Finset.mem_singleton]
        fin_cases j
        exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
          Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr5)))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr7))))]
      exact hS0 ((hbeq k (Finset.mem_range.mp hk) 0 hp.pos).symm.trans hSk)
    have hple6 : p ≤ 6 := by
      have hc : vals.card ≤ 6 := by
        refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
        refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
        refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
        refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
        refine le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ?_ 1)
        simp
      have := Finset.card_le_card hsub; rw [Finset.card_range] at this; omega
    have hp5eq : p = 5 := by
      rcases (by omega : p = 5 ∨ p = 6) with rfl|rfl
      · rfl
      · exact absurd (hp.eq_two_or_odd.resolve_left (by omega)) (by omega)
    subst hp5eq
    have hmate : ∀ a < N, (a * α % 5 + (N - a) % N * α % 5) % 5 = 0 := by
      intro a ha
      by_cases ha0 : a = 0
      · subst ha0; simp
      · rw [Nat.mod_eq_of_lt (by omega : N - a < N), ← Nat.add_mod, ← add_mul,
          show a + (N - a) = N - a + a by ring, Nat.sub_add_cancel ha.le]
        exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left hpN α)
    have hm01 : (r8 0 + r8 1) % 5 = 0 := hmate a₁ ha₁
    have hm23 : (r8 2 + r8 3) % 5 = 0 := hmate a₂ ha₂
    have hm46 : (r8 4 + r8 6) % 5 = 0 := hmate a₃ ha₃
    have hnorm_S : ∀ k < 5, ‖S k‖ =
        ‖(if r8 0 = k then uE x else 0) + (if r8 1 = k then -(uE x)⁻¹ else 0) +
          (if r8 2 = k then uE y else 0) + (if r8 3 = k then -(uE y)⁻¹ else 0) +
          (if r8 4 = k then (1 - Complex.I) * uE (z + 1 / 4) else 0) +
          (if r8 6 = k then (-1 - Complex.I) * (uE (z + 1 / 4))⁻¹ else 0)‖ := by
      intro k hk
      have hb := congr_arg norm (hbuck_S k hk)
      rw [norm_mul, norm_pow, norm_pow, hζnorm, one_pow, one_pow, one_mul] at hb; rw [hb]
      simp only [← hiff_km _ k hk, r8, d8, fsD, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue]
    have hcov : ∀ k < 5, k = r8 0 ∨ k = r8 1 ∨ k = r8 2 ∨ k = r8 3 ∨ k = r8 4 ∨ k = r8 6 :=
      fun k hk => by
        simpa only [vals, Finset.mem_insert, Finset.mem_singleton] using
          hsub (Finset.mem_range.mpr hk)
    have l0 : r8 0 < 5 := Nat.mod_lt _ (Nat.zero_lt_succ 4)
    have l1 : r8 1 < 5 := Nat.mod_lt _ (Nat.zero_lt_succ 4)
    have l2 : r8 2 < 5 := Nat.mod_lt _ (Nat.zero_lt_succ 4)
    have l3 : r8 3 < 5 := Nat.mod_lt _ (Nat.zero_lt_succ 4)
    have l4 : r8 4 < 5 := Nat.mod_lt _ (Nat.zero_lt_succ 4)
    have l6 : r8 6 < 5 := Nat.mod_lt _ (Nat.zero_lt_succ 4)
    have p5 : 0 < 5 := Nat.zero_lt_succ 4
    have hpair : ∀ {a b c d : ℕ}, a ≠ 0 → a < 5 → b < 5 → (a + b) % 5 = 0 →
        c < 5 → d < 5 → (c + d) % 5 = 0 →
        (∀ k < 5, k = 0 ∨ k = a ∨ k = b ∨ k = c ∨ k = d) →
        a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ c ≠ d ∧ c ≠ b := by
      clear * -; intro a b c d a0 a5 b5 ab c5 d5 cd hall
      have hb : b = 5 - a := by omega
      have hmiss : ∀ x, x ≠ 0 → x < 5 → ∃ k < 5, k ≠ 0 ∧ k ≠ x ∧ k ≠ 5 - x := by
        intro x x0 x5; rcases x with _|_|_|_|_|x
        · exact absurd rfl x0
        · exact ⟨2, by omega⟩
        · exact ⟨1, by omega⟩
        · exact ⟨1, by omega⟩
        · exact ⟨2, by omega⟩
        · omega
      obtain ⟨k, hk, k0, ka, kb⟩ := hmiss a a0 a5
      have hkcd : k = c ∨ k = d := by
        rcases hall k hk with rfl|rfl|rfl|h|h
        · exact absurd rfl k0
        · exact absurd rfl ka
        · exact absurd (hb ▸ rfl) kb
        · exact Or.inl h
        · exact Or.inr h
      clear hall hmiss; rcases hkcd with rfl|rfl <;> omega
    have hS_eq : ∀ {r : ℕ}, r < 5 → ‖S r‖ = ‖S 0‖ := fun {r} hr =>
      congr_arg norm (hbeq r hr 0 p5)
    by_cases hr40 : r8 4 = 0
    · have hr60 : r8 6 = 0 := by clear * - l6 hm46 hr40; omega
      have h4 : ∀ k < 5, k = 0 ∨ k = r8 0 ∨ k = r8 1 ∨ k = r8 2 ∨ k = r8 3 := fun k hk => by
        rcases hcov k hk with h|h|h|h|h|h
        exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
          Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h))),
          Or.inl (h.trans hr40), Or.inl (h.trans hr60)]
      have p0 : r8 0 ≠ 0 := fun e => by
        have c1 := h4 1 (Nat.ble_eq.mp rfl); have c2 := h4 2 (Nat.ble_eq.mp rfl)
        have c3 := h4 3 (Nat.ble_eq.mp rfl); clear * - e l1 hm01 c1 c2 c3; omega
      obtain ⟨n0, n1, n2, n3, d01, d02, d03, _, _⟩ := hpair p0 l0 l1 hm01 l2 l3 hm23 h4
      have hS0n : ‖S 0‖ = 1 := (hS_eq l0).symm.trans (by
        rw [hnorm_S (r8 0) l0, if_pos rfl, if_neg d01.symm, if_neg d02.symm,
          if_neg d03.symm, if_neg (hr40.trans_ne n0.symm), if_neg (hr60.trans_ne n0.symm)]
        simpa only [add_zero] using q10 x)
      rw [hnorm_S 0 p5, if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_pos hr40, if_pos hr60,
        zero_add, zero_add, zero_add, zero_add, uExp_z_sin] at hS0n
      have hsq : ‖(2 : ℂ) * Complex.I * ↑(√2 * Real.sin (π * z))‖ ^ 2 = 1 := by
        rw [hS0n, one_pow]
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
        mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, sq2] at hsq
      exact q32 z (by linarith)
    · have h1In : ‖S 0‖ = √2 → ‖S 0‖ = 1 → False := fun e1 e2 => by
        have h2 : (√2 : ℝ) ^ 2 = 1 := by rw [← e1, e2, one_pow]
        linarith [sq2]
      have hn1I : ‖(1 - Complex.I) * uE (z + 1 / 4)‖ = √2 := by
        rw [norm_mul, q10, mul_one, ← sq_eq_sq₀ (norm_nonneg _) s2p.le, sq2,
          Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
          Complex.I_re, Complex.I_im]; norm_num only
      have hr60 : r8 6 ≠ 0 := by clear * - hr40 l4 hm46; omega
      have h012 : (r8 0 = 0 ∧ r8 1 = 0) ∨ (r8 2 = 0 ∧ r8 3 = 0) := by
        have c0 := hcov 0 p5; clear * - c0 hr40 hr60 l0 l1 l2 l3 hm01 hm23; omega
      rcases h012 with ⟨e0, e1⟩|⟨e2, e3⟩
      · obtain ⟨n4, _, n2, _, d46, d42, d43, d23, d26⟩ := hpair hr40 l4 l6 hm46 l2 l3 hm23
          fun k hk => by
            rcases hcov k hk with h|h|h|h|h|h
            exacts [Or.inl (h.trans e0), Or.inl (h.trans e1),
              Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h))),
              Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
        refine h1In ((hS_eq l4).symm.trans ?_) ((hS_eq l2).symm.trans ?_)
        · rw [hnorm_S (r8 4) l4, if_neg (e0.trans_ne n4.symm), if_neg (e1.trans_ne n4.symm),
            if_neg d42.symm, if_neg d43.symm, if_pos rfl, if_neg d46.symm]
          simpa only [zero_add, add_zero] using hn1I
        · rw [hnorm_S (r8 2) l2, if_neg (e0.trans_ne n2.symm), if_neg (e1.trans_ne n2.symm),
            if_pos rfl, if_neg d23.symm, if_neg d42, if_neg d26.symm]
          simpa only [zero_add, add_zero] using q10 y
      · obtain ⟨n4, _, n0, _, d46, d40, d41, d01, d06⟩ := hpair hr40 l4 l6 hm46 l0 l1 hm01
          fun k hk => by
            rcases hcov k hk with h|h|h|h|h|h
            exacts [Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h))),
              Or.inl (h.trans e2), Or.inl (h.trans e3),
              Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
        refine h1In ((hS_eq l4).symm.trans ?_) ((hS_eq l0).symm.trans ?_)
        · rw [hnorm_S (r8 4) l4, if_neg d40.symm, if_neg d41.symm, if_neg (e2.trans_ne n4.symm),
            if_neg (e3.trans_ne n4.symm), if_pos rfl, if_neg d46.symm]
          simpa only [zero_add, add_zero] using hn1I
        · rw [hnorm_S (r8 0) l0, if_pos rfl, if_neg d01.symm, if_neg (e2.trans_ne n0.symm),
            if_neg (e3.trans_ne n0.symm), if_neg d40, if_neg d06.symm]
          simpa only [zero_add, add_zero] using q10 x
private lemma q23 {x y z : ℚ} {ε₁ ε₂ ε₃ : ℝ}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hε₃ : ε₃ = 1 ∨ ε₃ = -1)
    (hs : Real.sin (π * x) + Real.sin (π * y) + √2 * Real.sin (π * z) = 0)
    (hc : ε₁ * Real.cos (π * x) + ε₂ * Real.cos (π * y) + ε₃ * √2 * Real.cos (π * z) = 0) :
    FourSineClass x y z := by
  have h1s : ε₁ ^ 2 = 1 := by rcases hε₁ with rfl|rfl <;> norm_num only
  have h2s : ε₂ ^ 2 = 1 := by rcases hε₂ with rfl|rfl <;> norm_num only
  have h3s : ε₃ ^ 2 = 1 := by rcases hε₃ with rfl|rfl <;> norm_num only
  have hs2 : (√2 : ℝ) ^ 2 = 2 := sq2
  have hscx := Real.sin_sq_add_cos_sq (π * x)
  have hscy := Real.sin_sq_add_cos_sq (π * y)
  have hscz := Real.sin_sq_add_cos_sq (π * z)
  set sx := Real.sin (π * x); set cx := Real.cos (π * x)
  set sy := Real.sin (π * y); set cy := Real.cos (π * y)
  set sz := Real.sin (π * z); set cz := Real.cos (π * z)
  have hsq : (sx + sy) ^ 2 + (ε₁ * cx + ε₂ * cy) ^ 2 = 2 := by
    rw [show sx + sy = -(√2 * sz) by linarith only [hs],
      show ε₁ * cx + ε₂ * cy = -(ε₃ * √2 * cz) by linarith only [hc]]
    calc (-(√2 * sz)) ^ 2 + (-(ε₃ * √2 * cz)) ^ 2
        = (√2) ^ 2 * (sz ^ 2 + ε₃ ^ 2 * cz ^ 2) := by ring
      _ = 2 := by rw [hs2, h3s, one_mul, hscz, mul_one]
  have hsp : Real.sin (π * ((z + 1 / 4 : ℚ) : ℝ)) = (sz + cz) * (√2 / 2) := by
    rw [show π * ((z + 1 / 4 : ℚ) : ℝ) = π * z + π / 4 by push_cast; ring,
      Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  have hsm : Real.sin (π * ((z - 1 / 4 : ℚ) : ℝ)) = (sz - cz) * (√2 / 2) := by
    rw [show π * ((z - 1 / 4 : ℚ) : ℝ) = π * z - π / 4 by push_cast; ring,
      Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  have hprod_x : (sx + (sz + cz) * (√2 / 2)) * (sx + (sz - cz) * (√2 / 2)) = 0 := by
    have h2sz : √2 * sz = -(sx + sy) := by linarith only [hs]
    have h2cz : √2 * cz = -ε₃ * (ε₁ * cx + ε₂ * cy) := by
      have hmul : ε₃ * (ε₁ * cx + ε₂ * cy + ε₃ * √2 * cz) = 0 := by rw [hc, mul_zero]
      linear_combination hmul - √2 * cz * h3s
    have hexp : 4 * ((sx + (sz + cz) * (√2 / 2)) * (sx + (sz - cz) * (√2 / 2))) =
        4 * sx ^ 2 + 4 * sx * (√2 * sz) + (√2 * sz) ^ 2 - (√2 * cz) ^ 2 := by ring
    have hzr0 : 4 * sx ^ 2 + 4 * sx * (√2 * sz) + (√2 * sz) ^ 2 - (√2 * cz) ^ 2 = 0 := by
      rw [h2sz, h2cz]
      have hcr : sx * sy + ε₁ * ε₂ * (cx * cy) = 0 := by
        linear_combination (hsq - hscx - hscy - cx ^ 2 * h1s - cy ^ 2 * h2s) / 2
      have hsc_eq : sx ^ 2 = cy ^ 2 ∧ sy ^ 2 = cx ^ 2 := by
        have hdiff : sx ^ 2 - cy ^ 2 = 0 := by
          linear_combination -sx ^ 2 * hscy + cy ^ 2 * hscx +
            (sx * sy - ε₁ * ε₂ * (cx * cy)) * hcr +
            cx ^ 2 * cy ^ 2 * (ε₂ ^ 2 * h1s + h2s)
        exact ⟨sub_eq_zero.mp hdiff, by linarith only [hdiff, hscx, hscy]⟩
      linear_combination hsc_eq.1 + hsc_eq.2 - 2 * hcr - cx ^ 2 * h1s - cy ^ 2 * h2s -
        (ε₁ * cx + ε₂ * cy) ^ 2 * h3s
    linarith only [hexp, hzr0]
  have hsum_xy : (sx + (sz + cz) * (√2 / 2)) + (sy + (sz - cz) * (√2 / 2)) = 0 := by
    linear_combination hs
  have hsum_yx : (sx + (sz - cz) * (√2 / 2)) + (sy + (sz + cz) * (√2 / 2)) = 0 := by
    linear_combination hs
  rcases mul_eq_zero.mp hprod_x with hxp|hxm
  · refine Or.inr (Or.inl ⟨(sa_i _ _).mp (by rw [hsp]; exact hxp),
      (sa_i _ _).mp (by rw [hsm]; linarith only [hsum_xy, hxp])⟩)
  · refine Or.inr (Or.inr (Or.inl
      ⟨(sa_i _ _).mp (by rw [hsm]; exact hxm),
       (sa_i _ _).mp (by rw [hsp]; linarith only [hsum_yx, hxm])⟩))
private lemma q22 {x y z : ℚ}
    (h : Real.sin (π * x) + Real.sin (π * y) + √2 * Real.sin (π * z) = 0)
    {N k L a₁ a₂ a₃ : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hNpos : 0 < N) (h4N : 4 ∣ N)
    (hk4 : 4 ≤ k) (hL13 : L = 1 ∨ L = 3) (hNeq : N = 2 ^ k * L)
    (hζI : ζ ^ (N / 4) = Complex.I)
    (ha₁ : a₁ < N) (ha₂ : a₂ < N) (ha₃ : a₃ < N)
    (hu₁ : uE x = ζ ^ a₁) (hu₂ : uE y = ζ ^ a₂) (hu₃ : uE (z + 1 / 4) = ζ ^ a₃)
    (hb₁ : ζ ^ ((N - a₁) % N) = (uE x)⁻¹) (hb₂ : ζ ^ ((N - a₂) % N) = (uE y)⁻¹)
    (hb₃ : ζ ^ ((N - a₃) % N) = (uE (z + 1 / 4))⁻¹)
    (hnz2 : a₁ % 2 = 1 ∨ a₂ % 2 = 1 ∨ a₃ % 2 = 1)
    (hsum8 : ∑ j : Fin 8, (q00 j : ℂ) * ζ ^ fsD N a₁ a₂ a₃ j = 0) :
    FourSineClass x y z := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 4 := ⟨k - 4, by clear * - hk4; omega⟩
  let M := N / 2
  have hN16 : N = 16 * (2 ^ d * L) := by rw [hNeq, pow_add]; ring
  have hNM : N = 2 * M := by dsimp only [M]; clear * - hN16; omega
  have h2M : 2 ∣ M := ⟨4 * (2 ^ d * L), by dsimp only [M]; clear * - hN16; omega⟩
  have hMpos : 0 < M := by clear_value M; clear * - hNpos hNM; omega
  have hN4 : N / 4 = 4 * (2 ^ d * L) := by clear * - hN16; omega
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hbv1 := q11 Nat.prime_two hNM h2M hMpos hζ Finset.univ q00
    (fsD N a₁ a₂ a₃) hsum8 1 Nat.one_lt_two
  have hbm2 : ∀ a < N, (N - a) % N % 2 = a % 2 := fun a ha => by
    by_cases h0 : a = 0
    · subst h0; simp only [tsub_zero, Nat.mod_self, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (by clear * - ha h0; omega : N - a < N)]
      clear_value M; clear * - ha hNM; omega
  have hosn :
      (if a₁ % 2 = 1 then Real.sin (π * x) else 0) +
      (if a₂ % 2 = 1 then Real.sin (π * y) else 0) +
      (if a₃ % 2 = 1 then √2 * Real.sin (π * z) else 0) = 0 := by
    rw [Finset.sum_filter, q12 ⟨2 * (2 ^ d * L), by omega⟩ hζI
      hu₁ hu₂ hu₃ hb₁ hb₂ hb₃ 1, hbm2 a₁ ha₁, hbm2 a₂ ha₂, hbm2 a₃ ha₃] at hbv1
    have hmerge :
        (if a₁ % 2 = 1 then uE x - (uE x)⁻¹ else 0) +
        (if a₂ % 2 = 1 then uE y - (uE y)⁻¹ else 0) +
        (if a₃ % 2 = 1 then
          (1 - Complex.I) * uE (z + 1 / 4) + (-1 - Complex.I) * (uE (z + 1 / 4))⁻¹
          else 0) = 0 := by
      have hm1 : (if a₁ % 2 = 1 then uE x else 0) + (if a₁ % 2 = 1 then -(uE x)⁻¹ else 0) =
          if a₁ % 2 = 1 then uE x - (uE x)⁻¹ else 0 := by split_ifs <;> ring
      have hm2 : (if a₂ % 2 = 1 then uE y else 0) + (if a₂ % 2 = 1 then -(uE y)⁻¹ else 0) =
          if a₂ % 2 = 1 then uE y - (uE y)⁻¹ else 0 := by split_ifs <;> ring
      have hm3 : (if a₃ % 2 = 1 then (1 - Complex.I) * uE (z + 1 / 4) else 0) +
          (if a₃ % 2 = 1 then (-1 - Complex.I) * (uE (z + 1 / 4))⁻¹ else 0) =
          if a₃ % 2 = 1 then (1 - Complex.I) * uE (z + 1 / 4) +
            (-1 - Complex.I) * (uE (z + 1 / 4))⁻¹ else 0 := by split_ifs <;> ring
      linear_combination hbv1 - hm1 - hm2 - hm3
    rw [q02, q02, uExp_z_sin] at hmerge
    have hc0 : (2 * Complex.I) *
        ↑((if a₁ % 2 = 1 then Real.sin (π * x) else 0) +
          (if a₂ % 2 = 1 then Real.sin (π * y) else 0) +
          (if a₃ % 2 = 1 then √2 * Real.sin (π * z) else 0)) = 0 := by
      rw [← hmerge]
      have q1 : (if a₁ % 2 = 1 then (2 * Complex.I) * ↑(Real.sin (π * x)) else 0) =
          (2 * Complex.I) * ↑(if a₁ % 2 = 1 then Real.sin (π * x) else 0) := by
        split_ifs <;> simp only [Complex.ofReal_zero, mul_zero]
      have q2 : (if a₂ % 2 = 1 then (2 * Complex.I) * ↑(Real.sin (π * y)) else 0) =
          (2 * Complex.I) * ↑(if a₂ % 2 = 1 then Real.sin (π * y) else 0) := by
        split_ifs <;> simp only [Complex.ofReal_zero, mul_zero]
      have q3 : (if a₃ % 2 = 1 then 2 * Complex.I * ↑(√2 * Real.sin (π * z)) else 0) =
          (2 * Complex.I) * ↑(if a₃ % 2 = 1 then √2 * Real.sin (π * z) else 0) := by
        split_ifs <;> simp only [Complex.ofReal_zero, mul_zero]
      rw [q1, q2, q3]; push_cast; ring
    exact_mod_cast (mul_eq_zero.mp hc0).resolve_left h2I
  let m : ℕ := 1 + N / 4
  have hcpm : m.Coprime N := by
    rw [hNeq, Nat.coprime_mul_iff_right]
    refine ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
      (by simp only [m, hN4]; omega)).symm.pow_right _, ?_⟩
    rcases hL13 with rfl|rfl
    · exact Nat.coprime_one_right _
    · have hm3 : m % 3 = 1 := by simp only [m, hN4]; omega
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hm3]; rfl
  have hcm := q03 hNpos hcpm hζ Finset.univ q00
    (fsD N a₁ a₂ a₃) hsum8
  have hpwm : ∀ e : ℕ, (ζ ^ m) ^ e = Complex.I ^ e * ζ ^ e := fun e => by
    simp only [m]; rw [← pow_mul, add_mul, one_mul, pow_add, pow_mul, hζI, mul_comm]
  have hI_N4 : Complex.I ^ (N / 4) = 1 := by
    rw [hN4, pow_mul, Complex.I_pow_four, one_pow]
  have hconj :
      (Complex.I ^ a₁ * uE x - Complex.I ^ ((N - a₁) % N) * (uE x)⁻¹) +
      (Complex.I ^ a₂ * uE y - Complex.I ^ ((N - a₂) % N) * (uE y)⁻¹) +
      (Complex.I ^ a₃ * (1 - Complex.I) * uE (z + 1 / 4) +
        Complex.I ^ ((N - a₃) % N) * (-1 - Complex.I) * (uE (z + 1 / 4))⁻¹) = 0 := by
    rw [Fin.sum_univ_eight] at hcm
    simp only [q00, fsD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, hpwm] at hcm
    simp only [pow_add, hI_N4, hζI, hb₁, hb₂, hb₃, ← hu₁, ← hu₂, ← hu₃] at hcm
    push_cast at hcm; linear_combination hcm
  have hI_N : Complex.I ^ N = 1 := by
    rcases h4N with ⟨t, ht⟩; rw [ht, pow_mul, Complex.I_pow_four, one_pow]
  have hodd_pair : ∀ (a : ℕ) (q : ℚ), a < N → a % 2 = 1 →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        Complex.I ^ a * uE q - Complex.I ^ ((N - a) % N) * (uE q)⁻¹ =
          2 * Complex.I * ↑(ε * Real.cos (π * q)) := by
    intro a q ha hodd
    obtain ⟨t, rfl⟩ : ∃ t, a = 2 * t + 1 := ⟨a / 2, by omega⟩
    let ε : ℝ := if Even t then 1 else -1
    have hε : ε = 1 ∨ ε = -1 := by simp only [ε]; split_ifs <;> [left; right] <;> rfl
    have hIa : Complex.I ^ (2 * t + 1) = (ε : ℂ) * Complex.I := by
      rw [pow_add, pow_one, pow_mul, Complex.I_sq]; simp only [ε]; split_ifs with he
      · rw [he.neg_one_pow, Complex.ofReal_one, one_mul]
      · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, Complex.ofReal_neg, Complex.ofReal_one,
            neg_one_mul]
    have hIb : Complex.I ^ ((N - (2 * t + 1)) % N) = -(ε : ℂ) * Complex.I := by
      rw [Nat.mod_eq_of_lt (by omega : N - (2 * t + 1) < N)]
      apply mul_right_cancel₀ (pow_ne_zero (2 * t + 1) Complex.I_ne_zero)
      rw [← pow_add, Nat.sub_add_cancel ha.le, hI_N, hIa]
      rcases hε with h1|h1 <;> rw [h1] <;> push_cast <;>
          simp only [neg_mul, one_mul, mul_neg, Complex.I_mul_I, neg_neg]
    refine ⟨ε, hε, ?_⟩
    rw [hIa, hIb, show (ε : ℂ) * Complex.I * uE q - -(ε : ℂ) * Complex.I * (uE q)⁻¹ =
      (ε : ℂ) * Complex.I * (uE q + (uE q)⁻¹) by ring, q35]; push_cast; ring
  have hodd_z : a₃ % 2 = 1 →
      ∃ ε₃ : ℝ, (ε₃ = 1 ∨ ε₃ = -1) ∧
        Complex.I ^ a₃ * (1 - Complex.I) * uE (z + 1 / 4) +
          Complex.I ^ ((N - a₃) % N) * (-1 - Complex.I) * (uE (z + 1 / 4))⁻¹ =
        2 * Complex.I * ↑(ε₃ * √2 * Real.cos (π * z)) := by
    intro hodd
    obtain ⟨t, ht⟩ : ∃ t, a₃ = 2 * t + 1 := ⟨a₃ / 2, by omega⟩
    let ε : ℝ := if Even t then 1 else -1
    have hε : ε = 1 ∨ ε = -1 := by simp only [ε]; split_ifs <;> [left; right] <;> rfl
    have hIa : Complex.I ^ a₃ = (ε : ℂ) * Complex.I := by
      rw [ht, pow_add, pow_one, pow_mul, Complex.I_sq]; simp only [ε]; split_ifs with he
      · rw [he.neg_one_pow, Complex.ofReal_one, one_mul]
      · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow, Complex.ofReal_neg, Complex.ofReal_one,
            neg_one_mul]
    have hIb : Complex.I ^ ((N - a₃) % N) = -(ε : ℂ) * Complex.I := by
      rw [Nat.mod_eq_of_lt (by omega : N - a₃ < N)]
      apply mul_right_cancel₀ (pow_ne_zero a₃ Complex.I_ne_zero)
      rw [← pow_add, Nat.sub_add_cancel ha₃.le, hI_N, hIa]
      rcases hε with h1|h1 <;> rw [h1] <;> push_cast <;>
          simp only [neg_mul, one_mul, mul_neg, Complex.I_mul_I, neg_neg]
    exact ⟨ε, hε, by rw [hIa, hIb, uExp_z_cos]⟩
  have heven_zero : ∀ (a : ℕ) (q : ℚ), a < N → a % 2 = 0 → Real.sin (π * q) = 0 →
      Complex.I ^ a * uE q - Complex.I ^ ((N - a) % N) * (uE q)⁻¹ = 0 := by
    intro a q ha hev hsq0
    have hIb : Complex.I ^ ((N - a) % N) = Complex.I ^ a := by
      by_cases h0 : a = 0
      · subst h0; simp
      · rw [Nat.mod_eq_of_lt (by omega : N - a < N)]
        apply mul_right_cancel₀ (pow_ne_zero a Complex.I_ne_zero)
        rw [← pow_add, Nat.sub_add_cancel ha.le, hI_N, ← sq, ← pow_mul]
        obtain ⟨t, rfl⟩ : ∃ t, a = 2 * t := ⟨a / 2, by omega⟩
        rw [show 2 * t * 2 = 4 * t by ring, pow_mul, Complex.I_pow_four, one_pow]
    rw [hIb, ← mul_sub, q02, hsq0]; simp
  have one_ne_two : ∀ (q : ℚ) (εq ε₃ : ℝ), (εq = 1 ∨ εq = -1) → (ε₃ = 1 ∨ ε₃ = -1) →
      Real.sin (π * q) + √2 * Real.sin (π * z) = 0 →
      εq * Real.cos (π * q) + ε₃ * √2 * Real.cos (π * z) = 0 → False := by
    intro q εq ε₃ h1 h3 hs0 hc0
    have h1s : εq ^ 2 = 1 := by rcases h1 with rfl|rfl <;> norm_num only
    have h3s : ε₃ ^ 2 = 1 := by rcases h3 with rfl|rfl <;> norm_num only
    have hs2 : (√2 : ℝ) ^ 2 = 2 := sq2
    have h12 : (1 : ℝ) = 2 := by
      calc (1 : ℝ) = Real.sin (π * q) ^ 2 + εq ^ 2 * Real.cos (π * q) ^ 2 := by
            rw [h1s, one_mul, Real.sin_sq_add_cos_sq]
        _ = (-(√2 * Real.sin (π * z))) ^ 2 + (-(ε₃ * √2 * Real.cos (π * z))) ^ 2 := by
            have hsq' : Real.sin (π * q) = -(√2 * Real.sin (π * z)) := by linarith only [hs0]
            have hcq' : εq * Real.cos (π * q) = -(ε₃ * √2 * Real.cos (π * z)) := by
              linarith only [hc0]
            rw [hsq', ← mul_pow, hcq']
        _ = (√2) ^ 2 * (Real.sin (π * z) ^ 2 + ε₃ ^ 2 * Real.cos (π * z) ^ 2) := by ring
        _ = 2 := by rw [hs2, h3s, one_mul, Real.sin_sq_add_cos_sq, mul_one]
    norm_num only at h12
  by_cases p3 : a₃ % 2 = 1
  · obtain ⟨ε₃, hε₃, hz3⟩ := hodd_z p3
    rw [if_pos p3] at hosn
    by_cases p1 : a₁ % 2 = 1 <;> by_cases p2 : a₂ % 2 = 1
    · obtain ⟨ε₁, hε₁, hx1⟩ := hodd_pair a₁ x ha₁ p1
      obtain ⟨ε₂, hε₂, hy2⟩ := hodd_pair a₂ y ha₂ p2
      rw [hx1, hy2, hz3] at hconj
      have hc0 : (2 * Complex.I) *
          ↑(ε₁ * Real.cos (π * x) + ε₂ * Real.cos (π * y) + ε₃ * √2 * Real.cos (π * z)) = 0 := by
        simp only [Complex.ofReal_add]; linear_combination hconj
      exact q23 hε₁ hε₂ hε₃ h
        (by exact_mod_cast (mul_eq_zero.mp hc0).resolve_left h2I)
    · exfalso
      rw [if_pos p1, if_neg p2, add_zero] at hosn
      obtain ⟨ε₁, hε₁, hx1⟩ := hodd_pair a₁ x ha₁ p1
      rw [hx1, heven_zero a₂ y ha₂ (by clear * - p2; omega) (by linarith only [h, hosn]),
        add_zero, hz3] at hconj
      have hc0 : (2 * Complex.I) * ↑(ε₁ * Real.cos (π * x) + ε₃ * √2 * Real.cos (π * z)) = 0 := by
        simp only [Complex.ofReal_add]; linear_combination hconj
      exact one_ne_two x ε₁ ε₃ hε₁ hε₃ hosn
        (by exact_mod_cast (mul_eq_zero.mp hc0).resolve_left h2I)
    · exfalso
      rw [if_neg p1, if_pos p2, zero_add] at hosn
      obtain ⟨ε₂, hε₂, hy2⟩ := hodd_pair a₂ y ha₂ p2
      rw [heven_zero a₁ x ha₁ (by clear * - p1; omega) (by linarith only [h, hosn]),
        zero_add, hy2, hz3] at hconj
      have hc0 : (2 * Complex.I) * ↑(ε₂ * Real.cos (π * y) + ε₃ * √2 * Real.cos (π * z)) = 0 := by
        simp only [Complex.ofReal_add]; linear_combination hconj
      exact one_ne_two y ε₂ ε₃ hε₂ hε₃ hosn
        (by exact_mod_cast (mul_eq_zero.mp hc0).resolve_left h2I)
    · rw [if_neg p1, if_neg p2, add_zero, zero_add] at hosn
      have hsz0 : Real.sin (π * z) = 0 := (mul_eq_zero.mp hosn).resolve_left s2n
      exact Or.inl ⟨(srat0 z).mp hsz0,
        (sa_i x y).mp (by rw [hsz0, mul_zero, add_zero] at h; exact h)⟩
  · rw [if_neg p3, add_zero] at hosn
    have heven_of_sin0 : ∀ (q : ℚ) (a : ℕ), uE q = ζ ^ a → Real.sin (π * q) = 0 →
        a % 2 = 0 := by
      intro q a hqa hsq0
      obtain ⟨t, rfl⟩ := (srat0 q).mp hsq0
      have hpm : ζ ^ (a * 2) = 1 := by
        rw [pow_mul, ← hqa, uE, ← Complex.exp_nat_mul,
          show ((2 : ℕ) : ℂ) * (↑(π * (((t : ℤ) : ℚ) : ℝ)) * Complex.I) =
            (t : ℂ) * (2 * ↑π * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I t
      have h4a : 4 ∣ a * 2 := dvd_trans h4N (hζ.dvd_of_pow_eq_one _ hpm)
      clear * - h4a; omega
    by_cases p1 : a₁ % 2 = 1 <;> by_cases p2 : a₂ % 2 = 1
    · rw [if_pos p1, if_pos p2] at hosn
      have hsz0 : Real.sin (π * z) = 0 :=
        (mul_eq_zero.mp (by linarith only [h, hosn] : √2 * Real.sin (π * z) = 0)).resolve_left s2n
      exact Or.inl ⟨(srat0 z).mp hsz0, (sa_i x y).mp hosn⟩
    · exfalso; rw [if_pos p1, if_neg p2, add_zero] at hosn
      have he := heven_of_sin0 x a₁ hu₁ hosn; clear * - p1 he; omega
    · exfalso; rw [if_neg p1, if_pos p2, zero_add] at hosn
      have he := heven_of_sin0 y a₂ hu₂ hosn; clear * - p2 he; omega
    · exfalso; rcases hnz2 with h1|h2|h3 <;> contradiction

/-- Complete cyclotomic Diophantine classification of all rational solutions to
`sin(π x) + sin(π y) + √2 sin(π z) = 0`. -/
public theorem sin_add_sin_add_sqrt_two_mul_sin_eq_zero_iff (x y z : ℚ) :
    Real.sin (π * x) + Real.sin (π * y) + √2 * Real.sin (π * z) = 0 ↔ FourSineClass x y z := by
  refine ⟨?_, ?_⟩
  · intro h
    let w : ℚ := z + 1 / 4
    have hexN : ∃ N : ℕ, 0 < N ∧ 4 ∣ N ∧
        uE x ^ N = 1 ∧ uE y ^ N = 1 ∧ uE w ^ N = 1 := by
      have hpow : ∀ (q : ℚ) (m : ℕ), 2 * q.den ∣ m → uE q ^ m = 1 := by
        rintro q _ ⟨t, rfl⟩; rw [uE, ← Complex.exp_nat_mul]
        have hd : (q.den : ℝ) * (q : ℝ) = (q.num : ℤ) := by exact_mod_cast Rat.den_mul_eq_num q
        have hr : ((2 * q.den * t : ℕ) : ℝ) * (π * (q : ℝ)) =
            ((t * q.num : ℤ) : ℝ) * (2 * π) := by
          push_cast
          calc 2 * (q.den : ℝ) * (t : ℝ) * (π * q) =
              2 * π * (t : ℝ) * ((q.den : ℝ) * q) := by ring
            _ = (t : ℝ) * (q.num : ℤ) * (2 * π) := by rw [hd]; ring
        rw [show ((2 * q.den * t : ℕ) : ℂ) * (↑(π * (q : ℝ)) * Complex.I) =
          ((t * q.num : ℤ) : ℂ) * (2 * ↑π * Complex.I) by
            simpa [mul_assoc] using congr_arg (fun r : ℝ => (r : ℂ) * Complex.I) hr]
        exact Complex.exp_int_mul_two_pi_mul_I _
      let N₀ := 4 * (2 * x.den) * (2 * y.den) * (2 * w.den)
      exact ⟨N₀, by positivity, ⟨(2 * x.den) * (2 * y.den) * (2 * w.den), by ring⟩,
        hpow x N₀ ⟨4 * (2 * y.den) * (2 * w.den), by ring⟩,
        hpow y N₀ ⟨4 * (2 * x.den) * (2 * w.den), by ring⟩,
        hpow w N₀ ⟨4 * (2 * x.den) * (2 * y.den), by ring⟩⟩
    let N : ℕ := Nat.find hexN
    obtain ⟨hNpos, h4N, hu₁N, hu₂N, hu₃N⟩ := Nat.find_spec hexN
    have hNmin : ∀ M : ℕ, 0 < M → M < N → 4 ∣ M →
        ¬ (uE x ^ M = 1 ∧ uE y ^ M = 1 ∧ uE w ^ M = 1) :=
      fun M hM0 hMN h4M hall => Nat.find_min hexN hMN ⟨hM0, h4M, hall⟩
    let ζ : ℂ := Complex.exp (2 * ↑π * Complex.I / (N : ℂ))
    have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hNpos.ne'
    have hζnorm : ‖ζ‖ = 1 := by
      simp only [ζ]
      rw [show 2 * ↑π * Complex.I / (N : ℂ) = ↑(2 * π / (N : ℝ)) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have exp_pow : ∀ q : ℚ, uE q ^ N = 1 → ∃ a < N, uE q = ζ ^ a := by
      intro q hq; rw [uE, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hq
      rcases hq with ⟨t, ht⟩
      have htr : (N : ℝ) * (π * q) = (t : ℝ) * (2 * π) := by
        have hti : (↑((N : ℝ) * (π * q)) * Complex.I : ℂ) = ↑((t : ℝ) * (2 * π)) * Complex.I := by
          simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast,
            Complex.ofReal_ofNat, mul_assoc] using ht
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hti
      let a : ℕ := (t % (N : ℤ)).toNat
      have hNpz : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hNpos
      have halt : a < N := by
        have := Int.emod_lt_of_pos t hNpz; have := Int.emod_nonneg t hNpz.ne'; omega
      have haz : (a : ℤ) = t % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg t hNpz.ne')
      refine ⟨a, halt, ?_⟩
      simp only [uE, ζ, ← Complex.exp_nat_mul]; rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨t / (N : ℤ), ?_⟩
      have hdiv : (t : ℝ) = (N : ℝ) * ((t / (N : ℤ) : ℤ) : ℝ) + (a : ℝ) := by
        have := (Int.mul_ediv_add_emod t (N : ℤ)).symm
        rw [← haz] at this; exact_mod_cast this
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
      have hqr : π * (q : ℝ) =
          (a : ℝ) * (2 * π / (N : ℝ)) + ((t / (N : ℤ) : ℤ) : ℝ) * (2 * π) := by
        apply mul_left_cancel₀ hNr
        calc (N : ℝ) * (π * q) = (t : ℝ) * (2 * π) := htr
          _ = ((N : ℝ) * ((t / (N : ℤ) : ℤ) : ℝ) + a) * (2 * π) := by rw [hdiv]
          _ = (N : ℝ) * ((a : ℝ) * (2 * π / (N : ℝ)) + ((t / (N : ℤ) : ℤ) : ℝ) * (2 * π)) := by
              field_simp; ring
      have := congr_arg (fun r : ℝ => (r : ℂ) * Complex.I) hqr
      push_cast at this ⊢; linear_combination this
    obtain ⟨a₁, ha₁, hu₁⟩ := exp_pow x hu₁N
    obtain ⟨a₂, ha₂, hu₂⟩ := exp_pow y hu₂N
    obtain ⟨a₃, ha₃, hu₃⟩ := exp_pow w hu₃N
    have hζI : ζ ^ (N / 4) = Complex.I := by
      rcases h4N with ⟨t, ht⟩
      have ht' : N / 4 = t := by omega
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      rw [ht']; simp only [ζ, ← Complex.exp_nat_mul]
      rw [show (t : ℂ) * (2 * ↑π * Complex.I / (N : ℂ)) = ↑π / 2 * Complex.I by
        have hNc : (N : ℂ) = 4 * (t : ℂ) := by exact_mod_cast ht
        have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
        rw [hNc]; field_simp; ring, Complex.exp_pi_div_two_mul_I]
    have hbinv : ∀ (q : ℚ) (a : ℕ), a < N → uE q = ζ ^ a →
        ζ ^ ((N - a) % N) = (uE q)⁻¹ := by
      intro q a ha hqa; rw [hqa]; apply mul_right_cancel₀ (pow_ne_zero a (hζ.ne_zero hNpos.ne'))
      rw [inv_mul_cancel₀ (pow_ne_zero a (hζ.ne_zero hNpos.ne')), ← pow_add]
      by_cases h0 : a = 0
      · subst h0; simp
      · rw [Nat.mod_eq_of_lt (by omega : N - a < N), Nat.sub_add_cancel ha.le, hζ.pow_eq_one]
    have hb₁ := hbinv x a₁ ha₁ hu₁
    have hb₂ := hbinv y a₂ ha₂ hu₂
    have hb₃ := hbinv w a₃ ha₃ hu₃
    have hsum8 : ∑ j : Fin 8, (q00 j : ℂ) * ζ ^ fsD N a₁ a₂ a₃ j = 0 := by
      rw [Fin.sum_univ_eight]; simp only [q00, fsD, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, pow_add, hζI, hb₁, hb₂, hb₃, ← hu₁, ← hu₂, ← hu₃]
      have htot : (uE x - (uE x)⁻¹) + (uE y - (uE y)⁻¹) +
          ((1 - Complex.I) * uE w + (-1 - Complex.I) * (uE w)⁻¹) = 0 := by
        rw [q02, q02, uExp_z_sin]
        have hc : (Real.sin (π * x) : ℂ) + ↑(Real.sin (π * y)) +
            ↑(√2 * Real.sin (π * z)) = 0 := by
          rw [← Complex.ofReal_add, ← Complex.ofReal_add, h, Complex.ofReal_zero]
        linear_combination 2 * Complex.I * hc
      push_cast; linear_combination htot
    have odd_nz : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ N →
        a₁ % p ≠ 0 ∨ a₂ % p ≠ 0 ∨ a₃ % p ≠ 0 := by
      intro p hp hp2 hpN; by_contra hall
      let M := N / p
      have hMN : p * M = N := Nat.mul_div_cancel' hpN
      have h4M : 4 ∣ M := by
        have hcop : Nat.Coprime 4 p := (hp.coprime_iff_not_dvd.mpr fun hd => hp2 (by
          have h2 : p ∣ 2 := (hp.dvd_mul.mp (show p ∣ 2 * 2 from hd)).elim id id
          exact Nat.le_antisymm (Nat.le_of_dvd (by omega) h2) hp.two_le)).symm
        exact hcop.dvd_of_dvd_mul_left (hMN.symm ▸ h4N)
      have hpM : ∀ (q : ℚ) (a : ℕ), uE q = ζ ^ a → a % p = 0 → uE q ^ M = 1 := by
        intro q a hqa hap
        rcases Nat.dvd_of_mod_eq_zero hap with ⟨t, rfl⟩
        rw [hqa, ← pow_mul, show p * t * M = p * M * t by ring, hMN, pow_mul, hζ.pow_eq_one,
          one_pow]
      exact hNmin M (Nat.pos_of_ne_zero fun h0 =>
        hNpos.ne' (hMN.symm.trans (by rw [h0, mul_zero])))
        (Nat.div_lt_self hNpos hp.one_lt) h4M
        ⟨hpM x a₁ hu₁ (by tauto), hpM y a₂ hu₂ (by tauto), hpM w a₃ hu₃ (by tauto)⟩
    by_cases hsq : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p * p ∣ N
    · rcases hsq with ⟨p, hp, hp2, hppN⟩
      have hpN : p ∣ N := dvd_trans ⟨p, rfl⟩ hppN
      let M := N / p
      have hNM : N = p * M := (Nat.mul_div_cancel' hpN).symm
      have hpM : p ∣ M := by
        rcases hppN with ⟨t, ht⟩
        exact ⟨t, Nat.mul_left_cancel hp.pos (by rw [← hNM, ht]; ring)⟩
      have hMpos : 0 < M := Nat.pos_of_ne_zero fun h0 =>
        hNpos.ne' (hNM.trans (by rw [h0, mul_zero]))
      have hpN4 : p ∣ N / 4 := by
        have h4 : 4 * (N / 4) = N := Nat.mul_div_cancel' h4N
        have hcop4 : p.Coprime 4 := hp.coprime_iff_not_dvd.mpr fun hd =>
          hp2 (Nat.le_antisymm (Nat.le_of_dvd (by omega) ((hp.dvd_mul.mp (show p ∣ 2 * 2 from
            hd)).elim id id)) hp.two_le)
        exact hcop4.dvd_of_dvd_mul_left (h4.symm ▸ hpN)
      refine fcb0 h hp hp2 hpN ha₁ ha₂ ha₃
        (odd_nz p hp hp2 hpN) fun r hr => ?_
      have hbv := q11 hp hNM hpM hMpos hζ Finset.univ q00
        (fsD N a₁ a₂ a₃) hsum8 r hr
      rwa [Finset.sum_filter, q12 hpN4 hζI hu₁ hu₂ hu₃ hb₁ hb₂ hb₃ r] at hbv
    by_cases hp5 : ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ N
    · rcases hp5 with ⟨p, hp, hp5le, hpN⟩
      exact q14 h hζ h4N hp hp5le hpN
        (fun hs => hsq ⟨p, hp, by omega, hs⟩) hζI hNpos hζnorm ha₁ ha₂ ha₃
        hu₁ hu₂ hu₃ hb₁ hb₂ hb₃ (odd_nz p hp (by omega) hpN) hsum8
    have hNL : ∃ k L : ℕ, 2 ≤ k ∧ (L = 1 ∨ L = 3) ∧ N = 2 ^ k * L := by
      let k := N.factorization 2
      let L := N / 2 ^ k
      have hNeq : N = 2 ^ k * L := (Nat.mul_div_cancel' (Nat.ordProj_dvd N 2)).symm
      have hLodd : ¬ 2 ∣ L := Nat.not_dvd_ordCompl Nat.prime_two hNpos.ne'
      have hk2 : 2 ≤ k := by
        rcases h4N with ⟨t, ht⟩
        have h4eq : 2 ^ k * L = 4 * t := hNeq.symm.trans ht
        by_contra hlt
        rcases (by omega : k = 0 ∨ k = 1) with h0|h1
        · rw [h0] at h4eq; exact hLodd ⟨2 * t, by omega⟩
        · rw [h1] at h4eq; exact hLodd ⟨t, by omega⟩
      have prime_eq_3 : ∀ q : ℕ, q.Prime → q ∣ L → q = 3 := fun q hq hqL => by
        have hq2 : q ≠ 2 := fun h2 => hLodd (h2 ▸ hqL)
        have hqN : q ∣ N := hNeq ▸ dvd_mul_of_dvd_right hqL _
        have : q < 5 := by by_contra h5; exact hp5 ⟨q, hq, by omega, hqN⟩
        have hq4 : q ≠ 4 := fun h4 => hLodd (dvd_trans (by omega : 2 ∣ 4) (h4 ▸ hqL))
        have := hq.two_le; omega
      by_cases hL1 : L = 1
      · exact ⟨k, L, hk2, Or.inl hL1, hNeq⟩
      · have h3L : 3 ∣ L := prime_eq_3 L.minFac (Nat.minFac_prime hL1) (Nat.minFac_dvd L) ▸
          Nat.minFac_dvd L
        rcases h3L with ⟨Q, hQ⟩
        by_cases hQ1 : Q = 1
        · exact ⟨k, L, hk2, Or.inr (by omega), hNeq⟩
        · exfalso
          have h3Q : 3 ∣ Q := prime_eq_3 Q.minFac (Nat.minFac_prime hQ1)
            (hQ ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd Q) 3) ▸ Nat.minFac_dvd Q
          rcases h3Q with ⟨R, hR⟩
          exact hsq ⟨3, Nat.prime_three, by norm_num only,
            ⟨2 ^ k * R, by rw [hNeq, hQ, hR]; ring⟩⟩
    rcases hNL with ⟨k, L, hk2, hL13, hNeq⟩
    by_cases hk4 : 4 ≤ k
    · have hnz2 : a₁ % 2 = 1 ∨ a₂ % 2 = 1 ∨ a₃ % 2 = 1 := by
        by_contra hall
        let M := N / 2
        have hMN : 2 * M = N := by
          obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by clear * - hk2; omega⟩
          have he : N = 2 * (2 ^ d * L) := by rw [hNeq, pow_add]; ring
          dsimp only [M]; clear * - he; omega
        have h4M : 4 ∣ M := by
          obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by clear * - hk4; omega⟩
          have he : N = 2 * (4 * (2 ^ d * L)) := by rw [hNeq, pow_add]; ring
          exact ⟨2 ^ d * L, by clear_value M; clear * - hMN he; omega⟩
        have hpM : ∀ (q : ℚ) (a : ℕ), uE q = ζ ^ a → a % 2 = 0 → uE q ^ M = 1 := by
          intro q a hqa hae
          rcases Nat.dvd_of_mod_eq_zero hae with ⟨t, rfl⟩
          rw [hqa, ← pow_mul, show 2 * t * M = 2 * M * t by ring, hMN, pow_mul, hζ.pow_eq_one,
            one_pow]
        exact hNmin M (by clear_value M; clear * - hNpos hMN; omega)
          (by clear_value M; clear * - hNpos hMN; omega) h4M
          ⟨hpM x a₁ hu₁ (by clear * - hall; omega), hpM y a₂ hu₂ (by clear * - hall; omega),
           hpM w a₃ hu₃ (by clear * - hall; omega)⟩
      exact q22 h hζ hNpos h4N hk4 hL13 hNeq hζI
        ha₁ ha₂ ha₃ hu₁ hu₂ hu₃ hb₁ hb₂ hb₃ hnz2 hsum8
    · have hN24 : N ∣ 24 := by
        rcases (by omega : k = 2 ∨ k = 3) with rfl|rfl <;>
          rcases hL13 with rfl|rfl <;> norm_num [hNeq]
      have hden12 : ∀ q : ℚ, uE q ^ N = 1 → ∃ t : ℤ, q = t / 12 := by
        intro q hq
        have h24 : uE q ^ 24 = 1 := by
          rcases hN24 with ⟨s, hs⟩; rw [hs, pow_mul, hq, one_pow]
        rw [uE, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h24
        rcases h24 with ⟨t, ht⟩
        have htr : (24 : ℝ) * (π * q) = (t : ℝ) * (2 * π) := by
          have hti : (↑((24 : ℝ) * (π * q)) * Complex.I : ℂ) =
              ↑((t : ℝ) * (2 * π)) * Complex.I := by
            rw [Complex.ofReal_mul, Complex.ofReal_mul]; simpa [mul_assoc] using ht
          exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero hti
        exact ⟨t, by exact_mod_cast (show (q : ℝ) = (t : ℝ) / 12 from
          mul_left_cancel₀ Real.pi_ne_zero (by linarith))⟩
      obtain ⟨tx, htx⟩ := hden12 x hu₁N
      obtain ⟨ty, hty⟩ := hden12 y hu₂N
      obtain ⟨tw, htw⟩ := hden12 w hu₃N
      exact fc12 ⟨tx, htx⟩ ⟨ty, hty⟩
        ⟨tw - 3, by have : z = w - 1 / 4 := by dsimp only [w]; ring
                    rw [this, htw]; push_cast; ring⟩ h
  · have hs2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num only)
    have hsum_pm : Real.sin (π * ((z + 1 / 4 : ℚ) : ℝ)) +
        Real.sin (π * ((z - 1 / 4 : ℚ) : ℝ)) = √2 * Real.sin (π * z) := by
      rw [show π * ((z + 1 / 4 : ℚ) : ℝ) = π * z + π / 4 by push_cast; ring,
        show π * ((z - 1 / 4 : ℚ) : ℝ) = π * z - π / 4 by push_cast; ring,
        Real.sin_add, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
    rintro (⟨hz, hxy⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨ε, _, hsz, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
      ⟨ε, _, hsz, h1, h2⟩)
    · rw [(srat0 z).mpr hz, (sa_i x y).mpr hxy]; ring
    · linarith [(sa_i _ _).mpr h1,
        (sa_i _ _).mpr h2]
    · linarith [(sa_i _ _).mpr h1,
        (sa_i _ _).mpr h2]
    · rw [hsz, h1, h2]; ring
    · rw [hsz, h1, h2]; ring
    · rw [hsz, h1, h2]; linear_combination ε / 2 * hs2

/-! ## Section 2. The four-source radial ray arrangement and one-dimensional edge decomposition -/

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

/-! ### Stopping-time characterization and rotational symmetry -/
private def crs2 (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re
private lemma cross2_mul_I (u v : ℂ) : crs2 (Complex.I * u) (Complex.I * v) = crs2 u v := by
  simp only [crs2, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
private lemma q36 (j : Fin 4) : source j = Complex.I ^ j.val := by
  fin_cases j <;> simp [source, pow_succ]
private lemma s_nm (j : Fin 4) : ‖source j‖ = 1 := by
  rw [q36, norm_pow, Complex.norm_I, one_pow]
private lemma s_nz (j : Fin 4) : source j ≠ 0 := by
  intro h; have := s_nm j; simp [h] at this
private lemma src_inj : Function.Injective source := by
  intro i j h
  by_cases he : i = j
  · exact he
  · exfalso
    fin_cases i <;> fin_cases j <;> first | exact he rfl |
      (have h1 := congr_arg Complex.re h; have h2 := congr_arg Complex.im h
       simp only [source, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
         Complex.I_re, Complex.I_im] at h1 h2; linarith)
private def rt (j : Fin 4) : Fin 4 := ⟨(j.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
private lemma s_r4 : ∀ j : Fin 4, source (rt j) = Complex.I * source j
  | ⟨0, _⟩ => (mul_one _).symm
  | ⟨1, _⟩ => Complex.I_mul_I.symm
  | ⟨2, _⟩ => (mul_neg_one Complex.I).symm
  | ⟨3, _⟩ => by
      simp only [source, rt, Nat.reduceAdd, Nat.reduceMod, mul_neg, Complex.I_mul_I, neg_neg]
private lemma d_exp {n : ℕ} (j : Fin 4) (k : Fin n) :
    direction j k =
      Complex.exp (↑(π * ((j.val : ℝ) / 2 + 2 * (k.val : ℝ) / (n : ℝ))) * Complex.I) := by
  have hj : source j = Complex.exp (↑(π * ((j.val : ℝ) / 2)) * Complex.I) := by
    calc source j = (Complex.exp (↑π / 2 * Complex.I)) ^ j.val := by
          rw [q36, Complex.exp_pi_div_two_mul_I]
      _ = Complex.exp (↑(π * ((j.val : ℝ) / 2)) * Complex.I) := by
          rw [← Complex.exp_nat_mul]; exact congr_arg Complex.exp (by push_cast; ring)
  simp only [direction]; rw [hj, ← Complex.exp_add]
  congr 1; push_cast; ring
private lemma d_nm {n : ℕ} (j : Fin 4) (k : Fin n) : ‖direction j k‖ = 1 := by
  rw [d_exp]; exact Complex.norm_exp_ofReal_mul_I _
private lemma q30 {n : ℕ} (j : Fin 4) (k : Fin n) : direction j k ≠ 0 := by
  intro h; have := d_nm j k; simp [h] at this
private lemma direction_rot4 {n : ℕ} (j : Fin 4) (k : Fin n) :
    direction (rt j) k = Complex.I * direction j k := by
  simp only [direction, s_r4, mul_assoc]
private lemma q17 {n : ℕ} (i j : Fin 4) (k l : Fin n) :
    crs2 (direction i k) (direction j l) =
      Real.sin (π * (((j.val : ℝ) - i.val) / 2 + 2 * ((l.val : ℝ) - k.val) / (n : ℝ))) := by
  rw [d_exp, d_exp]
  set α := π * ((i.val : ℝ) / 2 + 2 * (k.val : ℝ) / (n : ℝ))
  set β := π * ((j.val : ℝ) / 2 + 2 * (l.val : ℝ) / (n : ℝ))
  simp only [crs2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [show π * (((j.val : ℝ) - i.val) / 2 + 2 * ((l.val : ℝ) - k.val) / (n : ℝ)) = β - α by
    simp only [α, β]; ring, Real.sin_sub]
  ring
private lemma c2d0 {n : ℕ} (hn : 0 < n) (i j : Fin 4) (k l : Fin n) :
    crs2 (direction i k) (direction j l) = 0 ↔
      (2 * n : ℤ) ∣ ((j.val : ℤ) - i.val) * n + 4 * ((l.val : ℤ) - k.val) := by
  rw [q17, Real.sin_eq_zero_iff]
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · rintro ⟨m, hm⟩
    have h1 : ((j.val : ℝ) - i.val) / 2 + 2 * ((l.val : ℝ) - k.val) / (n : ℝ) = (m : ℝ) :=
      mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have h2 : ((j.val : ℝ) - i.val) * (n : ℝ) + 4 * ((l.val : ℝ) - k.val) =
        2 * (n : ℝ) * (m : ℝ) := by
      field_simp at h1; linarith
    exact ⟨m, by exact_mod_cast h2⟩
  · rintro ⟨m, hm⟩; refine ⟨m, ?_⟩
    have h2 : ((j.val : ℝ) - i.val) * (n : ℝ) + 4 * ((l.val : ℝ) - k.val) =
        2 * (n : ℝ) * (m : ℝ) := by exact_mod_cast hm
    have h1 : ((j.val : ℝ) - i.val) / 2 + 2 * ((l.val : ℝ) - k.val) / (n : ℝ) = (m : ℝ) := by
      field_simp; linarith
    rw [h1]; ring
private lemma q05 {n : ℕ} (hn : 0 < n) (j i : Fin 4) (k : Fin n) {u : ℝ}
    (hij : i ≠ j) (hu : 0 < u) :
    source j + (u : ℂ) * direction j k = source i ↔
      ((i.val = (j.val + 2) % 4 ∧ 2 * k.val = n ∧ u = 2) ∨
       (i.val = (j.val + 1) % 4 ∧ 8 * k.val = 3 * n ∧ u = √2) ∨
       (i.val = (j.val + 3) % 4 ∧ 8 * k.val = 5 * n ∧ u = √2)) := by
  have hsj : source j ≠ 0 := s_nz j
  have hpi : 0 < π := Real.pi_pos
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set θ : ℝ := 2 * π * (k.val : ℝ) / n
  have hrel : source j + (u : ℂ) * direction j k = source i ↔
      (u : ℂ) * Complex.exp (↑θ * Complex.I) = source i / source j - 1 := by
    rw [direction, mul_comm Complex.I, div_sub_one hsj, eq_div_iff hsj]
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [hrel]
  have hpol : ∀ {r : ℝ} {a b : ℕ}, 0 < r → a < b →
      ((u : ℂ) * Complex.exp (↑θ * Complex.I) =
        (r : ℂ) * Complex.exp (↑(2 * π * (a : ℝ) / b) * Complex.I) ↔
      b * k.val = a * n ∧ u = r) := by
    intro r a b hr hab
    have hbr : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hab)
    constructor
    · intro h
      have hur : u = r := by
        have hn1 := congr_arg norm h
        simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
          Real.norm_of_nonneg hu.le, Real.norm_of_nonneg hr.le] at hn1
        exact hn1
      have hex := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (hur ▸ h)
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hex
      have hre : (k.val : ℝ) / n - (a : ℝ) / b = m := by
        have h1 := mul_right_cancel₀ Complex.I_ne_zero
          (show (↑θ : ℂ) * Complex.I = (↑(2 * π * (a : ℝ) / b + m * (2 * π)) : ℂ) * Complex.I by
            rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
              Complex.ofReal_mul, Complex.ofReal_ofNat]; linear_combination hm)
        have h2 : θ = 2 * π * (a : ℝ) / b + m * (2 * π) := Complex.ofReal_injective h1
        apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi.ne')
        dsimp only [θ] at h2; linear_combination h2
      have hk1 : (k.val : ℝ) / n < 1 := (div_lt_one hnr).mpr (Nat.cast_lt.mpr k.isLt)
      have ha1 : (a : ℝ) / b < 1 := (div_lt_one hbr).mpr (Nat.cast_lt.mpr hab)
      have hm0 : m = 0 := by
        have l1 : (-1 : ℤ) < m := by
          have h0 : 0 ≤ (k.val : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hnr.le
          exact_mod_cast (show (-1 : ℝ) < m by linarith)
        have l2 : m < (1 : ℤ) := by
          have h0 : 0 ≤ (a : ℝ) / b := div_nonneg (Nat.cast_nonneg _) hbr.le
          exact_mod_cast (show (m : ℝ) < 1 by linarith)
        clear * - l1 l2; omega
      have heq : (b : ℝ) * k.val = (a : ℝ) * n := by
        have : (k.val : ℝ) / n = (a : ℝ) / b := by
          rw [hm0, Int.cast_zero] at hre; exact sub_eq_zero.mp hre
        have := (div_eq_div_iff hnr.ne' hbr.ne').mp this; linear_combination this
      exact ⟨by exact_mod_cast heq, hur⟩
    · rintro ⟨hbk, rfl⟩; congr 3; apply congr_arg Complex.ofReal; dsimp only [θ]
      have : (b : ℝ) * k.val = (a : ℝ) * n := by exact_mod_cast hbk
      rw [div_eq_div_iff hnr.ne' hbr.ne']; linear_combination 2 * π * this
  have hs2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num only : (0 : ℝ) ≤ 2)
  have ec2 : (-2 : ℂ) = ((2 : ℝ) : ℂ) *
      Complex.exp (↑(2 * π * ((1 : ℕ) : ℝ) / (2 : ℕ)) * Complex.I) := by
    rw [show 2 * π * ((1 : ℕ) : ℝ) / (2 : ℕ) = π by push_cast; ring, Complex.exp_pi_mul_I]
    push_cast; ring
  have ec1 : (-1 + Complex.I : ℂ) =
      (√2 : ℂ) * Complex.exp (↑(2 * π * ((3 : ℕ) : ℝ) / (8 : ℕ)) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, show 2 * π * ((3 : ℕ) : ℝ) / (8 : ℕ) = π - π / 4 by
      push_cast; ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; linear_combination ((1 - Complex.I) / 2) * hs2
  have ec3 : (-1 - Complex.I : ℂ) =
      (√2 : ℂ) * Complex.exp (↑(2 * π * ((5 : ℕ) : ℝ) / (8 : ℕ)) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, show 2 * π * ((5 : ℕ) : ℝ) / (8 : ℕ) = π / 4 + π by
      push_cast; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; linear_combination ((1 + Complex.I) / 2) * hs2
  have hquot : (i.val = (j.val + 1) % 4 ∧ source i / source j - 1 = -1 + Complex.I) ∨
      (i.val = (j.val + 2) % 4 ∧ source i / source j - 1 = -2) ∨
      (i.val = (j.val + 3) % 4 ∧ source i / source j - 1 = -1 - Complex.I) := by
    have sqr : ∀ (d : ℕ), i.val = (j.val + d) % 4 →
        source i / source j = Complex.I ^ d := fun d hd => by
      have hq : j.val + d = 4 * ((j.val + d) / 4) + i.val := by clear * - hd; omega
      apply div_eq_of_eq_mul (s_nz j); rw [q36 i, q36 j, ← pow_add, add_comm, hq,
        pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
    have hvi : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hil := i.isLt; have hjl := j.isLt
    rcases (show i.val = (j.val + 1) % 4 ∨ i.val = (j.val + 2) % 4 ∨ i.val = (j.val + 3) % 4 by
      clear * - hvi hil hjl; omega) with h1 | h2 | h3
    · exact Or.inl ⟨h1, by rw [sqr 1 h1, pow_one]; ring⟩
    · exact Or.inr (Or.inl ⟨h2, by rw [sqr 2 h2, Complex.I_sq]; ring⟩)
    · exact Or.inr (Or.inr ⟨h3, by
        rw [sqr 3 h3, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq]; ring⟩)
  clear hs2 hrel
  rcases hquot with ⟨hi1, hq1⟩ | ⟨hi2, hq2⟩ | ⟨hi3, hq3⟩
  · have n12 : (j.val + 1) % 4 ≠ (j.val + 2) % 4 := by clear * -; omega
    have n13 : (j.val + 1) % 4 ≠ (j.val + 3) % 4 := by clear * -; omega
    rw [hq1, ec1, hpol (a := 3) (b := 8) s2p (Nat.ble_eq.mp rfl), hi1]
    simp only [n12, n13, false_and, true_and, false_or, or_false]
  · have n21 : (j.val + 2) % 4 ≠ (j.val + 1) % 4 := by clear * -; omega
    have n23 : (j.val + 2) % 4 ≠ (j.val + 3) % 4 := by clear * -; omega
    rw [hq2, ec2, hpol (a := 1) (b := 2) two_pos Nat.one_lt_two, one_mul, hi2]
    simp only [n21, n23, false_and, true_and, or_false]
  · have n32 : (j.val + 3) % 4 ≠ (j.val + 2) % 4 := by clear * -; omega
    have n31 : (j.val + 3) % 4 ≠ (j.val + 1) % 4 := by clear * -; omega
    rw [hq3, ec3, hpol (a := 5) (b := 8) s2p (Nat.ble_eq.mp rfl), hi3]
    simp only [n32, n31, false_and, true_and, false_or]
private noncomputable def cR (n k : ℕ) : Set ℝ :=
  if 2 * k = n then Set.Icc 0 2
  else if 8 * k = 3 * n ∨ 8 * k = 5 * n then Set.Icc 0 √2
  else Set.Ici 0
private noncomputable def oR (n k : ℕ) : Set ℝ :=
  if 2 * k = n then Set.Ioo 0 2
  else if 8 * k = 3 * n ∨ 8 * k = 5 * n then Set.Ioo 0 √2
  else Set.Ioi 0
private lemma tr_im {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    trace j k = (fun t : ℝ => source j + (t : ℂ) * direction j k) '' cR n k.val := by
  ext z
  simp only [trace, Set.mem_ofPred_eq, Set.mem_image, cR]
  constructor
  · rintro ⟨t, ht0, rfl, hstop⟩; refine ⟨t, ?_, rfl⟩
    by_cases h2 : 2 * k.val = n
    · rw [if_pos h2]; refine ⟨ht0, ?_⟩
      by_contra hgt
      let i : Fin 4 := ⟨(j.val + 2) % 4, Nat.mod_lt _ (by omega)⟩
      have hij : i ≠ j := fun h => by
        have := congr_arg Fin.val h; dsimp [i] at this; have := j.isLt; omega
      exact hstop i 2 hij (by norm_num only) (by linarith)
        ((q05 hn j i k hij (by norm_num only)).mpr (Or.inl ⟨rfl, h2, rfl⟩))
    · rw [if_neg h2]
      by_cases h35 : 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n
      · rw [if_pos h35]; refine ⟨ht0, ?_⟩
        by_contra hgt
        have hs2pos : (0 : ℝ) < √2 := s2p
        rcases h35 with h3|h5
        · let i : Fin 4 := ⟨(j.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
          have hij : i ≠ j := fun h => by
            have := congr_arg Fin.val h; dsimp [i] at this; have := j.isLt; omega
          exact hstop i √2 hij hs2pos (by linarith)
            ((q05 hn j i k hij hs2pos).mpr (Or.inr (Or.inl ⟨rfl, h3, rfl⟩)))
        · let i : Fin 4 := ⟨(j.val + 3) % 4, Nat.mod_lt _ (by omega)⟩
          have hij : i ≠ j := fun h => by
            have := congr_arg Fin.val h; dsimp [i] at this; have := j.isLt; omega
          exact hstop i √2 hij hs2pos (by linarith)
            ((q05 hn j i k hij hs2pos).mpr (Or.inr (Or.inr ⟨rfl, h5, rfl⟩)))
      · rw [if_neg h35]; exact ht0
  · rintro ⟨t, ht, rfl⟩
    have hcheck : 0 ≤ t ∧ ∀ (i : Fin 4) (u : ℝ), i ≠ j → 0 < u → u < t →
        source j + (u : ℂ) * direction j k ≠ source i := by
      by_cases h2 : 2 * k.val = n
      · rw [if_pos h2] at ht; refine ⟨ht.1, fun i u hij hu hut heq => ?_⟩
        rcases (q05 hn j i k hij hu).mp heq with ⟨_, _, rfl⟩|⟨_, h3, _⟩|⟨_, h5,
          _⟩
        · linarith [ht.2]
        · omega
        · omega
      · rw [if_neg h2] at ht
        by_cases h35 : 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n
        · rw [if_pos h35] at ht; refine ⟨ht.1, fun i u hij hu hut heq => ?_⟩
          rcases (q05 hn j i k hij hu).mp heq with
            ⟨_, h2', _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · omega
          · linarith [ht.2]
          · linarith [ht.2]
        · rw [if_neg h35] at ht; refine ⟨ht, fun i u hij hu _ heq => ?_⟩
          rcases (q05 hn j i k hij hu).mp heq with
            ⟨_, h2', _⟩ | ⟨_, h3, _⟩ | ⟨_, h5, _⟩
          · exact h2 h2'
          · exact h35 (Or.inl h3)
          · exact h35 (Or.inr h5)
    exact ⟨t, hcheck.1, rfl, hcheck.2⟩
private lemma tds {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    trace j k \ Set.range source =
      (fun t : ℝ => source j + (t : ℂ) * direction j k) '' oR n k.val := by
  rw [tr_im hn j k]
  ext z
  simp only [Set.mem_sdiff, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hns⟩; refine ⟨t, ?_, rfl⟩
    have ht0 : 0 < t := by
      have hge : 0 ≤ t := by
        simp only [cR] at ht
        split_ifs at ht with h1 h2
        · exact ht.1
        · exact ht.1
        · exact ht
      exact lt_of_le_of_ne hge fun h0 => hns ⟨j, by simp [← h0]⟩
    simp only [cR, oR] at ht ⊢
    by_cases h2 : 2 * k.val = n
    · rw [if_pos h2] at ht ⊢; refine ⟨ht0, lt_of_le_of_ne ht.2 fun h2t => hns ?_⟩
      let i : Fin 4 := ⟨(j.val + 2) % 4, Nat.mod_lt _ (by omega)⟩
      have hij : i ≠ j := fun h => by
        have := congr_arg Fin.val h; dsimp [i] at this; have := j.isLt; omega
      exact ⟨i, ((q05 hn j i k hij (by rw [h2t]; norm_num only)).mpr
        (Or.inl ⟨rfl, h2, h2t⟩)).symm⟩
    · rw [if_neg h2] at ht ⊢
      by_cases h35 : 8 * k.val = 3 * n ∨ 8 * k.val = 5 * n
      · rw [if_pos h35] at ht ⊢; refine ⟨ht0, lt_of_le_of_ne ht.2 fun hst => hns ?_⟩
        have hs2pos : (0 : ℝ) < √2 := s2p
        rcases h35 with h3|h5
        · let i : Fin 4 := ⟨(j.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
          have hij : i ≠ j := fun h => by
            have := congr_arg Fin.val h; dsimp [i] at this; have := j.isLt; omega
          exact ⟨i, ((q05 hn j i k hij (by rw [hst]; exact hs2pos)).mpr
            (Or.inr (Or.inl ⟨rfl, h3, hst⟩))).symm⟩
        · let i : Fin 4 := ⟨(j.val + 3) % 4, Nat.mod_lt _ (by omega)⟩
          have hij : i ≠ j := fun h => by
            have := congr_arg Fin.val h; dsimp [i] at this; have := j.isLt; omega
          exact ⟨i, ((q05 hn j i k hij (by rw [hst]; exact hs2pos)).mpr
            (Or.inr (Or.inr ⟨rfl, h5, hst⟩))).symm⟩
      · rw [if_neg h35] at ht ⊢; exact ht0
  · rintro ⟨t, ht, rfl⟩
    have hsub : oR n k ⊆ cR n k := by
      intro u hu; dsimp only [oR, cR] at hu ⊢
      by_cases h2 : 2 * k.val = n
      · rw [if_pos h2] at hu ⊢; exact ⟨hu.1.le, hu.2.le⟩
      · rw [if_neg h2] at hu ⊢
        split_ifs at hu ⊢
        · exact ⟨hu.1.le, hu.2.le⟩
        · exact le_of_lt (Set.mem_Ioi.mp hu)
    refine ⟨⟨t, hsub ht, rfl⟩, ?_⟩
    rintro ⟨i, hi⟩
    have ht0 : 0 < t := by
      simp only [oR] at ht; split_ifs at ht <;> [exact ht.1; exact ht.1; exact ht]
    by_cases hij : i = j
    · subst hij
      have h0 : (t : ℂ) * direction i k = 0 := by linear_combination hi.symm
      rcases mul_eq_zero.mp h0 with ht'|hd
      · exact ht0.ne' (by exact_mod_cast ht')
      · exact q30 i k hd
    · rcases (q05 hn j i k hij ht0).mp hi.symm with
        ⟨_, h2, rfl⟩ | ⟨_, h3, rfl⟩ | ⟨_, h5, rfl⟩
      · simp only [oR, if_pos h2] at ht; exact lt_irrefl 2 ht.2
      · simp only [oR, if_neg (by omega : ¬ 2 * k.val = n), if_pos (Or.inl h3)] at ht
        exact lt_irrefl (√2) ht.2
      · simp only [oR, if_neg (by omega : ¬ 2 * k.val = n), if_pos (Or.inr h5)] at ht
        exact lt_irrefl (√2) ht.2
private lemma q20 {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n)
    (hk : 2 * k.val = n) :
    trace ⟨(j.val + 2) % 4, Nat.mod_lt _ (by omega)⟩ k = trace j k := by
  let j' : Fin 4 := ⟨(j.val + 2) % 4, Nat.mod_lt _ (by omega)⟩
  change trace j' k = trace j k
  rw [tr_im hn j' k, tr_im hn j k]; simp only [cR, if_pos hk]
  have hsj' : source j' = -source j := by fin_cases j <;> simp [j', source]
  have hθ : 2 * π * (k.val : ℝ) / (n : ℝ) = π := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')]
    have hkr : 2 * (k.val : ℝ) = (n : ℝ) := by exact_mod_cast hk
    linear_combination π * hkr
  have hdj : direction j k = -source j := by
    simp only [direction, hθ, show Complex.I * ↑π = ↑π * Complex.I by ring,
      Complex.exp_pi_mul_I]; ring
  have hdj' : direction j' k = source j := by
    simp only [direction, hθ, hsj', show Complex.I * ↑π = ↑π * Complex.I by ring,
      Complex.exp_pi_mul_I]; ring
  ext z; simp only [Set.mem_image, Set.mem_Icc, hsj', hdj, hdj']
  constructor <;> rintro ⟨t, ⟨ht0, ht2⟩, rfl⟩ <;>
    exact ⟨2 - t, ⟨by linarith, by linarith⟩, by push_cast; ring⟩
private lemma trace_side_symm {n : ℕ} (hn : 0 < n) (j : Fin 4) (k₅ k₃ : Fin n)
    (hk₅ : 8 * k₅.val = 5 * n) (hk₃ : 8 * k₃.val = 3 * n) :
    trace j k₅ = trace ⟨(j.val + 3) % 4, Nat.mod_lt _ (by omega)⟩ k₃ := by
  let j' : Fin 4 := ⟨(j.val + 3) % 4, Nat.mod_lt _ (by omega)⟩
  change trace j k₅ = trace j' k₃
  rw [tr_im hn j k₅, tr_im hn j' k₃]; simp only [cR, if_neg (by omega : ¬ 2 * k₅.val = n),
    if_neg (by omega : ¬ 2 * k₃.val = n), if_pos (Or.inr hk₅), if_pos (Or.inl hk₃)]
  have hj'j : j.val = (j'.val + 1) % 4 := by
    have hjl := j.isLt; dsimp only [j']; clear * - hjl; omega
  have hs2pos : (0 : ℝ) < √2 := s2p
  have hjj' : j ≠ j' := fun h => by
    have hv := congr_arg Fin.val h; dsimp only [j'] at hv; clear * - hv; omega
  have hhit3 : source j' + (√2 : ℂ) * direction j' k₃ = source j :=
    (q05 hn j' j k₃ hjj' hs2pos).mpr (Or.inr (Or.inl ⟨hj'j, hk₃, rfl⟩))
  have hhit5 : source j + (√2 : ℂ) * direction j k₅ = source j' :=
    (q05 hn j j' k₅ hjj'.symm hs2pos).mpr (Or.inr (Or.inr ⟨rfl, hk₅, rfl⟩))
  have hdir : direction j k₅ = -direction j' k₃ := by
    have hs2c : (√2 : ℂ) ≠ 0 := by exact_mod_cast hs2pos.ne'
    apply mul_left_cancel₀ hs2c
    linear_combination hhit5 + hhit3
  ext z; simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨t, ⟨ht0, hts⟩, rfl⟩; refine ⟨√2 - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hdir, Complex.ofReal_sub]; linear_combination hhit3
  · rintro ⟨t, ⟨ht0, hts⟩, rfl⟩; refine ⟨√2 - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hdir, Complex.ofReal_sub]; linear_combination -hhit3
private def Cp (n : ℕ) (p : Fin 4 × Fin n) : Prop :=
  ¬ (2 * p.2.val = n ∧ 2 ≤ p.1.val) ∧ 8 * p.2.val ≠ 5 * n
private instance instDecidableIsCanonPiece (n : ℕ) (p : Fin 4 × Fin n) :
    Decidable (Cp n p) := by
  unfold Cp; infer_instance
private def cP (n : ℕ) : Finset (Fin 4 × Fin n) :=
  Finset.univ.filter (Cp n)
private def IsUnbP (n : ℕ) (p : Fin 4 × Fin n) : Prop :=
  2 * p.2.val ≠ n ∧ 8 * p.2.val ≠ 3 * n ∧ 8 * p.2.val ≠ 5 * n
private instance instDecidableIsUnboundedPiece (n : ℕ) (p : Fin 4 × Fin n) :
    Decidable (IsUnbP n p) := by
  unfold IsUnbP; infer_instance
private def uP (n : ℕ) : Finset (Fin 4 × Fin n) :=
  (cP n).filter (IsUnbP n)
private lemma q08 {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    ∃ p ∈ cP n, trace j k = trace p.1 p.2 ∧
      crs2 (direction j k) (direction p.1 p.2) = 0 := by
  by_cases h2 : 2 * k.val = n ∧ 2 ≤ j.val
  · have hjl : j.val < 4 := j.isLt
    let j' : Fin 4 := ⟨j.val - 2, by clear * - hjl; omega⟩
    have hjj' : j = ⟨(j'.val + 2) % 4, Nat.mod_lt _ (Nat.ble_eq.mp rfl)⟩ :=
      Fin.ext (by dsimp only [j']; clear * - h2 hjl; omega)
    refine ⟨(j', k), ?_, ?_, ?_⟩
    · simp only [cP, Finset.mem_filter, Finset.mem_univ, true_and, Cp, j']
      clear * - hn h2 hjl; omega
    · conv_lhs => rw [hjj']
      exact q20 hn j' k h2.1
    · rw [c2d0 hn]; refine ⟨-1, ?_⟩; dsimp only [j']
      rw [Nat.cast_sub h2.2]; push_cast; clear * -; omega
  · by_cases h5 : 8 * k.val = 5 * n
    · let k₃ : Fin n := ⟨3 * n / 8, by clear * - hn; omega⟩
      have hk₃ : 8 * k₃.val = 3 * n := by dsimp only [k₃]; clear * - h5; omega
      let j' : Fin 4 := ⟨(j.val + 3) % 4, Nat.mod_lt _ (Nat.ble_eq.mp rfl)⟩
      refine ⟨(j', k₃), ?_, trace_side_symm hn j k k₃ h5 hk₃, ?_⟩
      · simp only [cP, Finset.mem_filter, Finset.mem_univ, true_and, Cp]
        clear * - hn hk₃; omega
      · rw [c2d0 hn]; have hjl : j.val < 4 := j.isLt
        have e5 : 8 * (k.val : ℤ) = 5 * n := by exact_mod_cast h5
        have e3 : 8 * (k₃.val : ℤ) = 3 * n := by exact_mod_cast hk₃
        have ej : (j'.val : ℤ) = if j.val = 0 then 3 else (j.val : ℤ) - 1 := by
          dsimp only [j']; clear * - hjl; split_ifs <;> omega
        have ed : 4 * ((k₃.val : ℤ) - k.val) = -(n : ℤ) := by linarith only [e5, e3]
        refine ⟨if j.val = 0 then 1 else -1, ?_⟩
        rw [ej, ed]; split_ifs with h0
        · rw [h0]; push_cast; ring
        · ring
    · exact ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h5⟩, rfl,
        by dsimp only [crs2]; ring⟩
private lemma drw_cu {n : ℕ} (hn : 0 < n) :
    drawing n = ⋃ p ∈ cP n, trace p.1 p.2 := by
  ext z; simp only [drawing, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨j, k, hz⟩
    obtain ⟨p, hp, htr, _⟩ := q08 hn j k
    exact ⟨p, hp, htr ▸ hz⟩
  · rintro ⟨p, _, hz⟩; exact ⟨p.1, p.2, hz⟩
private lemma coinp {n : ℕ} (hn : 0 < n) {p q : Fin 4 × Fin n}
    (hp : p ∈ cP n) (hq : q ∈ cP n) (hpq : p ≠ q) {z : ℂ}
    (hzp : z ∈ trace p.1 p.2 \ Set.range source)
    (hzq : z ∈ trace q.1 q.2 \ Set.range source) :
    crs2 (direction p.1 p.2) (direction q.1 q.2) ≠ 0 := by
  intro hpar
  have hpC : Cp n p := (Finset.mem_filter.mp hp).2
  have hqC : Cp n q := (Finset.mem_filter.mp hq).2
  obtain ⟨tp, htp, rfl⟩ := (Set.ext_iff.mp (tds hn p.1 p.2) z).mp hzp
  obtain ⟨tq, htq, heq⟩ := (Set.ext_iff.mp (tds hn q.1 q.2) _).mp hzq
  have hop : ∀ {k t}, t ∈ oR n k → 0 < t := fun {k t} h => by
    dsimp only [oR] at h; split_ifs at h <;> [exact h.1; exact h.1; exact h]
  have p0 := hop htp; have q0 := hop htq
  have hpm : direction q.1 q.2 = direction p.1 p.2 ∨ direction q.1 q.2 = -direction p.1 p.2 := by
    have un : ∀ w : ℂ, ‖w‖ = 1 → w.re ^ 2 + w.im ^ 2 = 1 := fun w hw => by
      have := Complex.normSq_eq_norm_sq w; rw [hw, one_pow, Complex.normSq_apply] at this
      linear_combination this
    have hu := un _ (d_nm p.1 p.2); have hv := un _ (d_nm q.1 q.2)
    have hc : (direction p.1 p.2).re * (direction q.1 q.2).im -
        (direction p.1 p.2).im * (direction q.1 q.2).re = 0 := hpar
    have hd : ((direction p.1 p.2).re * (direction q.1 q.2).re +
        (direction p.1 p.2).im * (direction q.1 q.2).im) ^ 2 = 1 := by
      calc _ = ((direction p.1 p.2).re ^ 2 + (direction p.1 p.2).im ^ 2) *
            ((direction q.1 q.2).re ^ 2 + (direction q.1 q.2).im ^ 2) -
            ((direction p.1 p.2).re * (direction q.1 q.2).im -
              (direction p.1 p.2).im * (direction q.1 q.2).re) ^ 2 := by ring
        _ = 1 := by rw [hu, hv, hc]; ring
    have sq0 : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := fun a b h =>
      ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg b]) (sq_nonneg a)),
       sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a]) (sq_nonneg b))⟩
    rcases sq_eq_one_iff.mp hd with h | h
    · obtain ⟨e1, e2⟩ := sq0 _ _ (show ((direction q.1 q.2).re - (direction p.1 p.2).re) ^ 2 +
          ((direction q.1 q.2).im - (direction p.1 p.2).im) ^ 2 = 0 by
        linear_combination hu + hv - 2 * h)
      exact Or.inl (Complex.ext (sub_eq_zero.mp e1) (sub_eq_zero.mp e2))
    · obtain ⟨e1, e2⟩ := sq0 _ _ (show ((direction q.1 q.2).re + (direction p.1 p.2).re) ^ 2 +
          ((direction q.1 q.2).im + (direction p.1 p.2).im) ^ 2 = 0 by
        linear_combination hu + hv + 2 * h)
      exact Or.inr (Complex.ext (eq_neg_of_add_eq_zero_left e1) (eq_neg_of_add_eq_zero_left e2))
  have no_lt : ∀ {a b : Fin 4 × Fin n} {u t : ℝ}, Cp n a → b.1 ≠ a.1 → 0 < u → u < t →
      t ∈ oR n a.2 → source a.1 + (u : ℂ) * direction a.1 a.2 ≠ source b.1 :=
    fun {a b u t} ha hne hu hut ht hh => by
      rcases (q05 hn a.1 b.1 a.2 hne hu).mp hh with ⟨_, h2, rfl⟩ | ⟨_, h3, rfl⟩ | ⟨_, h5, _⟩
      · dsimp only [oR] at ht; rw [if_pos h2] at ht; exact not_lt_of_gt hut ht.2
      · have n2 : 2 * a.2.val ≠ n := by clear * - hn h3; omega
        dsimp only [oR] at ht; rw [if_neg n2, if_pos (Or.inl h3)] at ht; exact not_lt_of_gt hut ht.2
      · exact ha.2 h5
  by_cases hj : p.1 = q.1
  · rcases hpm with hpos | hneg
    · apply hpq; rcases p with ⟨j, kp⟩; rcases q with ⟨jq, kq⟩
      dsimp only at hj hpos; subst hj; refine Prod.ext rfl (Fin.ext ?_)
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ (s_nz j) hpos)
      have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 : 2 * π * (kq.val : ℝ) / n = 2 * π * (kp.val : ℝ) / n + m * (2 * π) :=
        Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (by
          rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
            Complex.ofReal_mul, Complex.ofReal_ofNat]; linear_combination hm))
      have h2 : (kq.val : ℝ) - kp.val = m * n := mul_left_cancel₀
        (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (by have := congr_arg (· * (n : ℝ)) h1
            simp only [add_mul, div_mul_cancel₀ _ hnr.ne'] at this; linear_combination this)
      have hz : (kq.val : ℤ) - kp.val = m * n := by exact_mod_cast h2
      have l1 := kp.isLt; have l2 := kq.isLt
      rcases lt_trichotomy m 0 with hm1 | rfl | hm1
      · exfalso; have := Int.mul_le_mul_of_nonneg_right
          (Int.le_sub_one_of_lt hm1) (Int.natCast_nonneg n)
        clear * - hz l1 l2 this; omega
      · exact Int.ofNat.inj (sub_eq_zero.mp (by rwa [zero_mul] at hz)).symm
      · exfalso; have := Int.mul_le_mul_of_nonneg_right
          (show (1 : ℤ) ≤ m by clear * - hm1; omega) (Int.natCast_nonneg n)
        rw [one_mul] at this; clear * - hz l1 l2 this; omega
    · rw [hneg, hj] at heq
      have := (mul_eq_zero.mp (show ((tp + tq : ℝ) : ℂ) * direction q.1 p.2 = 0 by
        push_cast; linear_combination -heq)).resolve_right (q30 q.1 p.2)
      exact (add_pos p0 q0).ne' (Complex.ofReal_injective this)
  · rcases hpm with hpos | hneg
    · rcases lt_trichotomy tp tq with hlt | rfl | hgt
      · refine no_lt hqC hj (sub_pos.mpr hlt) (sub_lt_self tq p0) htq ?_
        rw [hpos] at heq ⊢; push_cast; linear_combination heq
      · exact hj (src_inj (by rw [hpos] at heq; linear_combination -heq))
      · refine no_lt hpC (Ne.symm hj) (sub_pos.mpr hgt) (sub_lt_self tp q0) htp ?_
        rw [hpos] at heq; push_cast; linear_combination -heq
    · have h1q : source p.1 + ((tp + tq : ℝ) : ℂ) * direction p.1 p.2 = source q.1 := by
        rw [hneg] at heq; push_cast; linear_combination -heq
      have h2q : source q.1 + ((tp + tq : ℝ) : ℂ) * direction q.1 q.2 = source p.1 := by
        rw [hneg]; linear_combination -h1q
      rcases (q05 hn p.1 q.1 p.2 (Ne.symm hj) (add_pos p0 q0)).mp h1q with
        ⟨ej, h2p, _⟩ | ⟨ej, _, _⟩ | ⟨_, h5, _⟩
      · rcases (q05 hn q.1 p.1 q.2 hj (add_pos p0 q0)).mp h2q with
          ⟨_, h2q2, _⟩ | ⟨ej2, _, _⟩ | ⟨_, h5, _⟩
        · rcases p with ⟨jp, kp⟩; rcases q with ⟨jq, kq⟩
          dsimp only at ej h2p h2q2 hpC hqC
          fin_cases jp <;> fin_cases jq <;> cases ej
          exacts [hqC.1 ⟨h2q2, by norm_num⟩, hqC.1 ⟨h2q2, by norm_num⟩,
            hpC.1 ⟨h2p, by norm_num⟩, hpC.1 ⟨h2p, by norm_num⟩]
        · rcases p with ⟨jp, _⟩; rcases q with ⟨jq, _⟩
          dsimp only at ej ej2; fin_cases jp <;> fin_cases jq <;> cases ej <;> cases ej2
        · exact hqC.2 h5
      · rcases (q05 hn q.1 p.1 q.2 hj (add_pos p0 q0)).mp h2q with
          ⟨ej2, _, _⟩ | ⟨ej2, _, _⟩ | ⟨_, h5, _⟩
        · rcases p with ⟨jp, _⟩; rcases q with ⟨jq, _⟩
          dsimp only at ej ej2; fin_cases jp <;> fin_cases jq <;> cases ej <;> cases ej2
        · rcases p with ⟨jp, _⟩; rcases q with ⟨jq, _⟩
          dsimp only at ej ej2; fin_cases jp <;> fin_cases jq <;> cases ej <;> cases ej2
        · exact hqC.2 h5
      · exact hpC.2 h5
private lemma liu {s₁ s₂ u₁ u₂ : ℂ} (hnp : crs2 u₁ u₂ ≠ 0) {t₁ t₁' t₂ t₂' : ℝ}
    (h : s₁ + (t₁ : ℂ) * u₁ = s₂ + (t₂ : ℂ) * u₂)
    (h' : s₁ + (t₁' : ℂ) * u₁ = s₂ + (t₂' : ℂ) * u₂) :
    t₁ = t₁' ∧ t₂ = t₂' := by
  have hd : ((t₁ - t₁' : ℝ) : ℂ) * u₁ = ((t₂ - t₂' : ℝ) : ℂ) * u₂ := by
    push_cast; linear_combination h - h'
  have hre := congr_arg Complex.re hd
  have him := congr_arg Complex.im hd
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero] at hre him
  have h1 : (t₁ - t₁') * crs2 u₁ u₂ = 0 := by simp only [crs2]; linarith [
    show (t₁ - t₁') * u₁.re * u₂.im = (t₂ - t₂') * u₂.re * u₂.im by rw [hre],
    show (t₁ - t₁') * u₁.im * u₂.re = (t₂ - t₂') * u₂.im * u₂.re by rw [him]]
  have ht1 : t₁ = t₁' := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hnp)
  have h2 : (t₂ - t₂') * crs2 u₁ u₂ = 0 := by
    rw [ht1, sub_self, zero_mul] at hre him; simp only [crs2]
    have : u₁.re * ((t₂ - t₂') * u₂.im) - u₁.im * ((t₂ - t₂') * u₂.re) = 0 := by
      rw [← him, ← hre]; ring
    linarith
  exact ⟨ht1, sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hnp)⟩
private def nW (n : ℕ) : Set ℂ := vertices n \ Set.range source
private lemma m_nsv {n : ℕ} (hn : 0 < n) (z : ℂ) :
    z ∈ nW n ↔
      ∃ p ∈ cP n, ∃ q ∈ cP n, p ≠ q ∧
        z ∈ trace p.1 p.2 \ Set.range source ∧ z ∈ trace q.1 q.2 \ Set.range source := by
  simp only [nW, vertices, Set.union_sdiff_left, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨i, j, k, l, hzi, hzj, hnp⟩, hns⟩
    obtain ⟨p, hp, htp, hcp⟩ := q08 hn i k
    obtain ⟨q, hq, htq, hcq⟩ := q08 hn j l
    have hpq : p ≠ q := by
      rintro rfl
      apply hnp
      set w := direction p.1 p.2
      have hw : w.re ^ 2 + w.im ^ 2 = 1 := by
        have : ‖w‖ ^ 2 = 1 := by rw [d_nm]; norm_num only
        rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith
      simp only [crs2] at hcp hcq
      have : (w.re ^ 2 + w.im ^ 2) *
          ((direction i k).re * (direction j l).im - (direction i k).im * (direction j l).re) =
          0 := by
        linear_combination
          ((direction j l).re * w.re + (direction j l).im * w.im) * hcp -
          ((direction i k).re * w.re + (direction i k).im * w.im) * hcq
      rw [hw, one_mul] at this; exact this
    exact ⟨p, hp, q, hq, hpq, ⟨htp ▸ hzi, hns⟩, ⟨htq ▸ hzj, hns⟩⟩
  · rintro ⟨p, hp, q, hq, hpq, hzp, hzq⟩; exact ⟨⟨p.1, q.1, p.2, q.2, hzp.1, hzq.1,
      coinp hn hp hq hpq hzp hzq⟩, hzp.2⟩
private lemma q04 (n : ℕ) (hn : 0 < n) : (nW n).Finite := by
  let pairs := ((cP n) ×ˢ (cP n)).filter fun pq => pq.1 ≠ pq.2
  have hpick : ∀ pq : Fin 4 × Fin n × (Fin 4 × Fin n), True := fun _ => trivial
  let f : (Fin 4 × Fin n) × (Fin 4 × Fin n) → Set ℂ := fun pq =>
    (trace pq.1.1 pq.1.2 \ Set.range source) ∩ (trace pq.2.1 pq.2.2 \ Set.range source)
  have hsub : nW n ⊆ ⋃ pq ∈ (pairs : Set _), f pq := by
    intro z hz
    obtain ⟨p, hp, q, hq, hpq, hzp, hzq⟩ := (m_nsv hn z).mp hz
    exact Set.mem_biUnion (x :=
      (p, q)) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩) ⟨hzp, hzq⟩
  refine Set.Finite.subset (pairs.finite_toSet.biUnion fun pq hpq => ?_) hsub
  have hne : pq.1 ≠ pq.2 := (Finset.mem_filter.mp hpq).2
  have hp1 : pq.1 ∈ cP n := (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1
  have hp2 : pq.2 ∈ cP n := (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).2
  refine Set.Subsingleton.finite fun z₁ hz₁ z₂ hz₂ => ?_
  have hnp := coinp hn hp1 hp2 hne hz₁.1 hz₁.2
  have h1a := hz₁.1; have h1b := hz₁.2; have h2a := hz₂.1; have h2b := hz₂.2
  rw [tds hn] at h1a h1b h2a h2b
  rcases h1a with ⟨t₁, _, rfl⟩; rcases h1b with ⟨s₁, _, he₁⟩
  rcases h2a with ⟨t₂, _, rfl⟩; rcases h2b with ⟨s₂, _, he₂⟩
  rw [(liu hnp he₁.symm he₂.symm).1]
private lemma icT {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) :
    IsClosed (trace j k) := by
  rw [tr_im hn j k]
  let φ : ℝ → ℂ := fun t => source j + (t : ℂ) * direction j k
  have hiso : Isometry φ := by
    intro a b; simp only [φ, edist_dist, dist_eq_norm,
      show source j + ↑a * direction j k - (source j + ↑b * direction j k) =
        ((a - b : ℝ) : ℂ) * direction j k by push_cast; ring,
      norm_mul, d_nm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hcl : IsClosed (cR n k.val) := by
    simp only [cR]
    split_ifs <;> [exact isClosed_Icc; exact isClosed_Icc; exact isClosed_Ici]
  exact hiso.isClosedEmbedding.isClosedMap _ hcl
private lemma q16 : ∀ (d : ℕ) (a b : ℝ) (F : Finset ℝ),
    a < b → F.card = d → (∀ x ∈ F, a < x ∧ x < b) →
    ∃ S : Finset (Set ℝ), S.card = d + 1 ∧
      (∀ I ∈ S, I.Nonempty ∧ IsPreconnected I ∧ IsOpen I ∧ Bornology.IsBounded I) ∧
      (S : Set (Set ℝ)).PairwiseDisjoint id ∧
      ⋃ I ∈ S, I = Set.Ioo a b \ (F : Set ℝ)
  | 0, a, b, F, hab, hcard, _ => by
      have hF : F = ∅ := Finset.card_eq_zero.mp hcard
      subst hF; refine ⟨{Set.Ioo a b}, by simp, ?_, by simp, by simp⟩
      intro I hI; rw [Finset.mem_singleton.mp hI]
      exact ⟨⟨(a + b) / 2, by linarith, by linarith⟩, isPreconnected_Ioo, isOpen_Ioo,
        Metric.isBounded_Ioo a b⟩
  | d + 1, a, b, F, hab, hcard, hF => by
      have hne : F.Nonempty := Finset.card_pos.mp (by omega)
      let m := F.max' hne
      have hmF : m ∈ F := F.max'_mem hne
      obtain ⟨ham, hmb⟩ := hF m hmF
      let F' := F.erase m
      have hcard' : F'.card = d := by rw [Finset.card_erase_of_mem hmF]; omega
      have hF' : ∀ x ∈ F', a < x ∧ x < m := by
        intro x hx
        have hxF : x ∈ F := Finset.mem_of_mem_erase hx
        have hxne : x ≠ m := Finset.ne_of_mem_erase hx
        exact ⟨(hF x hxF).1, lt_of_le_of_ne (F.le_max' x hxF) hxne⟩
      obtain ⟨S', hSc', hpr', hdisj', hunion'⟩ :=
        q16 d a m F' ham hcard' hF'
      have hnm' : Set.Ioo m b ∉ S' := by
        intro hmem
        have hsub : Set.Ioo m b ⊆ Set.Ioo a m \ (F' : Set ℝ) := by
          rw [← hunion']; exact fun x hx => Set.mem_biUnion hmem hx
        have hmid : (m + b) / 2 ∈ Set.Ioo m b := ⟨by linarith, by linarith⟩
        have := (hsub hmid).1.2; linarith
      refine ⟨insert (Set.Ioo m b) S', by rw [Finset.card_insert_of_notMem hnm', hSc'],
        ?_, ?_, ?_⟩
      · intro I hI
        rcases Finset.mem_insert.mp hI with rfl|hI'
        · exact ⟨⟨(m + b) / 2, by linarith, by linarith⟩, isPreconnected_Ioo, isOpen_Ioo,
            Metric.isBounded_Ioo m b⟩
        · exact hpr' I hI'
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hnm']
        refine ⟨hdisj', fun J hJ => Set.disjoint_left.mpr fun x hx1 hx2 => ?_⟩
        have hxJ : x ∈ Set.Ioo a m \ (F' : Set ℝ) := by
          rw [← hunion']; exact Set.mem_biUnion hJ hx2
        linarith [hx1.1, hxJ.1.2]
      · ext x
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, hunion', Set.mem_union,
          Set.mem_sdiff, Set.mem_Ioo, Finset.mem_coe, F', Finset.mem_erase]
        constructor
        · rintro (⟨hmx, hxb⟩ | ⟨⟨hax, hxm⟩, hxF'⟩)
          · refine ⟨⟨by linarith, hxb⟩, fun hxF => ?_⟩
            linarith [F.le_max' x hxF]
          · exact ⟨⟨hax, by linarith⟩, fun hxF => hxF' ⟨by linarith, hxF⟩⟩
        · rintro ⟨⟨hax, hxb⟩, hxF⟩
          rcases lt_trichotomy x m with hlt|rfl|hgt
          · exact Or.inr ⟨⟨hax, hlt⟩, fun h => hxF h.2⟩
          · exact absurd hmF hxF
          · exact Or.inl ⟨hgt, hxb⟩
private lemma split_Ioi_finite (d : ℕ) (a : ℝ) (F : Finset ℝ)
    (hcard : F.card = d) (hF : ∀ x ∈ F, a < x) :
    ∃ (S : Finset (Set ℝ)) (U : Set ℝ), S.card = d + 1 ∧ U ∈ S ∧ ¬ Bornology.IsBounded U ∧
      (∀ I ∈ S, I ≠ U → Bornology.IsBounded I) ∧
      (∀ I ∈ S, I.Nonempty ∧ IsPreconnected I ∧ IsOpen I) ∧
      (S : Set (Set ℝ)).PairwiseDisjoint id ∧
      ⋃ I ∈ S, I = Set.Ioi a \ (F : Set ℝ) := by
  have iunb : ∀ r : ℝ, ¬ Bornology.IsBounded (Set.Ioi r) := fun r hr => by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hr
    have h0 : 0 ≤ max C 0 := le_max_right C 0
    have h1 := @hC (r + 1) (Set.mem_Ioi.mpr (lt_add_one r)) (r + 2 + max C 0)
      (Set.mem_Ioi.mpr (by linarith only [h0]))
    rw [Real.dist_eq, abs_of_nonpos (by linarith only [h0])] at h1
    linarith only [h1, le_max_left C 0]
  cases d with
  | zero =>
      obtain rfl := Finset.card_eq_zero.mp hcard
      refine ⟨{Set.Ioi a}, Set.Ioi a, Finset.card_singleton _, Finset.mem_singleton_self _,
        iunb a, fun I hI hne => absurd (Finset.mem_singleton.mp hI) hne, ?_,
        by simp only [Finset.coe_singleton, Set.pairwiseDisjoint_singleton],
        by simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Finset.coe_empty,
          Set.sdiff_empty]⟩
      intro I hI; rw [Finset.mem_singleton.mp hI]
      exact ⟨⟨a + 1, Set.mem_Ioi.mpr (lt_add_one a)⟩, isPreconnected_Ioi, isOpen_Ioi⟩
  | succ d' =>
      have hne : F.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos d')
      let m := F.max' hne
      have hmF : m ∈ F := F.max'_mem hne
      have ham : a < m := hF m hmF
      let F' := F.erase m
      have hcard' : F'.card = d' := by
        have hc := Finset.card_erase_of_mem hmF; dsimp only [F']; clear * - hc hcard; omega
      have hF' : ∀ x ∈ F', a < x ∧ x < m := fun x hx =>
        ⟨hF x (Finset.mem_of_mem_erase hx),
          lt_of_le_of_ne (F.le_max' x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)⟩
      obtain ⟨S', hSc', hpr', hdisj', hunion'⟩ := q16 d' a m F' ham hcard' hF'
      have hunb : ¬ Bornology.IsBounded (Set.Ioi m) := iunb m
      have hnm' : Set.Ioi m ∉ S' := fun hmem => hunb (hpr' _ hmem).2.2.2
      refine ⟨insert (Set.Ioi m) S', Set.Ioi m,
        by rw [Finset.card_insert_of_notMem hnm', hSc'],
        Finset.mem_insert_self _ _, hunb,
        fun I hI hne' => (hpr' I (Finset.mem_of_mem_insert_of_ne hI hne')).2.2.2,
        ?_, ?_, ?_⟩
      · intro I hI
        rcases Finset.mem_insert.mp hI with rfl|hI'
        · exact ⟨⟨m + 1, Set.mem_Ioi.mpr (lt_add_one m)⟩, isPreconnected_Ioi, isOpen_Ioi⟩
        · exact ⟨(hpr' I hI').1, (hpr' I hI').2.1, (hpr' I hI').2.2.1⟩
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert_of_notMem hnm']
        refine ⟨hdisj', fun J hJ => Set.disjoint_left.mpr fun x hx1 hx2 => ?_⟩
        have hxJ : x ∈ Set.Ioo a m \ (F' : Set ℝ) := by
          rw [← hunion']; exact Set.mem_biUnion hJ hx2
        have hmx : m < x := hx1
        linarith [hxJ.1.2]
      · ext x
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, hunion', Set.mem_union,
          Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioo, Finset.mem_coe, F', Finset.mem_erase]
        constructor
        · rintro (hmx | ⟨⟨hax, hxm⟩, hxF'⟩)
          · exact ⟨by linarith, fun hxF => by linarith [F.le_max' x hxF]⟩
          · exact ⟨hax, fun hxF => hxF' ⟨by linarith, hxF⟩⟩
        · rintro ⟨hax, hxF⟩
          rcases lt_trichotomy x m with hlt|rfl|hgt
          · exact Or.inr ⟨⟨hax, hlt⟩, fun h => hxF h.2⟩
          · exact absurd hmF hxF
          · exact Or.inl hgt
private noncomputable def vF (n : ℕ) (hn : 0 < n) : Finset ℂ :=
  (q04 n hn).toFinset
open scoped Classical in
private noncomputable def mult (n : ℕ) (z : ℂ) : ℕ :=
  ((cP n).filter fun p => z ∈ trace p.1 p.2 \ Set.range source).card
open scoped Classical in
private lemma ev_dc {n : ℕ} (hn : 0 < n) :
    (rayEdges n).ncard = (cP n).card + ∑ z ∈ vF n hn, mult n z ∧
    unboundedEdgeCount n = (uP n).card ∧
    edgeCount n = (cP n).card + (uP n).card +
      ∑ z ∈ vF n hn, mult n z ∧
    (vertices n).ncard = 4 + (vF n hn).card := by
  let s : Set ℂ := drawing n \ vertices n
  let φ : Fin 4 × Fin n → ℝ → ℂ := fun p t => source p.1 + (t : ℂ) * direction p.1 p.2
  have hiso : ∀ p : Fin 4 × Fin n, Isometry (φ p) := fun p a b => by
    simp only [φ, edist_dist, dist_eq_norm,
      show source p.1 + ↑a * direction p.1 p.2 - (source p.1 + ↑b * direction p.1 p.2) =
        ((a - b : ℝ) : ℂ) * direction p.1 p.2 by push_cast; ring,
      norm_mul, d_nm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  let Vp : Fin 4 × Fin n → Finset ℂ := fun p =>
    (vF n hn).filter fun z => z ∈ trace p.1 p.2 \ Set.range source
  have hpiece_split : ∀ p ∈ cP n,
      ∃ Sp : Finset (Set ℂ),
        Sp.card = (Vp p).card + 1 ∧
        (Sp.filter fun C => ¬ Bornology.IsBounded C).card =
          (if IsUnbP n p then 1 else 0) ∧
        (∀ C ∈ Sp, C.Nonempty ∧ IsPreconnected C ∧ C ⊆ s ∧
          ∃ K : Set ℂ, IsClosed K ∧ s \ C = s ∩ K) ∧
        (Sp : Set (Set ℂ)).PairwiseDisjoint id ∧
        ⋃ C ∈ Sp, C = trace p.1 p.2 \ vertices n := by
    intro p hp
    have hinj : Function.Injective (φ p) := (hiso p).injective
    let Fset : Set ℝ := {t ∈ oR n p.2.val | φ p t ∈ nW n}
    have hFbij : Set.BijOn (φ p) Fset (Vp p : Set ℂ) := by
      refine ⟨fun t ht => ?_, fun _ _ _ _ h => hinj h, fun z hz => ?_⟩
      · simp only [Vp, Finset.coe_filter, Set.mem_ofPred_eq, vF, Set.Finite.mem_toFinset]
        exact ⟨ht.2, by rw [tds hn]; exact ⟨t, ht.1, rfl⟩⟩
      · simp only [Vp, Finset.coe_filter, Set.mem_ofPred_eq, vF,
          Set.Finite.mem_toFinset] at hz
        have hz2 := hz.2; rw [tds hn] at hz2
        rcases hz2 with ⟨t, ht, rfl⟩
        exact ⟨t, ⟨ht, hz.1⟩, rfl⟩
    have hFfin : Fset.Finite :=
      Set.Finite.of_finite_image (by rw [hFbij.image_eq]; exact (Vp p).finite_toSet)
        (fun _ _ _ _ h => hinj h)
    let F : Finset ℝ := hFfin.toFinset
    have hFcard : F.card = (Vp p).card := by
      have hb : Set.BijOn (φ p) (F : Set ℝ) (Vp p : Set ℂ) := by
        simpa [F] using hFbij
      exact Finset.card_bij (fun t ht => φ p t) (fun t ht => hb.mapsTo ht)
        (fun _ _ _ _ h => hinj h) (fun z hz => by
          obtain ⟨t, ht, rfl⟩ := hb.surjOn hz; exact ⟨t, ht, rfl⟩)
    have htr_diff : trace p.1 p.2 \ vertices n = φ p '' (oR n p.2.val \ (F : Set ℝ)) := by
      have hv : trace p.1 p.2 \ vertices n =
          (trace p.1 p.2 \ Set.range source) \ nW n := by
        ext z; simp only [nW, vertices, Set.mem_sdiff, Set.mem_union]; tauto
      rw [hv, tds hn]
      ext z; simp only [Set.mem_sdiff, Set.mem_image, Finset.mem_coe, F, Set.Finite.mem_toFinset,
        Fset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hnv⟩; exact ⟨t, ⟨ht, fun h => hnv h.2⟩, rfl⟩
      · rintro ⟨t, ⟨ht, hnt⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, fun hv' => hnt ⟨ht, hv'⟩⟩
    have hlcl : ∀ I : Set ℝ, IsOpen I → I ⊆ oR n p.2.val \ (F : Set ℝ) →
        φ p '' I ⊆ s ∧ ∃ K : Set ℂ, IsClosed K ∧ s \ φ p '' I = s ∩ K := by
      intro I hIopen hIsub
      have hsub_tr : φ p '' I ⊆ trace p.1 p.2 \ vertices n := by
        rw [htr_diff]; exact Set.image_mono hIsub
      have hsub_s : φ p '' I ⊆ s := fun z hz =>
        ⟨by rw [drw_cu hn]; exact Set.mem_biUnion hp (hsub_tr hz).1,
         (hsub_tr hz).2⟩
      refine ⟨hsub_s, ?_⟩
      let Kp : Set ℂ := φ p '' (cR n p.2.val \ I)
      let K : Set ℂ := Kp ∪ ⋃ q ∈ (cP n).erase p, trace q.1 q.2
      have hKcl : IsClosed K := by
        refine IsClosed.union ?_ ?_
        · have hcp : IsClosed (cR n p.2.val) := by
            simp only [cR]
            split_ifs <;> [exact isClosed_Icc; exact isClosed_Icc; exact isClosed_Ici]
          exact (hiso p).isClosedEmbedding.isClosedMap _ (hcp.sdiff hIopen)
        · exact ((cP n).erase p).finite_toSet.isClosed_biUnion fun q _ =>
            icT hn q.1 q.2
      refine ⟨K, hKcl, ?_⟩
      ext z; simp only [Set.mem_sdiff, Set.mem_inter_iff]
      constructor
      · rintro ⟨hzs, hnz⟩; refine ⟨hzs, ?_⟩
        have hzd := hzs.1; rw [drw_cu hn] at hzd
        simp only [Set.mem_iUnion] at hzd
        rcases hzd with ⟨q, hq, hzq⟩
        by_cases hqp : q = p
        · subst hqp; left
          rw [tr_im hn] at hzq
          rcases hzq with ⟨t, ht, rfl⟩
          exact ⟨t, ⟨ht, fun htI => hnz ⟨t, htI, rfl⟩⟩, rfl⟩
        · right; exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hqp, hq⟩) hzq
      · rintro ⟨hzs, hzK⟩; refine ⟨hzs, fun hzI => ?_⟩
        rcases hzK with ⟨t, ⟨_, hntI⟩, htz⟩|hzq
        · rcases hzI with ⟨t', ht'I, ht'z⟩
          exact hntI (hinj (htz.trans ht'z.symm) ▸ ht'I)
        · simp only [Set.mem_iUnion] at hzq
          rcases hzq with ⟨q, hqe, hzq⟩
          have hqp : q ≠ p := (Finset.mem_erase.mp hqe).1
          have hq : q ∈ cP n := (Finset.mem_erase.mp hqe).2
          have hns : z ∉ Set.range source := fun hs => hzs.2 (Or.inl hs)
          have hzp : z ∈ trace p.1 p.2 \ Set.range source := ⟨(hsub_tr hzI).1, hns⟩
          have hv : z ∈ nW n :=
            (m_nsv hn z).mpr ⟨p, hp, q, hq, hqp.symm, hzp, ⟨hzq, hns⟩⟩
          exact hzs.2 hv.1
    have hbdd_iff : ∀ I : Set ℝ, Bornology.IsBounded (φ p '' I) ↔ Bornology.IsBounded I := by
      intro I; simp only [Metric.isBounded_iff, Set.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂, (hiso p).dist_eq]
    have hmap_finset : ∀ (S₀ : Finset (Set ℝ)),
        (∀ I ∈ S₀, I.Nonempty) →
        (S₀ : Set (Set ℝ)).PairwiseDisjoint id →
        (S₀.image fun I => φ p '' I).card = S₀.card := by
      intro S₀ hne₀ hdj₀; refine Finset.card_image_of_injOn fun I hI J hJ hIJ => ?_
      exact Set.image_injective.mpr hinj hIJ
    have h2or35 : IsUnbP n p ↔
        ¬ (2 * p.2.val = n) ∧ ¬ (8 * p.2.val = 3 * n ∨ 8 * p.2.val = 5 * n) := by
      simp only [IsUnbP]; tauto
    by_cases hunb : IsUnbP n p
    · obtain ⟨hn2, hn35⟩ := h2or35.mp hunb
      have hop : oR n p.2.val = Set.Ioi 0 := by simp only [oR, if_neg hn2, if_neg hn35]
      have hFpos : ∀ x ∈ F, 0 < x := fun x hx => by
        have := ((Set.Finite.mem_toFinset hFfin).mp hx).1; rwa [hop] at this
      obtain ⟨S₀, U, hSc₀, hUS₀, hUunb, hbdd₀, hpr₀, hdj₀, hun₀⟩ :=
        split_Ioi_finite (Vp p).card 0 F hFcard hFpos
      let Sp := S₀.image fun I => φ p '' I
      refine ⟨Sp, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmap_finset S₀ (fun I hI => (hpr₀ I hI).1) hdj₀, hSc₀]
      · rw [if_pos hunb]
        have hfilt : (Sp.filter fun C => ¬ Bornology.IsBounded C) = {φ p '' U} := by
          ext C; simp only [Sp, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨I, hI, rfl⟩, hnb⟩; rw [hbdd_iff] at hnb
            by_cases hIU : I = U
            · rw [hIU]
            · exact absurd (hbdd₀ I hI hIU) hnb
          · rintro rfl; exact ⟨⟨U, hUS₀, rfl⟩, mt (hbdd_iff U).mp hUunb⟩
        rw [hfilt, Finset.card_singleton]
      · intro C hC
        obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hC
        have hIsub : I ⊆ oR n p.2.val \ (F : Set ℝ) := by
          rw [hop, ← hun₀]; exact fun x hx => Set.mem_biUnion hI hx
        exact ⟨(hpr₀ I hI).1.image _, (hpr₀ I hI).2.1.image _ (hiso p).continuous.continuousOn,
          (hlcl I (hpr₀ I hI).2.2 hIsub).1, (hlcl I (hpr₀ I hI).2.2 hIsub).2⟩
      · intro C₁ hC₁ C₂ hC₂ hne
        obtain ⟨I₁, hI₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
        obtain ⟨I₂, hI₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
        have hI12 : I₁ ≠ I₂ := fun h => hne (h ▸ rfl)
        exact Set.disjoint_image_of_injective hinj (hdj₀ hI₁ hI₂ hI12)
      · rw [htr_diff, hop, ← hun₀, Set.image_iUnion₂]
        simp only [Sp, Finset.set_biUnion_finset_image]
    · obtain ⟨B, hBpos, hop⟩ : ∃ B : ℝ, 0 < B ∧ oR n p.2.val = Set.Ioo 0 B := by
        by_cases h2 : 2 * p.2.val = n
        · exact ⟨2, by norm_num only, by simp only [oR, if_pos h2]⟩
        · have h35 : 8 * p.2.val = 3 * n ∨ 8 * p.2.val = 5 * n := by
            by_contra hn35; exact hunb (h2or35.mpr ⟨h2, hn35⟩)
          exact ⟨√2, s2p, by
            simp only [oR, if_neg h2, if_pos h35]⟩
      have hFmem : ∀ x ∈ F, 0 < x ∧ x < B := fun x hx => by
        have := ((Set.Finite.mem_toFinset hFfin).mp hx).1; rwa [hop] at this
      obtain ⟨S₀, hSc₀, hpr₀, hdj₀, hun₀⟩ :=
        q16 (Vp p).card 0 B F hBpos hFcard hFmem
      let Sp := S₀.image fun I => φ p '' I
      refine ⟨Sp, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmap_finset S₀ (fun I hI => (hpr₀ I hI).1) hdj₀, hSc₀]
      · rw [if_neg hunb, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro C hC
        obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hC
        exact not_not.mpr ((hbdd_iff I).mpr (hpr₀ I hI).2.2.2)
      · intro C hC
        obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hC
        have hIsub : I ⊆ oR n p.2.val \ (F : Set ℝ) := by
          rw [hop, ← hun₀]; exact fun x hx => Set.mem_biUnion hI hx
        exact ⟨(hpr₀ I hI).1.image _, (hpr₀ I hI).2.1.image _ (hiso p).continuous.continuousOn,
          (hlcl I (hpr₀ I hI).2.2.1 hIsub).1,
          (hlcl I (hpr₀ I hI).2.2.1 hIsub).2⟩
      · intro C₁ hC₁ C₂ hC₂ hne
        obtain ⟨I₁, hI₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
        obtain ⟨I₂, hI₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
        exact Set.disjoint_image_of_injective hinj (hdj₀ hI₁ hI₂ fun h => hne (h ▸ rfl))
      · rw [htr_diff, hop, ← hun₀, Set.image_iUnion₂]
        simp only [Sp, Finset.set_biUnion_finset_image]
  choose Sp hSp_card hSp_unb hSp_pr hSp_dj hSp_un using fun p (hp : p ∈ cP n) =>
    hpiece_split p hp
  have htr_disj : ∀ p (hp : p ∈ cP n) q (hq : q ∈ cP n), p ≠ q →
      Disjoint (trace p.1 p.2 \ vertices n) (trace q.1 p.2 ∩ ∅ ∪ (trace q.1 q.2 \ vertices n)) := by
    intro p hp q hq hpq; simp only [Set.inter_empty, Set.empty_union]
    refine Set.disjoint_left.mpr fun z hzp hzq => hzp.2 ?_
    have hns : z ∉ Set.range source := fun hs => hzp.2 (Or.inl hs)
    exact ((m_nsv hn z).mpr
      ⟨p, hp, q, hq, hpq, ⟨hzp.1, hns⟩, ⟨hzq.1, hns⟩⟩).1
  let AllE : Finset (Set ℂ) := (cP n).attach.biUnion fun ⟨p, hp⟩ => Sp p hp
  have hSp_pw_disj : ∀ (a b : {p // p ∈ cP n}), a ≠ b →
      Disjoint (Sp a.1 a.2) (Sp b.1 b.2) := by
    intro ⟨p, hp⟩ ⟨q, hq⟩ hab
    have hpq : p ≠ q := fun h => hab (Subtype.ext h)
    refine Finset.disjoint_left.mpr fun C hCp hCq => ?_
    obtain ⟨z, hz⟩ := (hSp_pr p hp C hCp).1
    have hzp : z ∈ trace p.1 p.2 \ vertices n := by
      rw [← hSp_un p hp]; exact Set.mem_biUnion hCp hz
    have hzq : z ∈ trace q.1 q.2 \ vertices n := by
      rw [← hSp_un q hq]; exact Set.mem_biUnion hCq hz
    exact Set.disjoint_left.mp (by simpa using htr_disj p hp q hq hpq) hzp hzq
  have hcomp_eq : ∀ p (hp : p ∈ cP n) C, C ∈ Sp p hp → ∀ z ∈ C,
      connectedComponentIn s z = C := by
    intro p hp C hC z hz
    obtain ⟨_, hCpre, hCs, K, hKcl, hsK⟩ := hSp_pr p hp C hC
    have hle : C ⊆ connectedComponentIn s z := hCpre.subset_connectedComponentIn hz hCs
    refine Set.Subset.antisymm ?_ hle
    let W := connectedComponentIn s z
    have hWpre : IsPreconnected W := isPreconnected_connectedComponentIn
    have hWs : W ⊆ s := connectedComponentIn_subset s z
    have hU1_open : IsOpen Kᶜ := hKcl.isOpen_compl
    have hWC : W ∩ Kᶜ = W ∩ C := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_compl_iff]
      refine ⟨fun ⟨hw, hnw⟩ => ⟨hw, by
        by_contra hnc
        have : w ∈ s ∩ K := hsK ▸ ⟨hWs hw, hnc⟩
        exact hnw this.2⟩, fun ⟨hw, hwc⟩ => ⟨hw, fun hwk => by
          have : w ∈ s \ C := hsK.symm ▸ ⟨hWs hw, hwk⟩
          exact this.2 hwc⟩⟩
    have hother_open : ∃ U₂ : Set ℂ, IsOpen U₂ ∧ s \ C = s ∩ U₂ := by
      have hall_open : ∀ D ∈ AllE, ∃ UD : Set ℂ, IsOpen UD ∧ D = s ∩ UD := by
        intro D hD
        obtain ⟨⟨q, hq⟩, _, hDq⟩ := Finset.mem_biUnion.mp hD
        obtain ⟨_, _, hDs, KD, hKD, hsKD⟩ := hSp_pr q hq D hDq
        refine ⟨KDᶜ, hKD.isOpen_compl, ?_⟩
        ext w; simp only [Set.mem_inter_iff, Set.mem_compl_iff]
        exact ⟨fun hw => ⟨hDs hw, fun hwk => (Set.ext_iff.mp hsKD.symm w |>.mp ⟨hDs hw, hwk⟩).2 hw⟩,
          fun ⟨hws, hnw⟩ => by
            by_contra hnd; exact hnw (Set.ext_iff.mp hsKD w |>.mp ⟨hws, hnd⟩).2⟩
      choose UD hUDo hUDeq using fun D (hD : D ∈ AllE) => hall_open D hD
      refine ⟨⋃ D ∈ (AllE.erase C).attach, UD D.1 (Finset.mem_of_mem_erase D.2),
        isOpen_biUnion fun D _ => hUDo D.1 _, ?_⟩
      ext w; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion]
      constructor
      · rintro ⟨hws, hnwC⟩; refine ⟨hws, ?_⟩
        have hwd := hws.1; rw [drw_cu hn] at hwd
        simp only [Set.mem_iUnion] at hwd
        rcases hwd with ⟨q, hq, hwq⟩
        have hwtr : w ∈ trace q.1 q.2 \ vertices n := ⟨hwq, hws.2⟩
        rw [← hSp_un q hq] at hwtr; simp only [Set.mem_iUnion] at hwtr
        rcases hwtr with ⟨D, hDq, hwD⟩
        have hDA : D ∈ AllE := Finset.mem_biUnion.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, hDq⟩
        have hDC : D ≠ C := fun h => hnwC (h ▸ hwD)
        have hDe : D ∈ AllE.erase C := Finset.mem_erase.mpr ⟨hDC, hDA⟩
        exact ⟨⟨D, hDe⟩, Finset.mem_attach _ _, ((hUDeq D hDA).subset hwD).2⟩
      · rintro ⟨hws, ⟨D, hDe⟩, _, hwU⟩
        have hDA : D ∈ AllE := Finset.mem_of_mem_erase hDe
        have hDC : D ≠ C := (Finset.mem_erase.mp hDe).1
        have hwD : w ∈ D := (hUDeq D hDA).symm ▸ ⟨hws, hwU⟩
        refine ⟨hws, fun hwC => ?_⟩
        obtain ⟨⟨q, hq⟩, _, hDq⟩ := Finset.mem_biUnion.mp hDA
        by_cases hqp : q = p
        · subst hqp; exact Set.disjoint_left.mp (hSp_dj q hq hDq hC hDC) hwD hwC
        · have hwp : w ∈ trace p.1 p.2 \ vertices n := by
            rw [← hSp_un p hp]; exact Set.mem_biUnion hC hwC
          have hwq : w ∈ trace q.1 q.2 \ vertices n := by
            rw [← hSp_un q hq]; exact Set.mem_biUnion hDq hwD
          exact Set.disjoint_left.mp (by simpa using htr_disj q hq p hp hqp) hwq hwp
    obtain ⟨U₂, hU₂o, hsU₂⟩ := hother_open
    intro w hwW
    by_contra hnwC
    have hwU₂ : w ∈ U₂ := (Set.ext_iff.mp hsU₂ w |>.mp ⟨hWs hwW, hnwC⟩).2
    have hcov : W ⊆ Kᶜ ∪ U₂ := fun u hu => by
      by_cases huC : u ∈ C
      · left; exact (Set.ext_iff.mp hWC.symm u |>.mp ⟨hu, huC⟩).2
      · right; exact (Set.ext_iff.mp hsU₂ u |>.mp ⟨hWs hu, huC⟩).2
    have h1ne : (W ∩ Kᶜ).Nonempty := ⟨z, Set.ext_iff.mp hWC.symm z |>.mp ⟨hle hz, hz⟩⟩
    have h2ne : (W ∩ U₂).Nonempty := ⟨w, hwW, hwU₂⟩
    obtain ⟨u, huW, huK, huU⟩ := hWpre _ _ hKcl.isOpen_compl hU₂o hcov h1ne h2ne
    have huC : u ∈ C := (Set.ext_iff.mp hWC u |>.mp ⟨huW, huK⟩).2
    have hunC : u ∉ C := (Set.ext_iff.mp hsU₂.symm u |>.mp ⟨hWs huW, huU⟩).2
    exact hunC huC
  have hrye : rayEdges n = (AllE : Set (Set ℂ)) := by
    ext C; simp only [rayEdges, Set.mem_image, Finset.mem_coe, AllE, Finset.mem_biUnion,
      Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨z, hzs, rfl⟩
      have hzd := hzs.1; rw [drw_cu hn] at hzd
      simp only [Set.mem_iUnion] at hzd
      rcases hzd with ⟨p, hp, hzp⟩
      have hztr : z ∈ trace p.1 p.2 \ vertices n := ⟨hzp, hzs.2⟩
      rw [← hSp_un p hp] at hztr; simp only [Set.mem_iUnion] at hztr
      rcases hztr with ⟨D, hDp, hzD⟩
      refine ⟨p, hp, ?_⟩; rw [hcomp_eq p hp D hDp z hzD]; exact hDp
    · rintro ⟨p, hp, hCp⟩
      obtain ⟨z, hz⟩ := (hSp_pr p hp C hCp).1
      exact ⟨z, (hSp_pr p hp C hCp).2.2.1 hz, hcomp_eq p hp C hCp z hz⟩
  have hAEc : AllE.card = (cP n).card + ∑ z ∈ vF n hn, mult n z := by
    simp only [AllE]; rw [Finset.card_biUnion (fun a _ b _ hab => hSp_pw_disj a b hab)]
    have h1 : ∑ x ∈ (cP n).attach, (Sp x.1 x.2).card =
        ∑ p ∈ cP n, ((Vp p).card + 1) := by
      conv_rhs => rw [← Finset.sum_attach (cP n) (fun p => (Vp p).card + 1)]
      exact Finset.sum_congr rfl fun x _ => hSp_card x.1 x.2
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, add_comm]
    congr 1
    simp only [Vp, mult, Finset.card_filter]; exact Finset.sum_comm
  have hunb_eq : unboundedEdgeCount n = (uP n).card := by
    have hset : {e ∈ rayEdges n | ¬ Bornology.IsBounded e} =
        ((AllE.filter fun C => ¬ Bornology.IsBounded C) : Set (Set ℂ)) := by
      ext C; simp [hrye]
    rw [unboundedEdgeCount, hset, Set.ncard_coe_finset]; simp only [AllE, Finset.filter_biUnion]
    rw [Finset.card_biUnion (fun a _ b _ hab =>
      Finset.disjoint_filter_filter (hSp_pw_disj a b hab))]
    have h1 : ∑ x ∈ (cP n).attach,
          ((Sp x.1 x.2).filter fun C => ¬ Bornology.IsBounded C).card =
        ∑ p ∈ cP n, (if IsUnbP n p then 1 else 0) := by
      conv_rhs => rw [← Finset.sum_attach (cP n) (fun p => if IsUnbP n p then 1
        else 0)]
      exact Finset.sum_congr rfl fun x _ => hSp_unb x.1 x.2
    rw [h1, ← Finset.card_filter]; rfl
  have hrnc : (rayEdges n).ncard = AllE.card := by
    rw [hrye, Set.ncard_coe_finset]
  have hedge_eq : edgeCount n = AllE.card + unboundedEdgeCount n := by
    simp only [edgeCount]
    set sides := {e ∈ rayEdges n | ¬ Bornology.IsBounded e}
    have hrfin : (rayEdges n).Finite := by rw [hrye]; exact AllE.finite_toSet
    have hsfin : sides.Finite := hrfin.subset fun _ h => h.1
    have hdj : Disjoint (Sum.inl '' rayEdges n : Set (Set ℂ ⊕ Set ℂ)) (Sum.inr '' sides) :=
      Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ => by cases h1; cases h2
    rw [Set.ncard_union_eq hdj (hrfin.image _) (hsfin.image _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, hrnc]; rfl
  have hvert_eq : (vertices n).ncard = 4 + (vF n hn).card := by
    have hun : vertices n = Set.range source ∪ (vF n hn : Set ℂ) := by
      ext z; simp only [vF, Set.Finite.coe_toFinset, nW, Set.union_sdiff_self,
        Set.union_eq_right.mpr (show Set.range source ⊆ vertices n from Set.subset_union_left)]
    have hdj : Disjoint (Set.range source) (vF n hn : Set ℂ) := by
      simp only [vF, Set.Finite.coe_toFinset, nW]; exact disjoint_sdiff_self_right
    have hsrc : (Set.range source).ncard = 4 := by
      rw [Set.ncard_range_of_injective src_inj, Nat.card_fin]
    rw [hun, Set.ncard_union_eq hdj (Set.finite_range _) (vF n hn).finite_toSet,
      hsrc, Set.ncard_coe_finset]
  exact ⟨hrnc.trans hAEc, hunb_eq,
    by rw [hedge_eq, hAEc, hunb_eq]; ring, hvert_eq⟩

/-! ## Section 3. Multiplicity double-counting and exact pairwise crossing count `I₂(n)` -/
private lemma ccu {n : ℕ} (hn : 0 < n) :
    (cP n).card =
      (if n % 2 = 1 then 4 * n else if n % 8 = 0 then 4 * n - 6 else 4 * n - 2) ∧
    (uP n).card =
      (if n % 2 = 1 then 4 * n else if n % 8 = 0 then 4 * n - 12 else 4 * n - 4) := by
  have htot : (Finset.univ : Finset (Fin 4 × Fin n)).card = 4 * n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin 4, Fintype.card_fin n]
  have hc_e : ∀ (P : Fin 4 × Fin n → Prop) [DecidablePred P],
      (Finset.univ.filter P).card = 4 * n - (Finset.univ.filter fun p => ¬ P p).card := by
    intro P _; rw [← htot]
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
    omega
  have hu_f : uP n = Finset.univ.filter (IsUnbP n) := by
    ext p; simp only [uP, cP, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨⟨fun e => h.1 e.1, h.2.2⟩, h⟩⟩
  by_cases hodd : n % 2 = 1
  · rw [if_pos hodd, if_pos hodd]; refine ⟨?_, ?_⟩
    · convert htot; exact Finset.filter_true_of_mem fun p _ =>
        ⟨fun e => by have := e.1; omega, by omega⟩
    · rw [hu_f]; convert htot; exact Finset.filter_true_of_mem fun p _ =>
        ⟨by omega, by omega, by omega⟩
  · rw [if_neg hodd, if_neg hodd]
    by_cases h8 : n % 8 = 0
    · rw [if_pos h8, if_pos h8]
      set m := n / 8; have hnm : n = 8 * m := emd h8
      clear_value m; clear h8 hodd
      let k₂ : Fin n := ⟨4 * m, by omega⟩
      let k₃ : Fin n := ⟨3 * m, by omega⟩
      let k₅ : Fin n := ⟨5 * m, by omega⟩
      have hbad1 : (Finset.univ.filter fun p : Fin 4 × Fin n => ¬ Cp n p) =
          {(2, k₂), (3, k₂), (0, k₅), (1, k₅), (2, k₅), (3, k₅)} := by
        ext ⟨j, k⟩; have := j.isLt; have := k.isLt; rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Cp, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, k₂, k₅]
        change ¬ (¬ (2 * k.val = n ∧ 2 ≤ j.val) ∧ 8 * k.val ≠ 5 * n) ↔
          (j.val = 2 ∧ k.val = 4 * m) ∨ (j.val = 3 ∧ k.val = 4 * m) ∨
          (j.val = 0 ∧ k.val = 5 * m) ∨ (j.val = 1 ∧ k.val = 5 * m) ∨
          (j.val = 2 ∧ k.val = 5 * m) ∨ j.val = 3 ∧ k.val = 5 * m
        constructor
        · intro h; by_cases e5 : k.val = 5 * m
          · rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with e|e|e|e <;>
              simp only [e, e5, and_self, true_or, or_true]
          · have ek : k.val = 4 * m := by omega
            rcases (by omega : j.val = 2 ∨ j.val = 3) with e|e <;>
              simp only [e, ek, and_self, true_or, or_true]
        · rintro (h|h|h|h|h|h) <;> omega
      have hbad2 : (Finset.univ.filter fun p : Fin 4 × Fin n => ¬ IsUnbP n p) =
          (Finset.univ : Finset (Fin 4)) ×ˢ ({k₂, k₃, k₅} : Finset (Fin n)) := by
        ext ⟨j, k⟩; have := k.isLt; rw [Finset.mem_filter, Finset.mem_product]
        simp only [Finset.mem_univ, true_and, IsUnbP, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, k₂, k₃, k₅]
        exact ⟨fun h => by by_cases e : k.val = 4 * m; exacts [Or.inl e, by omega],
          by rintro (h|h|h) <;> omega⟩
      have hc1 : ({(2, k₂), (3, k₂), (0, k₅), (1, k₅), (2, k₅), (3, k₅)} :
          Finset (Fin 4 × Fin n)).card = 6 := by
        have hk25 : k₂ ≠ k₅ := Fin.ne_of_val_ne (by dsimp only [k₂, k₅]; omega)
        have hk52 : k₅ ≠ k₂ := hk25.symm
        repeat (rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          norm_num [Prod.mk.injEq, Fin.ext_iff, hk25, hk52])])
        rw [Finset.card_singleton]
      have hc2 : ((Finset.univ : Finset (Fin 4)) ×ˢ ({k₂, k₃, k₅} : Finset (Fin n))).card = 12 := by
        rw [Finset.card_product, Finset.card_fin]
        have h23 : k₂ ≠ k₃ := fun h => by
          have e := congr_arg Fin.val h; dsimp only [k₂, k₃] at e; omega
        have h25 : k₂ ≠ k₅ := fun h => by
          have e := congr_arg Fin.val h; dsimp only [k₂, k₅] at e; omega
        have h35 : k₃ ≠ k₅ := fun h => by
          have e := congr_arg Fin.val h; dsimp only [k₃, k₅] at e; omega
        simp [h23, h25, h35]
      exact ⟨by rw [cP, hc_e, hbad1, hc1],
        by rw [hu_f, hc_e, hbad2, hc2]⟩
    · rw [if_neg h8, if_neg h8]
      let k₂ : Fin n := ⟨n / 2, by omega⟩
      have hbad1 : (Finset.univ.filter fun p : Fin 4 × Fin n => ¬ Cp n p) =
          {(2, k₂), (3, k₂)} := by
        ext ⟨j, k⟩
        have hj4 : j.val < 4 := j.isLt; have hkl : k.val < n := k.isLt
        rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and, Cp, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        have v2 : (2 : Fin 4).val = 2 := rfl; have v3 : (3 : Fin 4).val = 3 := rfl
        have vk2 : k₂.val = n / 2 := rfl
        rw [v2, v3, vk2]; omega
      have hbad2 : (Finset.univ.filter fun p : Fin 4 × Fin n => ¬ IsUnbP n p) =
          (Finset.univ : Finset (Fin 4)) ×ˢ ({k₂} : Finset (Fin n)) := by
        ext ⟨j, k⟩
        have := k.isLt; rw [Finset.mem_filter, Finset.mem_product];
          simp only [Finset.mem_univ, true_and, IsUnbP, Finset.mem_singleton,
            Fin.ext_iff]; have a1 : k₂.val = n / 2 := rfl; rw [a1]; omega
      exact ⟨by rw [cP, hc_e, hbad1]; simp,
        by rw [hu_f, hc_e, hbad2, Finset.card_product]; simp⟩
private lemma ctsi {n : ℕ} (hn : 0 < n) {p q : Fin 4 × Fin n}
    (hp : p ∈ cP n) (hq : q ∈ cP n) (hpq : p ≠ q) {z : ℂ}
    (hzp : z ∈ trace p.1 p.2 \ Set.range source)
    (hzq : z ∈ trace q.1 q.2 \ Set.range source) :
    p.1 ≠ q.1 := by
  intro hj
  have hnp := coinp hn hp hq hpq hzp hzq
  rw [tds hn] at hzp hzq
  rcases hzp with ⟨tp, htp, rfl⟩
  rcases hzq with ⟨tq, _, heq⟩
  rw [hj] at heq hnp
  have hnp' : crs2 (direction q.1 p.2) (direction q.1 q.2) ≠ 0 := hnp
  have ht0 := (liu hnp' heq.symm (by simp : source q.1 +
    ((0 : ℝ) : ℂ) * direction q.1 p.2 = source q.1 + ((0 : ℝ) : ℂ) * direction q.1 q.2)).1
  have htp_pos : 0 < tp := by
    simp only [oR] at htp; split_ifs at htp <;> [exact htp.1; exact htp.1; exact htp]
  linarith
open scoped Classical in
private lemma m234 {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ∈ vF n hn) :
    mult n z = 2 ∨ mult n z = 3 ∨ mult n z = 4 := by
  simp only [mult]
  set S := (cP n).filter fun p => z ∈ trace p.1 p.2 \ Set.range source
  have hle4 : S.card ≤ 4 := by
    calc S.card = (S.image Prod.fst).card :=
          (Finset.card_image_of_injOn fun p hp q hq h => by
            by_contra hpq
            exact ctsi hn (Finset.mem_filter.mp hp).1
              (Finset.mem_filter.mp hq).1 hpq (Finset.mem_filter.mp hp).2
              (Finset.mem_filter.mp hq).2 h).symm
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 4 := Finset.card_fin 4
  have hge2 : 2 ≤ S.card := by
    have hzv : z ∈ nW n :=
      ((Set.Finite.mem_toFinset (q04 n hn)).mp hz)
    obtain ⟨p, hp, q, hq, hpq, hzp, hzq⟩ := (m_nsv hn z).mp hzv
    exact Finset.one_lt_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hzp⟩,
      q, Finset.mem_filter.mpr ⟨hq, hzq⟩, hpq⟩
  omega
open scoped Classical in
private noncomputable def pC (n : ℕ) : ℕ := by
  exact ((cP n).powersetCard 2 |>.filter fun A =>
    ∃ z : ℂ, ∀ p ∈ A, z ∈ trace p.1 p.2 \ Set.range source).card
open scoped Classical in
private noncomputable def tC (n : ℕ) : ℕ := by
  exact ((cP n).powersetCard 3 |>.filter fun A =>
    ∃ z : ℂ, ∀ p ∈ A, z ∈ trace p.1 p.2 \ Set.range source).card

/-- Number of non-source vertices of multiplicity `m` (`m ∈ {2, 3, 4}`). -/
@[expose] public noncomputable def crossingMultCount (n m : ℕ) : ℕ :=
  {z ∈ vertices n \ Set.range source |
    {p : Fin 4 × Fin n | ¬ (2 * p.2.val = n ∧ 2 ≤ p.1.val) ∧ 8 * p.2.val ≠ 5 * n ∧
      z ∈ trace p.1 p.2 \ Set.range source}.ncard = m}.ncard
open scoped Classical in
private lemma q21 {n : ℕ} (hn : 0 < n) (m : ℕ) :
    crossingMultCount n m = ((vF n hn).filter fun z => mult n z = m).card := by
  have hmult_eq : ∀ z : ℂ,
      {p : Fin 4 × Fin n | ¬ (2 * p.2.val = n ∧ 2 ≤ p.1.val) ∧ 8 * p.2.val ≠ 5 * n ∧
        z ∈ trace p.1 p.2 \ Set.range source}.ncard = mult n z := fun z => by
    have hset : {p : Fin 4 × Fin n | ¬ (2 * p.2.val = n ∧ 2 ≤ p.1.val) ∧ 8 * p.2.val ≠ 5 * n ∧
        z ∈ trace p.1 p.2 \ Set.range source} =
        (((cP n).filter fun p => z ∈ trace p.1 p.2 \ Set.range source) : Set _) := by
      ext p; simp [cP, Cp, and_assoc]
    rw [hset, Set.ncard_coe_finset]; rfl
  have hset : {z ∈ vertices n \ Set.range source |
      {p : Fin 4 × Fin n | ¬ (2 * p.2.val = n ∧ 2 ≤ p.1.val) ∧ 8 * p.2.val ≠ 5 * n ∧
        z ∈ trace p.1 p.2 \ Set.range source}.ncard = m} =
      (((vF n hn).filter fun z => mult n z = m) : Set ℂ) := by
    ext z; simp only [vF, nW, hmult_eq, Set.mem_ofPred_eq, Finset.mem_coe,
      Finset.mem_filter, Set.Finite.mem_toFinset]
  rw [crossingMultCount, hset, Set.ncard_coe_finset]
open scoped Classical in
private lemma dci {n : ℕ} (hn : 0 < n) :
    pC n = ∑ z ∈ vF n hn, (mult n z).choose 2 ∧
    tC n = ∑ z ∈ vF n hn, (mult n z).choose 3 ∧
    tC n = crossingMultCount n 3 + 4 * crossingMultCount n 4 ∧
    pC n = crossingMultCount n 2 + 3 * crossingMultCount n 3 +
      6 * crossingMultCount n 4 ∧
    (∑ z ∈ vF n hn, mult n z : ℤ) =
      2 * (pC n : ℤ) - 3 * (tC n : ℤ) +
        4 * (crossingMultCount n 4 : ℤ) ∧
    ((vF n hn).card : ℤ) =
      (pC n : ℤ) - 2 * (tC n : ℤ) +
        3 * (crossingMultCount n 4 : ℤ) := by
  have hpow_sum : ∀ r : ℕ, 2 ≤ r →
      (((cP n).powersetCard r).filter fun A =>
        ∃ z : ℂ, ∀ p ∈ A, z ∈ trace p.1 p.2 \ Set.range source).card =
      ∑ z ∈ vF n hn, (mult n z).choose r := by
    intro r hr
    let Sz : ℂ → Finset (Fin 4 × Fin n) := fun z =>
      (cP n).filter fun p => z ∈ trace p.1 p.2 \ Set.range source
    have hdisj : (vF n hn : Set ℂ).PairwiseDisjoint fun z => (Sz z).powersetCard r := by
      intro z₁ _ z₂ _ hne; refine Finset.disjoint_left.mpr fun A hA1 hA2 => hne ?_
      rw [Finset.mem_powersetCard] at hA1 hA2
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      have hp1 := (Finset.mem_filter.mp (hA1.1 hp)).2
      have hq1 := (Finset.mem_filter.mp (hA1.1 hq)).2
      have hp2 := (Finset.mem_filter.mp (hA2.1 hp)).2
      have hq2 := (Finset.mem_filter.mp (hA2.1 hq)).2
      have hnp := coinp hn (Finset.mem_filter.mp (hA1.1 hp)).1
        (Finset.mem_filter.mp (hA1.1 hq)).1 hpq hp1 hq1
      rw [tds hn] at hp1 hq1 hp2 hq2
      rcases hp1 with ⟨t₁, _, rfl⟩; rcases hq1 with ⟨s₁, _, he₁⟩
      rcases hp2 with ⟨t₂, _, rfl⟩; rcases hq2 with ⟨s₂, _, he₂⟩
      rw [(liu hnp he₁.symm he₂.symm).1]
    have hbiU : (((cP n).powersetCard r).filter fun A =>
        ∃ z : ℂ, ∀ p ∈ A, z ∈ trace p.1 p.2 \ Set.range source) =
        (vF n hn).biUnion fun z => (Sz z).powersetCard r := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion, Sz,
        Finset.subset_iff, vF, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨⟨hsub, hcard⟩, z, hz⟩
        obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
        refine ⟨z, (m_nsv hn z).mpr
          ⟨p, hsub hp, q, hsub hq, hpq, hz p hp, hz q hq⟩,
          fun a ha => ⟨hsub ha, hz a ha⟩, hcard⟩
      · rintro ⟨z, _, hsub, hcard⟩
        exact ⟨⟨fun a ha => (@hsub a ha).1, hcard⟩, z, fun a ha => (@hsub a ha).2⟩
    rw [hbiU, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun z _ => by simp [Finset.card_powersetCard, mult, Sz]
  have hp2 := hpow_sum 2 (by omega)
  have hp3 := hpow_sum 3 (by omega)
  simp only [q21 hn, Finset.card_filter]
  have hpt : ∀ z ∈ vF n hn,
      (mult n z).choose 3 = (if mult n z = 3 then 1 else 0) +
        4 * (if mult n z = 4 then 1 else 0) ∧
      (mult n z).choose 2 = (if mult n z = 2 then 1 else 0) +
        3 * (if mult n z = 3 then 1 else 0) + 6 * (if mult n z = 4 then 1 else 0) ∧
      (mult n z : ℤ) = 2 * ((mult n z).choose 2 : ℤ) - 3 * ((mult n z).choose 3 : ℤ) +
        4 * (if mult n z = 4 then (1 : ℤ) else 0) ∧
      (1 : ℤ) = ((mult n z).choose 2 : ℤ) - 2 * ((mult n z).choose 3 : ℤ) +
        3 * (if mult n z = 4 then (1 : ℤ) else 0) := by
    intro z hz
    rcases m234 hn hz with h|h|h <;> rw [h] <;> norm_num [Nat.choose]
  refine ⟨hp2, hp3, ?_, ?_, ?_, ?_⟩
  · simp only [tC, hp3, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z hz => (hpt z hz).1
  · simp only [pC, hp2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z hz => (hpt z hz).2.1
  · push_cast; rw [Finset.sum_congr rfl fun z hz => (hpt z hz).2.2.1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, pC,
      tC, hp2, hp3, Nat.cast_sum]
  · have h1 : ((vF n hn).card : ℤ) = ∑ _z ∈ vF n hn, (1 : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, Finset.sum_congr rfl fun z hz => (hpt z hz).2.2.2]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      pC, tC, hp2, hp3, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]

/-! ### Exact two-ray intersection geometry and evaluation of `pC n` -/
private lemma q15 {s₁ s₂ u₁ u₂ : ℂ} (hnp : crs2 u₁ u₂ ≠ 0) :
    let t₁ := crs2 (s₂ - s₁) u₂ / crs2 u₁ u₂
    let t₂ := crs2 (s₂ - s₁) u₁ / crs2 u₁ u₂
    s₁ + (t₁ : ℂ) * u₁ = s₂ + (t₂ : ℂ) * u₂ := by
  intro t₁ t₂
  apply Complex.ext
  · simp only [t₁, t₂, crs2, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]
    have hne : u₂.im * u₁.re - u₂.re * u₁.im ≠ 0 := fun h => hnp (by simp only [crs2]; linarith)
    field_simp [hne]; ring
  · simp only [t₁, t₂, crs2, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, add_zero]
    have hne : u₂.im * u₁.re - u₂.re * u₁.im ≠ 0 := fun h => hnp (by simp only [crs2]; linarith)
    field_simp [hne]; ring
private lemma crm_i {L α β : ℝ} (hL : 0 < L)
    (hα : -π < α ∧ α < π) (hβ : -π < β ∧ β < π) (hα0 : α ≠ 0) (_hβ0 : β ≠ 0) :
    let u₁ : ℂ := Complex.exp (↑α * Complex.I)
    let u₂ : ℂ := Complex.exp (↑(π - β) * Complex.I)
    (∃ t₁ > (0 : ℝ), ∃ t₂ > (0 : ℝ), (t₁ : ℂ) * u₁ = (L : ℂ) + (t₂ : ℂ) * u₂) ↔
      ((0 < α ∧ 0 < β ∧ α + β < π) ∨ (α < 0 ∧ β < 0 ∧ -π < α + β)) := by
  have ph : ∀ {a b : ℝ}, 0 < a → a < π → -π < b → b < π →
      ((∃ t₁ > (0 : ℝ), ∃ t₂ > (0 : ℝ),
        (t₁ : ℂ) * Complex.exp (↑a * Complex.I) =
          (L : ℂ) + (t₂ : ℂ) * Complex.exp (↑(π - b) * Complex.I)) ↔
        0 < b ∧ a + b < π) := fun {a b} ha0 ha1 hb0 hb1 => by
    have sa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 ha1
    have eqc : ∀ t₁ t₂ : ℝ,
        (t₁ : ℂ) * Complex.exp (↑a * Complex.I) =
          (L : ℂ) + (t₂ : ℂ) * Complex.exp (↑(π - b) * Complex.I) ↔
        t₁ * Real.cos a = L - t₂ * Real.cos b ∧ t₁ * Real.sin a = t₂ * Real.sin b := fun t₁ t₂ => by
      rw [Complex.ext_iff]; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Real.cos_pi_sub, Real.sin_pi_sub, zero_mul, sub_zero,
        add_zero, zero_add, mul_neg, ← sub_eq_add_neg]
    refine ⟨?_, ?_⟩
    · rintro ⟨t₁, ht₁, t₂, ht₂, h⟩; rw [eqc] at h
      have sb : 0 < Real.sin b := pos_of_mul_pos_right (h.2 ▸ mul_pos ht₁ sa) ht₂.le
      have hbp : 0 < b := not_le.mp fun hle =>
        not_le_of_gt sb (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hb0.le)
      have hcr : t₁ * Real.sin (a + b) = L * Real.sin b := by
        rw [Real.sin_add]; linear_combination Real.sin b * h.1 + Real.cos b * h.2
      have ss : 0 < Real.sin (a + b) := pos_of_mul_pos_right (hcr ▸ mul_pos hL sb) ht₁.le
      refine ⟨hbp, not_le.mp fun hge => not_le_of_gt ss ?_⟩
      have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hge) (by linarith)
      rwa [Real.sin_sub_pi, neg_nonneg] at this
    · rintro ⟨hb, hab⟩
      have sb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb hb1
      have ss : 0 < Real.sin (a + b) := Real.sin_pos_of_pos_of_lt_pi (add_pos ha0 hb) hab
      refine ⟨L * Real.sin b / Real.sin (a + b), div_pos (mul_pos hL sb) ss,
        L * Real.sin a / Real.sin (a + b), div_pos (mul_pos hL sa) ss, (eqc _ _).mpr ⟨?_, ?_⟩⟩
      · apply mul_right_cancel₀ ss.ne'
        rw [sub_mul, mul_right_comm _ _ (Real.sin (a + b)), div_mul_cancel₀ _ ss.ne',
          mul_right_comm _ _ (Real.sin (a + b)), div_mul_cancel₀ _ ss.ne', Real.sin_add]; ring
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div]; congr 1; ring
  dsimp only; rcases lt_or_gt_of_ne hα0 with han | hap
  · have hcj : (∃ t₁ > (0 : ℝ), ∃ t₂ > (0 : ℝ),
        (t₁ : ℂ) * Complex.exp (↑α * Complex.I) =
          (L : ℂ) + (t₂ : ℂ) * Complex.exp (↑(π - β) * Complex.I)) ↔
        ∃ t₁ > (0 : ℝ), ∃ t₂ > (0 : ℝ),
        (t₁ : ℂ) * Complex.exp (↑(-α) * Complex.I) =
          (L : ℂ) + (t₂ : ℂ) * Complex.exp (↑(π - -β) * Complex.I) := by
      have ce : ∀ θ : ℝ, (starRingEnd ℂ) (Complex.exp (↑θ * Complex.I)) =
          Complex.exp (↑(-θ) * Complex.I) := fun θ => by
        rw [← Complex.exp_conj]; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I,
          Complex.ofReal_neg, mul_neg, neg_mul]
      have c2 : Complex.exp (↑(-(π - β)) * Complex.I) = Complex.exp (↑(π - -β) * Complex.I) := by
        rw [Complex.exp_eq_exp_iff_exists_int]; refine ⟨-1, ?_⟩; push_cast; ring
      refine ⟨fun ⟨t₁, h1, t₂, h2, h⟩ => ⟨t₁, h1, t₂, h2, ?_⟩,
        fun ⟨t₁, h1, t₂, h2, h⟩ => ⟨t₁, h1, t₂, h2, ?_⟩⟩
      · simpa only [map_mul, map_add, Complex.conj_ofReal, ce, c2] using
          congr_arg (starRingEnd ℂ) h
      · exact (starRingEnd ℂ).injective
          (by simpa only [map_mul, map_add, Complex.conj_ofReal, ce, c2] using h)
    rw [hcj, ph (neg_pos.mpr han) (neg_lt.mp hα.1) (neg_lt_neg hβ.2) (neg_lt.mp hβ.1),
      or_iff_right fun g => not_lt_of_gt han g.1, neg_pos, ← neg_add, neg_lt]
    exact ⟨fun h => ⟨han, h⟩, And.right⟩
  · rw [ph hap hα.2 hβ.1 hβ.2, or_iff_left fun g => not_lt_of_gt hap g.1]
    exact ⟨fun h => ⟨hap, h⟩, And.right⟩
/-! ### Counting pairwise crossings `pC n` -/
private def pM {n : ℕ} (p q : Fin 4 × Fin n) : Prop :=
  ∃ z : ℂ, z ∈ trace p.1 p.2 \ Set.range source ∧ z ∈ trace q.1 q.2 \ Set.range source
private lemma piecesMeet_comm {n : ℕ} (p q : Fin 4 × Fin n) :
    pM p q ↔ pM q p :=
  ⟨fun ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩, fun ⟨z, h1, h2⟩ => ⟨z, h2, h1⟩⟩
private lemma tdsr {n : ℕ} (hn : 0 < n) (j : Fin 4) (k : Fin n) (z : ℂ) :
    Complex.I * z ∈ trace (rt j) k \ Set.range source ↔ z ∈ trace j k \ Set.range source := by
  simp only [tds hn, s_r4, direction_rot4]
  constructor
  · rintro ⟨t, ht, heq⟩; refine ⟨t, ht, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
    linear_combination heq
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by ring⟩
private lemma pm_r4 {n : ℕ} (hn : 0 < n) (p q : Fin 4 × Fin n) :
    pM (rt p.1, p.2) (rt q.1, q.2) ↔ pM p q := by
  constructor
  · rintro ⟨z, h1, h2⟩
    have hz : z = Complex.I * (-Complex.I * z) := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [hz, tdsr hn] at h1 h2; exact ⟨-Complex.I * z, h1, h2⟩
  · rintro ⟨z, h1, h2⟩; exact ⟨Complex.I * z, (tdsr hn p.1 p.2 z).mpr h1,
      (tdsr hn q.1 q.2 z).mpr h2⟩
open scoped Classical in
private lemma q39 {n : ℕ} (hn : 0 < n) :
    pC n =
      2 * ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
          Cp n (0, kk.1) ∧ Cp n (2, kk.2) ∧
            pM (0, kk.1) (2, kk.2)).card +
      ∑ j : Fin 4, ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
          Cp n (j, kk.1) ∧ Cp n (rt j, kk.2) ∧
            pM (j, kk.1) (rt j, kk.2)).card := by
  let pSt (i j : Fin 4) : Finset (Finset (Fin 4 × Fin n)) :=
    (((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
      Cp n (i, kk.1) ∧ Cp n (j, kk.2) ∧
        pM (i, kk.1) (j, kk.2)).image fun kk => ({(i, kk.1), (j, kk.2)} : Finset _))
  have hcps : ∀ i j : Fin 4, i ≠ j → (pSt i j).card =
      ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
        Cp n (i, kk.1) ∧ Cp n (j, kk.2) ∧
          pM (i, kk.1) (j, kk.2)).card := by
    intro i j hij; refine Finset.card_image_of_injOn fun a _ b _ heq => ?_
    have h1 : (i, a.1) ∈ ({(i, b.1), (j, b.2)} : Finset _) := heq ▸ Finset.mem_insert_self _ _
    have h2 : (j, a.2) ∈ ({(i, b.1), (j, b.2)} : Finset _) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, hij, hij.symm,
      false_and, or_false, false_or, true_and] at h1 h2
    exact Prod.ext h1 h2
  let ps6 : Finset (Fin 4 × Fin 4) := {(0, 2), (1, 3), (0, 1), (1, 2), (2, 3), (3, 0)}
  have hdisj : (ps6 : Set (Fin 4 × Fin 4)).PairwiseDisjoint fun ij => pSt ij.1 ij.2 := by
    intro a ha b hb hab; refine Finset.disjoint_left.mpr fun A hAa hAb => hab ?_
    simp only [pSt, Finset.mem_image] at hAa hAb
    rcases hAa with ⟨ka, _, rfl⟩; rcases hAb with ⟨kb, _, heq⟩
    have himg : ({a.1, a.2} : Finset (Fin 4)) = {b.1, b.2} := by
      have := congr_arg (fun S : Finset (Fin 4 × Fin n) => S.image Prod.fst) heq
      simpa using this.symm
    have mem6 : ∀ p ∈ ps6, p = (0, 2) ∨ p = (1, 3) ∨ p = (0, 1) ∨
        p = (1, 2) ∨ p = (2, 3) ∨ p = (3, 0) := by
      intro p hp; simpa [ps6] using hp
    have ne_pair : ∀ x y u v : Fin 4, ({x, y} : Finset (Fin 4)) = {u, v} →
        (x = u ∨ x = v) ∧ (y = u ∨ y = v) := fun x y u v h =>
      ⟨by simpa using (h ▸ Finset.mem_insert_self x {y} : x ∈ ({u, v} : Finset (Fin 4))),
       by simpa using (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y) :
         y ∈ ({u, v} : Finset (Fin 4)))⟩
    have ⟨h1, h2⟩ := ne_pair a.1 a.2 b.1 b.2 himg
    have ⟨h3, h4⟩ := ne_pair b.1 b.2 a.1 a.2 himg.symm
    have v6 : ∀ p ∈ ps6, (p.1.val = 0 ∧ p.2.val = 2) ∨ (p.1.val = 1 ∧ p.2.val = 3) ∨
        (p.1.val = 0 ∧ p.2.val = 1) ∨ (p.1.val = 1 ∧ p.2.val = 2) ∨
        (p.1.val = 2 ∧ p.2.val = 3) ∨ (p.1.val = 3 ∧ p.2.val = 0) := fun p hp => by
      rcases mem6 p hp with rfl|rfl|rfl|rfl|rfl|rfl
      exacts [Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))]
    have va := v6 a ha; have vb := v6 b hb
    simp only [Fin.ext_iff] at h1 h2 h3 h4
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have htot : ((cP n).powersetCard 2 |>.filter fun A =>
      ∃ z : ℂ, ∀ p ∈ A, z ∈ trace p.1 p.2 \ Set.range source) =
      ps6.biUnion fun ij => pSt ij.1 ij.2 := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion, pSt,
      Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, z, hz⟩; rw [Finset.card_eq_two] at hcard
      rcases hcard with ⟨p, q, hpq, rfl⟩
      have mp : p ∈ ({p, q} : Finset _) := Finset.mem_insert_self p {q}
      have mq : q ∈ ({p, q} : Finset _) := Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
      have hp : p ∈ cP n := hsub mp; have hq : q ∈ cP n := hsub mq
      have hzp := hz p mp; have hzq := hz q mq
      have hij : p.1 ≠ q.1 := ctsi hn hp hq hpq hzp hzq
      have hpc : Cp n p := (Finset.mem_filter.mp hp).2
      have hqc : Cp n q := (Finset.mem_filter.mp hq).2
      have hpm : pM p q := ⟨z, hzp, hzq⟩
      have fwd : (p.1, q.1) ∈ ps6 →
        ∃ a ∈ ps6, ∃ kk : Fin n × Fin n, (Cp n (a.1, kk.1) ∧
          Cp n (a.2, kk.2) ∧ pM (a.1, kk.1) (a.2, kk.2)) ∧
            ({(a.1, kk.1), (a.2, kk.2)} : Finset _) = {p, q} := fun hm =>
        ⟨(p.1, q.1), hm, (p.2, q.2), ⟨hpc, hqc, hpm⟩, rfl⟩
      have rev : (q.1, p.1) ∈ ps6 →
        ∃ a ∈ ps6, ∃ kk : Fin n × Fin n, (Cp n (a.1, kk.1) ∧
          Cp n (a.2, kk.2) ∧ pM (a.1, kk.1) (a.2, kk.2)) ∧
            ({(a.1, kk.1), (a.2, kk.2)} : Finset _) = {p, q} := fun hm =>
        ⟨(q.1, p.1), hm, (q.2, p.2), ⟨hqc, hpc, (piecesMeet_comm p q).mp hpm⟩,
          Finset.pair_comm q p⟩
      rcases p with ⟨i, kp⟩; rcases q with ⟨j, kq⟩
      have m02 : ((0 : Fin 4), 2) ∈ ps6 := Finset.mem_insert_self _ _
      have m13 : ((1 : Fin 4), 3) ∈ ps6 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have m01 : ((0 : Fin 4), 1) ∈ ps6 :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have m12 : ((1 : Fin 4), 2) ∈ ps6 := Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      have m23 : ((2 : Fin 4), 3) ∈ ps6 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      have m30 : ((3 : Fin 4), 0) ∈ ps6 := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      fin_cases i <;> fin_cases j <;> simp only at hij fwd rev
      · exact absurd rfl hij
      · exact fwd m01
      · exact fwd m02
      · exact rev m30
      · exact rev m01
      · exact absurd rfl hij
      · exact fwd m12
      · exact fwd m13
      · exact rev m02
      · exact rev m12
      · exact absurd rfl hij
      · exact fwd m23
      · exact fwd m30
      · exact rev m13
      · exact rev m23
      · exact absurd rfl hij
    · rintro ⟨⟨i, j⟩, hij, ⟨ki, kj⟩, ⟨hci, hcj, z, hzi, hzj⟩, rfl⟩
      have hne : i ≠ j := by fin_cases hij <;> intro h <;> cases h
      have hpne : ((i, ki) : Fin 4 × Fin n) ≠ (j, kj) := fun h => hne (congr_arg Prod.fst h)
      refine ⟨⟨?_, Finset.card_pair hpne⟩, z, ?_⟩
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl|hx
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
        · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl|hx
        · exact hzi
        · rw [Finset.mem_singleton.mp hx]; exact hzj
  change ((cP n).powersetCard 2 |>.filter _).card = _
  rw [htot, Finset.card_biUnion hdisj]
  have h13_eq : ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
      Cp n (1, kk.1) ∧ Cp n (3, kk.2) ∧
        pM (1, kk.1) (3, kk.2)) =
      ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
      Cp n (0, kk.1) ∧ Cp n (2, kk.2) ∧
        pM (0, kk.1) (2, kk.2)) := by
    ext ⟨k₁, k₂⟩
    have hr := pm_r4 hn ((0 : Fin 4), k₁) ((2 : Fin 4), k₂)
    have h01 : rt 0 = 1 := rfl
    have h23 : rt 2 = 3 := rfl
    rw [h01, h23] at hr; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_product, Finset.mem_univ, true_and, hr, Cp]
    have v0 : (0 : Fin 4).val = 0 := rfl; have v1 : (1 : Fin 4).val = 1 := rfl
    have v2 : (2 : Fin 4).val = 2 := rfl; have v3 : (3 : Fin 4).val = 3 := rfl
    rw [v0, v1, v2, v3]; by_cases hpm : pM (0, k₁) (2, k₂)
    · simp only [hpm, and_true]; omega
    · simp only [hpm, and_false]
  have hexp6 : ∑ ij ∈ ps6, (pSt ij.1 ij.2).card =
      (pSt 0 2).card + (pSt 1 3).card +
      ((pSt 0 1).card + (pSt 1 2).card + (pSt 2 3).card + (pSt 3 0).card) := by
    simp only [ps6]
    repeat (rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]; norm_num)])
    rw [Finset.sum_singleton]; ring
  rw [hexp6, hcps 0 2 (fun h => by cases h), hcps 1 3 (fun h => by cases h), h13_eq,
    hcps 0 1 (fun h => by cases h), hcps 1 2 (fun h => by cases h),
    hcps 2 3 (fun h => by cases h), hcps 3 0 (fun h => by cases h), Fin.sum_univ_four]
  have : rt 0 = 1 := rfl
  have : rt 1 = 2 := rfl
  have : rt 2 = 3 := rfl
  have : rt 3 = 0 := rfl
  simp only [‹rt 0 = 1›, ‹rt 1 = 2›, ‹rt 2 = 3›, ‹rt 3 = 0›]; ring
private def AUp (n : ℕ) (a b : Fin n) : Prop :=
  0 < a.val ∧ 2 * a.val < n ∧ n < 2 * b.val ∧ 8 * b.val ≠ 5 * n ∧
    if 8 * a.val = 3 * n then 8 * b.val < 5 * n else 2 * b.val < n + 2 * a.val
private lemma q01 (θ : ℝ) (m : ℤ) :
    Complex.exp (↑(θ + (m : ℝ) * (2 * π)) * Complex.I) = Complex.exp (↑θ * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add,
    show ↑((m : ℝ) * (2 * π)) * Complex.I = (m : ℂ) * (2 * ↑π * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]
private lemma sr2_i {γ : ℝ} (h0 : 0 < γ) (h1 : γ < π)
    (hs : 0 < Real.sin (γ + π / 4)) :
    √2 * Real.sin γ / Real.sin (γ + π / 4) < 2 ↔ γ < π / 2 := by
  rw [div_lt_iff₀ hs, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hcos : √2 * Real.sin γ < 2 * (Real.sin γ * (√2 / 2) + Real.cos γ * (√2 / 2)) ↔
      0 < Real.cos γ := by
    have hs2 : 0 < √2 := s2p
    exact ⟨fun h => pos_of_mul_pos_right (by linarith : 0 < √2 * Real.cos γ) hs2.le,
      fun h => by linarith [mul_pos hs2 h]⟩
  rw [hcos]
  constructor
  · intro hc; by_contra hge
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_gt hge) (by linarith)
    linarith
  · intro hlt; exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
private lemma srs_i {γ : ℝ} (h0 : 0 < γ) (h1 : γ < π / 2)
    (hs : 0 < Real.sin (γ + π / 2)) :
    √2 * Real.sin γ / Real.sin (γ + π / 2) < √2 ↔ γ < π / 4 := by
  have hs2 : 0 < √2 := s2p
  rw [div_lt_iff₀ hs, Real.sin_add_pi_div_two]
  have hsc : √2 * Real.sin γ < √2 * Real.cos γ ↔ 0 < Real.sin (π / 4 - γ) := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four,
      show √2 / 2 * Real.cos γ - √2 / 2 * Real.sin γ = (Real.cos γ - Real.sin γ) * (√2 / 2) by ring]
    refine ⟨fun h => mul_pos (sub_pos.mpr (lt_of_mul_lt_mul_left h hs2.le)) (by positivity),
      fun h => mul_lt_mul_of_pos_left
        (sub_pos.mp ((mul_pos_iff_of_pos_right (show (0 : ℝ) < √2 / 2 by positivity)).mp h)) hs2⟩
  rw [hsc]
  constructor
  · intro hp; by_contra hge
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (show π / 4 - γ ≤ 0 by linarith) (by linarith)
    linarith
  · intro hlt; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
private lemma q38 {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 3 * π / 4)
    (hs : 0 < Real.sin (γ + π / 4)) :
    2 * Real.sin γ / Real.sin (γ + π / 4) < √2 ↔ γ < π / 4 := by
  have hs2 : 0 < √2 := s2p
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num only)
  rw [div_lt_iff₀ hs, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsc : 2 * Real.sin γ < √2 * (Real.sin γ * (√2 / 2) + Real.cos γ * (√2 / 2)) ↔
      0 < Real.sin (π / 4 - γ) := by
    rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have he : √2 * (Real.sin γ * (√2 / 2) + Real.cos γ * (√2 / 2)) = Real.sin γ + Real.cos γ := by
      linear_combination ((Real.sin γ + Real.cos γ) / 2) * hsq
    rw [he, show √2 / 2 * Real.cos γ - √2 / 2 * Real.sin γ =
      (Real.cos γ - Real.sin γ) * (√2 / 2) by ring]
    refine ⟨fun h => mul_pos (by linarith) (by positivity),
      fun h => by
        have := (mul_pos_iff_of_pos_right (show (0 : ℝ) < √2 / 2 by positivity)).mp h
        linarith⟩
  rw [hsc]
  constructor
  · intro hp; by_contra hge
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (show π / 4 - γ ≤ 0 by linarith) (by linarith)
    linarith
  · intro hlt; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
private lemma an_p {n : ℕ} (hn : 0 < n) (k₀ k₂ : Fin n) :
    (Cp n (0, k₀) ∧ Cp n (2, k₂) ∧ pM (0, k₀) (2, k₂)) ↔
      (AUp n k₀ k₂ ∨ AUp n k₂ k₀) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : 0 < π := Real.pi_pos
  have hop : ∀ {k : Fin n} {t : ℝ}, t ∈ oR n k → 0 < t := fun {k t} ht => by
    dsimp only [oR] at ht; split_ifs at ht <;> [exact ht.1; exact ht.1; exact ht]
  have hd0 : ∀ a : Fin n, direction 0 a = Complex.exp (↑(2 * π * a.val / n) * Complex.I) :=
    fun a => by change (1 : ℂ) * _ = _; rw [one_mul, mul_comm Complex.I]
  have hd2 : ∀ b : Fin n, direction 2 b = -Complex.exp (↑(2 * π * b.val / n) * Complex.I) :=
    fun b => by change (-1 : ℂ) * _ = _; rw [neg_one_mul, mul_comm Complex.I]
  have hiff : ∀ a b : Fin n, pM (0, a) (2, b) ↔ ∃ t₀ ∈ oR n a, ∃ t₂ ∈ oR n b,
      (t₀ : ℂ) * (-direction 0 a) = 2 + (t₂ : ℂ) * (-direction 2 b) :=
    fun a b => by
      have s0 : source 0 = 1 := rfl; have s2 : source 2 = -1 := rfl
      simp only [pM, tds hn]; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨t₀, h0, rfl⟩, ⟨t₂, h2, h⟩⟩
        rw [s0, s2] at h; exact ⟨t₀, h0, t₂, h2, by linear_combination h⟩
      · rintro ⟨t₀, h0, t₂, h2, h⟩
        exact ⟨_, ⟨t₀, h0, rfl⟩, ⟨t₂, h2, by rw [s0, s2]; linear_combination h⟩⟩
  have hsym : ∀ a b : Fin n, pM (0, a) (2, b) ↔ pM (0, b) (2, a) := fun a b => by
    have e1 := pm_r4 hn (0, a) (2, b); have e2 := pm_r4 hn (1, a) (3, b)
    have r0 : rt 0 = 1 := rfl; have r1 : rt 1 = 2 := rfl
    have r2 : rt 2 = 3 := rfl; have r3 : rt 3 = 0 := rfl
    rw [r0, r2] at e1; rw [r1, r3] at e2; exact e1.symm.trans (e2.symm.trans (piecesMeet_comm _ _))
  have ahalf : ∀ a b : Fin n, 0 < a.val → 2 * a.val < n → n < 2 * b.val →
      ((Cp n (0, a) ∧ Cp n (2, b) ∧ pM (0, a) (2, b)) ↔ AUp n a b) := by
    intro a b hap han hbn
    have ha2 : 2 * a.val ≠ n := by clear * - han; omega
    have hb2 : 2 * b.val ≠ n := by clear * - hbn; omega
    have ha5 : 8 * a.val ≠ 5 * n := by clear * - han; omega
    have hca : Cp n (0, a) := ⟨fun h => ha2 h.1, ha5⟩
    have hcb : ∀ h5 : 8 * b.val ≠ 5 * n, Cp n (2, b) := fun h5 => ⟨fun h => hb2 h.1, h5⟩
    let α : ℝ := π * (2 * (a.val : ℝ) / n - 1)
    let β : ℝ := π * (1 - 2 * (b.val : ℝ) / n)
    have ha_r : 0 < (a.val : ℝ) / n ∧ 2 * (a.val : ℝ) / n < 1 :=
      ⟨div_pos (Nat.cast_pos.mpr hap) hnr, (div_lt_one hnr).mpr (by exact_mod_cast han)⟩
    have hb_r : 1 < 2 * (b.val : ℝ) / n ∧ (b.val : ℝ) / n < 1 :=
      ⟨(one_lt_div hnr).mpr (by exact_mod_cast hbn), (div_lt_one hnr).mpr (Nat.cast_lt.mpr b.isLt)⟩
    have hαn : -π < α ∧ α < 0 :=
      ⟨by dsimp only [α]; rw [mul_div_assoc]; have hp := mul_pos hpi ha_r.1; linarith only [hp],
        mul_neg_of_pos_of_neg hpi (sub_neg.mpr ha_r.2)⟩
    have hβn : -π < β ∧ β < 0 :=
      ⟨by dsimp only [β]; rw [mul_div_assoc]
          have hp := mul_lt_mul_of_pos_left hb_r.2 hpi; linarith only [hp],
        mul_neg_of_pos_of_neg hpi (sub_neg.mpr hb_r.1)⟩
    have hu1 : -direction 0 a = Complex.exp (↑α * Complex.I) := by
      rw [hd0]; symm
      rw [show (↑α : ℂ) * Complex.I = ↑(2 * π * a.val / n) * Complex.I - ↑π * Complex.I by
        dsimp only [α]; push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    have hu2 : -direction 2 b = Complex.exp (↑(π - β) * Complex.I) := by
      rw [hd2, neg_neg]; congr 2; apply congr_arg Complex.ofReal; dsimp only [β]; ring
    have hch := crm_i two_pos ⟨hαn.1, hαn.2.trans hpi⟩ ⟨hβn.1, hβn.2.trans hpi⟩ hαn.2.ne hβn.2.ne
    have hgt : -π < α + β ↔ 2 * b.val < n + 2 * a.val := by
      have hab : α + β = π * ((2 * (a.val : ℝ) - 2 * b.val) / n) := by dsimp only [α, β]; ring
      rw [hab, show (-π : ℝ) = π * (-1) by ring, mul_lt_mul_iff_right₀ hpi, lt_div_iff₀ hnr]
      exact ⟨fun h => by exact_mod_cast (show 2 * (b.val : ℝ) < n + 2 * a.val by linarith only [h]),
        fun h => by
          have h' : 2 * (b.val : ℝ) < n + 2 * a.val := by exact_mod_cast h
          linarith only [h']⟩
    have hcr : ∀ {t₀ t₂ : ℝ},
        (t₀ : ℂ) * Complex.exp (↑α * Complex.I) =
          2 + (t₂ : ℂ) * Complex.exp (↑(π - β) * Complex.I) →
        -π < α + β → t₀ = 2 * Real.sin (-β) / Real.sin (-β - α) := fun {t₀ t₂} he h3 => by
      have hs : Real.sin (-β - α) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hαn.2, hβn.2])
          (by linarith only [h3])).ne'
      have hc : crs2 (Complex.exp (↑α * Complex.I)) (Complex.exp (↑(π - β) * Complex.I)) =
          -Real.sin (-β - α) := by
        simp only [crs2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        rw [show -β - α = -(α + β) by ring, Real.sin_neg, neg_neg, Real.sin_add,
          Real.sin_pi_sub, Real.cos_pi_sub]; ring
      have hnp : crs2 (Complex.exp (↑α * Complex.I)) (Complex.exp (↑(π - β) * Complex.I)) ≠ 0 := by
        rw [hc]; exact neg_ne_zero.mpr hs
      have h1 := (liu hnp (by simpa only [zero_add] using he) (q15 (s₁ := 0) (s₂ := 2) hnp)).1
      rw [h1, hc]; simp only [sub_zero, crs2, Complex.exp_ofReal_mul_I_im, Complex.im_ofNat,
        Complex.re_ofNat, zero_mul, Real.sin_pi_sub, Real.sin_neg]; ring
    have h3iff : 8 * a.val = 3 * n → -π < α + β →
        (2 * Real.sin (-β) / Real.sin (-β - α) < √2 ↔ 8 * b.val < 5 * n) := fun h3a h3 => by
      have hαe : α = -(π / 4) := by
        have h8a : 8 * (a.val : ℝ) = 3 * n := by exact_mod_cast h3a
        dsimp only [α]; rw [show 2 * (a.val : ℝ) / n = 3 / 4 from
          (div_eq_iff hnr.ne').mpr (by linarith only [h8a])]; ring
      have hsp : 0 < Real.sin (-β + π / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith only [hβn.2, hpi])
          (by linarith only [h3, hαe])
      rw [hαe, sub_neg_eq_add, q38 (neg_pos.mpr hβn.2) (by linarith only [h3, hαe]) hsp]
      constructor
      · intro h
        have h1 := lt_of_mul_lt_mul_left (show π * (2 * (b.val : ℝ) / n - 1) < π * (1 / 4) by
          dsimp only [β] at h; linarith only [h]) hpi.le
        have h2 := (div_lt_iff₀ hnr).mp (show 2 * (b.val : ℝ) / n < 5 / 4 by linarith only [h1])
        exact_mod_cast (show 8 * (b.val : ℝ) < 5 * n by linarith only [h2])
      · intro h
        have h8b : 8 * (b.val : ℝ) < 5 * n := by exact_mod_cast h
        have h1 : 2 * (b.val : ℝ) / n < 5 / 4 := (div_lt_iff₀ hnr).mpr (by linarith only [h8b])
        have h2 := mul_lt_mul_of_pos_left h1 hpi
        dsimp only [β]; linarith only [h2]
    rw [hiff, hu1, hu2]; dsimp only [AUp]
    constructor
    · rintro ⟨_, hc₂, t₀, ht₀, t₂, ht₂, he⟩
      have h3 : -π < α + β :=
        ((hch.mp ⟨t₀, hop ht₀, t₂, hop ht₂, he⟩).resolve_left
          fun g => not_lt_of_gt hαn.2 g.1).2.2
      refine ⟨hap, han, hbn, hc₂.2, ?_⟩
      split_ifs with h3a
      · dsimp only [oR] at ht₀; rw [if_neg ha2, if_pos (Or.inl h3a)] at ht₀
        exact (h3iff h3a h3).mp (hcr he h3 ▸ ht₀.2)
      · exact hgt.mp h3
    · rintro ⟨_, _, _, hb5, hcond⟩
      have hlt : 2 * b.val < n + 2 * a.val := by
        clear * - hcond; split_ifs at hcond with h3a <;> omega
      have h3 := hgt.mpr hlt
      obtain ⟨t₀, ht₀, t₂, ht₂, he⟩ := hch.mpr (Or.inr ⟨hαn.2, hβn.2, h3⟩)
      refine ⟨hca, hcb hb5, t₀, ?_, t₂, ?_, he⟩
      · dsimp only [oR]; rw [if_neg ha2]; split_ifs with h35
        · have h3a := h35.resolve_right ha5; rw [if_pos h3a] at hcond
          exact ⟨ht₀, hcr he h3 ▸ (h3iff h3a h3).mpr hcond⟩
        · exact ht₀
      · have nb3 : ¬ (8 * b.val = 3 * n ∨ 8 * b.val = 5 * n) := by clear * - hbn hb5; omega
        dsimp only [oR]; rw [if_neg hb2, if_neg nb3]; exact ht₂
  by_cases c1 : 0 < k₀.val ∧ 2 * k₀.val < n ∧ n < 2 * k₂.val
  · have nf : ¬ AUp n k₂ k₀ := fun g => by have := g.2.1; clear * - c1 this; omega
    rw [or_iff_left nf]; exact ahalf k₀ k₂ c1.1 c1.2.1 c1.2.2
  · by_cases c2 : 0 < k₂.val ∧ 2 * k₂.val < n ∧ n < 2 * k₀.val
    · have nf : ¬ AUp n k₀ k₂ := fun g => by have := g.2.1; clear * - c2 this; omega
      have ecp : (Cp n (0, k₀) ∧ Cp n (2, k₂)) ↔ (Cp n (0, k₂) ∧ Cp n (2, k₀)) := by
        have n0 : 2 * k₀.val ≠ n := by clear * - c2; omega
        have n2 : 2 * k₂.val ≠ n := by clear * - c2; omega
        dsimp only [Cp]; simp only [n0, n2, false_and, not_false_eq_true, true_and]; exact and_comm
      rw [or_iff_right nf, ← and_assoc, ecp, and_assoc, hsym k₀ k₂]
      exact ahalf k₂ k₀ c2.1 c2.2.1 c2.2.2
    · refine iff_of_false ?_ (by
        rintro (⟨g1, g2, g3, _⟩ | ⟨g1, g2, g3, _⟩); exacts [c1 ⟨g1, g2, g3⟩, c2 ⟨g1, g2, g3⟩])
      rintro ⟨_, hc₂, hpm⟩; obtain ⟨t₀, ht₀, t₂, ht₂, he⟩ := (hiff k₀ k₂).mp hpm
      have p0 := hop ht₀; have p2 := hop ht₂
      have hb2 : 2 * k₂.val ≠ n := fun e => hc₂.1 ⟨e, le_rfl⟩
      rw [hd0, hd2, neg_neg] at he
      have him := congr_arg Complex.im he; have hre := congr_arg Complex.re he
      simp only [Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re, Complex.add_im,
        Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_re, Complex.im_ofNat, Complex.re_ofNat, zero_mul, add_zero,
        sub_zero] at him hre
      have sgn : ∀ k : Fin n, (0 < k.val → 2 * k.val < n → 0 < Real.sin (2 * π * k.val / n)) ∧
          (n < 2 * k.val → Real.sin (2 * π * k.val / n) < 0) := fun k => by
        have hkl : (k.val : ℝ) < n := Nat.cast_lt.mpr k.isLt
        refine ⟨fun hp hl => Real.sin_pos_of_pos_of_lt_pi
          (div_pos (mul_pos (mul_pos two_pos hpi) (Nat.cast_pos.mpr hp)) hnr)
          ((div_lt_iff₀ hnr).mpr (by
            have hm := mul_lt_mul_of_pos_left (show 2 * (k.val : ℝ) < n by exact_mod_cast hl) hpi
            linarith only [hm])),
          fun hg => ?_⟩
        have : 0 < Real.sin (2 * π - 2 * π * k.val / n) := Real.sin_pos_of_pos_of_lt_pi
          (sub_pos.mpr ((div_lt_iff₀ hnr).mpr
            (by have hm := mul_lt_mul_of_pos_left hkl hpi; linarith only [hm]))) (by
            have hm := mul_lt_mul_of_pos_left (show (n : ℝ) < 2 * k.val by exact_mod_cast hg) hpi
            have hq : π < 2 * π * k.val / n := (lt_div_iff₀ hnr).mpr (by linarith only [hm])
            linarith only [hq])
        rwa [Real.sin_two_pi_sub, neg_pos] at this
      have hc0 : k₀.val = 0 → Real.sin (2 * π * k₀.val / n) = 0 ∧
          Real.cos (2 * π * k₀.val / n) = 1 := fun e => by
        rw [e, Nat.cast_zero, mul_zero, zero_div]; exact ⟨Real.sin_zero, Real.cos_zero⟩
      have hcases : k₀.val = 0 ∨ 2 * k₀.val = n ∨ k₂.val = 0 ∨
          (0 < k₀.val ∧ 2 * k₀.val < n ∧ 0 < k₂.val ∧ 2 * k₂.val < n) ∨
          (n < 2 * k₀.val ∧ n < 2 * k₂.val) := by clear * - c1 c2 hb2; omega
      rcases hcases with e0 | en | e2 | ⟨a1, a2, b1, b2⟩ | ⟨a3, b3⟩
      · rw [(hc0 e0).1] at him; rw [(hc0 e0).2] at hre
        have s2z := (mul_eq_zero.mp (by linarith only [him] : t₂ * Real.sin _ = 0)).resolve_left
          p2.ne'
        rcases (by clear * - hb2; omega : k₂.val = 0 ∨ (0 < k₂.val ∧ 2 * k₂.val < n) ∨
            n < 2 * k₂.val) with g | ⟨g1, g2⟩ | g
        · rw [g, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero] at hre
          linarith only [hre, p0, p2]
        · exact ((sgn k₂).1 g1 g2).ne' s2z
        · exact ((sgn k₂).2 g).ne s2z
      · have ha : 2 * π * k₀.val / n = π := (div_eq_iff hnr.ne').mpr (by
          have h : 2 * (k₀.val : ℝ) = n := by exact_mod_cast en
          linear_combination π * h)
        rw [ha, Real.sin_pi] at him; rw [ha, Real.cos_pi] at hre
        have s2z := (mul_eq_zero.mp (by linarith only [him] : t₂ * Real.sin _ = 0)).resolve_left
          p2.ne'
        rcases (by clear * - hb2; omega : k₂.val = 0 ∨ (0 < k₂.val ∧ 2 * k₂.val < n) ∨
            n < 2 * k₂.val) with g | ⟨g1, g2⟩ | g
        · dsimp only [oR] at ht₀; rw [if_pos en] at ht₀
          rw [g, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero] at hre
          linarith only [hre, ht₀.2, p2]
        · exact ((sgn k₂).1 g1 g2).ne' s2z
        · exact ((sgn k₂).2 g).ne s2z
      · rw [e2, Nat.cast_zero, mul_zero, zero_div, Real.sin_zero] at him
        rw [e2, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero] at hre
        have s0z := (mul_eq_zero.mp (by linarith only [him] : t₀ * Real.sin _ = 0)).resolve_left
          p0.ne'
        rcases (by clear * -; omega : k₀.val = 0 ∨ 2 * k₀.val = n ∨
            (0 < k₀.val ∧ 2 * k₀.val < n) ∨ n < 2 * k₀.val) with g | g | ⟨g1, g2⟩ | g
        · rw [(hc0 g).2] at hre; linarith only [hre, p0, p2]
        · have ha : 2 * π * k₀.val / n = π := (div_eq_iff hnr.ne').mpr (by
            have h : 2 * (k₀.val : ℝ) = n := by exact_mod_cast g
            linear_combination π * h)
          dsimp only [oR] at ht₀; rw [if_pos g] at ht₀
          rw [ha, Real.cos_pi] at hre; linarith only [hre, ht₀.2, p2]
        · exact ((sgn k₀).1 g1 g2).ne' s0z
        · exact ((sgn k₀).2 g).ne s0z
      · have q1 := mul_pos p0 ((sgn k₀).1 a1 a2); have q2 := mul_pos p2 ((sgn k₂).1 b1 b2)
        linarith only [him, q1, q2]
      · have q1 := mul_neg_of_pos_of_neg p0 ((sgn k₀).2 a3)
        have q2 := mul_neg_of_pos_of_neg p2 ((sgn k₂).2 b3)
        linarith only [him, q1, q2]
private def aoA (n k : ℕ) : ℕ := if 8 * k < 3 * n then 3 * n - 8 * k else 11 * n - 8 * k
private def aoB (n k : ℕ) : ℕ := if 5 * n < 8 * k then 8 * k - 5 * n else 8 * k + 3 * n
private def AjO (n : ℕ) (k₀ k₁ : Fin n) : Prop :=
  (8 * k₀.val < 3 * n ∨ 7 * n < 8 * k₀.val) ∧
  (5 * n < 8 * k₁.val ∨ 8 * k₁.val < n) ∧
  aoA n k₀.val + aoB n k₁.val < 4 * n
private def AiC (n : ℕ) (k₀ k₁ : Fin n) : Prop :=
  3 * n < 8 * k₀.val ∧ 8 * k₀.val < 7 * n ∧
  n < 8 * k₁.val ∧ 8 * k₁.val < 5 * n ∧
  (8 * k₀.val - 3 * n) + (5 * n - 8 * k₁.val) < 4 * n ∧
  (2 * k₀.val = n → 5 * n - 8 * k₁.val < 2 * n) ∧
  (2 * k₁.val = n → 8 * k₀.val - 3 * n < 2 * n) ∧
  (8 * k₁.val = 3 * n → 8 * k₀.val - 3 * n < n)
private lemma mac {n : ℕ} {k₀ k₁ : Fin n}
    (h1 : 3 * n < 8 * k₀.val) (h2 : 8 * k₀.val < 7 * n)
    (h3 : n < 8 * k₁.val) (h4 : 8 * k₁.val < 5 * n)
    (h5 : 8 * k₀.val < 8 * k₁.val + 2 * n) (h6 : 2 * k₀.val = n → 3 * n < 8 * k₁.val)
    (h7 : 2 * k₁.val = n → 8 * k₀.val < 5 * n) (h8 : 8 * k₁.val = 3 * n → 2 * k₀.val < n) :
    AiC n k₀ k₁ :=
  ⟨h1, h2, h3, h4, by omega, fun e => by have := h6 e; omega,
    fun e => by have := h7 e; omega, fun e => by have := h8 e; omega⟩
private lemma q37 {n : ℕ} (hpos : 0 < n) (k₀ k₁ : Fin n)
    (hk15 : 8 * k₁.val ≠ 5 * n)
    (hpar : 8 * k₀.val = 3 * n ∨ 8 * k₀.val = 7 * n ∨ 8 * k₁.val = n ∨ 8 * k₁.val = 5 * n) :
    ¬ ∃ t₀ ∈ oR n k₀, ∃ t₁ ∈ oR n k₁,
      t₀ * (Complex.exp (↑(-3 * π / 4) * Complex.I) * direction 0 k₀) =
        ↑(√2) + t₁ * (Complex.exp (↑(-3 * π / 4) * Complex.I) * direction 1 k₁) := by
  have hpi : 0 < π := Real.pi_pos
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
  have hs2 : 0 < √2 := s2p
  let e : ℂ := Complex.exp (↑(-3 * π / 4) * Complex.I)
  have hed : ∀ (j : Fin 4) (k : Fin n) (c : ℝ), (j.val : ℝ) / 2 - 3 / 4 = -c / 4 →
      e * direction j k = Complex.exp (↑(π * (2 * (k.val : ℝ) / n - c / 4)) * Complex.I) :=
    fun j k c hc => by
      rw [d_exp]; dsimp only [e]; rw [← Complex.exp_add]; congr 1
      have hc' := congr_arg Complex.ofReal hc
      push_cast at hc' ⊢; linear_combination (↑π * Complex.I) * hc'
  have hop : ∀ {k : Fin n} {t : ℝ}, t ∈ oR n k → 0 < t := fun {k t} ht => by
    dsimp only [oR] at ht; split_ifs at ht <;> [exact ht.1; exact ht.1; exact ht]
  have snz : ∀ (k : Fin n) (c : ℕ), c < 4 → 8 * k.val ≠ c * n → 8 * k.val ≠ (c + 4) * n →
      Real.sin (π * (2 * (k.val : ℝ) / n - (c : ℝ) / 4)) ≠ 0 := fun k c hc h1 h2 hs => by
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
    have hq : 2 * (k.val : ℝ) / n - (c : ℝ) / 4 = m :=
      mul_left_cancel₀ hpi.ne' (by linear_combination -hm)
    have hkl : 2 * (k.val : ℝ) / n < 2 := (div_lt_iff₀ hnr).mpr
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr k.isLt) two_pos)
    have hcl : (c : ℝ) < 4 := by exact_mod_cast hc
    have h0 : 0 ≤ 2 * (k.val : ℝ) / n := div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
      hnr.le
    have l1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by linarith only [hq, h0, hcl])
    have l2 : m < (2 : ℤ) := by
      have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      exact_mod_cast (show (m : ℝ) < 2 by linarith only [hq, hkl, hc0])
    rcases (by clear * - l1 l2; omega : m = 0 ∨ m = 1) with rfl | rfl
    · apply h1; have he : 2 * (k.val : ℝ) = (c : ℝ) / 4 * n :=
        (div_eq_iff hnr.ne').mp (by rw [Int.cast_zero] at hq; linarith only [hq])
      exact_mod_cast (show 8 * (k.val : ℝ) = c * n by linarith only [he])
    · apply h2; have he : 2 * (k.val : ℝ) = ((c : ℝ) + 4) / 4 * n :=
        (div_eq_iff hnr.ne').mp (by rw [Int.cast_one] at hq; linarith only [hq])
      exact_mod_cast (show 8 * (k.val : ℝ) = (c + 4 : ℕ) * n by push_cast; linarith only [he])
  have ev : ∀ (k : Fin n) (c : ℕ),
      (8 * k.val = c * n → π * (2 * (k.val : ℝ) / n - (c : ℝ) / 4) = 0) ∧
      (8 * k.val = (c + 4) * n → π * (2 * (k.val : ℝ) / n - (c : ℝ) / 4) = π) := fun k c =>
    ⟨fun h => by
      have he : 8 * (k.val : ℝ) = c * n := by exact_mod_cast h
      rw [show 2 * (k.val : ℝ) / n = (c : ℝ) / 4 from
        (div_eq_iff hnr.ne').mpr (by linarith only [he])]; ring,
     fun h => by
      have he : 8 * (k.val : ℝ) = (c + 4 : ℕ) * n := by exact_mod_cast h
      rw [show 2 * (k.val : ℝ) / n = (c : ℝ) / 4 + 1 from
        (div_eq_iff hnr.ne').mpr (by push_cast at he; linarith only [he])]; ring⟩
  rintro ⟨t₀, ht₀, t₁, ht₁, heq⟩
  have p0 := hop ht₀; have p1 := hop ht₁
  change (t₀ : ℂ) * (e * direction 0 k₀) = ↑(√2) + (t₁ : ℂ) * (e * direction 1 k₁) at heq
  rw [hed 0 k₀ (3 : ℕ) (by change ((0 : ℕ) : ℝ) / 2 - _ = _; norm_num only),
    hed 1 k₁ (1 : ℕ) (by change ((1 : ℕ) : ℝ) / 2 - _ = _; norm_num only)] at heq
  have him := congr_arg Complex.im heq; have hre := congr_arg Complex.re heq
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re,
    zero_mul, add_zero, sub_zero] at him hre
  clear hed hop heq; clear_value e
  rcases hpar with h03 | h07 | h11 | h15
  · rw [(ev k₀ 3).1 h03, Real.sin_zero, mul_zero] at him
    rw [(ev k₀ 3).1 h03, Real.cos_zero, mul_one] at hre
    by_cases h11 : 8 * k₁.val = n
    · have e1 := (ev k₁ 1).1 (by rwa [one_mul])
      dsimp only [oR] at ht₀
      rw [if_neg (by clear * - hpos h03; omega), if_pos (Or.inl h03)] at ht₀
      rw [e1, Real.cos_zero, mul_one] at hre; linarith only [hre, ht₀.2, p1]
    · exact snz k₁ 1 (Nat.ble_eq.mp rfl) (by rwa [one_mul]) hk15
        ((mul_eq_zero.mp (by linarith only [him])).resolve_left p1.ne')
  · rw [(ev k₀ 3).2 h07, Real.sin_pi, mul_zero] at him
    rw [(ev k₀ 3).2 h07, Real.cos_pi, mul_neg_one] at hre
    by_cases h11 : 8 * k₁.val = n
    · rw [(ev k₁ 1).1 (by rwa [one_mul]), Real.cos_zero, mul_one] at hre
      linarith only [hre, p0, p1, hs2]
    · exact snz k₁ 1 (Nat.ble_eq.mp rfl) (by rwa [one_mul]) hk15
        ((mul_eq_zero.mp (by linarith only [him])).resolve_left p1.ne')
  · have e1 := (ev k₁ 1).1 (by rwa [one_mul])
    rw [e1, Real.sin_zero, mul_zero, add_zero] at him
    rw [e1, Real.cos_zero, mul_one] at hre
    by_cases h03 : 8 * k₀.val = 3 * n
    · dsimp only [oR] at ht₀
      rw [if_neg (by clear * - hpos h03; omega), if_pos (Or.inl h03)] at ht₀
      rw [(ev k₀ 3).1 h03, Real.cos_zero, mul_one] at hre; linarith only [hre, ht₀.2, p1]
    · by_cases h07 : 8 * k₀.val = 7 * n
      · rw [(ev k₀ 3).2 h07, Real.cos_pi, mul_neg_one] at hre; linarith only [hre, p0, p1, hs2]
      · exact snz k₀ 3 (Nat.ble_eq.mp rfl) h03 h07 ((mul_eq_zero.mp him).resolve_left p0.ne')
  · exact hk15 h15
private lemma aj_p {n : ℕ} (hn : 0 < n) (j : Fin 4) (k₀ k₁ : Fin n)
    (hc₀ : Cp n (j, k₀)) (hc₁ : Cp n (rt j, k₁)) :
    pM (j, k₀) (rt j, k₁) ↔ (AjO n k₀ k₁ ∨ AiC n k₀ k₁) := by
  have hrot0 : pM (j, k₀) (rt j, k₁) ↔ pM (0, k₀) (1, k₁) := by
    fin_cases j
    · rfl
    · exact pm_r4 hn (0, k₀) (1, k₁)
    · exact (pm_r4 hn (1, k₀) (2, k₁)).trans (pm_r4 hn (0, k₀) (1, k₁))
    · exact (pm_r4 hn (2, k₀) (3, k₁)).trans
        ((pm_r4 hn (1, k₀) (2, k₁)).trans (pm_r4 hn (0, k₀) (1, k₁)))
  rw [hrot0]
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi : 0 < π := Real.pi_pos
  have hs2 : 0 < √2 := s2p
  let e : ℂ := Complex.exp (↑(-(3 * π / 4)) * Complex.I)
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have he_chord : e * (Complex.I - 1) = (√2 : ℂ) := by
    apply Complex.ext
    · simp only [e, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Real.cos_neg, Real.sin_neg,
        show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
    · simp only [e, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_im, Real.cos_neg, Real.sin_neg,
        show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
  have hpm_iff : pM (0, k₀) (1, k₁) ↔
      ∃ t₀ ∈ oR n k₀, ∃ t₁ ∈ oR n k₁,
        (t₀ : ℂ) * (e * direction 0 k₀) = (√2 : ℂ) + (t₁ : ℂ) * (e * direction 1 k₁) := by
    simp only [pM, tds hn]
    have hs0 : source 0 = 1 := rfl
    have hs1 : source 1 = Complex.I := rfl
    constructor
    · rintro ⟨z, ⟨t₀, ht₀, rfl⟩, ⟨t₁, ht₁, h⟩⟩; refine ⟨t₀, ht₀, t₁, ht₁, ?_⟩; rw [hs0, hs1] at h
      calc (t₀ : ℂ) * (e * direction 0 k₀) = e * ((t₀ : ℂ) * direction 0 k₀) := by ring
        _ = e * ((Complex.I - 1) + (t₁ : ℂ) * direction 1 k₁) := by
            congr 1; linear_combination -h
        _ = (√2 : ℂ) + (t₁ : ℂ) * (e * direction 1 k₁) := by rw [mul_add, he_chord]; ring
    · rintro ⟨t₀, ht₀, t₁, ht₁, h⟩; refine ⟨_, ⟨t₀, ht₀, rfl⟩, ⟨t₁, ht₁, ?_⟩⟩; rw [hs0, hs1]
      apply mul_left_cancel₀ he_ne
      calc e * (Complex.I + (t₁ : ℂ) * direction 1 k₁) =
            e * 1 + (e * (Complex.I - 1) + (t₁ : ℂ) * (e * direction 1 k₁)) := by ring
        _ = e * (1 + (t₀ : ℂ) * direction 0 k₀) := by rw [he_chord, ← h]; ring
  have hop_pos : ∀ {k : Fin n} {t : ℝ}, t ∈ oR n k → 0 < t := by
    intro k t ht; simp only [oR] at ht
    split_ifs at ht <;> [exact ht.1; exact ht.1; exact ht]
  have hed0 : e * direction 0 k₀ =
      Complex.exp (↑(π * (2 * (k₀.val : ℝ) / n - 3 / 4)) * Complex.I) := by
    rw [d_exp]; have v0 : (0 : Fin 4).val = 0 := rfl; simp only [e, v0, Nat.cast_zero]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hed1 : e * direction 1 k₁ =
      Complex.exp (↑(π * (2 * (k₁.val : ℝ) / n - 1 / 4)) * Complex.I) := by
    rw [d_exp]; have v1 : (1 : Fin 4).val = 1 := rfl; simp only [e, v1, Nat.cast_one]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hpm_iff]
  by_cases hpar : 8 * k₀.val = 3 * n ∨ 8 * k₀.val = 7 * n ∨ 8 * k₁.val = n ∨ 8 * k₁.val = 5 * n
  · constructor
    · rintro ⟨t₀, ht₀, t₁, ht₁, heq⟩
      have he_eq : e = Complex.exp (↑(-3 * π / 4) * Complex.I) := by
        dsimp only [e]; congr 2; push_cast; ring
      exfalso; refine q37 hn k₀ k₁ hc₁.2 hpar ⟨t₀, ht₀, t₁, ht₁, ?_⟩
      change (t₀ : ℂ) * (e * direction 0 k₀) = ↑(√2) + (t₁ : ℂ) * (e * direction 1 k₁) at heq
      rwa [he_eq] at heq
    · clear hed0 hed1 hop_pos hpm_iff he_chord he_ne hs2 hpi hnr hrot0 hc₀ hc₁
      clear_value e; clear * - hpar; rintro (⟨h1, h2, _⟩ | ⟨h1, h2, h3, h4, _⟩) <;>
        (rcases hpar with h|h|h|h <;> omega)
  obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = (if 8 * k₀.val < 7 * n then π * (2 * (k₀.val : ℝ) / n - 3 / 4)
      else π * (2 * (k₀.val : ℝ) / n - 11 / 4)) := ⟨_, rfl⟩
  obtain ⟨β, hβ_def⟩ : ∃ β : ℝ, β = (if 8 * k₁.val < n then π * (-3 / 4 - 2 * (k₁.val : ℝ) / n)
      else π * (5 / 4 - 2 * (k₁.val : ℝ) / n)) := ⟨_, rfl⟩
  have hk0lt : (k₀.val : ℝ) < n := Nat.cast_lt.mpr k₀.isLt
  have hk1lt : (k₁.val : ℝ) < n := Nat.cast_lt.mpr k₁.isLt
  have dn : ∀ x : ℝ, x / (n : ℝ) * (4 * (n : ℝ)) = 4 * x := fun x => by
    rw [mul_comm (4 : ℝ), ← mul_assoc, div_mul_cancel₀ x hnr.ne', mul_comm]
  have h4n : (4 * (n : ℝ)) ≠ 0 := by positivity
  have hαn : 8 * k₀.val < 3 * n ∨ 7 * n < 8 * k₀.val →
      α = -(π * (aoA n k₀.val : ℝ) / (4 * n)) := by
    intro h; rw [hα_def]; simp only [aoA]; rcases h with h1|h2
    · rw [if_pos (by omega), if_pos h1, Nat.cast_sub h1.le, ← neg_div, eq_div_iff h4n]
      push_cast; rw [mul_assoc, sub_mul, dn]; ring
    · rw [if_neg (by omega), if_neg (by omega), Nat.cast_sub (by omega : 8 * k₀.val ≤ 11 * n),
        ← neg_div, eq_div_iff h4n]; push_cast; rw [mul_assoc, sub_mul, dn]; ring
  have hαp : 3 * n < 8 * k₀.val ∧ 8 * k₀.val < 7 * n →
      α = π * ((8 * k₀.val - 3 * n : ℕ) : ℝ) / (4 * n) := by
    rintro ⟨h1, h2⟩; rw [hα_def, if_pos h2, Nat.cast_sub h1.le, eq_div_iff h4n]
    push_cast; rw [mul_assoc, sub_mul, dn]; ring
  have hβn : 5 * n < 8 * k₁.val ∨ 8 * k₁.val < n →
      β = -(π * (aoB n k₁.val : ℝ) / (4 * n)) := by
    intro h; rw [hβ_def]; simp only [aoB]; rcases h with h1|h2
    · rw [if_neg (by omega), if_pos h1, Nat.cast_sub h1.le, ← neg_div, eq_div_iff h4n]
      push_cast; rw [mul_assoc, sub_mul, dn]; ring
    · rw [if_pos h2, if_neg (by omega), ← neg_div, eq_div_iff h4n]
      push_cast; rw [mul_assoc, sub_mul, dn]; ring
  have hβp : n < 8 * k₁.val ∧ 8 * k₁.val < 5 * n →
      β = π * ((5 * n - 8 * k₁.val : ℕ) : ℝ) / (4 * n) := by
    rintro ⟨h1, h2⟩; rw [hβ_def, if_neg (by omega : ¬ 8 * k₁.val < n), Nat.cast_sub h2.le,
      eq_div_iff h4n]; push_cast; rw [mul_assoc, sub_mul, dn]; ring
  have hαc : ((8 * k₀.val < 3 * n ∨ 7 * n < 8 * k₀.val) ∧ -π < α ∧ α < 0) ∨
      ((3 * n < 8 * k₀.val ∧ 8 * k₀.val < 7 * n) ∧ 0 < α ∧ α < π) := by
    by_cases hmid : 3 * n < 8 * k₀.val ∧ 8 * k₀.val < 7 * n
    · right; refine ⟨hmid, ?_, ?_⟩
      · rw [hαp hmid]
        have : (0 : ℝ) < (8 * k₀.val - 3 * n : ℕ) :=
          Nat.cast_pos.mpr (by clear_value e; clear * - hmid; omega)
        positivity
      · rw [hαp hmid, div_lt_iff₀ (mul_pos four_pos hnr)]
        have hr : ((8 * k₀.val - 3 * n : ℕ) : ℝ) < 4 * n := by
          exact_mod_cast (show 8 * k₀.val - 3 * n < 4 * n by clear_value e; clear * - hmid; omega)
        exact mul_lt_mul_of_pos_left hr hpi
    · have hout : 8 * k₀.val < 3 * n ∨ 7 * n < 8 * k₀.val := by
        have n1 : 8 * k₀.val ≠ 3 * n := fun h => hpar (Or.inl h)
        have n2 : 8 * k₀.val ≠ 7 * n := fun h => hpar (Or.inr (Or.inl h))
        clear_value e; clear * - hmid n1 n2; omega
      have ha_b : 0 < aoA n k₀.val ∧ aoA n k₀.val < 4 * n := by
        have hk := k₀.isLt; clear_value e; clear * - hout hk; dsimp only [aoA]; split_ifs <;> omega
      left; refine ⟨hout, ?_, ?_⟩
      · rw [hαn hout, neg_lt_neg_iff, div_lt_iff₀ (mul_pos four_pos hnr)]
        exact mul_lt_mul_of_pos_left (by exact_mod_cast ha_b.2) hpi
      · rw [hαn hout, neg_neg_iff_pos]
        exact div_pos (mul_pos hpi (Nat.cast_pos.mpr ha_b.1)) (mul_pos four_pos hnr)
  have hβc : ((5 * n < 8 * k₁.val ∨ 8 * k₁.val < n) ∧ -π < β ∧ β < 0) ∨
      ((n < 8 * k₁.val ∧ 8 * k₁.val < 5 * n) ∧ 0 < β ∧ β < π) := by
    by_cases hmid : n < 8 * k₁.val ∧ 8 * k₁.val < 5 * n
    · right; refine ⟨hmid, ?_, ?_⟩
      · rw [hβp hmid]
        exact div_pos (mul_pos hpi (Nat.cast_pos.mpr (by clear_value e; clear * - hmid; omega)))
          (mul_pos four_pos hnr)
      · rw [hβp hmid, div_lt_iff₀ (mul_pos four_pos hnr)]
        have hr : ((5 * n - 8 * k₁.val : ℕ) : ℝ) < 4 * n := by
          exact_mod_cast (show 5 * n - 8 * k₁.val < 4 * n by clear_value e; clear * - hmid; omega)
        exact mul_lt_mul_of_pos_left hr hpi
    · have hout : 5 * n < 8 * k₁.val ∨ 8 * k₁.val < n := by
        have n1 : 8 * k₁.val ≠ n := fun h => hpar (Or.inr (Or.inr (Or.inl h)))
        have n2 : 8 * k₁.val ≠ 5 * n := fun h => hpar (Or.inr (Or.inr (Or.inr h)))
        clear_value e; clear * - hmid n1 n2; omega
      have hb_b : 0 < aoB n k₁.val ∧ aoB n k₁.val < 4 * n := by
        have hk := k₁.isLt; clear_value e; clear * - hout hk; dsimp only [aoB]; split_ifs <;> omega
      left; refine ⟨hout, ?_, ?_⟩
      · rw [hβn hout, neg_lt_neg_iff, div_lt_iff₀ (mul_pos four_pos hnr)]
        exact mul_lt_mul_of_pos_left (by exact_mod_cast hb_b.2) hpi
      · rw [hβn hout, neg_neg_iff_pos]
        exact div_pos (mul_pos hpi (Nat.cast_pos.mpr hb_b.1)) (mul_pos four_pos hnr)
  have hα_b : -π < α ∧ α < π := hαc.elim (fun ⟨_, h1, h2⟩ => ⟨h1, h2.trans hpi⟩)
    (fun ⟨_, h1, h2⟩ => ⟨(neg_lt_zero.mpr hpi).trans h1, h2⟩)
  have hβ_b : -π < β ∧ β < π := hβc.elim (fun ⟨_, h1, h2⟩ => ⟨h1, h2.trans hpi⟩)
    (fun ⟨_, h1, h2⟩ => ⟨(neg_lt_zero.mpr hpi).trans h1, h2⟩)
  have hα0 : α ≠ 0 := hαc.elim (fun ⟨_, _, h⟩ => h.ne) (fun ⟨_, h, _⟩ => h.ne')
  have hβ0 : β ≠ 0 := hβc.elim (fun ⟨_, _, h⟩ => h.ne) (fun ⟨_, h, _⟩ => h.ne')
  have hu0 : e * direction 0 k₀ = Complex.exp (↑α * Complex.I) := by
    rw [hed0, hα_def]; split_ifs
    · rfl
    · rw [← q01 _ (-1)]
      congr 1; push_cast; ring
  have hu1 : e * direction 1 k₁ = Complex.exp (↑(π - β) * Complex.I) := by
    rw [hed1, hβ_def]; split_ifs
    · rw [← q01 _ 1]
      congr 1; push_cast; ring
    · congr 1; push_cast; ring
  clear hed0 hed1 hα_def hβ_def he_chord he_ne hrot0
  have hcram : ∀ {t₀ t₁ : ℝ},
      (t₀ : ℂ) * Complex.exp (↑α * Complex.I) =
        (√2 : ℂ) + (t₁ : ℂ) * Complex.exp (↑(π - β) * Complex.I) →
      Real.sin (α + β) ≠ 0 →
      t₀ = √2 * Real.sin β / Real.sin (α + β) ∧ t₁ = √2 * Real.sin α / Real.sin (α + β) := by
    intro t₀ t₁ heq hsnz
    have hcr : crs2 (Complex.exp (↑α * Complex.I)) (Complex.exp (↑(π - β) * Complex.I)) =
        Real.sin (α + β) := by
      simp only [crs2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Real.cos_pi_sub, Real.sin_pi_sub]; rw [Real.sin_add]; ring
    have hnp : crs2 (Complex.exp (↑α * Complex.I)) (Complex.exp (↑(π - β) * Complex.I)) ≠ 0 :=
      hcr ▸ hsnz
    have hlu := liu hnp (by simpa only [zero_add] using heq)
      (q15 (s₁ := 0) (s₂ := (√2 : ℂ)) hnp)
    rw [sub_zero, hcr] at hlu;
      simp only [crs2, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hlu
    exact hlu
  have h4np : (0 : ℝ) < 4 * n := mul_pos four_pos hnr
  have hsni : ∀ a b : ℕ,
      π * (a : ℝ) / (4 * n) + π * (b : ℝ) / (4 * n) < π ↔ a + b < 4 * n := fun a b => by
    rw [← add_div, div_lt_iff₀ h4np, ← mul_add]
    constructor <;> intro h
    · have h1 : (a : ℝ) + b < 4 * n := lt_of_mul_lt_mul_left h hpi.le
      exact_mod_cast h1
    · exact mul_lt_mul_of_pos_left (by exact_mod_cast h) hpi
  have hhi : ∀ a : ℕ, π * (a : ℝ) / (4 * n) < π / 2 ↔ a < 2 * n := fun a => by
    rw [div_lt_div_iff₀ h4np two_pos]
    constructor <;> intro h
    · exact_mod_cast lt_of_mul_lt_mul_left (show π * (a : ℝ) < π * (2 * n) by linarith only [h])
        hpi.le
    · have := mul_lt_mul_of_pos_left (show (a : ℝ) < 2 * n by exact_mod_cast h) hpi
      linarith only [this]
  have hqi : ∀ a : ℕ, π * (a : ℝ) / (4 * n) < π / 4 ↔ a < n := fun a => by
    rw [div_lt_div_iff₀ h4np four_pos]; refine ⟨fun h => ?_, fun h => ?_⟩
    · exact_mod_cast lt_of_mul_lt_mul_left (show π * (a : ℝ) < π * n by linarith only [h]) hpi.le
    · have := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) hpi; linarith only [this]
  have hchord := crm_i hs2 hα_b hβ_b hα0 hβ0
  rw [hu0, hu1]
  constructor
  · rintro ⟨t₀, ht₀, t₁, ht₁, heq⟩
    rcases hchord.mp ⟨t₀, hop_pos ht₀, t₁, hop_pos ht₁, heq⟩ with ⟨h1, h2, h3⟩|⟨h1, h2, h3⟩
    · right
      have hm0 : 3 * n < 8 * k₀.val ∧ 8 * k₀.val < 7 * n :=
        hαc.elim (fun ⟨_, _, hn0⟩ => absurd h1 (not_lt_of_gt hn0)) And.left
      have hm1 : n < 8 * k₁.val ∧ 8 * k₁.val < 5 * n :=
        hβc.elim (fun ⟨_, _, hn1⟩ => absurd h2 (not_lt_of_gt hn1)) And.left
      have hsum : (8 * k₀.val - 3 * n) + (5 * n - 8 * k₁.val) < 4 * n := by
            rw [← hsni]; rwa [hαp hm0, hβp hm1] at h3
      have hspos : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (add_pos h1 h2) h3
      obtain ⟨ht0eq, ht1eq⟩ := hcram heq hspos.ne'
      refine ⟨hm0.1, hm0.2, hm1.1, hm1.2, hsum, ?_, ?_, ?_⟩
      · intro hd0
        have ht0lt : t₀ < 2 := by dsimp only [oR] at ht₀; rw [if_pos hd0] at ht₀; exact ht₀.2
        have hαeq : α = π / 4 := by
          rw [hαp hm0, show 8 * k₀.val - 3 * n = n by clear_value e; clear * - hd0; omega,
            div_eq_iff h4n]; ring
        have hs' : 0 < Real.sin (β + π / 4) := by rwa [add_comm, ← hαeq]
        have hβlt := (sr2_i h2 hβ_b.2 hs').mp
          (by rwa [add_comm, ← hαeq, ← ht0eq])
        rwa [hβp hm1, hhi] at hβlt
      · intro hd1
        have ht1lt : t₁ < 2 := by dsimp only [oR] at ht₁; rw [if_pos hd1] at ht₁; exact ht₁.2
        have hβeq : β = π / 4 := by
          rw [hβp hm1, show 5 * n - 8 * k₁.val = n by clear_value e; clear * - hd1; omega,
            div_eq_iff h4n]; ring
        have hs' : 0 < Real.sin (α + π / 4) := by rwa [← hβeq]
        have hαlt := (sr2_i h1 hα_b.2 hs').mp (by rwa [← hβeq, ← ht1eq])
        rwa [hαp hm0, hhi] at hαlt
      · intro hs1
        have ht1lt : t₁ < √2 := by
          have hne2 : 2 * k₁.val ≠ n := by clear_value e; clear * - hn hs1; omega
          dsimp only [oR] at ht₁; rw [if_neg hne2, if_pos (Or.inl hs1)] at ht₁; exact ht₁.2
        have hβeq : β = π / 2 := by
          rw [hβp hm1, show 5 * n - 8 * k₁.val = 2 * n by clear_value e; clear * - hs1; omega,
            div_eq_iff h4n]
          push_cast; ring
        have hs' : 0 < Real.sin (α + π / 2) := by rwa [← hβeq]
        have hαlt := (srs_i h1 (by linarith only [h3, hβeq]) hs').mp (by rwa [← hβeq, ← ht1eq])
        rwa [hαp hm0, hqi] at hαlt
    · left
      have ho0 : 8 * k₀.val < 3 * n ∨ 7 * n < 8 * k₀.val :=
        hαc.elim And.left (fun ⟨_, hp0, _⟩ => absurd h1 (not_lt_of_gt hp0))
      have ho1 : 5 * n < 8 * k₁.val ∨ 8 * k₁.val < n :=
        hβc.elim And.left (fun ⟨_, hp1, _⟩ => absurd h2 (not_lt_of_gt hp1))
      refine ⟨ho0, ho1, (hsni _ _).mp ?_⟩
      rw [hαn ho0, hβn ho1] at h3; linarith only [h3]
  · rintro (⟨ho0, ho1, hsum⟩ | ⟨h0a, h0b, h1a, h1b, hsum, hd0, hd1, hs1⟩)
    · have h1 : α < 0 := by
        rcases hαc with ⟨_, _, hn0⟩|⟨hm, _⟩; · exact hn0
        · clear_value e; clear * - ho0 hm; omega
      have h2 : β < 0 := by
        rcases hβc with ⟨_, _, hn1⟩|⟨hm, _⟩; · exact hn1
        · clear_value e; clear * - ho1 hm; omega
      have h3 : -π < α + β := by
        have hs := (hsni _ _).mpr hsum; rw [hαn ho0, hβn ho1]; linarith only [hs]
      obtain ⟨t₀, ht₀, t₁, ht₁, heq⟩ := hchord.mpr (Or.inr ⟨h1, h2, h3⟩)
      refine ⟨t₀, ?_, t₁, ?_, heq⟩
      · have ⟨n1, n2⟩ : 2 * k₀.val ≠ n ∧ ¬(8 * k₀.val = 3 * n ∨ 8 * k₀.val = 5 * n) := by
          clear_value e; clear * - ho0; omega
        dsimp only [oR]; rw [if_neg n1, if_neg n2]; exact ht₀
      · have ⟨n1, n2⟩ : 2 * k₁.val ≠ n ∧ ¬(8 * k₁.val = 3 * n ∨ 8 * k₁.val = 5 * n) := by
          clear_value e; clear * - ho1; omega
        dsimp only [oR]; rw [if_neg n1, if_neg n2]; exact ht₁
    · have h1 : 0 < α := by
        rcases hαc with ⟨ho, _⟩|⟨_, hp0, _⟩
        · clear_value e; clear * - ho h0a h0b; omega
        · exact hp0
      have h2 : 0 < β := by
        rcases hβc with ⟨ho, _⟩|⟨_, hp1, _⟩
        · clear_value e; clear * - ho h1a h1b; omega
        · exact hp1
      have h3 : α + β < π := by
        rw [hαp ⟨h0a, h0b⟩, hβp ⟨h1a, h1b⟩]; exact (hsni _ _).mpr hsum
      obtain ⟨t₀, ht₀, t₁, ht₁, heq⟩ := hchord.mpr (Or.inl ⟨h1, h2, h3⟩)
      have hspos : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (add_pos h1 h2) h3
      obtain ⟨ht0eq, ht1eq⟩ := hcram heq hspos.ne'
      refine ⟨t₀, ?_, t₁, ?_, heq⟩
      · have no0 : ¬(8 * k₀.val = 3 * n ∨ 8 * k₀.val = 5 * n) :=
          fun h => h.elim (ne_of_gt h0a) hc₀.2
        dsimp only [oR]; by_cases h20 : 2 * k₀.val = n
        · rw [if_pos h20]; refine ⟨ht₀, ?_⟩
          have hαeq : α = π / 4 := by
            rw [hαp ⟨h0a, h0b⟩, show 8 * k₀.val - 3 * n = n by clear_value e; clear * - h20; omega,
              div_eq_iff h4n]; ring
          rw [ht0eq, hαeq, add_comm]; exact (sr2_i h2 hβ_b.2 (by rwa [add_comm, ← hαeq])).mpr
            (by rw [hβp ⟨h1a, h1b⟩, hhi]; exact hd0 h20)
        · rw [if_neg h20, if_neg no0]; exact ht₀
      · dsimp only [oR]; split_ifs with h21 h35
        · refine ⟨ht₁, ?_⟩
          have hβeq : β = π / 4 := by
            rw [hβp ⟨h1a, h1b⟩, show 5 * n - 8 * k₁.val = n by clear_value e; clear * - h21; omega,
              div_eq_iff h4n]; ring
          rw [ht1eq, hβeq]; exact (sr2_i h1 hα_b.2 (by rwa [← hβeq])).mpr
            (by rw [hαp ⟨h0a, h0b⟩, hhi]; exact hd1 h21)
        · refine ⟨ht₁, ?_⟩
          have h31 : 8 * k₁.val = 3 * n := h35.resolve_right hc₁.2
          have hβeq : β = π / 2 := by
            rw [hβp ⟨h1a, h1b⟩,
              show 5 * n - 8 * k₁.val = 2 * n by clear_value e; clear * - h31; omega,
              div_eq_iff h4n]
            push_cast; ring
          rw [ht1eq, hβeq]; exact (srs_i h1 (by linarith only [h3, hβeq]) (by rwa [← hβeq])).mpr
            (by rw [hαp ⟨h0a, h0b⟩, hqi]; exact hs1 h31)
        · exact ht₁
private lemma sr2m (m : ℕ) : 2 * ∑ i ∈ Finset.range m, i = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => rfl
    | succ k => simp only [Nat.add_sub_cancel]; ring
private lemma q40 (K : ℕ) :
    2 * ((Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter
      fun ij : ℕ × ℕ => ij.1 + ij.2 ≤ K).card = (K + 1) * (K + 2) := by
  have hbi : ((Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter
      fun ij : ℕ × ℕ => ij.1 + ij.2 ≤ K) =
      (Finset.range (K + 1)).biUnion fun i => {i} ×ˢ Finset.range (K + 1 - i) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hi, _⟩, hle⟩; exact ⟨i, hi, rfl, by omega⟩
    · rintro ⟨i', hi', rfl, hj⟩; exact ⟨⟨hi', by omega⟩, by omega⟩
  have hdj : (Finset.range (K + 1) : Set ℕ).PairwiseDisjoint
      fun i => ({i} : Finset ℕ) ×ˢ Finset.range (K + 1 - i) := fun i _ j _ hij =>
    Finset.disjoint_left.mpr fun p h1 h2 => hij ((Finset.mem_singleton.mp (Finset.mem_product.mp
      h1).1).symm.trans (Finset.mem_singleton.mp (Finset.mem_product.mp h2).1))
  rw [hbi, Finset.card_biUnion hdj]
  simp only [Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]
  have hrev : ∑ i ∈ Finset.range (K + 1), (K + 1 - i) =
      ∑ j ∈ Finset.range (K + 1), (j + 1) := by
    refine Finset.sum_bij (fun i _ => K - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
    · intro b hb; rw [Finset.mem_range] at hb;
        exact ⟨K - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_range] at hi; omega
  rw [hrev, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    mul_add, sr2m (K + 1), Nat.add_sub_cancel]
  ring
private lemma q07 {n r : ℕ} (hr1 : 1 ≤ r) (hr8 : r ≤ 8) :
    2 * (((Finset.range n ×ˢ Finset.range n).filter fun ij : ℕ × ℕ =>
      (r + 8 * ij.1) + (r + 8 * ij.2) < 4 * n)).card =
      if 4 * n ≤ 2 * r then 0
      else ((4 * n - 2 * r - 1) / 8 + 1) * ((4 * n - 2 * r - 1) / 8 + 2) := by
  split_ifs with hle
  · convert mul_zero 2; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨i, j⟩ _; omega
  · set K := (4 * n - 2 * r - 1) / 8
    have heq : ((Finset.range n ×ˢ Finset.range n).filter fun ij : ℕ × ℕ =>
        (r + 8 * ij.1) + (r + 8 * ij.2) < 4 * n) =
        ((Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter fun ij : ℕ × ℕ =>
        ij.1 + ij.2 ≤ K) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    rw [heq]; exact q40 K
open scoped Classical in
private lemma c_aU {n : ℕ} (hn : 3 ≤ n) :
    2 * ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
      AUp n kk.1 kk.2).card =
      if n % 2 = 1 then (n / 2) * (n / 2 + 1)
      else if n % 8 = 0 then 2 * (8 * (n / 8) ^ 2 + 3 - 11 * (n / 8))
      else (n / 2 - 1) * (n / 2 - 2) := by
  let g (a : ℕ) : ℕ := ((Finset.Ioo (n / 2) n).filter fun b =>
    8 * b ≠ 5 * n ∧ if 8 * a = 3 * n then 8 * b < 5 * n else 2 * b < n + 2 * a).card
  have hfib : ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
      AUp n kk.1 kk.2).card = ∑ a ∈ Finset.Ico 1 ((n + 1) / 2), g a := by
    rw [Finset.card_filter, Finset.sum_product]
    have h1 : ∀ a : Fin n, (∑ b : Fin n, if AUp n a b then 1 else 0) =
        if a.val ∈ Finset.Ico 1 ((n + 1) / 2) then g a.val else 0 := fun a => by
      by_cases ha : a.val ∈ Finset.Ico 1 ((n + 1) / 2)
      · rw [if_pos ha, ← Finset.card_filter]; rw [Finset.mem_Ico] at ha; dsimp only [g]
        have ha2 : 0 < a.val ∧ 2 * a.val < n := by clear * - ha; omega
        refine Finset.card_bij (fun b _ => b.val) (fun b hb => ?_)
          (fun _ _ _ _ => Fin.ext) (fun b hb => ?_)
        · rw [Finset.mem_filter] at hb ⊢
          obtain ⟨_, _, _, hb1, hb5, hbc⟩ := hb
          exact ⟨Finset.mem_Ioo.mpr ⟨by clear * - hb1; omega, b.isLt⟩, hb5, hbc⟩
        · rw [Finset.mem_filter, Finset.mem_Ioo] at hb
          obtain ⟨⟨hb1, hb2⟩, hb5, hbc⟩ := hb
          exact ⟨⟨b, hb2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ha2.1, ha2.2, by dsimp only; clear * - hb1; omega, hb5, hbc⟩, rfl⟩
      · rw [if_neg ha]; refine Finset.sum_eq_zero fun b _ => if_neg fun h =>
          ha (Finset.mem_Ico.mpr ?_)
        have x1 := h.1; have x2 := h.2.1; clear * - x1 x2; omega
    simp_rw [h1]; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun a _ => a.val) (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ => Fin.ext) (fun a ha => ?_) (fun _ _ => rfl)
    have hlt : a < n := by rw [Finset.mem_Ico] at ha; clear * - ha hn; omega
    exact ⟨⟨a, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hsp0 : ∀ k : ℕ, 2 * ∑ a ∈ Finset.Ico 1 k, (a - 1) = (k - 1) * (k - 2) := fun k => by
    rcases k with _ | k
    · rfl
    · have : ∑ a ∈ Finset.Ico 1 (k + 1), (a - 1) = ∑ i ∈ Finset.range k, i := by
        rw [← Finset.sum_Ico_add' (fun x => x - 1) 0 k 1, Finset.range_eq_Ico]; rfl
      rw [this, sr2m]; rfl
  have hflt : ∀ {q a : ℕ}, n = 2 * q → 1 ≤ a → a < q → 8 * a ≠ 3 * n →
      (∀ b, q < b → b < q + a → 8 * b ≠ 5 * n) → g a = a - 1 := fun {q a} hnq ha1 haq h3 h5 => by
    have : ((Finset.Ioo (n / 2) n).filter fun b =>
        8 * b ≠ 5 * n ∧ if 8 * a = 3 * n then 8 * b < 5 * n else 2 * b < n + 2 * a) =
        Finset.Ico (q + 1) (q + a) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico, if_neg h3]
      exact ⟨fun h => by clear * - hnq ha1 haq h; omega,
        fun h => ⟨by clear * - hnq haq h; omega, h5 b (by clear * - h; omega) h.2,
          by clear * - hnq h; omega⟩⟩
    dsimp only [g]; rw [this, Nat.card_Ico]; clear * -; omega
  rw [hfib]; split_ifs with hodd h8
  · set q := n / 2; have hnq : n = 2 * q + 1 := by dsimp only [q]; clear * - hodd; omega
    clear_value q; clear hfib hflt hodd
    have hd : (n + 1) / 2 = q + 1 := by clear * - hnq; omega
    have ht : ∀ a ∈ Finset.Ico 1 (q + 1), g a = a := fun a ha => by
      rw [Finset.mem_Ico] at ha; have h3 : 8 * a ≠ 3 * n := by clear * - hnq; omega
      have : ((Finset.Ioo (n / 2) n).filter fun b =>
          8 * b ≠ 5 * n ∧ if 8 * a = 3 * n then 8 * b < 5 * n else 2 * b < n + 2 * a) =
          Finset.Ico (q + 1) (q + 1 + a) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico, if_neg h3]
        clear * - hnq ha; omega
      dsimp only [g]; rw [this, Nat.card_Ico]; clear * -; omega
    rw [hd, Finset.sum_congr rfl ht]
    have h0 : ∑ a ∈ Finset.Ico 1 (q + 1), a = ∑ a ∈ Finset.range (q + 1), a := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ q), zero_add]
    rw [h0, sr2m, Nat.add_sub_cancel, mul_comm]
  · set m := n / 8; have hnm : n = 8 * m := emd h8; have hm : 1 ≤ m := by omega
    clear_value m; clear hfib hodd h8
    have hnq : n = 2 * (4 * m) := by clear * - hnm; omega
    have hd : (n + 1) / 2 = 4 * m := by clear * - hnm; omega
    have ht : ∀ a ∈ Finset.Ico 1 (4 * m), g a +
        (if a ≤ m then 0 else if a = 3 * m then 2 * m else 1) = a - 1 := fun a ha => by
      rw [Finset.mem_Ico] at ha; split_ifs with h1 h3
      · rw [add_zero]; exact hflt hnq ha.1 ha.2 (by clear * - hnm hm h1; omega)
          fun b _ hb2 => by clear * - hnm h1 hb2; omega
      · have e3 : 8 * a = 3 * n := by clear * - hnm h3; omega
        have : ((Finset.Ioo (n / 2) n).filter fun b =>
            8 * b ≠ 5 * n ∧ if 8 * a = 3 * n then 8 * b < 5 * n else 2 * b < n + 2 * a) =
            Finset.Ico (4 * m + 1) (5 * m) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico, if_pos e3]
          clear * - hnm hm; omega
        dsimp only [g]; rw [this, Nat.card_Ico]; clear * - hm h3; omega
      · have e3 : 8 * a ≠ 3 * n := by clear * - hnm h3; omega
        have : ((Finset.Ioo (n / 2) n).filter fun b =>
            8 * b ≠ 5 * n ∧ if 8 * a = 3 * n then 8 * b < 5 * n else 2 * b < n + 2 * a) =
            (Finset.Ico (4 * m + 1) (4 * m + a)).erase (5 * m) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_erase, Finset.mem_Ico,
            if_neg e3]; clear * - hnm hm ha h1; omega
        have hmem : 5 * m ∈ Finset.Ico (4 * m + 1) (4 * m + a) :=
          Finset.mem_Ico.mpr (by clear * - hm h1; omega)
        dsimp only [g]; rw [this, Finset.card_erase_of_mem hmem, Nat.card_Ico]
        clear * - hm h1; omega
    have hbase := Finset.sum_congr (rfl : Finset.Ico 1 (4 * m) = _) ht
    rw [Finset.sum_add_distrib] at hbase
    have hpen : ∑ a ∈ Finset.Ico 1 (4 * m),
        (if a ≤ m then 0 else if a = 3 * m then 2 * m else 1) = 5 * m - 2 := by
      have hsp : ∀ a ∈ Finset.Ico 1 (4 * m),
          (if a ≤ m then 0 else if a = 3 * m then 2 * m else 1) =
          (if m < a then 1 else 0) + (if a = 3 * m then 2 * m - 1 else 0) :=
        fun a _ => by clear * - hm; split_ifs <;> omega
      rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib, ← Finset.card_filter,
        Finset.sum_ite_eq', if_pos (Finset.mem_Ico.mpr (by clear * - hm; omega))]
      have : ((Finset.Ico 1 (4 * m)).filter fun a => m < a) = Finset.Ico (m + 1) (4 * m) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_Ico]; clear * - hm; omega
      rw [this, Nat.card_Ico]; clear * - hm; omega
    have h2 := congr_arg (2 * ·) hbase; rw [mul_add, hpen, hsp0 (4 * m)] at h2
    have hid : (4 * m - 1) * (4 * m - 2) = 2 * (8 * m ^ 2 + 3 - 11 * m) + 2 * (5 * m - 2) := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by clear * - hm; omega⟩
      rw [show 4 * (k + 1) - 1 = 4 * k + 3 from rfl, show 4 * (k + 1) - 2 = 4 * k + 2 from rfl,
        show 5 * (k + 1) - 2 = 5 * k + 3 from rfl,
        show 8 * (k + 1) ^ 2 + 3 - 11 * (k + 1) = 8 * k ^ 2 + 5 * k from
          Nat.sub_eq_of_eq_add (by ring)]; ring
    rw [hd]; clear * - h2 hid; omega
  · set q := n / 2; have hnq : n = 2 * q := by omega
    clear_value q; clear hfib hodd
    have hd : (n + 1) / 2 = q := by clear * - hnq; omega
    have ht : ∀ a ∈ Finset.Ico 1 q, g a = a - 1 := fun a ha => by
      rw [Finset.mem_Ico] at ha
      exact hflt hnq ha.1 ha.2 (fun e => h8 (by clear * - hnq e; omega))
        fun b _ _ e => h8 (by clear * - hnq e; omega)
    rw [hd, Finset.sum_congr rfl ht, hsp0]
open scoped Classical in
private lemma caO {n : ℕ} (hn : 3 ≤ n) :
    let r₀ := if 3 * n % 8 = 0 then 8 else 3 * n % 8
    2 * ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
      AjO n kk.1 kk.2).card =
      if 4 * n ≤ 2 * r₀ then 0
      else ((4 * n - 2 * r₀ - 1) / 8 + 1) * ((4 * n - 2 * r₀ - 1) / 8 + 2) := by
  intro r₀
  have hr1 : 1 ≤ r₀ := by dsimp only [r₀]; clear * -; split_ifs <;> omega
  have hr8 : r₀ ≤ 8 := by dsimp only [r₀]; clear * -; split_ifs <;> omega
  have hrm : r₀ % 8 = 3 * n % 8 := by dsimp only [r₀]; clear * -; split_ifs <;> omega
  have hsub0 : ∀ x : ℕ, 0 < x → x % 8 = r₀ % 8 → x = r₀ + 8 * ((x - r₀) / 8) := by
    clear_value r₀; clear hrm hn; intro x hx hm; omega
  have hAm : ∀ k < n, 8 * k < 3 * n ∨ 7 * n < 8 * k →
      0 < aoA n k ∧ aoA n k % 8 = r₀ % 8 := by
    clear_value r₀; clear hsub0 hr1 hr8; intro k hk ho
    dsimp only [aoA]; split_ifs <;> omega
  have hBm : ∀ k < n, 5 * n < 8 * k ∨ 8 * k < n →
      0 < aoB n k ∧ aoB n k % 8 = r₀ % 8 := by
    clear_value r₀; clear hsub0 hr1 hr8 hAm; intro k hk ho
    dsimp only [aoB]; split_ifs <;> omega
  rw [← q07 (n := n) hr1 hr8]
  clear_value r₀
  congr 1
  refine Finset.card_bij
    (fun kk _ => ((aoA n kk.1.val - r₀) / 8, (aoB n kk.2.val - r₀) / 8)) ?_ ?_ ?_
  · intro kk h; rw [Finset.mem_filter] at h; rw [Finset.mem_filter]
    rcases kk with ⟨k₀, k₁⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, AjO, Finset.mem_range] at h ⊢
    rcases h with ⟨h0, h1, hsum⟩
    have ha := hsub0 _ (hAm k₀.val k₀.isLt h0).1 (hAm k₀.val k₀.isLt h0).2
    have hb := hsub0 _ (hBm k₁.val k₁.isLt h1).1 (hBm k₁.val k₁.isLt h1).2
    clear hsub0 hAm hBm hrm h0 h1; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro a ha b hb heq; rw [Finset.mem_filter] at ha hb
    rcases a with ⟨a₀, a₁⟩; rcases b with ⟨b₀, b₁⟩
    have ha' := ha.2; have hb' := hb.2; dsimp only [AjO] at ha' hb'
    have h1 : (aoA n a₀.val - r₀) / 8 = (aoA n b₀.val - r₀) / 8 :=
      congr_arg Prod.fst heq
    have h2 : (aoB n a₁.val - r₀) / 8 = (aoB n b₁.val - r₀) / 8 :=
      congr_arg Prod.snd heq
    have hA : aoA n a₀.val = aoA n b₀.val := by
      rw [hsub0 _ (hAm _ a₀.isLt ha'.1).1 (hAm _ a₀.isLt ha'.1).2,
        hsub0 _ (hAm _ b₀.isLt hb'.1).1 (hAm _ b₀.isLt hb'.1).2, h1]
    have hB : aoB n a₁.val = aoB n b₁.val := by
      rw [hsub0 _ (hBm _ a₁.isLt ha'.2.1).1 (hBm _ a₁.isLt ha'.2.1).2,
        hsub0 _ (hBm _ b₁.isLt hb'.2.1).1 (hBm _ b₁.isLt hb'.2.1).2, h2]
    clear ha hb ha' hb' heq h1 h2 hsub0 hAm hBm hrm
    have hk0 : a₀.val = b₀.val := by
      have := a₀.isLt; have := b₀.isLt; dsimp only [aoA] at hA; split_ifs at hA <;> omega
    have hk1 : a₁.val = b₁.val := by
      have := a₁.isLt; have := b₁.isLt; dsimp only [aoB] at hB; split_ifs at hB <;> omega
    exact Prod.ext (Fin.ext hk0) (Fin.ext hk1)
  · intro ij h; rw [Finset.mem_filter] at h; rcases ij with ⟨i, j⟩
    simp only [Finset.mem_product, Finset.mem_range] at h
    clear hsub0 hAm hBm
    set A := r₀ + 8 * i; set B := r₀ + 8 * j
    let k₀v : ℕ := if A ≤ 3 * n then (3 * n - A) / 8 else (11 * n - A) / 8
    let k₁v : ℕ := if B < 3 * n then (5 * n + B) / 8 else (B - 3 * n) / 8
    have hAb : 1 ≤ A ∧ A < 4 * n ∧ A % 8 = 3 * n % 8 := by
      have h2 := h.2; dsimp only [A] at h2 ⊢; clear * - h2 hr1 hrm; omega
    have hBb : 1 ≤ B ∧ B < 4 * n ∧ B % 8 = 3 * n % 8 := by
      have h2 := h.2; dsimp only [B] at h2 ⊢; clear * - h2 hr1 hrm; omega
    have hk₀ : k₀v < n ∧ (8 * k₀v < 3 * n ∨ 7 * n < 8 * k₀v) ∧ aoA n k₀v = A := by
      dsimp only [k₀v, aoA]; clear_value A; clear * - hAb; split_ifs <;> omega
    have hk₁ : k₁v < n ∧ (5 * n < 8 * k₁v ∨ 8 * k₁v < n) ∧ aoB n k₁v = B := by
      dsimp only [k₁v, aoB]; clear_value B; clear * - hBb; split_ifs <;> omega
    refine ⟨(⟨k₀v, hk₀.1⟩, ⟨k₁v, hk₁.1⟩), ?_, ?_⟩
    · rw [Finset.mem_filter];
        exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hk₀.2.1, hk₁.2.1,
          by dsimp only; rw [hk₀.2.2, hk₁.2.2]; exact h.2⟩
    · ext <;> dsimp only <;> [rw [hk₀.2.2]; rw [hk₁.2.2]] <;>
        (dsimp only [A, B]; clear * -; omega)
open scoped Classical in
private lemma q41 {n r₁ : ℕ}
    (hr1_eq : r₁ = if 5 * n % 8 = 0 then 8 else 5 * n % 8) (j : Fin 4) :
    ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
      Cp n (j, kk.1) ∧ Cp n (rt j, kk.2) ∧
        AiC n kk.1 kk.2).card =
    (((Finset.range n ×ˢ Finset.range n).filter fun ij : ℕ × ℕ =>
      (r₁ + 8 * ij.1) + (r₁ + 8 * ij.2) < 4 * n).filter fun ij : ℕ × ℕ =>
      let b₀ := r₁ + 8 * ij.1; let b₁ := r₁ + 8 * ij.2
      b₀ ≠ 2 * n ∧ ¬ (b₀ = n ∧ 2 ≤ j.val) ∧ ¬ (b₁ = n ∧ 2 ≤ (rt j).val) ∧
      (b₀ = n → b₁ < 2 * n) ∧ (b₁ = n → b₀ < 2 * n) ∧ (b₁ = 2 * n → b₀ < n)).card := by
  let T := (Finset.range n ×ˢ Finset.range n).filter fun ij : ℕ × ℕ =>
    (r₁ + 8 * ij.1) + (r₁ + 8 * ij.2) < 4 * n
  let P (j' : Fin 4) (ij : ℕ × ℕ) : Prop :=
    let b₀ := r₁ + 8 * ij.1; let b₁ := r₁ + 8 * ij.2
    b₀ ≠ 2 * n ∧ ¬ (b₀ = n ∧ 2 ≤ j'.val) ∧ ¬ (b₁ = n ∧ 2 ≤ (rt j').val) ∧
    (b₀ = n → b₁ < 2 * n) ∧ (b₁ = n → b₀ < 2 * n) ∧ (b₁ = 2 * n → b₀ < n)
  have hr1_mod : r₁ % 8 = 5 * n % 8 ∧ 1 ≤ r₁ ∧ r₁ ≤ 8 := by
    rw [hr1_eq]; clear * -; split_ifs <;> omega
  have hsA : ∀ k : ℕ, 3 * n < 8 * k → 8 * k - 3 * n = r₁ + 8 * ((8 * k - 3 * n - r₁) / 8) :=
    fun k hk => by
      have hge : r₁ ≤ 8 * k - 3 * n := by clear * - hr1_mod hk; omega
      have hd : 8 ∣ 8 * k - 3 * n - r₁ := Nat.dvd_of_mod_eq_zero (by clear * - hr1_mod hk; omega)
      rw [Nat.mul_div_cancel' hd]; clear * - hge; omega
  have hsB : ∀ k : ℕ, 8 * k < 5 * n → 5 * n - 8 * k = r₁ + 8 * ((5 * n - 8 * k - r₁) / 8) :=
    fun k hk => by
      have hge : r₁ ≤ 5 * n - 8 * k := by clear * - hr1_mod hk; omega
      have hd : 8 ∣ 5 * n - 8 * k - r₁ := Nat.dvd_of_mod_eq_zero (by clear * - hr1_mod hk; omega)
      rw [Nat.mul_div_cancel' hd]; clear * - hge; omega
  refine Finset.card_bij
    (fun (kk : Fin n × Fin n) _ =>
      ((8 * kk.1.val - 3 * n - r₁) / 8, (5 * n - 8 * kk.2.val - r₁) / 8)) ?_ ?_ ?_
  · intro kk h; rw [Finset.mem_filter] at h; rw [Finset.mem_filter]
    rcases kk with ⟨k₀, k₁⟩
    rcases h with ⟨_, hc0, hc1, hcore⟩
    dsimp only [Cp, AiC] at hc0 hc1 hcore; dsimp only [T, P]
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have := k₀.isLt; have := k₁.isLt
    have hb0 := hsA k₀.val hcore.1
    have hb1 := hsB k₁.val hcore.2.2.2.1
    set i0 := (8 * k₀.val - 3 * n - r₁) / 8
    set i1 := (5 * n - 8 * k₁.val - r₁) / 8
    have r1p : 1 ≤ r₁ := hr1_mod.2.1; clear_value i0 i1; clear hsA hsB hr1_eq hr1_mod T P
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcore
    have g1 : (i0 < n ∧ i1 < n) ∧ (r₁ + 8 * i0) + (r₁ + 8 * i1) < 4 * n ∧ r₁ + 8 * i0 ≠ 2 * n := by
      have n5 := hc0.2; clear hc0 hc1 c6 c7 c8; omega
    have eA : ∀ x, r₁ + 8 * i0 = x → 8 * k₀.val = 3 * n + x :=
      fun x e => by clear * - hb0 c1 e; omega
    have eB : ∀ x, r₁ + 8 * i1 = x → 8 * k₁.val + x = 5 * n :=
      fun x e => by clear * - hb1 c4 e; omega
    exact ⟨⟨g1.1, g1.2.1⟩, g1.2.2,
      fun ⟨e, hj⟩ => hc0.1 ⟨by have := eA n e; clear * - this; omega, hj⟩,
      fun ⟨e, hj⟩ => hc1.1 ⟨by have := eB n e; clear * - this; omega, hj⟩,
      fun e => by have := c6 (by have := eA n e; clear * - this; omega); rwa [← hb1],
      fun e => by have := c7 (by have := eB n e; clear * - this; omega); rwa [← hb0],
      fun e => by have := eB (2 * n) e; have := c8 (by clear * - this; omega); rwa [← hb0]⟩
  · intro a ha b hb heq; rw [Finset.mem_filter] at ha hb
    rcases a with ⟨a₀, a₁⟩; rcases b with ⟨b₀, b₁⟩
    have ca := ha.2.2.2; have cb := hb.2.2.2
    dsimp only [AiC] at ca cb
    have h1 : (8 * a₀.val - 3 * n - r₁) / 8 = (8 * b₀.val - 3 * n - r₁) / 8 :=
      congr_arg Prod.fst heq
    have h2 : (5 * n - 8 * a₁.val - r₁) / 8 = (5 * n - 8 * b₁.val - r₁) / 8 :=
      congr_arg Prod.snd heq
    have ca0 : 3 * n < 8 * a₀.val := ca.1; have cb0 : 3 * n < 8 * b₀.val := cb.1
    have ca1 : 8 * a₁.val < 5 * n := ca.2.2.2.1; have cb1 : 8 * b₁.val < 5 * n := cb.2.2.2.1
    have r1m := hr1_mod.1; clear ha hb ca cb heq hr1_eq hr1_mod T P
    have ea0 := hsA a₀.val ca0; have eb0 := hsA b₀.val cb0
    have ea1 := hsB a₁.val ca1; have eb1 := hsB b₁.val cb1
    have e0 : 8 * a₀.val - 3 * n = 8 * b₀.val - 3 * n := by rw [ea0, eb0, h1]
    have e1 : 5 * n - 8 * a₁.val = 5 * n - 8 * b₁.val := by rw [ea1, eb1, h2]
    clear hsA hsB ea0 eb0 ea1 eb1 h1 h2 r1m
    exact Prod.ext (Fin.ext (show a₀.val = b₀.val by omega))
      (Fin.ext (show a₁.val = b₁.val by omega))
  · intro uv h; rw [Finset.mem_filter] at h; rcases uv with ⟨u, v⟩
    rcases h with ⟨hT, hP⟩; dsimp only [T, P] at hT hP
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hT
    let k₀v := (3 * n + r₁ + 8 * u) / 8
    let k₁v := (5 * n - (r₁ + 8 * v)) / 8
    have hk0 : 8 * k₀v = 3 * n + r₁ + 8 * u ∧ k₀v < n := by
      have m1 := hr1_mod.1; have m2 := hT.2; have m3 := hr1_mod.2.1
      have e : 8 * k₀v = 3 * n + r₁ + 8 * u :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by clear * - m1; omega))
      refine ⟨e, by clear_value k₀v; clear * - e m2 m3; omega⟩
    have hk1 : 8 * k₁v = 5 * n - (r₁ + 8 * v) ∧ k₁v < n := by
      have m1 := hr1_mod.1; have m2 := hT.2; have m3 := hr1_mod.2.1
      have e : 8 * k₁v = 5 * n - (r₁ + 8 * v) :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by clear * - m1 m2 m3; omega))
      refine ⟨e, by clear_value k₁v; clear * - e m2 m3; omega⟩
    let a0 : Fin n := ⟨k₀v, hk0.2⟩; let a1 : Fin n := ⟨k₁v, hk1.2⟩
    refine ⟨(a0, a1), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      have ht2 := hT.2; have h1 := hr1_mod.2.1
      have e0 : 8 * a0.val = 3 * n + r₁ + 8 * u := hk0.1
      have e1 : 8 * a1.val + r₁ + 8 * v = 5 * n := by
        have hk1e : 8 * a1.val = 5 * n - (r₁ + 8 * v) := hk1.1
        clear_value a0 a1 k₀v k₁v; clear * - hk1e ht2; omega
      clear hsA hsB hr1_eq hr1_mod T P hT; clear_value a0 a1 k₀v k₁v
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP; dsimp only [Cp]
      refine ⟨⟨fun ⟨e, hj⟩ => p2 ⟨by clear * - e0 e; omega, hj⟩, by clear * - e0 p1; omega⟩,
        ⟨fun ⟨e, hj⟩ => p3 ⟨by clear * - e1 e; omega, hj⟩, by clear * - e1 ht2 h1 p6; omega⟩,
        mac (by clear * - e0 h1; omega) (by clear * - e0 ht2 h1; omega)
          (by clear * - e1 ht2 h1; omega) (by clear * - e1 h1; omega)
          (by clear * - e0 e1 ht2; omega)
          (fun e => by have hp := p4 (by clear * - e0 e; omega); clear * - e1 hp; omega)
          (fun e => by have hp := p5 (by clear * - e1 e; omega); clear * - e0 hp; omega)
          (fun e => by have hp := p6 (by clear * - e1 e; omega); clear * - e0 hp; omega)⟩
    · have hlt := hT.2; clear_value k₀v k₁v; clear * - hlt
      ext <;> dsimp only [a0, a1] <;> omega
private def aiL (n r₁ : ℕ) (ij : ℕ × ℕ) : ℕ :=
  let b₀ := r₁ + 8 * ij.1; let b₁ := r₁ + 8 * ij.2
  if b₀ = 2 * n then 4
  else if b₁ = 2 * n then (if b₀ < n then 0 else 4)
  else if b₀ = n ∧ b₁ = n then 3
  else if b₀ = n then (if b₁ < 2 * n then 2 else 4)
  else if b₁ = n then (if b₀ < 2 * n then 2 else 4)
  else 0
private lemma ail_e {n : ℕ} (hn : 3 ≤ n) (h2 : n % 2 = 0) (h8 : n % 8 ≠ 0) :
    let r₁ := n % 8
    let T := (Finset.range n ×ˢ Finset.range n).filter fun ij : ℕ × ℕ =>
      (r₁ + 8 * ij.1) + (r₁ + 8 * ij.2) < 4 * n
    ∑ ij ∈ T, aiL n r₁ ij =
      4 * (2 * ((3 * n - 1 - r₁) / 8 + 1) - ((2 * n - 1 - r₁) / 8 + 1) - 1) + 3 := by
  intro r₁ T
  have hr1 : 1 ≤ r₁ ∧ r₁ ≤ 8 := by dsimp only [r₁]; omega
  have hno2 : ∀ u : ℕ, r₁ + 8 * u ≠ 2 * n := fun u => by omega
  let u₀ := (n - r₁) / 8
  have hu₀ : u₀ < n ∧ r₁ + 8 * u₀ = n := by dsimp only [u₀]; omega
  clear_value r₁ u₀; clear h2 h8
  have hpc : ∀ M : ℕ, r₁ < M → M ≤ 3 * n →
      ((Finset.range n).filter fun v => r₁ + 8 * v < M).card = (M - 1 - r₁) / 8 + 1 := by
    intro M hM hM3
    have : ((Finset.range n).filter fun v => r₁ + 8 * v < M) =
        Finset.range ((M - 1 - r₁) / 8 + 1) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  set c₂ := (2 * n - 1 - r₁) / 8 + 1
  set c₃ := (3 * n - 1 - r₁) / 8 + 1
  let g3 (ij : ℕ × ℕ) : ℕ := if ij.1 = u₀ ∧ ij.2 = u₀ then 3 else 0
  let g4 (ij : ℕ × ℕ) : ℕ :=
    if ij.1 = u₀ ∧ ij.2 ≠ u₀ then (if r₁ + 8 * ij.2 < 2 * n then 2 else 4) else 0
  let g5 (ij : ℕ × ℕ) : ℕ :=
    if ij.2 = u₀ ∧ ij.1 ≠ u₀ then (if r₁ + 8 * ij.1 < 2 * n then 2 else 4) else 0
  have hdec : ∀ ij ∈ T, aiL n r₁ ij = g3 ij + g4 ij + g5 ij := by
    intro ⟨u, v⟩ _
    have eu : (r₁ + 8 * u = n) ↔ u = u₀ := by omega
    have ev : (r₁ + 8 * v = n) ↔ v = u₀ := by omega
    dsimp only [aiL, g3, g4, g5]; simp only [hno2 u, hno2 v, eu, ev, if_false]
    by_cases du : u = u₀ <;> by_cases dv : v = u₀
    · simp only [ne_eq, du, dv, not_true_eq_false, and_self, and_false, if_true, if_false, add_zero]
    · simp only [ne_eq, du, dv, not_false_eq_true, and_self, and_false, false_and, if_true,
        if_false, zero_add, add_zero]
    · simp only [ne_eq, du, dv, not_false_eq_true, and_self, false_and, if_true, if_false, zero_add]
    · simp only [du, dv, false_and, if_false, add_zero]
  rw [Finset.sum_congr rfl hdec, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hg3 : ∑ ij ∈ T, g3 ij = 3 := by
    simp only [g3, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm _ 3]
    have : (T.filter fun ij => ij.1 = u₀ ∧ ij.2 = u₀) = {(u₀, u₀)} := by
      ext ⟨u, v⟩; simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_range, Prod.mk.injEq]; omega
    rw [this, Finset.card_singleton, mul_one]
  have hg4 : ∑ ij ∈ T, g4 ij = 2 * (2 * c₃ - c₂ - 1) := by
    have hsp : ∑ ij ∈ T, g4 ij +
        2 * (T.filter fun ij => ij.1 = u₀ ∧ ij.2 ≠ u₀ ∧ r₁ + 8 * ij.2 < 2 * n).card =
        4 * (T.filter fun ij => ij.1 = u₀ ∧ ij.2 ≠ u₀).card := by
      simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => by
        by_cases hu : u = u₀
        · simp only [g4, hu, true_and]; split_ifs <;> omega
        · simp only [g4, hu, false_and, ite_false, mul_zero, add_zero]
    have hA : (T.filter fun ij => ij.1 = u₀ ∧ ij.2 ≠ u₀ ∧ r₁ + 8 * ij.2 < 2 * n) =
        ({u₀} : Finset ℕ) ×ˢ (((Finset.range n).filter fun v => r₁ + 8 * v < 2 * n).erase u₀) := by
      ext ⟨u, v⟩; simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_erase, Finset.mem_range, ne_eq]; omega
    have hB : (T.filter fun ij => ij.1 = u₀ ∧ ij.2 ≠ u₀) =
        ({u₀} : Finset ℕ) ×ˢ (((Finset.range n).filter fun v => r₁ + 8 * v < 3 * n).erase u₀) := by
      ext ⟨u, v⟩; simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
        Finset.mem_erase, Finset.mem_range, ne_eq]; omega
    have hcA : (T.filter fun ij => ij.1 = u₀ ∧ ij.2 ≠ u₀ ∧
        r₁ + 8 * ij.2 < 2 * n).card = c₂ - 1 := by
      rw [hA, Finset.card_product, Finset.card_singleton, one_mul,
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu₀.1, by omega⟩),
        hpc (2 * n) (by omega) (by omega)]
    have hcB : (T.filter fun ij => ij.1 = u₀ ∧ ij.2 ≠ u₀).card = c₃ - 1 := by
      rw [hB, Finset.card_product, Finset.card_singleton, one_mul,
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu₀.1, by omega⟩),
        hpc (3 * n) (by omega) (by omega)]
    have h1 : c₂ ≤ c₃ := by dsimp only [c₂, c₃]; omega
    have h2' : 1 ≤ c₂ := by dsimp only [c₂]; omega
    rw [hcA, hcB] at hsp; clear_value c₂ c₃; clear hpc hA hB hcA hcB; omega
  have hg5 : ∑ ij ∈ T, g5 ij = 2 * (2 * c₃ - c₂ - 1) := by
    rw [← hg4]; refine Finset.sum_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨u, v⟩ h
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢; omega
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; cases h; rfl
    · intro ⟨u, v⟩ h; refine ⟨(v, u), ?_, rfl⟩
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢; omega
  rw [hg3, hg4, hg5]; omega
open scoped Classical in
private lemma c_aI {n : ℕ} (hn : 3 ≤ n) :
    let r₁ := if 5 * n % 8 = 0 then 8 else 5 * n % 8
    let base2 := if 4 * n ≤ 2 * r₁ then 0
      else ((4 * n - 2 * r₁ - 1) / 8 + 1) * ((4 * n - 2 * r₁ - 1) / 8 + 2)
    2 * ∑ j : Fin 4, ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
        Cp n (j, kk.1) ∧ Cp n (rt j, kk.2) ∧
          AiC n kk.1 kk.2).card =
      if n % 2 = 1 then 4 * base2
      else if n % 8 = 0 then 2 * (32 * (n / 8) ^ 2 + 21 - 52 * (n / 8))
      else 4 * base2 - 8 * (2 * ((3 * n - 1 - r₁) / 8 + 1) -
        ((2 * n - 1 - r₁) / 8 + 1) - 1) - 6 := by
  intro r₁ base2
  have hr1 : 1 ≤ r₁ := by dsimp only [r₁]; clear * -; split_ifs <;> omega
  have hr8 : r₁ ≤ 8 := by dsimp only [r₁]; clear * -; split_ifs <;> omega
  let T := (Finset.range n ×ˢ Finset.range n).filter fun ij : ℕ × ℕ =>
    (r₁ + 8 * ij.1) + (r₁ + 8 * ij.2) < 4 * n
  have hT : 2 * T.card = base2 := q07 hr1 hr8
  let P (j : Fin 4) (ij : ℕ × ℕ) : Prop :=
    let b₀ := r₁ + 8 * ij.1; let b₁ := r₁ + 8 * ij.2
    b₀ ≠ 2 * n ∧ ¬ (b₀ = n ∧ 2 ≤ j.val) ∧ ¬ (b₁ = n ∧ 2 ≤ (rt j).val) ∧
    (b₀ = n → b₁ < 2 * n) ∧ (b₁ = n → b₀ < 2 * n) ∧ (b₁ = 2 * n → b₀ < n)
  have hslc : ∀ j : Fin 4,
      ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
        Cp n (j, kk.1) ∧ Cp n (rt j, kk.2) ∧
          AiC n kk.1 kk.2).card = (T.filter (P j)).card :=
    fun j => q41 rfl j
  have hsmj : ∑ j : Fin 4, ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
      Cp n (j, kk.1) ∧ Cp n (rt j, kk.2) ∧
        AiC n kk.1 kk.2).card =
      ∑ ij ∈ T, ∑ j : Fin 4, (if P j ij then 1 else 0) := by
    simp_rw [hslc, Finset.card_filter]; exact Finset.sum_comm
  rw [hsmj]
  have hcmp : 4 * T.card =
      ∑ ij ∈ T, ∑ j : Fin 4, (if P j ij then 1 else 0) +
      ∑ ij ∈ T, (4 - ∑ j : Fin 4, (if P j ij then 1 else 0)) := by
    rw [← Finset.sum_add_distrib]
    have : ∀ ij ∈ T, ∑ j : Fin 4, (if P j ij then 1 else 0) +
        (4 - ∑ j : Fin 4, (if P j ij then 1 else 0)) = 4 := fun ij _ => by
      have : ∑ j : Fin 4, (if P j ij then 1 else 0) ≤ 4 := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4)))
          (fun j _ => show (if P j ij then 1 else 0) ≤ 1 by split_ifs <;> omega)
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have hl_p : ∀ ij ∈ T,
      4 - ∑ j : Fin 4, (if P j ij then 1 else 0) =
        let b₀ := r₁ + 8 * ij.1; let b₁ := r₁ + 8 * ij.2
        if b₀ = 2 * n then 4
        else if b₁ = 2 * n then (if b₀ < n then 0 else 4)
        else if b₀ = n ∧ b₁ = n then 3
        else if b₀ = n then (if b₁ < 2 * n then 2 else 4)
        else if b₁ = n then (if b₀ < 2 * n then 2 else 4)
        else 0 := by
    intro ⟨u, v⟩ h; rw [Fin.sum_univ_four]
    have hsum : (r₁ + 8 * u) + (r₁ + 8 * v) < 4 * n := by
      dsimp only [T] at h; rw [Finset.mem_filter] at h; exact h.2
    have r0 : (rt 0).val = 1 := rfl; have r1 : (rt 1).val = 2 := rfl
    have r2 : (rt 2).val = 3 := rfl; have r3 : (rt 3).val = 0 := rfl
    have v0 : (0 : Fin 4).val = 0 := rfl; have v1 : (1 : Fin 4).val = 1 := rfl
    have v2 : (2 : Fin 4).val = 2 := rfl; have v3 : (3 : Fin 4).val = 3 := rfl
    dsimp only [P]; rw [r0, r1, r2, r3, v0, v1, v2, v3]
    set b₀ := r₁ + 8 * u; set b₁ := r₁ + 8 * v
    have hlt2 : n < 2 * n := by omega
    have hne : n ≠ 2 * n := hlt2.ne
    have f0 : ¬ (2 ≤ 0) := Nat.not_succ_le_zero 1
    have f1 : ¬ (2 ≤ 1) := fun h => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)
    simp only [f0, f1, le_refl, Nat.le_succ, and_false, and_true, not_false_eq_true, true_and]
    clear h hsum hr1 hr8 hT hslc hsmj hcmp r0 r1 r2 r3 v0 v1 v2 v3 f0 f1
    clear_value b₀ b₁ T r₁ base2
    have w0 : 4 - (0 + 0 + 0 + 0) = 4 := rfl
    have w4 : 4 - (1 + 1 + 1 + 1) = 0 := rfl
    have w1 : 4 - (1 + 0 + 0 + 0) = 3 := rfl
    have w2a : 4 - (1 + 1 + 0 + 0) = 2 := rfl
    have w2b : 4 - (1 + 0 + 0 + 1) = 2 := rfl
    by_cases e0 : b₀ = 2 * n
    · simp only [e0, ne_eq, not_true_eq_false, false_and, if_false, if_true, w0]
    · by_cases e1 : b₁ = 2 * n
      · by_cases lt0 : b₀ < n
        · have d0 : b₀ ≠ n := lt0.ne
          simp only [e0, e1, d0, lt0, hne.symm, ne_eq, not_false_eq_true, and_true,
            if_true, if_false, forall_const, IsEmpty.forall_iff, w4]
        · by_cases d0 : b₀ = n <;>
            simp only [e0, e1, d0, lt0, hne, hne.symm, hlt2, lt_self_iff_false, ne_eq,
              not_true_eq_false, not_false_eq_true, and_self, true_and, if_true,
              if_false, forall_const, IsEmpty.forall_iff, w0]
      · by_cases d0 : b₀ = n <;> by_cases d1 : b₁ = n
        · simp only [d0, d1, hne, hlt2, ne_eq, not_true_eq_false, not_false_eq_true, and_self,
            false_and, true_and, if_true, if_false, forall_const, IsEmpty.forall_iff, w1]
        · by_cases lt1 : b₁ < 2 * n <;>
            simp only [d0, e1, d1, lt1, hne, ne_eq, not_true_eq_false, not_false_eq_true,
              and_self, false_and, true_and, if_true, if_false, forall_const,
              IsEmpty.forall_iff, w0, w2a]
        · by_cases lt0 : b₀ < 2 * n <;>
            simp only [d1, e0, d0, lt0, hne, ne_eq, not_true_eq_false, not_false_eq_true,
              and_self, false_and, true_and, if_true, if_false, forall_const,
              IsEmpty.forall_iff, w0, w2b]
        · simp only [e0, e1, d0, d1, ne_eq, not_false_eq_true, and_self, if_true, if_false,
            IsEmpty.forall_iff, w4]
  split_ifs with hodd h8
  · have hzr0 : ∀ ij ∈ T, 4 - ∑ j : Fin 4, (if P j ij then 1 else 0) = 0 := by
      intro ij hij; rw [hl_p ij hij]
      have : r₁ % 8 = 5 * n % 8 := by dsimp only [r₁]; clear * -; split_ifs <;> omega
      have hodd' : n % 2 = 1 := hodd
      have hne : ∀ k, r₁ + 8 * k ≠ 2 * n ∧ r₁ + 8 * k ≠ n := fun _ => by
        clear * - this hodd'; omega
      dsimp only; simp only [(hne ij.1).1, (hne ij.1).2, (hne ij.2).1, (hne ij.2).2,
        if_false, false_and]
    rw [Finset.sum_congr rfl hzr0, Finset.sum_const_zero, add_zero] at hcmp
    rw [← hcmp, ← hT]; ring
  · set m := n / 8
    have hnm : n = 8 * m := emd h8
    have hm1 : 1 ≤ m := by omega
    have hr18 : r₁ = 8 := by dsimp only [r₁]; split_ifs <;> omega
    have hbm : base2 = 2 * (8 * m ^ 2 + 1 - 6 * m) := by
      dsimp only [base2]
      rw [hr18, if_neg (by clear_value m; clear * - hnm hm1; omega : ¬ 4 * n ≤ 2 * 8),
        show (4 * n - 2 * 8 - 1) / 8 = 4 * m - 3 by clear_value m; clear * - hnm hm1; omega]
      obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by clear_value m; clear * - hm1; omega⟩
      rw [hk, show 4 * (k + 1) - 3 = 4 * k + 1 from rfl,
        show 8 * (k + 1) ^ 2 + 1 - 6 * (k + 1) = 8 * k ^ 2 + 10 * k + 3 from
          Nat.sub_eq_of_eq_add (by ring)]; ring
    have hTcard : T.card = 8 * m ^ 2 + 1 - 6 * m := by clear_value m r₁ base2; omega
    clear_value m r₁ base2; clear h8 hodd hslc hsmj hbm hT
    have hl_e : ∑ ij ∈ T, (4 - ∑ j : Fin 4, (if P j ij then 1 else 0)) =
        28 * m - 17 := by
      rw [Finset.sum_congr rfl hl_p]
      let f1 (ij : ℕ × ℕ) : ℕ := if ij.1 = 2 * m - 1 then 4 else 0
      let f2 (ij : ℕ × ℕ) : ℕ :=
        if ij.1 ≠ 2 * m - 1 ∧ ij.2 = 2 * m - 1 ∧ m - 1 ≤ ij.1 then 4 else 0
      let f3 (ij : ℕ × ℕ) : ℕ := if ij.1 = m - 1 ∧ ij.2 = m - 1 then 3 else 0
      let f4 (ij : ℕ × ℕ) : ℕ :=
        if ij.1 = m - 1 ∧ ij.2 ≠ m - 1 ∧ ij.2 ≠ 2 * m - 1 then
          (if ij.2 < 2 * m - 1 then 2 else 4) else 0
      let f5 (ij : ℕ × ℕ) : ℕ :=
        if ij.2 = m - 1 ∧ ij.1 ≠ m - 1 ∧ ij.1 ≠ 2 * m - 1 then
          (if ij.1 < 2 * m - 1 then 2 else 4) else 0
      have hdec : ∀ ij ∈ T,
          (let b₀ := r₁ + 8 * ij.1; let b₁ := r₁ + 8 * ij.2
           if b₀ = 2 * n then 4
           else if b₁ = 2 * n then (if b₀ < n then 0 else 4)
           else if b₀ = n ∧ b₁ = n then 3
           else if b₀ = n then (if b₁ < 2 * n then 2 else 4)
           else if b₁ = n then (if b₀ < 2 * n then 2 else 4)
           else 0) = f1 ij + f2 ij + f3 ij + f4 ij + f5 ij := by
        rintro ⟨u, v⟩ _; dsimp only [f1, f2, f3, f4, f5]
        have eqk : ∀ k c, 1 ≤ c → ((8 + 8 * k = 8 * c) ↔ k = c - 1) ∧
            ((8 + 8 * k < 8 * c) ↔ k < c - 1) := fun _ _ hc => by clear * - hc; omega
        have e1 : ∀ k, ((8 + 8 * k = n) ↔ k = m - 1) ∧ ((8 + 8 * k < n) ↔ k < m - 1) :=
          fun k => hnm ▸ eqk k m hm1
        have h2n : 2 * n = 8 * (2 * m) := by rw [hnm]; ring
        have hm2 : 1 ≤ 2 * m := le_trans hm1 (Nat.le_mul_of_pos_left m (Nat.ble_eq.mp rfl))
        have e2 : ∀ k, ((8 + 8 * k = 2 * n) ↔ k = 2 * m - 1) ∧
            ((8 + 8 * k < 2 * n) ↔ k < 2 * m - 1) := fun k => h2n ▸ eqk k (2 * m) hm2
        simp only [hr18, (e2 u).1, (e2 v).1, (e1 u).1, (e1 v).1,
          ((e1 u).2).trans not_le.symm, (e2 u).2, (e2 v).2]
        have hne_m : 2 * m - 1 ≠ m - 1 := by clear * - hm1; omega
        clear hcmp hTcard hl_p hr18 eqk e1 h2n hm2 e2
        by_cases e0 : u = 2 * m - 1
        · simp only [e0, hne_m, ne_eq, not_true_eq_false, and_false, false_and, if_true, if_false,
            add_zero]
        · by_cases e1 : v = 2 * m - 1
          · by_cases l0 : m - 1 ≤ u <;>
              simp only [e0, e1, l0, hne_m, ne_eq, not_true_eq_false, not_false_eq_true, and_self,
                and_false, false_and, if_true, if_false, add_zero, zero_add]
          · by_cases d0 : u = m - 1 <;> by_cases d1 : v = m - 1
            · simp only [d0, d1, hne_m.symm, ne_eq, not_true_eq_false, and_self, and_false,
                false_and, if_true, if_false, add_zero, zero_add]
            · by_cases lv : v < 2 * m - 1 <;>
                simp only [d0, e1, d1, lv, hne_m.symm, ne_eq, not_true_eq_false,
                  not_false_eq_true, and_self, and_false, false_and, if_true, if_false,
                  add_zero, zero_add]
            · by_cases lu' : u < 2 * m - 1 <;>
                simp only [d1, e0, d0, lu', hne_m.symm, ne_eq, not_true_eq_false,
                  not_false_eq_true, and_self, and_false, false_and, if_true, if_false, zero_add]
            · simp only [e0, e1, d0, d1, ne_eq, and_false, false_and, if_false, add_zero]
      rw [Finset.sum_congr rfl hdec]; simp only [Finset.sum_add_distrib]
      have hs1 : ∑ ij ∈ T, f1 ij = 4 * (2 * m - 1) := by
        simp only [f1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm _ 4]
        congr 1
        have : (T.filter fun ij => ij.1 = 2 * m - 1) =
            ({2 * m - 1} : Finset ℕ) ×ˢ Finset.range (2 * m - 1) := by
          ext ⟨u, v⟩; rw [Finset.mem_filter]
          simp only [T, hr18, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
            Finset.mem_range]; clear * - hnm hm1; omega
        rw [this, Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]
      have hs2 : ∑ ij ∈ T, f2 ij = 4 * m := by
        simp only [f2, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm _ 4]
        congr 1
        have : (T.filter fun ij => ij.1 ≠ 2 * m - 1 ∧ ij.2 = 2 * m - 1 ∧ m - 1 ≤ ij.1) =
            Finset.Ico (m - 1) (2 * m - 1) ×ˢ ({2 * m - 1} : Finset ℕ) := by
          ext ⟨u, v⟩; rw [Finset.mem_filter]
          simp only [T, hr18, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
            Finset.mem_range, Finset.mem_Ico]; clear * - hnm hm1; omega
        rw [this, Finset.card_product, Nat.card_Ico, Finset.card_singleton]
        clear * - hm1; omega
      have hs3 : ∑ ij ∈ T, f3 ij = 3 := by
        simp only [f3, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm _ 3]
        have : (T.filter fun ij => ij.1 = m - 1 ∧ ij.2 = m - 1) = {(m - 1, m - 1)} := by
          ext ⟨u, v⟩; rw [Finset.mem_filter]
          simp only [T, hr18, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
            Finset.mem_range, Prod.mk.injEq]; clear * - hnm hm1; omega
        rw [this, Finset.card_singleton, mul_one]
      have hs4 : ∑ ij ∈ T, f4 ij = 8 * m - 8 := by
        have hsp : ∑ ij ∈ T, f4 ij =
            2 * (T.filter fun ij => ij.1 = m - 1 ∧ ij.2 ≠ m - 1 ∧ ij.2 < 2 * m - 1).card +
            4 * (T.filter fun ij => ij.1 = m - 1 ∧ 2 * m - 1 < ij.2).card := by
          simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => by
            by_cases hu : u = m - 1
            · simp only [f4, hu, true_and]; clear * -; split_ifs <;> omega
            · simp only [f4, hu, false_and, ite_false, mul_zero, add_zero]
        have hcA : (T.filter fun ij => ij.1 = m - 1 ∧ ij.2 ≠ m - 1 ∧ ij.2 < 2 * m - 1) =
            ({m - 1} : Finset ℕ) ×ˢ ((Finset.range (2 * m - 1)).erase (m - 1)) := by
          ext ⟨u, v⟩; rw [Finset.mem_filter]
          simp only [T, hr18, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
            Finset.mem_range, Finset.mem_erase, ne_eq]; clear * - hnm hm1; omega
        have hcB : (T.filter fun ij => ij.1 = m - 1 ∧ 2 * m - 1 < ij.2) =
            ({m - 1} : Finset ℕ) ×ˢ Finset.Ico (2 * m) (3 * m - 1) := by
          ext ⟨u, v⟩; rw [Finset.mem_filter]
          simp only [T, hr18, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
            Finset.mem_range, Finset.mem_Ico]; clear * - hnm hm1; omega
        rw [hsp, hcA, hcB, Finset.card_product, Finset.card_product,
          Finset.card_erase_of_mem (Finset.mem_range.mpr (by clear * - hm1; omega)),
          Finset.card_range, Nat.card_Ico, Finset.card_singleton]; clear * - hm1; omega
      have hs5 : ∑ ij ∈ T, f5 ij = 8 * m - 8 := by
        rw [← hs4]; refine Finset.sum_bij (fun ij _ => (ij.2, ij.1)) ?_ ?_ ?_ ?_
        · intro ⟨u, v⟩ h; simp only [T, Finset.mem_filter, Finset.mem_product,
            Finset.mem_range] at h ⊢; clear * - h; omega
        · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h; cases h; rfl
        · intro ⟨u, v⟩ h; refine ⟨(v, u), ?_, rfl⟩
          simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h ⊢
          clear * - h; omega
        · intro ⟨u, v⟩ _; rfl
      rw [hs1, hs2, hs3, hs4, hs5]; clear * - hm1; omega
    rw [hl_e, hTcard] at hcmp
    have : ∑ ij ∈ T, ∑ j : Fin 4, (if P j ij then 1 else 0) =
        32 * m ^ 2 + 21 - 52 * m := by
      have hid : 4 * (8 * m ^ 2 + 1 - 6 * m) = (32 * m ^ 2 + 21 - 52 * m) + (28 * m - 17) := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by clear * - hm1; omega⟩
        rw [show 28 * (k + 1) - 17 = 28 * k + 11 from rfl,
          show 8 * (k + 1) ^ 2 + 1 - 6 * (k + 1) = 8 * k ^ 2 + 10 * k + 3 from
            Nat.sub_eq_of_eq_add (by ring),
          show 32 * (k + 1) ^ 2 + 21 - 52 * (k + 1) = 32 * k ^ 2 + 12 * k + 1 from
            Nat.sub_eq_of_eq_add (by ring)]; ring
      clear * - hcmp hid; omega
    rw [this]
  · have hr1_eq : r₁ = n % 8 := by dsimp only [r₁]; split_ifs <;> omega
    have hle : ∑ ij ∈ T, (4 - ∑ j : Fin 4, (if P j ij then 1 else 0)) =
        4 * (2 * ((3 * n - 1 - r₁) / 8 + 1) - ((2 * n - 1 - r₁) / 8 + 1) - 1) + 3 := by
      rw [Finset.sum_congr rfl hl_p]
      simpa only [aiL, T, hr1_eq] using ail_e hn (by omega) (by omega)
    rw [hle] at hcmp
    set L := 2 * ((3 * n - 1 - r₁) / 8 + 1) - ((2 * n - 1 - r₁) / 8 + 1) - 1
    set S := ∑ ij ∈ T, ∑ j : Fin 4, (if P j ij then 1 else 0)
    clear_value L S T r₁ base2; clear hle hl_p hr1_eq hslc hsmj hodd h8; omega
private lemma mdvd {n m d r : ℕ} (hd : d ∣ m) (h : n % m = r) : n % d = r % d := by
  rw [← Nat.mod_mod_of_dvd n hd, h]
private lemma mmod {n d r : ℕ} (c : ℕ) (h : n % d = r) : c * n % d = c * r % d := by
  rw [Nat.mul_mod, Nat.mul_mod c r, ← h, Nat.mod_mod]
private lemma edma {n m r : ℕ} (h : n % m = r) : n = m * (n / m) + r := by
  have e := (Nat.div_add_mod n m).symm; rwa [h] at e
private lemma dlin {a b q r : ℕ} (hb : 0 < b) (hr : r < b) (h : a = b * q + r) :
    a / b = q := by
  rw [h, add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hr, zero_add]
private lemma m8c (n : ℕ) :
    n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
    n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 := by
  have := Nat.mod_lt n (Nat.zero_lt_succ 7); omega
private lemma m48c (n : ℕ) :
    n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 ∨ n % 8 = 2 ∨ n % 8 = 6 ∨ n % 8 = 4 ∨
    n % 48 = 8 ∨ n % 48 = 40 ∨ n % 48 = 16 ∨ n % 48 = 32 ∨ n % 48 = 24 ∨ n % 48 = 0 := by
  rcases m8c n with h8|h8|h8|h8|h8|h8|h8|h8
  · right; right; right; right; right; right; right
    have e2 := Nat.div_add_mod (n / 8) 6
    set t := n / 8 % 6
    have hlt : t < 6 := Nat.mod_lt _ (Nat.zero_lt_succ 5)
    have h48 : n % 48 = 8 * t := by
      have := edma h8; clear_value t; omega
    clear_value t
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h48)))), Or.inl h48,
      Or.inr (Or.inr (Or.inl h48)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h48)))),
      Or.inr (Or.inr (Or.inr (Or.inl h48))), Or.inr (Or.inl h48)]
  exacts [Or.inl h8, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))), Or.inr (Or.inl h8),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8)))))),
    Or.inr (Or.inr (Or.inl h8)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))),
    Or.inr (Or.inr (Or.inr (Or.inl h8)))]
private lemma m48s {n r : ℕ} (h : n % 48 = r) :
    n % 2 = r % 2 ∧ n % 4 = r % 4 ∧ n % 8 = r % 8 ∧ n % 16 = r % 16 ∧ n % 24 = r % 24 :=
  ⟨mdvd ⟨24, rfl⟩ h, mdvd ⟨12, rfl⟩ h, mdvd ⟨6, rfl⟩ h, mdvd ⟨3, rfl⟩ h, mdvd ⟨2, rfl⟩ h⟩
private lemma m48p (n : ℕ) :
    (n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 ∨ n % 8 = 2 ∨ n % 8 = 6 ∨ n % 8 = 4) ∨
    (n % 48 = 8 ∨ n % 48 = 40 ∨ n % 48 = 16 ∨ n % 48 = 32 ∨ n % 48 = 24 ∨ n % 48 = 0) := by
  rcases m48c n with h|h|h|h|h|h|h|h
  exacts [Or.inl (Or.inl h), Or.inl (Or.inr (Or.inl h)), Or.inl (Or.inr (Or.inr (Or.inl h))),
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h)))),
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))),
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))), Or.inr h]
open scoped Classical in
private lemma pc2_e {n : ℕ} (hn : 3 ≤ n) :
    2 * (pC n : ℤ) =
      let x : ℤ := n
      if n % 8 = 1 ∨ n % 8 = 7 then 3 * x ^ 2 - 3
      else if n % 8 = 3 ∨ n % 8 = 5 then 3 * x ^ 2 + 5
      else if n % 4 = 2 then 3 * x ^ 2 - 10 * x + 10
      else if n % 8 = 4 then 3 * x ^ 2 - 14 * x + 18
      else 3 * x ^ 2 - 30 * x + 74 := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  rw [q39 hpos]
  have hanti : ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
      Cp n (0, kk.1) ∧ Cp n (2, kk.2) ∧
        pM (0, kk.1) (2, kk.2)).card =
      2 * ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
        AUp n kk.1 kk.2).card := by
    let SU := (Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n => AUp n kk.1 kk.2
    let SL := (Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n => AUp n kk.2 kk.1
    have hun : ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
        Cp n (0, kk.1) ∧ Cp n (2, kk.2) ∧
          pM (0, kk.1) (2, kk.2)) = SU ∪ SL := by
      ext ⟨k₀, k₂⟩
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_univ,
        true_and, SU, SL, an_p hpos]
    have hdj : Disjoint SU SL := Finset.disjoint_left.mpr fun ⟨k₀, k₂⟩ h1 h2 => by
      dsimp only [SU, SL] at h1 h2; rw [Finset.mem_filter] at h1 h2;
        dsimp only [AUp] at h1 h2; omega
    have hswap : SL.card = SU.card :=
      Finset.card_bij (fun kk _ => (kk.2, kk.1))
        (fun ⟨a, b⟩ h => by
          simpa only [SU, SL, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] using h)
        (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h => by cases h; rfl)
        (fun ⟨a, b⟩ h => ⟨(b, a), by
          simpa only [SU, SL, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and] using h, rfl⟩)
    rw [hun, Finset.card_union_of_disjoint hdj, hswap, two_mul]
  have hadj : ∀ j : Fin 4, ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
      Cp n (j, kk.1) ∧ Cp n (rt j, kk.2) ∧
        pM (j, kk.1) (rt j, kk.2)).card =
      ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
        AjO n kk.1 kk.2).card +
      ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
        Cp n (j, kk.1) ∧ Cp n (rt j, kk.2) ∧
          AiC n kk.1 kk.2).card := by
    intro j
    let SO := (Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n => AjO n kk.1 kk.2
    let SI := (Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
      Cp n (j, kk.1) ∧ Cp n (rt j, kk.2) ∧ AiC n kk.1 kk.2
    have hun : ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
        Cp n (j, kk.1) ∧ Cp n (rt j, kk.2) ∧
          pM (j, kk.1) (rt j, kk.2)) = SO ∪ SI := by
      ext ⟨k₀, k₁⟩
      simp only [SO, SI, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and]
      by_cases hc : Cp n (j, k₀) ∧ Cp n (rt j, k₁)
      · simp only [hc.1, hc.2, true_and, aj_p hpos j k₀ k₁ hc.1 hc.2]
      · constructor
        · rintro ⟨h1, h2, _⟩; exact absurd ⟨h1, h2⟩ hc
        · rintro (ho | ⟨h1, h2, _⟩)
          · exfalso; apply hc; rcases ho with ⟨p1, p2, _⟩
            refine ⟨⟨fun h => ?_, ?_⟩, ⟨fun h => ?_, ?_⟩⟩
            · have e := h.1; dsimp only at e; rcases p1 with p|p <;> omega
            · dsimp only; rcases p1 with p|p <;> omega
            · have e := h.1; dsimp only at e; rcases p2 with p|p <;> omega
            · dsimp only; rcases p2 with p|p <;> omega
          · exact absurd ⟨h1, h2⟩ hc
    have hdj : Disjoint SO SI := Finset.disjoint_left.mpr fun ⟨k₀, k₁⟩ h1 h2 => by
      dsimp only [SO, SI] at h1 h2; rw [Finset.mem_filter] at h1 h2
      obtain ⟨p1, _, _⟩ := h1.2; obtain ⟨_, _, q1, q2, _⟩ := h2.2
      rcases p1 with p|p <;> omega
    rw [hun, Finset.card_union_of_disjoint hdj]
  simp_rw [hanti, hadj, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hAU := c_aU hn
  have hAO := caO hn
  have hAI := c_aI hn
  set cAU := ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
    AUp n kk.1 kk.2).card
  set cAO := ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
    AjO n kk.1 kk.2).card
  set cAI := ∑ j : Fin 4, ((Finset.univ ×ˢ Finset.univ).filter fun kk : Fin n × Fin n =>
    Cp n (j, kk.1) ∧ Cp n (rt j, kk.2) ∧ AiC n kk.1 kk.2).card
  dsimp only at hAO hAI ⊢
  set m := n / 8
  have htot_eq : (2 * (2 * (2 * cAU) + (4 * cAO + cAI)) : ℤ) =
      4 * ((2 * cAU : ℕ) : ℤ) + 4 * ((2 * cAO : ℕ) : ℤ) + ((2 * cAI : ℕ) : ℤ) := by
    push_cast; ring
  have hcast : (2 * ((2 * (2 * cAU) + (4 * cAO + cAI) : ℕ) : ℤ)) =
      4 * ((2 * cAU : ℕ) : ℤ) + 4 * ((2 * cAO : ℕ) : ℤ) + ((2 * cAI : ℕ) : ℤ) := by
    push_cast; ring
  rw [hcast, hAU, hAO, hAI]
  clear hAU hAO hAI htot_eq hcast hanti hadj; clear_value cAU cAO cAI
  have d8 : ∀ {a q r : ℕ}, Nat.ble (r + 1) 8 = true → a = 8 * q + r → a / 8 = q :=
    fun hr => dlin (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp hr)
  have d2 : ∀ {a q r : ℕ}, Nat.ble (r + 1) 2 = true → a = 2 * q + r → a / 2 = q :=
    fun hr => dlin (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp hr)
  have gt : ∀ {c : ℕ}, Nat.ble (c + 1) 12 = true → ¬ (4 * n ≤ c) := fun {c} h => by
    have : c < 12 := Nat.ble_eq.mp h; omega
  have ds : ∀ {c r b k s : ℕ}, n = 8 * m + r → Nat.ble b (c * r) = true →
      Nat.ble (s + 1) 8 = true → c * r - b = 8 * k + s → (c * n - b) / 8 = c * m + k :=
    fun h hle hs he => d8 hs (by
      rw [h, mul_add, Nat.add_sub_assoc (Nat.ble_eq.mp hle), he]; ring)
  have d0 : ∀ {c r b s : ℕ}, n = 8 * m + r → Nat.ble b (c * r) = true →
      Nat.ble (s + 1) 8 = true → c * r - b = s → (c * n - b) / 8 = c * m :=
    fun h hle hs he => d8 hs (by
      rw [h, mul_add, Nat.add_sub_assoc (Nat.ble_eq.mp hle), he]; ring)
  rcases m8c n with hr|hr|hr|hr|hr|hr|hr|hr
  · have hnm : n = 8 * m := by have := edma hr; rwa [add_zero] at this
    clear_value m
    have hm1 : 1 ≤ m := by clear * - hn hnm; omega
    rw [mdvd (d := 2) ⟨4, rfl⟩ hr, mdvd (d := 4) ⟨2, rfl⟩ hr,
      mmod 3 hr, mmod 5 hr, hr]
    simp only [Nat.reduceMul, Nat.reduceMod, Nat.reduceEqDiff, Nat.sub_sub, Nat.reduceAdd,
      if_true, if_false, or_self]
    rw [if_neg (show ¬ (4 * n ≤ 16) by clear * - hnm hm1; omega),
      d8 (q := 4 * m - 3) (r := 7) rfl (by clear * - hnm hm1; omega), hnm]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by clear * - hm1; omega⟩
    rw [show 4 * (k + 1) - 3 = 4 * k + 1 from rfl,
      show 8 * (k + 1) ^ 2 + 3 - 11 * (k + 1) = 8 * k ^ 2 + 5 * k from
        Nat.sub_eq_of_eq_add (by ring),
      show 32 * (k + 1) ^ 2 + 21 - 52 * (k + 1) = 32 * k ^ 2 + 12 * k + 1 from
        Nat.sub_eq_of_eq_add (by ring)]
    push_cast; ring
  · have hnm : n = 8 * m + 1 := edma hr
    clear_value m
    have hm1 : 1 ≤ m := by clear * - hn hnm; omega
    rw [mdvd (d := 2) ⟨4, rfl⟩ hr, mmod 3 hr, mmod 5 hr, hr]
    simp only [Nat.reduceMul, Nat.reduceMod, Nat.reduceEqDiff, Nat.sub_sub, Nat.reduceAdd,
      if_true, if_false, true_or]
    rw [if_neg (gt rfl), if_neg (gt rfl),
      d2 (q := 4 * m) (r := 1) rfl (by rw [hnm]; ring),
      d8 (q := 4 * m - 1) (r := 5) rfl (by clear * - hnm hm1; omega),
      d8 (q := 4 * m - 1) (r := 1) rfl (by clear * - hnm hm1; omega), hnm]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by clear * - hm1; omega⟩
    rw [show 4 * (k + 1) - 1 = 4 * k + 3 from rfl]; push_cast; ring
  · have hnm : n = 8 * m + 2 := edma hr
    clear_value m
    have hm1 : 1 ≤ m := by clear * - hn hnm; omega
    rw [mdvd (d := 2) ⟨4, rfl⟩ hr, mdvd (d := 4) ⟨2, rfl⟩ hr,
      mmod 3 hr, mmod 5 hr, hr]
    simp only [Nat.reduceMul, Nat.reduceMod, Nat.reduceEqDiff, Nat.sub_sub, Nat.reduceAdd,
      if_true, if_false, or_self]
    rw [if_neg (show ¬ (4 * n ≤ 12) by clear * - hnm hm1; omega), if_neg (gt rfl),
      d2 (q := 4 * m + 1) (r := 0) rfl (by rw [hnm]; ring),
      d8 (q := 4 * m - 1) (r := 3) rfl (by clear * - hnm hm1; omega),
      d0 (c := 4) (s := 3) hnm rfl rfl rfl,
      d0 (c := 3) (s := 3) hnm rfl rfl rfl,
      d0 (c := 2) (s := 1) hnm rfl rfl rfl,
      show 2 * (3 * m + 1) - (2 * m + 1 + 1) = 4 * m by clear * -; omega,
      show 4 * m + 1 - 1 = 4 * m from rfl, show 4 * m + 1 - 2 = 4 * m - 1 from rfl,
      show 4 * ((4 * m + 1) * (4 * m + 2)) - (8 * (4 * m) + 6) = 64 * m ^ 2 + 16 * m + 2 from
        Nat.sub_eq_of_eq_add (by ring), hnm]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by clear * - hm1; omega⟩
    rw [show 4 * (k + 1) - 1 = 4 * k + 3 from rfl]; push_cast; ring
  · have hnm : n = 8 * m + 3 := edma hr
    clear_value m
    by_cases hm0 : m = 0
    · rw [show n = 3 by clear * - hnm hm0; omega]; norm_num only [Nat.reduceMul, Nat.reduceMod,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceLeDiff, Nat.reduceEqDiff,
        Nat.reducePow, if_true, if_false, or_self, true_or, or_true]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      rw [mdvd (d := 2) ⟨4, rfl⟩ hr, mmod 3 hr, mmod 5 hr, hr]
      simp only [Nat.reduceMul, Nat.reduceMod, Nat.reduceEqDiff, Nat.sub_sub, Nat.reduceAdd,
        if_true, if_false, or_self, true_or]
      rw [if_neg (gt rfl), if_neg (show ¬ (4 * n ≤ 14) by clear * - hnm hm1; omega),
        d2 (q := 4 * m + 1) (r := 1) rfl (by rw [hnm]; ring),
        ds (c := 4) (k := 1) (s := 1) hnm rfl rfl rfl,
        d8 (q := 4 * m - 1) (r := 5) rfl (by clear * - hnm hm1; omega), hnm]
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by clear * - hm1; omega⟩
      rw [show 4 * (k + 1) - 1 = 4 * k + 3 from rfl]; push_cast; ring
  · have hnm : n = 8 * m + 4 := edma hr
    clear_value m
    rw [mdvd (d := 2) ⟨4, rfl⟩ hr, mdvd (d := 4) ⟨2, rfl⟩ hr,
      mmod 3 hr, mmod 5 hr, hr]
    simp only [Nat.reduceMul, Nat.reduceMod, Nat.reduceEqDiff, Nat.sub_sub, Nat.reduceAdd,
      if_true, if_false, or_self]
    rw [if_neg (gt rfl),
      d2 (q := 4 * m + 2) (r := 0) rfl (by rw [hnm]; ring),
      d0 (c := 4) (s := 7) hnm rfl rfl rfl,
      d0 (c := 3) (s := 7) hnm rfl rfl rfl,
      d0 (c := 2) (s := 3) hnm rfl rfl rfl,
      show 2 * (3 * m + 1) - (2 * m + 1 + 1) = 4 * m by clear * -; omega,
      show 4 * m + 2 - 1 = 4 * m + 1 from rfl, show 4 * m + 2 - 2 = 4 * m from rfl,
      show 4 * ((4 * m + 1) * (4 * m + 2)) - (8 * (4 * m) + 6) = 64 * m ^ 2 + 16 * m + 2 from
        Nat.sub_eq_of_eq_add (by ring), hnm]
    push_cast; ring
  · have hnm : n = 8 * m + 5 := edma hr
    clear_value m
    rw [mdvd (d := 2) ⟨4, rfl⟩ hr, mmod 3 hr, mmod 5 hr, hr]
    simp only [Nat.reduceMul, Nat.reduceMod, Nat.reduceEqDiff, Nat.sub_sub, Nat.reduceAdd,
      if_true, if_false, or_self, or_true]
    rw [if_neg (show ¬ (4 * n ≤ 14) by clear * - hnm; omega), if_neg (gt rfl),
      d2 (q := 4 * m + 2) (r := 1) rfl (by rw [hnm]; ring),
      d0 (c := 4) (s := 5) hnm rfl rfl rfl,
      ds (c := 4) (k := 2) (s := 1) hnm rfl rfl rfl, hnm]
    push_cast; ring
  · have hnm : n = 8 * m + 6 := edma hr
    clear_value m
    rw [mdvd (d := 2) ⟨4, rfl⟩ hr, mdvd (d := 4) ⟨2, rfl⟩ hr,
      mmod 3 hr, mmod 5 hr, hr]
    simp only [Nat.reduceMul, Nat.reduceMod, Nat.reduceEqDiff, Nat.sub_sub, Nat.reduceAdd,
      if_true, if_false, or_self]
    rw [if_neg (gt rfl), if_neg (show ¬ (4 * n ≤ 12) by clear * - hnm; omega),
      d2 (q := 4 * m + 3) (r := 0) rfl (by rw [hnm]; ring),
      ds (c := 4) (k := 2) (s := 3) hnm rfl rfl rfl,
      ds (c := 4) (k := 1) (s := 3) hnm rfl rfl rfl,
      ds (c := 3) (k := 1) (s := 3) hnm rfl rfl rfl,
      d0 (c := 2) (s := 5) hnm rfl rfl rfl,
      show 2 * (3 * m + 1 + 1) - (2 * m + 1 + 1) = 4 * m + 2 by clear * -; omega,
      show 4 * m + 3 - 1 = 4 * m + 2 from rfl, show 4 * m + 3 - 2 = 4 * m + 1 from rfl,
      show 4 * ((4 * m + 1 + 1) * (4 * m + 1 + 2)) - (8 * (4 * m + 2) + 6) =
        64 * m ^ 2 + 48 * m + 2 from Nat.sub_eq_of_eq_add (by ring), hnm]
    push_cast; ring
  · have hnm : n = 8 * m + 7 := edma hr
    clear_value m
    rw [mdvd (d := 2) ⟨4, rfl⟩ hr, mmod 3 hr, mmod 5 hr, hr]
    simp only [Nat.reduceMul, Nat.reduceMod, Nat.reduceEqDiff, Nat.sub_sub, Nat.reduceAdd,
      if_true, if_false, or_true]
    rw [if_neg (gt rfl), if_neg (gt rfl),
      d2 (q := 4 * m + 3) (r := 1) rfl (by rw [hnm]; ring),
      ds (c := 4) (k := 2) (s := 1) hnm rfl rfl rfl,
      ds (c := 4) (k := 2) (s := 5) hnm rfl rfl rfl, hnm]
    push_cast; ring

/-! ## Section 4. Exact classification of triple and quadruple ray crossings -/
private def TM012 (n : ℕ) (k₀ k₁ k₂ : Fin n) : Prop :=
  Cp n (0, k₀) ∧ Cp n (1, k₁) ∧ Cp n (2, k₂) ∧
  ∃ z : ℂ, z ∈ trace 0 k₀ \ Set.range source ∧
    z ∈ trace 1 k₁ \ Set.range source ∧ z ∈ trace 2 k₂ \ Set.range source
private def triX (n : ℕ) (k₀ k₁ k₂ : Fin n) : ℚ :=
  2 * ((k₁.val : ℚ) + k₂.val - k₀.val) / n - 1 / 4
private def triY (n : ℕ) (k₀ k₁ k₂ : Fin n) : ℚ :=
  2 * ((k₁.val : ℚ) + k₀.val - k₂.val) / n + 1 / 4
private def triZ (n : ℕ) (k₀ k₁ k₂ : Fin n) : ℚ :=
  2 * ((k₀.val : ℚ) + k₂.val - k₁.val) / n
private lemma q28 {n : ℕ} (hn : 0 < n) (k₀ k₁ k₂ : Fin n) :
    TM012 n k₀ k₁ k₂ ↔
      Cp n (0, k₀) ∧ Cp n (1, k₁) ∧ Cp n (2, k₂) ∧
      (AUp n k₀ k₂ ∨ AUp n k₂ k₀) ∧
      (AjO n k₀ k₁ ∨ AiC n k₀ k₁) ∧
      FourSineClass (triX n k₀ k₁ k₂) (triY n k₀ k₁ k₂) (triZ n k₀ k₁ k₂) := by
  let φ (k : Fin n) : ℝ := 2 * π * (k.val : ℝ) / n
  have htrig_id :
      Real.sin (π * (triX n k₀ k₁ k₂ : ℝ)) + Real.sin (π * (triY n k₀ k₁ k₂ : ℝ)) +
        √2 * Real.sin (π * (triZ n k₀ k₁ k₂ : ℝ)) =
      √2 * (Real.sin (φ k₀ + φ k₂ - φ k₁) +
        Real.sin (φ k₁) * (Real.cos (φ k₀ - φ k₂) - Real.sin (φ k₀ - φ k₂))) := by
    have hX : π * (triX n k₀ k₁ k₂ : ℝ) = φ k₁ - (φ k₀ - φ k₂ + π / 4) := by
      simp only [triX, φ]; push_cast; ring
    have hY : π * (triY n k₀ k₁ k₂ : ℝ) = φ k₁ + (φ k₀ - φ k₂ + π / 4) := by
      simp only [triY, φ]; push_cast; ring
    have hZ : π * (triZ n k₀ k₁ k₂ : ℝ) = φ k₀ + φ k₂ - φ k₁ := by
      simp only [triZ, φ]; push_cast; ring
    rw [hX, hY, hZ, Real.sin_sub, Real.sin_add (φ k₁),
      Real.cos_add (φ k₀ - φ k₂), Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have hdet_id : ∀ x y : ℝ,
      Real.sin (φ k₀) * x - Real.cos (φ k₀) * y = Real.sin (φ k₀) →
      Real.sin (φ k₂) * x - Real.cos (φ k₂) * y = -Real.sin (φ k₂) →
      Real.sin (φ k₀ - φ k₂) * (Real.cos (φ k₁) * x + Real.sin (φ k₁) * (y - 1)) =
        Real.sin (φ k₀ + φ k₂ - φ k₁) +
          Real.sin (φ k₁) * (Real.cos (φ k₀ - φ k₂) - Real.sin (φ k₀ - φ k₂)) := by
    intro x y h0 h2; rw [Real.sin_sub (φ k₀), Real.cos_sub (φ k₀),
      Real.sin_sub (φ k₀ + φ k₂), Real.sin_add (φ k₀), Real.cos_add (φ k₀)]
    have hcs0 := Real.sin_sq_add_cos_sq (φ k₀)
    have hcs2 := Real.sin_sq_add_cos_sq (φ k₂)
    linear_combination
      (Real.cos (φ k₁) * Real.cos (φ k₂) + Real.sin (φ k₁) * Real.sin (φ k₂)) * h0 -
      (Real.cos (φ k₁) * Real.cos (φ k₀) + Real.sin (φ k₁) * Real.sin (φ k₀)) * h2
  have hline0 : ∀ {z : ℂ}, z ∈ trace 0 k₀ \ Set.range source →
      Real.sin (φ k₀) * z.re - Real.cos (φ k₀) * z.im = Real.sin (φ k₀) := by
    intro z hz; rw [tds hn] at hz; rcases hz with ⟨t, _, rfl⟩
    have : source 0 = 1 := rfl
    simp only [direction, this, one_mul, mul_comm Complex.I, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, φ]; ring
  have hline2 : ∀ {z : ℂ}, z ∈ trace 2 k₂ \ Set.range source →
      Real.sin (φ k₂) * z.re - Real.cos (φ k₂) * z.im = -Real.sin (φ k₂) := by
    intro z hz; rw [tds hn] at hz; rcases hz with ⟨t, _, rfl⟩
    have : source 2 = -1 := rfl
    simp only [direction, this, mul_comm Complex.I, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, φ]; ring
  have hline1 : ∀ {z : ℂ}, z ∈ trace 1 k₁ \ Set.range source →
      Real.cos (φ k₁) * z.re + Real.sin (φ k₁) * (z.im - 1) = 0 := by
    intro z hz; rw [tds hn] at hz; rcases hz with ⟨t, _, rfl⟩
    have : source 1 = Complex.I := rfl
    simp only [direction, this, mul_comm Complex.I, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, φ]; ring
  have hs2ne : (√2 : ℝ) ≠ 0 := s2n
  constructor
  · rintro ⟨hc0, hc1, hc2, z, hz0, hz1, hz2⟩; refine ⟨hc0, hc1, hc2,
      (an_p hn k₀ k₂).mp ⟨hc0, hc2, z, hz0, hz2⟩,
      (aj_p hn 0 k₀ k₁ hc0 hc1).mp ⟨z, hz0, hz1⟩,
      (sin_add_sin_add_sqrt_two_mul_sin_eq_zero_iff _ _ _).mp ?_⟩
    rw [htrig_id, ← hdet_id z.re z.im (hline0 hz0) (hline2 hz2), hline1 hz1, mul_zero, mul_zero]
  · rintro ⟨hc0, hc1, hc2, h02, h01, hfs⟩; refine ⟨hc0, hc1, hc2, ?_⟩
    obtain ⟨_, _, z, hz0, hz2⟩ := (an_p hn k₀ k₂).mpr h02
    obtain ⟨z', hz0', hz1'⟩ := (aj_p hn 0 k₀ k₁ hc0 hc1).mpr h01
    refine ⟨z, hz0, ?_, hz2⟩
    have hdet0 : Real.sin (φ k₀ + φ k₂ - φ k₁) +
        Real.sin (φ k₁) * (Real.cos (φ k₀ - φ k₂) - Real.sin (φ k₀ - φ k₂)) = 0 := by
      have := (sin_add_sin_add_sqrt_two_mul_sin_eq_zero_iff _ _ _).mpr hfs
      rw [htrig_id] at this; exact (mul_eq_zero.mp this).resolve_left hs2ne
    have hcr02 : Real.sin (φ k₀ - φ k₂) ≠ 0 := by
      have hnp := coinp hn
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)
        (fun h => by cases h) hz0 hz2
      intro hs0; apply hnp
      rw [q17]
      have v0 : (0 : Fin 4).val = 0 := rfl; have v2 : (2 : Fin 4).val = 2 := rfl
      rw [v0, v2, show π * (((2 : ℕ) - (0 : ℕ) : ℝ) / 2 + 2 * ((k₂.val : ℝ) - k₀.val) / n) =
        π - (φ k₀ - φ k₂) by simp only [φ]; push_cast; ring, Real.sin_pi_sub]; exact hs0
    have hcr01 : Real.cos (φ k₁ - φ k₀) ≠ 0 := by
      have hnp := coinp hn
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩)
        (fun h => by cases h) hz0' hz1'
      intro hc0'; apply hnp
      rw [q17]
      have v0 : (0 : Fin 4).val = 0 := rfl; have v1 : (1 : Fin 4).val = 1 := rfl
      rw [v0, v1, show π * (((1 : ℕ) - (0 : ℕ) : ℝ) / 2 + 2 * ((k₁.val : ℝ) - k₀.val) / n) =
        (φ k₁ - φ k₀) + π / 2 by simp only [φ]; push_cast; ring, Real.sin_add_pi_div_two];
          exact hc0'
    have hzl1 : Real.cos (φ k₁) * z.re + Real.sin (φ k₁) * (z.im - 1) = 0 :=
      (mul_eq_zero.mp ((hdet_id z.re z.im (hline0 hz0) (hline2 hz2)).trans hdet0)).resolve_left
        hcr02
    have hz'l1 := hline1 hz1'
    have hzeq : z = z' := by
      have hz0a := (Set.ext_iff.mp (tds hn 0 k₀) z).mp hz0
      have hz0b := (Set.ext_iff.mp (tds hn 0 k₀) z').mp hz0'
      rcases hz0a with ⟨t, _, rfl⟩; rcases hz0b with ⟨t', _, rfl⟩
      have hdiff : (t - t') * Real.cos (φ k₁ - φ k₀) = 0 := by
        have : source 0 = 1 := rfl
        simp only [direction, this, one_mul, mul_comm Complex.I, Complex.add_re, Complex.add_im,
          Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          φ] at hzl1 hz'l1
        rw [Real.cos_sub]; linear_combination hzl1 - hz'l1
      rw [sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hcr01)]
    rwa [hzeq]
private lemma q06 (q r : ℚ) :
    Real.sin (π * q) = Real.sin (π * r) ↔ SinOpp q (-r) := by
  have : Real.sin (π * q) = Real.sin (π * r) ↔ Real.sin (π * q) + Real.sin (π * (-r : ℚ)) = 0 := by
    rw [Rat.cast_neg, mul_neg, Real.sin_neg, ← sub_eq_add_neg, sub_eq_zero]
  rw [this]; exact sa_i q (-r)
private lemma sin_sp (q : ℚ) :
    (Real.sin (π * q) = 0 ↔ ∃ t : ℤ, q = t) ∧
    (Real.sin (π * q) = 1 / 2 ↔ ∃ t : ℤ, 6 * q = 12 * t + 1 ∨ 6 * q = 12 * t + 5) ∧
    (Real.sin (π * q) = -(1 / 2) ↔ ∃ t : ℤ, 6 * q = 12 * t - 1 ∨ 6 * q = 12 * t - 5) ∧
    (Real.sin (π * q) = √2 / 2 ↔ ∃ t : ℤ, 4 * q = 8 * t + 1 ∨ 4 * q = 8 * t + 3) ∧
    (Real.sin (π * q) = -(√2 / 2) ↔ ∃ t : ℤ, 4 * q = 8 * t - 1 ∨ 4 * q = 8 * t - 3) := by
  have s6 : Real.sin (π * ((1 / 6 : ℚ) : ℝ)) = 1 / 2 := by
    rw [show π * ((1 / 6 : ℚ) : ℝ) = π / 6 by push_cast; ring, Real.sin_pi_div_six]
  have m6 : Real.sin (π * ((-1 / 6 : ℚ) : ℝ)) = -(1 / 2) := by
    rw [show π * ((-1 / 6 : ℚ) : ℝ) = -(π / 6) by push_cast; ring,
      Real.sin_neg, Real.sin_pi_div_six]
  have s4 : Real.sin (π * ((1 / 4 : ℚ) : ℝ)) = √2 / 2 := by
    rw [show π * ((1 / 4 : ℚ) : ℝ) = π / 4 by push_cast; ring, Real.sin_pi_div_four]
  have m4 : Real.sin (π * ((-1 / 4 : ℚ) : ℝ)) = -(√2 / 2) := by
    rw [show π * ((-1 / 4 : ℚ) : ℝ) = -(π / 4) by push_cast; ring,
      Real.sin_neg, Real.sin_pi_div_four]
  refine ⟨by rw [Real.sin_eq_zero_iff]; exact ⟨fun ⟨t, ht⟩ => ⟨t, by
        exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero
          (show π * (q : ℝ) = π * t by linear_combination -ht)⟩,
      fun ⟨t, ht⟩ => ⟨t, by rw [ht]; push_cast; ring⟩⟩,
    by rw [← s6, q06, SinOpp]; exact ⟨by
        rintro (⟨t, h⟩ | ⟨t, h⟩); exacts [⟨t, Or.inl (by linear_combination 6 * h)⟩,
          ⟨t, Or.inr (by linear_combination 6 * h)⟩],
      by rintro ⟨t, h | h⟩; exacts [Or.inl ⟨t, by linear_combination h / 6⟩,
          Or.inr ⟨t, by linear_combination h / 6⟩]⟩,
    by rw [← m6, q06, SinOpp]; exact ⟨by
        rintro (⟨t, h⟩ | ⟨t, h⟩); exacts [⟨t, Or.inl (by linear_combination 6 * h)⟩,
          ⟨t + 1, Or.inr (by push_cast; linear_combination 6 * h)⟩],
      by rintro ⟨t, h | h⟩; exacts [Or.inl ⟨t, by linear_combination h / 6⟩,
          Or.inr ⟨t - 1, by push_cast; linear_combination h / 6⟩]⟩,
    by rw [← s4, q06, SinOpp]; exact ⟨by
        rintro (⟨t, h⟩ | ⟨t, h⟩); exacts [⟨t, Or.inl (by linear_combination 4 * h)⟩,
          ⟨t, Or.inr (by linear_combination 4 * h)⟩],
      by rintro ⟨t, h | h⟩; exacts [Or.inl ⟨t, by linear_combination h / 4⟩,
          Or.inr ⟨t, by linear_combination h / 4⟩]⟩,
    by rw [← m4, q06, SinOpp]; exact ⟨by
        rintro (⟨t, h⟩ | ⟨t, h⟩); exacts [⟨t, Or.inl (by linear_combination 4 * h)⟩,
          ⟨t + 1, Or.inr (by push_cast; linear_combination 4 * h)⟩],
      by rintro ⟨t, h | h⟩; exacts [Or.inl ⟨t, by linear_combination h / 4⟩,
          Or.inr ⟨t - 1, by push_cast; linear_combination h / 4⟩]⟩⟩
private def TrD (n : ℕ) (a b c : ℕ) : Prop :=
  2 * b = n ∧ a + c = n ∧ 3 * n < 8 * a ∧ 8 * a < 5 * n ∧ 2 * a ≠ n
private def TrA (n : ℕ) (a b c : ℕ) : Prop :=
  b = 0 ∧ a + c = n ∧ n < 4 * a ∧ 8 * a < 3 * n
private def q19 (n : ℕ) (a b c : ℕ) : Prop :=
  n % 8 = 0 ∧
    let m := n / 8
    ((m < a ∧ a < 4 * m ∧ a ≠ 2 * m ∧ a ≠ 3 * m ∧ b = (2 * a + 3 * m) % n ∧ c = a + 3 * m) ∨
     (4 * m < a ∧ a < 5 * m ∧ 2 * a ≠ 9 * m ∧ b = 2 * a - 5 * m ∧ c = a - m))
private def q09 (n : ℕ) (a b c : ℕ) : Prop :=
  n % 8 = 0 ∧
    let m := n / 8
    2 * m < a ∧ a < 6 * m ∧ a ≠ 3 * m ∧ a ≠ 4 * m ∧ a ≠ 5 * m ∧
    b = (if a < 3 * m then a + 3 * m else a - m) ∧
    c = (if a < 4 * m then a + 2 * m else a - 2 * m)
private def s2T : List (ℕ × ℕ × ℕ) :=
  [(2, 18, 13), (7, 18, 14), (10, 6, 17), (11, 6, 22),
   (10, 14, 13), (11, 10, 14), (14, 10, 5), (19, 14, 10)]
private def s1T : List (ℕ × ℕ × ℕ) :=
  [(4, 33, 25), (7, 39, 28), (11, 33, 26), (14, 39, 29),
   (19, 27, 28), (19, 9, 34), (20, 21, 29), (20, 9, 41),
   (22, 27, 25), (22, 15, 37), (23, 21, 26), (23, 15, 44),
   (28, 21, 13), (31, 21, 10), (35, 27, 20), (38, 27, 17)]
private def q42 (n : ℕ) (a b c : ℕ) : Prop :=
  n % 24 = 0 ∧ ∃ t ∈ s2T, a = t.1 * (n / 24) ∧ b = t.2.1 * (n / 24) ∧ c = t.2.2 * (n / 24)
private def q43 (n : ℕ) (a b c : ℕ) : Prop :=
  n % 48 = 0 ∧ ∃ t ∈ s1T, a = t.1 * (n / 48) ∧ b = t.2.1 * (n / 48) ∧ c = t.2.2 * (n / 48)
private def s1iB (t : ℕ × ℕ × ℕ) : Bool :=
  Nat.ble 1 t.1 && Nat.ble (t.1 + 1) 48 && Nat.ble 1 t.2.1 && Nat.ble (t.2.1 + 1) 48 &&
  Nat.ble 1 t.2.2 && Nat.ble (t.2.2 + 1) 48 && !(t.1 == 24) && !(t.2.1 == 24) &&
  !(t.2.2 == 24) && !(t.1 % 3 == 0) && (t.2.1 % 6 == 3) && !(t.2.2 % 3 == 0)
private lemma s1Ti {t : ℕ × ℕ × ℕ} (ht : t ∈ s1T) :
    0 < t.1 ∧ t.1 < 48 ∧ 0 < t.2.1 ∧ t.2.1 < 48 ∧ 0 < t.2.2 ∧ t.2.2 < 48 ∧
      t.1 ≠ 24 ∧ t.2.1 ≠ 24 ∧ t.2.2 ≠ 24 ∧ t.1 % 3 ≠ 0 ∧ t.2.1 % 6 = 3 ∧ t.2.2 % 3 ≠ 0 := by
  have h := List.all_eq_true.mp (rfl : s1T.all s1iB = true) t ht
  simp only [s1iB, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq,
    Nat.ble_eq, Nat.succ_le_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩,k⟩,l⟩,m⟩
  exact ⟨a,b,c,d,e,f,g,i,j,k,l,m⟩
private def s2iB (t : ℕ × ℕ × ℕ) : Bool :=
  Nat.ble 1 t.1 && Nat.ble (t.1 + 1) 24 && Nat.ble 1 t.2.1 && Nat.ble (t.2.1 + 1) 24 &&
  Nat.ble 1 t.2.2 && Nat.ble (t.2.2 + 1) 24 && !(t.1 == 12) && !(t.2.1 == 12) &&
  !(t.2.2 == 12) && !(t.2.2 == t.1 + 9) && !(t.1 == t.2.2 + 3) && !(t.2.2 == t.1 + 6) &&
  !(t.1 == t.2.2 + 6) && !(t.2.1 == t.1 + 9) && !(t.1 == t.2.1 + 3) &&
  !(t.2.2 == t.2.1 + 9) && !(t.2.1 == t.2.2 + 3)
private lemma s2Ti {t : ℕ × ℕ × ℕ} (ht : t ∈ s2T) :
    0 < t.1 ∧ t.1 < 24 ∧ 0 < t.2.1 ∧ t.2.1 < 24 ∧ 0 < t.2.2 ∧ t.2.2 < 24 ∧
      t.1 ≠ 12 ∧ t.2.1 ≠ 12 ∧ t.2.2 ≠ 12 ∧
      t.2.2 ≠ t.1 + 9 ∧ t.1 ≠ t.2.2 + 3 ∧ t.2.2 ≠ t.1 + 6 ∧ t.1 ≠ t.2.2 + 6 ∧
      t.2.1 ≠ t.1 + 9 ∧ t.1 ≠ t.2.1 + 3 ∧ t.2.2 ≠ t.2.1 + 9 ∧ t.2.1 ≠ t.2.2 + 3 := by
  have h := List.all_eq_true.mp (rfl : s2T.all s2iB = true) t ht
  simp only [s2iB, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.ble_eq,
    Nat.succ_le_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩,k⟩,l⟩,m⟩,n⟩,o⟩,p⟩,q⟩,r⟩
  exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q,r⟩
private def Td (n : ℕ) (a b c : ℕ) : Prop :=
  TrA n a b c ∨ q19 n a b c ∨ q09 n a b c ∨ q42 n a b c ∨ q43 n a b c
private lemma dvd8o {c : ℤ} {n : ℕ} (hc : c % 2 = 1) (h : (8 : ℤ) ∣ c * n) :
    n % 8 = 0 := by
  have step : ∀ m : ℤ, c * m % 2 = 0 → m % 2 = 0 := fun m hm => by
    rw [Int.mul_emod, hc, one_mul, Int.emod_emod] at hm; exact hm
  rcases h with ⟨k, hk⟩
  have h1 : (n : ℤ) % 2 = 0 := step n (by omega)
  have h2 : (n : ℤ) / 2 % 2 = 0 := step ((n : ℤ) / 2) (by
    have : c * ((n : ℤ) / 2) = 4 * k := by
      have : c * (2 * ((n : ℤ) / 2)) = 8 * k := by
        rwa [show 2 * ((n : ℤ) / 2) = n by omega]
      linarith
    omega)
  have h3 : (n : ℤ) / 4 % 2 = 0 := step ((n : ℤ) / 4) (by
    have : c * ((n : ℤ) / 4) = 2 * k := by
      have : c * (4 * ((n : ℤ) / 4)) = 8 * k := by
        rwa [show 4 * ((n : ℤ) / 4) = n by omega]
      linarith
    omega)
  omega
private lemma dvd3c {c : ℤ} {n : ℕ} (hc : c % 3 ≠ 0) (h : (3 : ℤ) ∣ c * n) :
    n % 3 = 0 := by
  have hm : c % 3 * ((n : ℤ) % 3) % 3 = 0 := by
    rw [← Int.mul_emod, Int.dvd_iff_emod_eq_zero.mp h]
  have h1 : c % 3 = 1 ∨ c % 3 = 2 := by omega
  have h2 : (n : ℤ) % 3 = 0 ∨ (n : ℤ) % 3 = 1 ∨ (n : ℤ) % 3 = 2 := by omega
  rcases h1 with r1|r1 <;> rcases h2 with r2|r2|r2 <;>
    rw [r1, r2] at hm <;> omega
private lemma chom {n m w An Bn Cn : ℕ} (hw : 0 < w) (hn : n = 8 * m * w)
    {k₀ k₁ k₂ : Fin n} (hA : k₀.val = An * w) (hB : k₁.val = Bn * w) (hC : k₂.val = Cn * w)
    (hc1 : Cp n (1, k₁))
    (h02 : AUp n k₀ k₂ ∨ AUp n k₂ k₀)
    (h01 : AjO n k₀ k₁ ∨ AiC n k₀ k₁) :
    Bn ≠ 5 * m ∧
    ((0 < An ∧ 2 * An < 8 * m ∧ 8 * m < 2 * Cn ∧ Cn ≠ 5 * m ∧
        (An = 3 * m → Cn < 5 * m) ∧ 2 * Cn < 8 * m + 2 * An) ∨
     (0 < Cn ∧ 2 * Cn < 8 * m ∧ 8 * m < 2 * An ∧ An ≠ 5 * m ∧
        (Cn = 3 * m → An < 5 * m) ∧ 2 * An < 8 * m + 2 * Cn)) ∧
    (((An < 3 * m ∨ 7 * m < An) ∧ (5 * m < Bn ∨ Bn < m) ∧
        (if An < 3 * m then 3 * m - An else 11 * m - An) +
          (if 5 * m < Bn then Bn - 5 * m else Bn + 3 * m) < 4 * m) ∨
     (3 * m < An ∧ An < 7 * m ∧ m < Bn ∧ Bn < 5 * m ∧ (An - 3 * m) + (5 * m - Bn) < 4 * m ∧
        (An = 4 * m → 5 * m - Bn < 2 * m) ∧ (Bn = 4 * m → An - 3 * m < 2 * m) ∧
        (Bn = 3 * m → An - 3 * m < m))) := by
  have ltc : ∀ {x y : ℕ}, x * w < y * w → x < y := Nat.lt_of_mul_lt_mul_right
  have l8 : ∀ {x y : ℕ}, 8 * (x * w) < y * (8 * m * w) → x < y * m := fun h =>
    Nat.lt_of_mul_lt_mul_left (a := 8) (ltc (by rw [← mul_assoc]; linarith))
  have g8 : ∀ {x y : ℕ}, y * (8 * m * w) < 8 * (x * w) → y * m < x := fun h =>
    Nat.lt_of_mul_lt_mul_left (a := 8) (ltc (by rw [← mul_assoc]; linarith))
  have aup : ∀ {u v : Fin n} {U V : ℕ}, u.val = U * w → v.val = V * w → AUp n u v →
      0 < U ∧ 2 * U < 8 * m ∧ 8 * m < 2 * V ∧ V ≠ 5 * m ∧
        (U = 3 * m → V < 5 * m) ∧ 2 * V < 8 * m + 2 * U := by
    rintro u v U V hU hV ⟨p1, p2, p3, p4, p5⟩
    rw [hU] at p1 p2 p5; rw [hV] at p3 p4 p5; rw [hn] at p2 p3 p4 p5
    refine ⟨Nat.pos_of_ne_zero fun e => by simp [e] at p1,
      ltc (by rwa [← mul_assoc] at p2), ltc (by rwa [← mul_assoc] at p3),
      fun h => p4 (by rw [h]; ring), fun h => l8 (by rwa [if_pos (by rw [h]; ring)] at p5), ?_⟩
    split_ifs at p5 with h3
    · have : U = 3 * m := Nat.eq_of_mul_eq_mul_left (Nat.ble_eq.mp rfl : 0 < 8)
        (Nat.eq_of_mul_eq_mul_right hw (by linarith))
      have := l8 p5; omega
    · exact ltc (by rwa [← mul_assoc, ← mul_assoc, ← add_mul] at p5)
  refine ⟨fun h => hc1.2 (by dsimp only; rw [hB, hn, h]; ring),
    h02.imp (aup hA hC) (aup hC hA), ?_⟩
  clear aup h02 hc1 hC; unfold AjO AiC aoA aoB at h01
  have hw8 : 0 < 8 * w := Nat.mul_pos (Nat.ble_eq.mp rfl) hw
  have sub8 : ∀ x y : ℕ, (x - y) * (8 * w) = x * (8 * w) - y * (8 * w) :=
    fun x y => Nat.sub_mul x y _
  have m8 : ∀ u k : ℕ, u * (8 * w) = 8 * (u * w) ∧ k * m * (8 * w) = k * (8 * m * w) :=
    fun _ _ => ⟨by ring, by ring⟩
  rcases h01 with ⟨q1, q2, q3⟩|⟨q1, q2, q3, q4, q5, q6, q7, q8⟩
  · left; rw [hA] at q1 q3; rw [hB] at q2 q3; rw [hn] at q1 q2 q3
    refine ⟨q1.imp l8 g8, q2.imp g8
      (fun h => by simpa only [one_mul] using l8 (y := 1) (by rwa [one_mul])), ?_⟩
    have eA : (if 8 * (An * w) < 3 * (8 * m * w) then 3 * (8 * m * w) - 8 * (An * w)
        else 11 * (8 * m * w) - 8 * (An * w)) =
        (if An < 3 * m then 3 * m - An else 11 * m - An) * (8 * w) := by
      split_ifs with d1 c1 c1
      · rw [sub8, (m8 An 3).1, (m8 An 3).2]
      · exact absurd (l8 d1) c1
      · rw [← (m8 An 3).1, ← (m8 An 3).2] at d1
        exact absurd (Nat.mul_lt_mul_of_pos_right c1 hw8) d1
      · rw [sub8, (m8 An 11).1, (m8 An 11).2]
    have eB : (if 5 * (8 * m * w) < 8 * (Bn * w) then 8 * (Bn * w) - 5 * (8 * m * w)
        else 8 * (Bn * w) + 3 * (8 * m * w)) =
        (if 5 * m < Bn then Bn - 5 * m else Bn + 3 * m) * (8 * w) := by
      split_ifs with d2 c2 c2
      · rw [sub8, (m8 Bn 5).1, (m8 Bn 5).2]
      · exact absurd (g8 d2) c2
      · rw [← (m8 Bn 5).1, ← (m8 Bn 5).2] at d2
        exact absurd (Nat.mul_lt_mul_of_pos_right c2 hw8) d2
      · ring
    rw [eA, eB, ← add_mul, ← (m8 0 4).2] at q3
    exact Nat.lt_of_mul_lt_mul_right q3
  · right; rw [hA] at q1 q2 q5 q6 q7 q8; rw [hB] at q3 q4 q5 q6 q7 q8
    rw [hn] at q1 q2 q3 q4 q5 q6 q7 q8
    refine ⟨g8 q1, l8 q2, by simpa only [one_mul] using g8 (y := 1) (by rwa [one_mul]),
      l8 q4, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h : ((An - 3 * m) + (5 * m - Bn)) * (8 * w) < 4 * m * (8 * w) := by
        rwa [add_mul, sub8, sub8, (m8 An 3).1, (m8 An 3).2, (m8 Bn 5).2, (m8 Bn 5).1, (m8 0 4).2]
      exact Nat.lt_of_mul_lt_mul_right h
    · have hq : (5 * m - Bn) * (8 * w) < 2 * m * (8 * w) := by
        rw [sub8, (m8 Bn 5).2, (m8 Bn 5).1, (m8 0 2).2]; exact q6 (by rw [h]; ring)
      exact Nat.lt_of_mul_lt_mul_right hq
    · have hq : (An - 3 * m) * (8 * w) < 2 * m * (8 * w) := by
        rw [sub8, (m8 An 3).1, (m8 An 3).2, (m8 0 2).2]; exact q7 (by rw [h]; ring)
      exact Nat.lt_of_mul_lt_mul_right hq
    · have hq : (An - 3 * m) * (8 * w) < m * (8 * w) := by
        rw [sub8, (m8 An 3).1, (m8 An 3).2, show m * (8 * w) = 8 * m * w by ring]
        exact q8 (by rw [h]; ring)
      exact Nat.lt_of_mul_lt_mul_right hq
private def S1Mod (cX cY cZ : ℤ) : Prop :=
  ((cZ % 12 = 1 ∨ cZ % 12 = 5) ∧
    ((cX % 4 = 1 ∧ (cY % 8 = 6 ∨ cY % 8 = 4)) ∨ (cY % 4 = 3 ∧ (cX % 8 = 0 ∨ cX % 8 = 6)))) ∨
  ((cZ % 12 = 7 ∨ cZ % 12 = 11) ∧
    ((cX % 4 = 1 ∧ (cY % 8 = 0 ∨ cY % 8 = 2)) ∨ (cY % 4 = 3 ∧ (cX % 8 = 2 ∨ cX % 8 = 4))))
private def S2Mod (cX cY cZ : ℤ) : Prop :=
  ((cZ % 8 = 1 ∨ cZ % 8 = 3) ∧ (cX % 24 = 1 ∨ cX % 24 = 17) ∧ (cY % 24 = 19 ∨ cY % 24 = 11)) ∨
  ((cZ % 8 = 5 ∨ cZ % 8 = 7) ∧ (cX % 24 = 5 ∨ cX % 24 = 13) ∧ (cY % 24 = 23 ∨ cY % 24 = 7))
private def S1Ok (An Bn Cn : ℕ) : Prop :=
  An < 48 ∧ Bn < 48 ∧ Cn < 48 ∧ Bn ≠ 30 ∧
  ((0 < An ∧ An < 24 ∧ 24 < Cn ∧ Cn ≠ 30 ∧ (An = 18 → Cn < 30) ∧ Cn < 24 + An) ∨
   (0 < Cn ∧ Cn < 24 ∧ 24 < An ∧ An ≠ 30 ∧ (Cn = 18 → An < 30) ∧ An < 24 + Cn)) ∧
  ((An < 18 ∧ 30 < Bn ∧ Bn < An + 36) ∨ (An < 18 ∧ Bn < 6 ∧ Bn + 12 < An) ∨
   (42 < An ∧ 30 < Bn ∧ Bn + 12 < An) ∨
   (18 < An ∧ An < 42 ∧ 6 < Bn ∧ Bn < 30 ∧ An < Bn + 12 ∧
     (An = 24 → 18 < Bn) ∧ (Bn = 24 → An < 30) ∧ (Bn = 18 → An < 24)))
private lemma imod {x m r : ℤ} (h : x % m = r) : ∃ q : ℤ, x = m * q + r :=
  ⟨x / m, by rw [← h]; exact (Int.mul_ediv_add_emod x m).symm⟩
private def S1Adj (a b : ℕ) : Prop :=
  (a < 18 ∧ 30 < b ∧ b < a + 36) ∨ (a < 18 ∧ b < 6 ∧ b + 12 < a) ∨ (42 < a ∧ 30 < b ∧ b + 12 < a) ∨
  (18 < a ∧ a < 42 ∧ 6 < b ∧ b < 30 ∧ a < b + 12 ∧ (a = 24 → 18 < b) ∧ (b = 24 → a < 30) ∧
    (b = 18 → a < 24))
private def s1B (a b : ℕ) : Bool :=
  (Nat.ble (a + 1) 18 && Nat.ble 31 b && Nat.ble (b + 1) (a + 36)) ||
  (Nat.ble (a + 1) 18 && Nat.ble (b + 1) 6 && Nat.ble (b + 13) a) ||
  (Nat.ble 43 a && Nat.ble 31 b && Nat.ble (b + 13) a) ||
  (Nat.ble 19 a && Nat.ble (a + 1) 42 && Nat.ble 7 b && Nat.ble (b + 1) 30 &&
    Nat.ble (a + 1) (b + 12) && (!(a == 24) || Nat.ble 19 b) &&
    (!(b == 24) || Nat.ble (a + 1) 30) && (!(b == 18) || Nat.ble (a + 1) 24))
private lemma s1af {a b : ℕ} (h : s1B a b = false) : ¬ S1Adj a b := by
  have bf : ∀ x y, (Nat.ble x y = false) ↔ y < x := fun _ _ => by
    rw [← Bool.not_eq_true, Nat.ble_eq, not_le]
  simp only [s1B, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
    beq_iff_eq, bf] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; rintro (g|g|g|g)
  · rcases h1 with (h|h)|h <;> omega
  · rcases h2 with (h|h)|h <;> omega
  · rcases h3 with (h|h)|h <;> omega
  · rcases h4 with (((((((h|h)|h)|h)|h)|h)|h)|h) <;> omega
private def s1P (u w rZ a b c : ℕ) : Bool :=
  let ok5 := (Nat.ble 1 u && Nat.ble u 23 && Nat.ble 25 w && Nat.ble w (23 + u) && !(w == 30)) ||
    (Nat.ble 1 w && Nat.ble w 23 && Nat.ble 25 u && Nat.ble u (23 + w) && !(u == 30))
  !ok5 || !s1B u ((u + w + 48 - rZ) % 48) ||
    (u == a && w == c && Nat.ble b 47 && ((a + c + 48 - b) % 48 == rZ))
private def s1C (rV rD rZ a b c : ℕ) (isL : Bool) : Bool :=
  let chk (u : ℕ) :=
    let r := (u + rD) % 12
    if isL then s1P u r rZ a b c && s1P u (r + 12) rZ a b c &&
      s1P u (r + 24) rZ a b c && s1P u (r + 36) rZ a b c
    else s1P r u rZ a b c && s1P (r + 12) u rZ a b c &&
      s1P (r + 24) u rZ a b c && s1P (r + 36) u rZ a b c
  chk rV && chk (rV + 24)
private lemma s1_pf {An Bn Cn rV rD rZ a b c : ℕ} {isL : Bool} (hok : S1Ok An Bn Cn)
    (hV : (if isL then An else Cn) % 24 = rV) (hZ : ((An : ℤ) + Cn - Bn) % 48 = rZ)
    (hD : (if isL then (Cn : ℤ) - An else (An : ℤ) - Cn) % 12 = rD)
    (hc : s1C rV rD rZ a b c isL = true) (hm : (a, b, c) ∈ s1T) : (An, Bn, Cn) ∈ s1T := by
  obtain ⟨h1, h2, h3, _, h5, h6⟩ := hok
  have hp : s1P An Cn rZ a b c = true := by
    dsimp only [s1C] at hc; simp only [Bool.and_eq_true] at hc
    cases isL <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.and_eq_true] at hV hD hc
    · set r := (Cn + rD) % 12
      rcases (by omega : Cn = rV ∨ Cn = rV + 24) with hC|hC <;>
        [have q := hc.1; have q := hc.2] <;> rw [← hC] at q <;>
        (rcases (by omega : An = r ∨ An = r + 12 ∨ An = r + 24 ∨ An = r + 36) with e|e|e|e <;>
          rw [e]; exacts [q.1.1.1, q.1.1.2, q.1.2, q.2])
    · set r := (An + rD) % 12
      rcases (by omega : An = rV ∨ An = rV + 24) with hA|hA <;>
        [have q := hc.1; have q := hc.2] <;> rw [← hA] at q <;>
        (rcases (by omega : Cn = r ∨ Cn = r + 12 ∨ Cn = r + 24 ∨ Cn = r + 36) with e|e|e|e <;>
          rw [e]; exacts [q.1.1.1, q.1.1.2, q.1.2, q.2])
  clear hc hV hD; dsimp only [s1P] at hp
  have h5t : ((Nat.ble 1 An && Nat.ble An 23 && Nat.ble 25 Cn && Nat.ble Cn (23 + An) &&
      !(Cn == 30)) || (Nat.ble 1 Cn && Nat.ble Cn 23 && Nat.ble 25 An &&
      Nat.ble An (23 + Cn) && !(An == 30))) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq,
      beq_eq_false_iff_ne]
    exact h5.imp (fun g => ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, g.2.2.2.1⟩)
      (fun g => ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, g.2.2.2.1⟩)
  have hB : (An + Cn + 48 - rZ) % 48 = Bn := by omega
  rw [h5t, hB] at hp
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    beq_iff_eq, Nat.ble_eq] at hp
  rcases hp with hn | ⟨⟨⟨rfl, rfl⟩, hb⟩, eb⟩
  · exact (s1af hn h6).elim
  · rwa [show Bn = b by omega]
private lemma s1_L {An Bn Cn : ℕ} {cX cY cZ : ℤ} (hk : S1Ok An Bn Cn)
    (eA : (An : ℤ) = 3 * cY + 2 * cZ) (eB : (Bn : ℤ) = 3 * (cX + cY))
    (eC : (Cn : ℤ) = 3 * cX + 2 * cZ) (ry rz a b c : ℕ)
    (hz : cZ % 12 = rz) (hx : cX % 4 = 1) (hy : cY % 8 = ry)
    (hc : s1C ((3 * ry + 2 * rz) % 24) ((27 - 3 * ry) % 12) (4 * rz) a b c true = true)
    (hm : (a, b, c) ∈ s1T) : (An, Bn, Cn) ∈ s1T :=
  s1_pf hk (by simp only [ite_true]; omega) (by omega) (by simp only [ite_true]; omega) hc hm
private lemma s1_R {An Bn Cn : ℕ} {cX cY cZ : ℤ} (hk : S1Ok An Bn Cn)
    (eA : (An : ℤ) = 3 * cY + 2 * cZ) (eB : (Bn : ℤ) = 3 * (cX + cY))
    (eC : (Cn : ℤ) = 3 * cX + 2 * cZ) (rx rz a b c : ℕ)
    (hz : cZ % 12 = rz) (hy : cY % 4 = 3) (hx : cX % 8 = rx)
    (hc : s1C ((3 * rx + 2 * rz) % 24) ((33 - 3 * rx) % 12) (4 * rz) a b c false = true)
    (hm : (a, b, c) ∈ s1T) : (An, Bn, Cn) ∈ s1T :=
  s1_pf hk (by simp only [Bool.false_eq_true, ite_false]; omega) (by omega)
    (by simp only [Bool.false_eq_true, ite_false]; omega) hc hm
private lemma s1_lo {An Bn Cn : ℕ} {cX cY cZ : ℤ} (hok : S1Ok An Bn Cn)
    (eA : (An : ℤ) = 3 * cY + 2 * cZ) (eB : (Bn : ℤ) = 3 * (cX + cY))
    (eC : (Cn : ℤ) = 3 * cX + 2 * cZ) (hz : cZ % 12 = 1 ∨ cZ % 12 = 5)
    (hxy : (cX % 4 = 1 ∧ (cY % 8 = 6 ∨ cY % 8 = 4)) ∨
      (cY % 4 = 3 ∧ (cX % 8 = 0 ∨ cX % 8 = 6))) : (An, Bn, Cn) ∈ s1T := by
  have fL := s1_L hok eA eB eC; have fR := s1_R hok eA eB eC; clear hok eA eB eC
  rcases hz with hz|hz <;> rcases hxy with ⟨hx, hy|hy⟩|⟨hy, hx|hx⟩
  · exact fL 6 1 20 9 41 hz hx hy rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
  · exact fL 4 1 14 39 29 hz hx hy rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
  · exact fR 0 1 11 33 26 hz hy hx rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
  · exact fR 6 1 23 15 44 hz hy hx rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
  · exact fL 6 5 28 21 13 hz hx hy rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
  · exact fL 4 5 22 27 25 hz hx hy rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
  · exact fR 0 5 31 21 10 hz hy hx rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
  · exact fR 6 5 19 27 28 hz hy hx rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
private lemma s1_hi {An Bn Cn : ℕ} {cX cY cZ : ℤ} (hok : S1Ok An Bn Cn)
    (eA : (An : ℤ) = 3 * cY + 2 * cZ) (eB : (Bn : ℤ) = 3 * (cX + cY))
    (eC : (Cn : ℤ) = 3 * cX + 2 * cZ) (hz : cZ % 12 = 7 ∨ cZ % 12 = 11)
    (hxy : (cX % 4 = 1 ∧ (cY % 8 = 0 ∨ cY % 8 = 2)) ∨
      (cY % 4 = 3 ∧ (cX % 8 = 2 ∨ cX % 8 = 4))) : (An, Bn, Cn) ∈ s1T := by
  have fL := s1_L hok eA eB eC; have fR := s1_R hok eA eB eC; clear hok eA eB eC
  rcases hz with hz|hz <;> rcases hxy with ⟨hx, hy|hy⟩|⟨hy, hx|hx⟩
  · exact fL 0 7 38 27 17 hz hx hy rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
  · exact fL 2 7 20 21 29 hz hx hy rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
  · exact fR 2 7 35 27 20 hz hy hx rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
  · exact fR 4 7 23 21 26 hz hy hx rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
  · exact fL 0 11 22 15 37 hz hx hy rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
  · exact fL 2 11 4 33 25 hz hx hy rfl
      (by simp only [s1T, List.mem_cons, true_or])
  · exact fR 2 11 7 39 28 hz hy hx rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
  · exact fR 4 11 19 9 34 hz hy hx rfl
      (by simp only [s1T, List.mem_cons, true_or, or_true])
private lemma s1_mt {An Bn Cn : ℕ} {cX cY cZ : ℤ}
    (hbd : An < 48 ∧ Bn < 48 ∧ Cn < 48)
    (eA : (An : ℤ) = 3 * cY + 2 * cZ) (eB : (Bn : ℤ) = 3 * (cX + cY))
    (eC : (Cn : ℤ) = 3 * cX + 2 * cZ) (hmod : S1Mod cX cY cZ) (hBno : Bn ≠ 5 * 6)
    (h02' : (0 < An ∧ 2 * An < 8 * 6 ∧ 8 * 6 < 2 * Cn ∧ Cn ≠ 5 * 6 ∧
        (An = 3 * 6 → Cn < 5 * 6) ∧ 2 * Cn < 8 * 6 + 2 * An) ∨
      (0 < Cn ∧ 2 * Cn < 8 * 6 ∧ 8 * 6 < 2 * An ∧ An ≠ 5 * 6 ∧
        (Cn = 3 * 6 → An < 5 * 6) ∧ 2 * An < 8 * 6 + 2 * Cn))
    (h01' : ((An < 3 * 6 ∨ 7 * 6 < An) ∧ (5 * 6 < Bn ∨ Bn < 6) ∧
        (if An < 3 * 6 then 3 * 6 - An else 11 * 6 - An) +
          (if 5 * 6 < Bn then Bn - 5 * 6 else Bn + 3 * 6) < 4 * 6) ∨
      (3 * 6 < An ∧ An < 7 * 6 ∧ 6 < Bn ∧ Bn < 5 * 6 ∧ (An - 3 * 6) + (5 * 6 - Bn) < 4 * 6 ∧
        (An = 4 * 6 → 5 * 6 - Bn < 2 * 6) ∧ (Bn = 4 * 6 → An - 3 * 6 < 2 * 6) ∧
        (Bn = 3 * 6 → An - 3 * 6 < 6))) :
    (An, Bn, Cn) ∈ s1T := by
  have hok : S1Ok An Bn Cn := by
    clear hmod eA eB eC; refine ⟨hbd.1, hbd.2.1, hbd.2.2, hBno,
      h02'.imp (fun g => ⟨g.1, by omega, by omega, g.2.2.2.1, g.2.2.2.2.1, by omega⟩)
        (fun g => ⟨g.1, by omega, by omega, g.2.2.2.1, g.2.2.2.2.1, by omega⟩), ?_⟩
    clear h02'; rcases h01' with ⟨q1, q2, q3⟩|q
    · split_ifs at q3
      exacts [Or.inl ⟨by omega, by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩),
        Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)), False.elim (by omega)]
    · obtain ⟨a1, a2, b1, b2, ab, i1, i2, i3⟩ := q
      exact Or.inr (Or.inr (Or.inr ⟨a1, a2, b1, b2, by omega, fun e => by have := i1 e; omega,
        fun e => by have := i2 e; omega, fun e => by have := i3 e; omega⟩))
  rcases hmod with ⟨hz, hxy⟩|⟨hz, hxy⟩
  · exact s1_lo hok eA eB eC hz hxy
  · exact s1_hi hok eA eB eC hz hxy
private def S2Ok (An Bn Cn : ℕ) : Prop :=
  An < 24 ∧ Bn < 24 ∧ Cn < 24 ∧ Bn ≠ 15 ∧
  ((0 < An ∧ An < 12 ∧ 12 < Cn ∧ Cn ≠ 15 ∧ (An = 9 → Cn < 15) ∧ Cn < 12 + An) ∨
   (0 < Cn ∧ Cn < 12 ∧ 12 < An ∧ An ≠ 15 ∧ (Cn = 9 → An < 15) ∧ An < 12 + Cn)) ∧
  ((An < 9 ∧ 15 < Bn ∧ Bn < An + 18) ∨ (An < 9 ∧ Bn < 3 ∧ Bn + 6 < An) ∨
   (21 < An ∧ 15 < Bn ∧ Bn + 6 < An) ∨
   (9 < An ∧ An < 21 ∧ 3 < Bn ∧ Bn < 15 ∧ An < Bn + 6 ∧
     (An = 12 → 9 < Bn) ∧ (Bn = 12 → An < 15) ∧ (Bn = 9 → An < 12)))
private def S2Adj (a b : ℕ) : Prop :=
  (a < 9 ∧ 15 < b ∧ b < a + 18) ∨ (a < 9 ∧ b < 3 ∧ b + 6 < a) ∨ (21 < a ∧ 15 < b ∧ b + 6 < a) ∨
  (9 < a ∧ a < 21 ∧ 3 < b ∧ b < 15 ∧ a < b + 6 ∧ (a = 12 → 9 < b) ∧ (b = 12 → a < 15) ∧
    (b = 9 → a < 12))
private lemma s2af {a b : ℕ} (h : s1B (2 * a) (2 * b) = false) : ¬ S2Adj a b := fun g => by
  have d : ∀ {x y : ℕ}, x < y → 2 * x < 2 * y := fun p =>
    Nat.mul_lt_mul_of_pos_left p (Nat.ble_eq.mp rfl)
  have c : ∀ {x y : ℕ}, 2 * x = 2 * y → x = y := Nat.eq_of_mul_eq_mul_left (Nat.ble_eq.mp rfl)
  exact s1af h <| g.imp (fun p => ⟨d p.1, d p.2.1, by simpa only [mul_add] using d p.2.2⟩) fun g =>
    g.imp (fun p => ⟨d p.1, d p.2.1, by simpa only [mul_add] using d p.2.2⟩) fun g =>
    g.imp (fun p => ⟨d p.1, d p.2.1, by simpa only [mul_add] using d p.2.2⟩)
      fun ⟨a1, a2, b1, b2, ab, i1, i2, i3⟩ =>
      ⟨d a1, d a2, d b1, d b2, by simpa only [mul_add] using d ab,
        fun e => d (i1 (c e)), fun e => d (i2 (c e)), fun e => d (i3 (c e))⟩
private def s2P (u w rZ a b c : ℕ) : Bool :=
  let ok5 := (Nat.ble 1 u && Nat.ble u 11 && Nat.ble 13 w && Nat.ble w (11 + u) && !(w == 15)) ||
    (Nat.ble 1 w && Nat.ble w 11 && Nat.ble 13 u && Nat.ble u (11 + w) && !(u == 15))
  !ok5 || !s1B (2 * u) (2 * ((u + w + 24 - rZ) % 24)) ||
    (u == a && w == c && Nat.ble b 23 && ((a + c + 24 - b) % 24 == rZ))
private def s2C (rz rx ry a b c : ℕ) : Bool :=
  let rA := ((ry + 3 * rz) / 2) % 12; let rC := ((rx + 3 * rz) / 2) % 12; let rZ := (3 * rz) % 24
  s2P rA rC rZ a b c && s2P rA (rC + 12) rZ a b c &&
    s2P (rA + 12) rC rZ a b c && s2P (rA + 12) (rC + 12) rZ a b c
private lemma s2_G {An Bn Cn : ℕ} {cX cY cZ : ℤ} (hk : S2Ok An Bn Cn)
    (eA : 2 * (An : ℤ) = cY + 3 * cZ) (eB : 2 * (Bn : ℤ) = cX + cY)
    (eC : 2 * (Cn : ℤ) = cX + 3 * cZ) (rz rx ry a b c : ℕ)
    (hz : cZ % 8 = rz) (hx : cX % 24 = rx) (hy : cY % 24 = ry)
    (_hp2 : rz % 2 = 1 ∧ rx % 2 = 1 ∧ ry % 2 = 1) (hc : s2C rz rx ry a b c = true)
    (hm : a = 0 ∨ (a, b, c) ∈ s2T) : (An, Bn, Cn) ∈ s2T := by
  obtain ⟨h1, h2, h3, _, h5, h6⟩ := hk
  set rA := ((ry + 3 * rz) / 2) % 12; set rC := ((rx + 3 * rz) / 2) % 12; set rZ := (3 * rz) % 24
  have hp : s2P An Cn rZ a b c = true := by
    dsimp only [s2C] at hc; simp only [Bool.and_eq_true] at hc
    have e1 : An = rA ∨ An = rA + 12 := by clear hc h2 h3 h5 h6 eB eC hx; omega
    have e2 : Cn = rC ∨ Cn = rC + 12 := by clear hc h1 h2 h5 h6 eA eB hy e1; omega
    rcases e1 with e1|e1 <;> rcases e2 with e2|e2 <;> rw [e1, e2]
    exacts [hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
  dsimp only [s2P] at hp
  have h5t : ((Nat.ble 1 An && Nat.ble An 11 && Nat.ble 13 Cn && Nat.ble Cn (11 + An) &&
      !(Cn == 15)) || (Nat.ble 1 Cn && Nat.ble Cn 11 && Nat.ble 13 An &&
      Nat.ble An (11 + Cn) && !(An == 15))) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq,
      beq_eq_false_iff_ne]
    exact h5.imp (fun g => ⟨⟨⟨⟨g.1, by omega⟩, by omega⟩, by omega⟩, g.2.2.2.1⟩)
      (fun g => ⟨⟨⟨⟨g.1, by omega⟩, by omega⟩, by omega⟩, g.2.2.2.1⟩)
  have hB : (An + Cn + 24 - rZ) % 24 = Bn := by omega
  rw [h5t, hB] at hp
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    beq_iff_eq, Nat.ble_eq] at hp
  rcases hp with hn | ⟨⟨⟨rfl, rfl⟩, hb⟩, eb⟩
  · exact (s2af hn h6).elim
  · rcases hm with rfl | hm
    · exfalso; rcases h5 with g|g <;> omega
    · rwa [show Bn = b by omega]
private lemma s2_lo {An Bn Cn : ℕ} {cX cY cZ : ℤ} (hok : S2Ok An Bn Cn)
    (eA : 2 * (An : ℤ) = cY + 3 * cZ) (eB : 2 * (Bn : ℤ) = cX + cY)
    (eC : 2 * (Cn : ℤ) = cX + 3 * cZ) (hz : cZ % 8 = 1 ∨ cZ % 8 = 3)
    (hx : cX % 24 = 1 ∨ cX % 24 = 17) (hy : cY % 24 = 19 ∨ cY % 24 = 11) :
    (An, Bn, Cn) ∈ s2T := by
  have g := s2_G hok eA eB eC; clear eA eB eC hok
  rcases hz with hz|hz <;> rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact g 1 1 19 0 0 0 hz hx hy ⟨rfl, rfl, rfl⟩ rfl (Or.inl rfl)
  · exact g 1 1 11 7 18 14 hz hx hy ⟨rfl, rfl, rfl⟩ rfl
      (Or.inr (by simp only [s2T, List.mem_cons, true_or, or_true]))
  · exact g 1 17 19 11 6 22 hz hx hy ⟨rfl, rfl, rfl⟩ rfl
      (Or.inr (by simp only [s2T, List.mem_cons, true_or, or_true]))
  · exact g 1 17 11 0 0 0 hz hx hy ⟨rfl, rfl, rfl⟩ rfl (Or.inl rfl)
  · exact g 3 1 19 14 10 5 hz hx hy ⟨rfl, rfl, rfl⟩ rfl
      (Or.inr (by simp only [s2T, List.mem_cons, true_or, or_true]))
  · exact g 3 1 11 0 0 0 hz hx hy ⟨rfl, rfl, rfl⟩ rfl (Or.inl rfl)
  · exact g 3 17 19 0 0 0 hz hx hy ⟨rfl, rfl, rfl⟩ rfl (Or.inl rfl)
  · exact g 3 17 11 10 14 13 hz hx hy ⟨rfl, rfl, rfl⟩ rfl
      (Or.inr (by simp only [s2T, List.mem_cons, true_or, or_true]))
private lemma s2_hi {An Bn Cn : ℕ} {cX cY cZ : ℤ} (hok : S2Ok An Bn Cn)
    (eA : 2 * (An : ℤ) = cY + 3 * cZ) (eB : 2 * (Bn : ℤ) = cX + cY)
    (eC : 2 * (Cn : ℤ) = cX + 3 * cZ) (hz : cZ % 8 = 5 ∨ cZ % 8 = 7)
    (hx : cX % 24 = 5 ∨ cX % 24 = 13) (hy : cY % 24 = 23 ∨ cY % 24 = 7) :
    (An, Bn, Cn) ∈ s2T := by
  have g := s2_G hok eA eB eC; clear eA eB eC hok
  rcases hz with hz|hz <;> rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact g 5 5 23 19 14 10 hz hx hy ⟨rfl, rfl, rfl⟩ rfl
      (Or.inr (by simp only [s2T, List.mem_cons, true_or, or_true]))
  · exact g 5 5 7 0 0 0 hz hx hy ⟨rfl, rfl, rfl⟩ rfl (Or.inl rfl)
  · exact g 5 13 23 0 0 0 hz hx hy ⟨rfl, rfl, rfl⟩ rfl (Or.inl rfl)
  · exact g 5 13 7 11 10 14 hz hx hy ⟨rfl, rfl, rfl⟩ rfl
      (Or.inr (by simp only [s2T, List.mem_cons, true_or, or_true]))
  · exact g 7 5 23 0 0 0 hz hx hy ⟨rfl, rfl, rfl⟩ rfl (Or.inl rfl)
  · exact g 7 5 7 2 18 13 hz hx hy ⟨rfl, rfl, rfl⟩ rfl
      (Or.inr (by simp only [s2T, List.mem_cons, true_or]))
  · exact g 7 13 23 10 6 17 hz hx hy ⟨rfl, rfl, rfl⟩ rfl
      (Or.inr (by simp only [s2T, List.mem_cons, true_or, or_true]))
  · exact g 7 13 7 0 0 0 hz hx hy ⟨rfl, rfl, rfl⟩ rfl (Or.inl rfl)
private lemma s2_mt {An Bn Cn : ℕ} {cX cY cZ : ℤ}
    (hbd : An < 24 ∧ Bn < 24 ∧ Cn < 24)
    (eA : 2 * (An : ℤ) = cY + 3 * cZ) (eB : 2 * (Bn : ℤ) = cX + cY)
    (eC : 2 * (Cn : ℤ) = cX + 3 * cZ) (hmod : S2Mod cX cY cZ) (hBno : Bn ≠ 5 * 3)
    (h02' : (0 < An ∧ 2 * An < 8 * 3 ∧ 8 * 3 < 2 * Cn ∧ Cn ≠ 5 * 3 ∧
        (An = 3 * 3 → Cn < 5 * 3) ∧ 2 * Cn < 8 * 3 + 2 * An) ∨
      (0 < Cn ∧ 2 * Cn < 8 * 3 ∧ 8 * 3 < 2 * An ∧ An ≠ 5 * 3 ∧
        (Cn = 3 * 3 → An < 5 * 3) ∧ 2 * An < 8 * 3 + 2 * Cn))
    (h01' : ((An < 3 * 3 ∨ 7 * 3 < An) ∧ (5 * 3 < Bn ∨ Bn < 3) ∧
        (if An < 3 * 3 then 3 * 3 - An else 11 * 3 - An) +
          (if 5 * 3 < Bn then Bn - 5 * 3 else Bn + 3 * 3) < 4 * 3) ∨
      (3 * 3 < An ∧ An < 7 * 3 ∧ 3 < Bn ∧ Bn < 5 * 3 ∧ (An - 3 * 3) + (5 * 3 - Bn) < 4 * 3 ∧
        (An = 4 * 3 → 5 * 3 - Bn < 2 * 3) ∧ (Bn = 4 * 3 → An - 3 * 3 < 2 * 3) ∧
        (Bn = 3 * 3 → An - 3 * 3 < 3))) :
    (An, Bn, Cn) ∈ s2T := by
  have hok : S2Ok An Bn Cn := by
    clear hmod eA eB eC; refine ⟨hbd.1, hbd.2.1, hbd.2.2, hBno,
      h02'.imp (fun g => ⟨g.1, by omega, by omega, g.2.2.2.1, g.2.2.2.2.1, by omega⟩)
        (fun g => ⟨g.1, by omega, by omega, g.2.2.2.1, g.2.2.2.2.1, by omega⟩), ?_⟩
    clear h02'; rcases h01' with ⟨q1, q2, q3⟩|q
    · split_ifs at q3
      exacts [Or.inl ⟨by omega, by omega, by omega⟩, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩),
        Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)), False.elim (by omega)]
    · obtain ⟨a1, a2, b1, b2, ab, i1, i2, i3⟩ := q
      exact Or.inr (Or.inr (Or.inr ⟨a1, a2, b1, b2, by omega, fun e => by have := i1 e; omega,
        fun e => by have := i2 e; omega, fun e => by have := i3 e; omega⟩))
  rcases hmod with ⟨hz, hx, hy⟩|⟨hz, hx, hy⟩
  · exact s2_lo hok eA eB eC hz hx hy
  · exact s2_hi hok eA eB eC hz hx hy
private lemma tm_s1 {n : ℕ} (hn : 3 ≤ n) (k₀ k₁ k₂ : Fin n)
    (hc1 : Cp n (1, k₁))
    (h02 : AUp n k₀ k₂ ∨ AUp n k₂ k₀)
    (h01 : AjO n k₀ k₁ ∨ AiC n k₀ k₁)
    (hs1 : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Real.sin (π * triZ n k₀ k₁ k₂) = ε / 2 ∧
      ((Real.sin (π * triX n k₀ k₁ k₂) = 0 ∧ Real.sin (π * triY n k₀ k₁ k₂) = -(ε * (√2 / 2))) ∨
       (Real.sin (π * triY n k₀ k₁ k₂) = 0 ∧ Real.sin (π * triX n k₀ k₁ k₂) = -(ε * (√2 / 2))))) :
    q43 n k₀.val k₁.val k₂.val := by
  have hnr : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  set a := k₀.val; set b := k₁.val; set c := k₂.val
  have ha : a < n := k₀.isLt; have hb : b < n := k₁.isLt; have hc : c < n := k₂.isLt
  have hex : ∃ cX cY cZ : ℤ,
      8 * ((b : ℤ) + c - a) = cX * n ∧ 8 * ((b : ℤ) + a - c) = cY * n ∧
      12 * ((a : ℤ) + c - b) = cZ * n ∧ S1Mod cX cY cZ := by
    have spX := sin_sp (triX n k₀ k₁ k₂)
    have spY := sin_sp (triY n k₀ k₁ k₂)
    have spZ := sin_sp (triZ n k₀ k₁ k₂)
    have eqX : ∀ q : ℤ, 4 * triX n k₀ k₁ k₂ = q → 8 * ((b : ℤ) + c - a) = (q + 1) * n := by
      intro q hq; have hq := congr_arg (· * (n : ℚ)) hq
      rw [triX, mul_sub, sub_mul, ← mul_div_assoc, div_mul_cancel₀ _ hnr] at hq
      exact_mod_cast (show (8 * ((b : ℤ) + c - a) : ℚ) =
        (((q + 1) * (n : ℤ) : ℤ) : ℚ) by push_cast; linear_combination hq)
    have eqY : ∀ q : ℤ, 4 * triY n k₀ k₁ k₂ = q → 8 * ((b : ℤ) + a - c) = (q - 1) * n := by
      intro q hq; have hq := congr_arg (· * (n : ℚ)) hq
      rw [triY, mul_add, add_mul, ← mul_div_assoc, div_mul_cancel₀ _ hnr] at hq
      exact_mod_cast (show (8 * ((b : ℤ) + a - c) : ℚ) =
        (((q - 1) * (n : ℤ) : ℤ) : ℚ) by push_cast; linear_combination hq)
    have eqZ : ∀ q : ℤ, 6 * triZ n k₀ k₁ k₂ = q → 12 * ((a : ℤ) + c - b) = q * n := by
      intro q hq; have hq := congr_arg (· * (n : ℚ)) hq
      rw [triZ, ← mul_div_assoc, div_mul_cancel₀ _ hnr] at hq
      exact_mod_cast (show (12 * ((a : ℤ) + c - b) : ℚ) = ((q * (n : ℤ) : ℤ) : ℚ) by
        push_cast; linarith)
    have p1 : ∀ (q : ℚ) (m t u v : ℤ), q = m * t + u ∨ q = m * t + v →
        ∃ r : ℤ, (r = u ∨ r = v) ∧ q = ↑(m * t + r) := fun _ _ _ u v h =>
      h.elim (fun e => ⟨u, Or.inl rfl, by rw [e]; push_cast; ring⟩)
        (fun e => ⟨v, Or.inr rfl, by rw [e]; push_cast; ring⟩)
    have p2 : ∀ (q : ℚ) (m t u v : ℤ), q = m * t - u ∨ q = m * t - v →
        ∃ r : ℤ, (r = -u ∨ r = -v) ∧ q = ↑(m * t + r) := fun _ _ _ u v h =>
      h.elim (fun e => ⟨-u, Or.inl rfl, by rw [e]; push_cast; ring⟩)
        (fun e => ⟨-v, Or.inr rfl, by rw [e]; push_cast; ring⟩)
    have ex_eq : ∀ (qx qy qz : ℤ), 4 * triX n k₀ k₁ k₂ = qx → 4 * triY n k₀ k₁ k₂ = qy →
        6 * triZ n k₀ k₁ k₂ = qz → S1Mod (qx + 1) (qy - 1) qz →
        ∃ cX cY cZ : ℤ, 8 * ((b : ℤ) + c - a) = cX * n ∧ 8 * ((b : ℤ) + a - c) = cY * n ∧
          12 * ((a : ℤ) + c - b) = cZ * n ∧ S1Mod cX cY cZ :=
      fun qx qy qz hx hy hz hm => ⟨qx + 1, qy - 1, qz, eqX qx hx, eqY qy hy, eqZ qz hz, hm⟩
    have sm1 : ∀ {tz rz : ℤ}, rz = 1 ∨ rz = 5 →
        (12 * tz + rz) % 12 = 1 ∨ (12 * tz + rz) % 12 = 5 := fun _ => by omega
    have sm2 : ∀ {tz rz : ℤ}, rz = -1 ∨ rz = -5 →
        (12 * tz + rz) % 12 = 7 ∨ (12 * tz + rz) % 12 = 11 := fun _ => by omega
    have sm4 : ∀ t : ℤ, (4 * t + 1) % 4 = 1 ∧ (4 * t - 1) % 4 = 3 := fun _ => by omega
    have m4 : ∀ {q : ℚ} {t : ℤ}, q = t → 4 * q = ↑(4 * t) := fun h => by rw [h]; push_cast; rfl
    clear eqX eqY eqZ hc1 h02 h01 ha hb hc hpos hn hnr
    rcases hs1 with ⟨ε, rfl|rfl, hZ, ⟨hX, hY⟩|⟨hY, hX⟩⟩
    · obtain ⟨tz, htz⟩ := spZ.2.1.mp hZ; obtain ⟨tx, htx⟩ := spX.1.mp hX
      obtain ⟨ty, hty⟩ := spY.2.2.2.2.mp (by rwa [one_mul] at hY); clear spX spY spZ
      obtain ⟨rz, mrz, ez⟩ := p1 _ 12 tz 1 5 htz; obtain ⟨ry, mry, ey⟩ := p2 _ 8 ty 1 3 hty
      exact ex_eq _ _ _ (m4 htx) ey ez (Or.inl ⟨sm1 mrz, Or.inl ⟨(sm4 tx).1,
        by rcases mry with rfl|rfl <;> omega⟩⟩)
    · obtain ⟨tz, htz⟩ := spZ.2.1.mp hZ; obtain ⟨ty, hty⟩ := spY.1.mp hY
      obtain ⟨tx, htx⟩ := spX.2.2.2.2.mp (by rwa [one_mul] at hX); clear spX spY spZ
      obtain ⟨rz, mrz, ez⟩ := p1 _ 12 tz 1 5 htz; obtain ⟨rx, mrx, ex⟩ := p2 _ 8 tx 1 3 htx
      exact ex_eq _ _ _ ex (m4 hty) ez (Or.inl ⟨sm1 mrz, Or.inr ⟨(sm4 ty).2,
        by rcases mrx with rfl|rfl <;> omega⟩⟩)
    · obtain ⟨tz, htz⟩ := spZ.2.2.1.mp (by rwa [neg_div] at hZ); obtain ⟨tx, htx⟩ := spX.1.mp hX
      obtain ⟨ty, hty⟩ := spY.2.2.2.1.mp (by rwa [neg_one_mul, neg_neg] at hY); clear spX spY spZ
      obtain ⟨rz, mrz, ez⟩ := p2 _ 12 tz 1 5 htz; obtain ⟨ry, mry, ey⟩ := p1 _ 8 ty 1 3 hty
      exact ex_eq _ _ _ (m4 htx) ey ez (Or.inr ⟨sm2 mrz, Or.inl ⟨(sm4 tx).1,
        by rcases mry with rfl|rfl <;> omega⟩⟩)
    · obtain ⟨tz, htz⟩ := spZ.2.2.1.mp (by rwa [neg_div] at hZ); obtain ⟨ty, hty⟩ := spY.1.mp hY
      obtain ⟨tx, htx⟩ := spX.2.2.2.1.mp (by rwa [neg_one_mul, neg_neg] at hX); clear spX spY spZ
      obtain ⟨rz, mrz, ez⟩ := p2 _ 12 tz 1 5 htz; obtain ⟨rx, mrx, ex⟩ := p1 _ 8 tx 1 3 htx
      exact ex_eq _ _ _ ex (m4 hty) ez (Or.inr ⟨sm2 mrz, Or.inr ⟨(sm4 ty).2,
        by rcases mrx with rfl|rfl <;> omega⟩⟩)
  rcases hex with ⟨cX, cY, cZ, heX, heY, heZ, hmod⟩
  dsimp only [S1Mod] at hmod
  have h8n : n % 8 = 0 := by
    rcases (show cX % 2 = 1 ∨ cY % 2 = 1 by clear * - hmod; omega) with h1|h1
    · exact dvd8o h1 ⟨(b : ℤ) + c - a, heX.symm⟩
    · exact dvd8o h1 ⟨(b : ℤ) + a - c, heY.symm⟩
  have h3n : n % 3 = 0 :=
    dvd3c (show cZ % 3 ≠ 0 by clear * - hmod; omega) ⟨4 * ((a : ℤ) + c - b), by linarith only [heZ]⟩
  have h48 : n % 48 = 0 := by
    set u : ℤ := (n : ℤ) / 24
    have hnu : (n : ℤ) = 24 * u := by dsimp only [u]; clear * - h8n h3n; omega
    have hsum : 2 * (b : ℤ) = 3 * (cX + cY) * u := by rw [hnu] at heX heY; linarith only [heX, heY]
    have hm2 : 3 * (cX + cY) * u % 2 = 0 := by clear * - hsum; omega
    rw [Int.mul_emod, show 3 * (cX + cY) % 2 = 1 by clear * - hmod; omega,
      one_mul, Int.emod_emod] at hm2; clear * - hnu hm2; omega
  set w := n / 48
  have hnw : n = 48 * w := emd h48
  have hwN : 0 < w := by clear * - hpos hnw; omega
  have hwpos : (0 : ℤ) < (w : ℤ) := Nat.cast_pos.mpr hwN
  have hnwZ : (n : ℤ) = 48 * (w : ℤ) := by exact_mod_cast hnw
  rw [hnwZ] at heX heY heZ
  have hX' : (b : ℤ) + c - a = 6 * cX * w := by linarith only [heX]
  have hY' : (b : ℤ) + a - c = 6 * cY * w := by linarith only [heY]
  have hZ' : (a : ℤ) + c - b = 4 * cZ * w := by linarith only [heZ]
  let A : ℤ := 3 * cY + 2 * cZ
  let B : ℤ := 3 * (cX + cY)
  let C : ℤ := 3 * cX + 2 * cZ
  have haw : (a : ℤ) = A * w := by dsimp only [A]; linarith only [hY', hZ']
  have hbw : (b : ℤ) = B * w := by dsimp only [B]; linarith only [hX', hY']
  have hcw : (c : ℤ) = C * w := by dsimp only [C]; linarith only [hX', hZ']
  have hbnd : ∀ (x : ℕ) (X : ℤ), x < n → (x : ℤ) = X * w →
      0 ≤ X ∧ X < 48 ∧ x = X.toNat * w := fun x X hx hxw => by
    have h0 : 0 ≤ X := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ X * w) hwpos
    have hxl : (x : ℤ) < 48 * (w : ℤ) := by exact_mod_cast (show x < 48 * w by omega)
    have h1 : X < 48 := lt_of_mul_lt_mul_right (show X * w < 48 * w by linarith) hwpos.le
    refine ⟨h0, h1, ?_⟩
    have : (x : ℤ) = ((X.toNat * w : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg h0]; exact hxw
    exact_mod_cast this
  obtain ⟨hA0, hA1, hAn⟩ := hbnd a A ha haw
  obtain ⟨hB0, hB1, hBn⟩ := hbnd b B hb hbw
  obtain ⟨hC0, hC1, hCn⟩ := hbnd c C hc hcw
  obtain ⟨hBno, h02', h01'⟩ :=
    chom (m := 6) hwN (by omega) hAn hBn hCn hc1 h02 h01
  have eA : (A.toNat : ℤ) = 3 * cY + 2 * cZ := Int.toNat_of_nonneg hA0
  have eB : (B.toNat : ℤ) = 3 * (cX + cY) := Int.toNat_of_nonneg hB0
  have eC : (C.toNat : ℤ) = 3 * cX + 2 * cZ := Int.toNat_of_nonneg hC0
  have hbd : A.toNat < 48 ∧ B.toNat < 48 ∧ C.toNat < 48 :=
    ⟨(Int.toNat_lt hA0).mpr hA1, (Int.toNat_lt hB0).mpr hB1, (Int.toNat_lt hC0).mpr hC1⟩
  have hmem : (A.toNat, B.toNat, C.toNat) ∈ s1T :=
    s1_mt hbd eA eB eC hmod hBno h02' h01'
  exact ⟨h48, (A.toNat, B.toNat, C.toNat), hmem, hAn, hBn, hCn⟩
private lemma tm_s2 {n : ℕ} (hn : 3 ≤ n) (k₀ k₁ k₂ : Fin n)
    (hc1 : Cp n (1, k₁))
    (h02 : AUp n k₀ k₂ ∨ AUp n k₂ k₀)
    (h01 : AjO n k₀ k₁ ∨ AiC n k₀ k₁)
    (hs2 : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Real.sin (π * triZ n k₀ k₁ k₂) = ε * (√2 / 2) ∧
      Real.sin (π * triX n k₀ k₁ k₂) = -(ε / 2) ∧
      Real.sin (π * triY n k₀ k₁ k₂) = -(ε / 2)) :
    q42 n k₀.val k₁.val k₂.val := by
  have hnr : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  set a := k₀.val; set b := k₁.val; set c := k₂.val
  have ha : a < n := k₀.isLt; have hb : b < n := k₁.isLt; have hc : c < n := k₂.isLt
  have hex : ∃ cX cY cZ : ℤ,
      24 * ((b : ℤ) + c - a) = cX * n ∧ 24 * ((b : ℤ) + a - c) = cY * n ∧
      8 * ((a : ℤ) + c - b) = cZ * n ∧ S2Mod cX cY cZ := by
    have spX := sin_sp (triX n k₀ k₁ k₂)
    have spY := sin_sp (triY n k₀ k₁ k₂)
    have spZ := sin_sp (triZ n k₀ k₁ k₂)
    have eqX : ∀ q : ℤ, 6 * triX n k₀ k₁ k₂ = q → 24 * ((b : ℤ) + c - a) = (2 * q + 3) * n := by
      intro q hq; have hq := congr_arg (· * (n : ℚ)) hq
      rw [triX, mul_sub, sub_mul, ← mul_div_assoc, div_mul_cancel₀ _ hnr] at hq
      exact_mod_cast (show (24 * ((b : ℤ) + c - a) : ℚ) =
        (((2 * q + 3) * (n : ℤ) : ℤ) : ℚ) by push_cast; linear_combination 2 * hq)
    have eqY : ∀ q : ℤ, 6 * triY n k₀ k₁ k₂ = q → 24 * ((b : ℤ) + a - c) = (2 * q - 3) * n := by
      intro q hq; have hq := congr_arg (· * (n : ℚ)) hq
      rw [triY, mul_add, add_mul, ← mul_div_assoc, div_mul_cancel₀ _ hnr] at hq
      exact_mod_cast (show (24 * ((b : ℤ) + a - c) : ℚ) =
        (((2 * q - 3) * (n : ℤ) : ℤ) : ℚ) by push_cast; linear_combination 2 * hq)
    have eqZ : ∀ q : ℤ, 4 * triZ n k₀ k₁ k₂ = q → 8 * ((a : ℤ) + c - b) = q * n := by
      intro q hq; have hq := congr_arg (· * (n : ℚ)) hq
      rw [triZ, ← mul_div_assoc, div_mul_cancel₀ _ hnr] at hq
      exact_mod_cast (show (8 * ((a : ℤ) + c - b) : ℚ) = ((q * (n : ℤ) : ℤ) : ℚ) by
        push_cast; linarith)
    have ex_eq : ∀ (qx qy qz : ℤ), 6 * triX n k₀ k₁ k₂ = qx → 6 * triY n k₀ k₁ k₂ = qy →
        4 * triZ n k₀ k₁ k₂ = qz → S2Mod (2 * qx + 3) (2 * qy - 3) qz →
        ∃ cX cY cZ : ℤ, 24 * ((b : ℤ) + c - a) = cX * n ∧ 24 * ((b : ℤ) + a - c) = cY * n ∧
          8 * ((a : ℤ) + c - b) = cZ * n ∧ S2Mod cX cY cZ :=
      fun qx qy qz hx hy hz hm => ⟨2*qx+3, 2*qy-3, qz, eqX qx hx, eqY qy hy, eqZ qz hz, hm⟩
    have p1 : ∀ (q : ℚ) (m t a b : ℤ), q = m * t + a ∨ q = m * t + b →
        ∃ r : ℤ, (r = a ∨ r = b) ∧ q = ↑(m * t + r) := fun _ _ _ a b h =>
      h.elim (fun e => ⟨a, Or.inl rfl, by rw [e]; push_cast; ring⟩)
        (fun e => ⟨b, Or.inr rfl, by rw [e]; push_cast; ring⟩)
    have p2 : ∀ (q : ℚ) (m t a b : ℤ), q = m * t - a ∨ q = m * t - b →
        ∃ r : ℤ, (r = -a ∨ r = -b) ∧ q = ↑(m * t + r) := fun _ _ _ a b h =>
      h.elim (fun e => ⟨-a, Or.inl rfl, by rw [e]; push_cast; ring⟩)
        (fun e => ⟨-b, Or.inr rfl, by rw [e]; push_cast; ring⟩)
    rcases hs2 with ⟨ε, rfl|rfl, hZ, hX, hY⟩ <;>
      clear eqX eqY eqZ hc1 h02 h01 ha hb hc hpos hn
    · rw [one_mul, spZ.2.2.2.1] at hZ; rw [spX.2.2.1] at hX; rw [spY.2.2.1] at hY; clear spX spY spZ
      rcases hZ with ⟨tz, htz⟩; rcases hX with ⟨tx, htx⟩; rcases hY with ⟨ty, hty⟩
      obtain ⟨rz, mz, htz⟩ := p1 _ 8 tz 1 3 htz
      obtain ⟨rx, mx, htx⟩ := p2 _ 12 tx 1 5 htx
      obtain ⟨ry, my, hty⟩ := p2 _ 12 ty 1 5 hty
      clear p1 p2; exact ex_eq (12 * tx + rx) (12 * ty + ry) (8 * tz + rz) htx hty htz
        (Or.inl ⟨by clear htz htx hty ex_eq; omega, by clear htz htx hty ex_eq; omega,
          by clear htz htx hty ex_eq; omega⟩)
    · rw [neg_one_mul, spZ.2.2.2.2] at hZ; rw [neg_div, neg_neg, spX.2.1] at hX
      rw [neg_div, neg_neg, spY.2.1] at hY; clear spX spY spZ
      rcases hZ with ⟨tz, htz⟩; rcases hX with ⟨tx, htx⟩; rcases hY with ⟨ty, hty⟩
      obtain ⟨rz, mz, htz⟩ := p2 _ 8 tz 1 3 htz
      obtain ⟨rx, mx, htx⟩ := p1 _ 12 tx 1 5 htx
      obtain ⟨ry, my, hty⟩ := p1 _ 12 ty 1 5 hty
      clear p1 p2; exact ex_eq (12 * tx + rx) (12 * ty + ry) (8 * tz + rz) htx hty htz
        (Or.inr ⟨by clear htz htx hty ex_eq; omega, by clear htz htx hty ex_eq; omega,
          by clear htz htx hty ex_eq; omega⟩)
  rcases hex with ⟨cX, cY, cZ, heX, heY, heZ, hmod⟩
  dsimp only [S2Mod] at hmod
  have h24 : n % 24 = 0 := by
    have h8 := dvd8o (show cX % 2 = 1 by clear * - hmod; omega)
      ⟨3 * ((b : ℤ) + c - a), by rw [← heX]; ring⟩
    have h3 := dvd3c (show cX % 3 ≠ 0 by clear * - hmod; omega)
      ⟨8 * ((b : ℤ) + c - a), by rw [← heX]; ring⟩
    clear * - h8 h3; omega
  set u := n / 24
  have hnu : n = 24 * u := emd h24
  have huN : 0 < u := by clear * - hpos hnu; omega
  have hupos : (0 : ℤ) < (u : ℤ) := Nat.cast_pos.mpr huN
  have hnuZ : (n : ℤ) = 24 * (u : ℤ) := by exact_mod_cast hnu
  rw [hnuZ] at heX heY heZ
  have hX' : (b : ℤ) + c - a = cX * u := by linarith only [heX]
  have hY' : (b : ℤ) + a - c = cY * u := by linarith only [heY]
  have hZ' : (a : ℤ) + c - b = 3 * cZ * u := by linarith only [heZ]
  let A : ℤ := (cY + 3 * cZ) / 2
  let B : ℤ := (cX + cY) / 2
  let C : ℤ := (cX + 3 * cZ) / 2
  have hA2 : 2 * A = cY + 3 * cZ := by dsimp only [A]; clear * - hmod; omega
  have hB2 : 2 * B = cX + cY := by dsimp only [B]; clear * - hmod; omega
  have hC2 : 2 * C = cX + 3 * cZ := by dsimp only [C]; clear * - hmod; omega
  have haw : (a : ℤ) = A * u := by
    have h1 := congr_arg (· * (u : ℤ)) hA2; linarith only [h1, hY', hZ']
  have hbw : (b : ℤ) = B * u := by
    have h1 := congr_arg (· * (u : ℤ)) hB2; linarith only [h1, hX', hY']
  have hcw : (c : ℤ) = C * u := by
    have h1 := congr_arg (· * (u : ℤ)) hC2; linarith only [h1, hX', hZ']
  have hbnd : ∀ (x : ℕ) (X : ℤ), x < n → (x : ℤ) = X * u →
      0 ≤ X ∧ X < 24 ∧ x = X.toNat * u := fun x X hx hxw => by
    have h0 : 0 ≤ X := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ X * u) hupos
    have hxl : (x : ℤ) < 24 * (u : ℤ) := by exact_mod_cast (show x < 24 * u by omega)
    have h1 : X < 24 := lt_of_mul_lt_mul_right (show X * u < 24 * u by linarith) hupos.le
    refine ⟨h0, h1, ?_⟩
    have : (x : ℤ) = ((X.toNat * u : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg h0]; exact hxw
    exact_mod_cast this
  obtain ⟨hA0, hA1, hAn⟩ := hbnd a A ha haw
  obtain ⟨hB0, hB1, hBn⟩ := hbnd b B hb hbw
  obtain ⟨hC0, hC1, hCn⟩ := hbnd c C hc hcw
  obtain ⟨hBno, h02', h01'⟩ :=
    chom (m := 3) huN (by omega) hAn hBn hCn hc1 h02 h01
  have eA : 2 * (A.toNat : ℤ) = cY + 3 * cZ := by rwa [Int.toNat_of_nonneg hA0]
  have eB : 2 * (B.toNat : ℤ) = cX + cY := by rwa [Int.toNat_of_nonneg hB0]
  have eC : 2 * (C.toNat : ℤ) = cX + 3 * cZ := by rwa [Int.toNat_of_nonneg hC0]
  have hbd : A.toNat < 24 ∧ B.toNat < 24 ∧ C.toNat < 24 :=
    ⟨(Int.toNat_lt hA0).mpr hA1, (Int.toNat_lt hB0).mpr hB1, (Int.toNat_lt hC0).mpr hC1⟩
  have hmem : (A.toNat, B.toNat, C.toNat) ∈ s2T :=
    s2_mt hbd eA eB eC hmod hBno h02' h01'
  exact ⟨h24, (A.toNat, B.toNat, C.toNat), hmem, hAn, hBn, hCn⟩
private lemma tm_b3 {n a b c : ℕ} (hn : 3 ≤ n) (ha : a < n) (hb : b < n) (_hc : c < n)
    (_hc15 : 8 * b ≠ 5 * n)
    (h02 : (0 < a ∧ 2 * a < n ∧ n < 2 * c ∧ 8 * c ≠ 5 * n ∧
        (8 * a = 3 * n → 8 * c < 5 * n) ∧ 2 * c < n + 2 * a) ∨
      (0 < c ∧ 2 * c < n ∧ n < 2 * a ∧ 8 * a ≠ 5 * n ∧
        (8 * c = 3 * n → 8 * a < 5 * n) ∧ 2 * a < n + 2 * c))
    (h01 : AjO n ⟨a, ha⟩ ⟨b, hb⟩ ∨ AiC n ⟨a, ha⟩ ⟨b, hb⟩)
    (hx : 8 * c = n ∨ 4 * ((b : ℤ) - a) = -3 * n ∨ 4 * ((b : ℤ) - a) = -n ∨
      4 * ((b : ℤ) - a) = n ∨ 4 * ((b : ℤ) - a) = 3 * n)
    (hy : 8 * a = 3 * n ∨ 8 * a = 7 * n ∨ 4 * ((b : ℤ) - c) = -3 * n ∨
      4 * ((b : ℤ) - c) = -n ∨ 4 * ((b : ℤ) - c) = n ∨ 4 * ((b : ℤ) - c) = 3 * n) :
    TrD n a b c ∨ Td n a b c := by
  have h01' : ((8 * a < 3 * n ∨ 7 * n < 8 * a) ∧ (5 * n < 8 * b ∨ 8 * b < n) ∧
      (if 8 * a < 3 * n then 3 * n - 8 * a else 11 * n - 8 * a) +
        (if 5 * n < 8 * b then 8 * b - 5 * n else 8 * b + 3 * n) < 4 * n) ∨
    (3 * n < 8 * a ∧ 8 * a < 7 * n ∧ n < 8 * b ∧ 8 * b < 5 * n ∧
      (8 * a - 3 * n) + (5 * n - 8 * b) < 4 * n ∧
      (2 * a = n → 5 * n - 8 * b < 2 * n) ∧ (2 * b = n → 8 * a - 3 * n < 2 * n) ∧
      (8 * b = 3 * n → 8 * a - 3 * n < n)) := by
    simpa only [AjO, AiC, aoA, aoB] using h01
  clear h01
  have h01f : (8 * a < 3 * n ∧ 5 * n < 8 * b ∧ 8 * b < 8 * a + 6 * n) ∨
      (8 * a < 3 * n ∧ 8 * b < n ∧ 8 * b + 2 * n < 8 * a) ∨
      (7 * n < 8 * a ∧ 5 * n < 8 * b ∧ 8 * b + 2 * n < 8 * a) ∨
      (3 * n < 8 * a ∧ 8 * a < 7 * n ∧ n < 8 * b ∧ 8 * b < 5 * n ∧ 8 * a < 8 * b + 2 * n ∧
        (8 * b = 3 * n → 8 * a < 4 * n)) := by
    clear hx hy h02
    rcases h01' with ⟨p1, p2, p3⟩|p
    · rcases p1 with p1|p1 <;> rcases p2 with p2|p2 <;> (split_ifs at p3 <;> omega)
    · obtain ⟨p1, p2, p3, p4, p5, _, _, p8⟩ := p
      exact Or.inr (Or.inr (Or.inr ⟨p1, p2, p3, p4, by omega, fun e => by have := p8 e; omega⟩))
  clear h01'; exfalso; rcases hx with h|h
  · have ha4 : 4 * n < 8 * a ∧ 8 * a < 5 * n := by
      clear * - h h02; rcases h02 with g|g <;> omega
    have hb4 : n < 8 * b ∧ 8 * b < 5 * n ∧ (8 * b = 3 * n → 8 * a < 4 * n) := by
      clear * - ha4 h01f; rcases h01f with f|f|f|f <;> omega
    have hb3 : 8 * b = 3 * n := by
      clear * - h ha4 hb4 hy; rcases hy with y|y|y|y|y|y <;> omega
    have := hb4.2.2 hb3; clear * - this ha4; omega
  · clear * - h ha hb h01f; rcases h with h|h|h|h <;> rcases h01f with f|f|f|f <;> omega
private lemma tm_b2 {n a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (h8 : n % 8 = 0)
    (h02 : (0 < a ∧ 2 * a < n ∧ n < 2 * c ∧ 8 * c ≠ 5 * n ∧
        (8 * a = 3 * n → 8 * c < 5 * n) ∧ 2 * c < n + 2 * a) ∨
      (0 < c ∧ 2 * c < n ∧ n < 2 * a ∧ 8 * a ≠ 5 * n ∧
        (8 * c = 3 * n → 8 * a < 5 * n) ∧ 2 * a < n + 2 * c))
    (h01 : AjO n ⟨a, ha⟩ ⟨b, hb⟩ ∨ AiC n ⟨a, ha⟩ ⟨b, hb⟩)
    (hba : 8 * ((b : ℤ) - a) = 3 * n ∨ 8 * ((b : ℤ) - a) = -(n : ℤ) ∨
      8 * ((b : ℤ) - a) = -5 * n ∨ 8 * ((b : ℤ) - a) = 7 * n)
    (hbc : 8 * ((b : ℤ) - c) = n ∨ 8 * ((b : ℤ) - c) = -3 * n ∨
      8 * ((b : ℤ) - c) = 5 * n ∨ 8 * ((b : ℤ) - c) = -7 * n) :
    q09 n a b c := by
  have hab : (a < 3 * (n / 8) ∧ b = a + 3 * (n / 8)) ∨
      (3 * (n / 8) < a ∧ a < 7 * (n / 8) ∧ b = a - n / 8) := by
    set m := n / 8; have hnm : n = 8 * m := emd h8; clear_value m; clear h02 hbc h8
    have hba' : b = a + 3 * m ∨ a = b + m ∨ a = b + 5 * m ∨ b = a + 7 * m := by
      clear h01; rcases hba with e|e|e|e <;> omega
    clear hba; rcases h01 with ⟨q1, q2, q3⟩|q
    · have hf : (a < 3 * m ∧ 5 * m < b ∧ b < a + 6 * m) ∨ (a < 3 * m ∧ b < m ∧ b + 2 * m < a) ∨
          (7 * m < a ∧ 5 * m < b ∧ b + 2 * m < a) := by
        clear hba'; dsimp only [aoA, aoB] at q1 q2 q3
        rcases q1 with q1|q1 <;> rcases q2 with q2|q2 <;> (split_ifs at q3 <;> omega)
      clear q1 q2 q3; rcases hf with f|f|f <;> rcases hba' with e|e|e|e <;> omega
    · dsimp only [AiC] at q; obtain ⟨q1, q2, q3, q4, q5, _⟩ := q
      rcases hba' with e|e|e|e <;> omega
  clear h01 hba
  have hu : 2 * (n / 8) < a ∧ a < 6 * (n / 8) ∧ a ≠ 3 * (n / 8) ∧ a ≠ 4 * (n / 8) ∧
      a ≠ 5 * (n / 8) ∧ (a < 3 * (n / 8) → b = a + 3 * (n / 8)) ∧
      (¬a < 3 * (n / 8) → b = a - n / 8) ∧ (a < 4 * (n / 8) → c = a + 2 * (n / 8)) ∧
      (¬a < 4 * (n / 8) → c = a - 2 * (n / 8)) := by
    set m := n / 8; have hnm : n = 8 * m := emd h8; clear_value m; clear h8
    have hbc' : c + m = b ∨ b + 3 * m = c ∨ c + 5 * m = b ∨ b + 7 * m = c := by
      clear h02 hab; rcases hbc with e|e|e|e <;> omega
    clear hbc
    have hc' : (2 * m < a ∧ a < 4 * m ∧ c = a + 2 * m) ∨
        (4 * m < a ∧ a < 6 * m ∧ a ≠ 5 * m ∧ c = a - 2 * m) := by
      have eqc : c = a + 2 * m ∨ c + 2 * m = a ∨ c = a + 6 * m ∨ c + 6 * m = a := by
        clear h02; rcases hab with h1|h1 <;> rcases hbc' with h2|h2|h2|h2 <;> omega
      clear hab hbc'; rcases h02 with g|g <;> rcases eqc with e|e|e|e <;> omega
    clear h02 hbc'; rcases hc' with h|h <;> rcases hab with g|g <;>
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hu
  exact ⟨h8, p1, p2, p3, p4, p5, by split_ifs with g; exacts [p6 g, p7 g],
    by split_ifs with g; exacts [p8 g, p9 g]⟩
private lemma tm_mp {n : ℕ} (hn : 3 ≤ n) (k₀ k₁ k₂ : Fin n) :
    TM012 n k₀ k₁ k₂ →
      TrD n k₀.val k₁.val k₂.val ∨ Td n k₀.val k₁.val k₂.val := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  have hnr : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [q28 hpos]
  set a := k₀.val; set b := k₁.val; set c := k₂.val
  have ha : a < n := k₀.isLt; have hb : b < n := k₁.isLt; have hc : c < n := k₂.isLt
  rintro ⟨hc0, hc1, hc2, h02, h01, hfs⟩
  have h02l : (0 < a ∧ 2 * a < n ∧ n < 2 * c ∧ 8 * c ≠ 5 * n ∧
      (8 * a = 3 * n → 8 * c < 5 * n) ∧ 2 * c < n + 2 * a) ∨
      (0 < c ∧ 2 * c < n ∧ n < 2 * a ∧ 8 * a ≠ 5 * n ∧
      (8 * c = 3 * n → 8 * a < 5 * n) ∧ 2 * a < n + 2 * c) := by
    clear * - h02; simp only [AUp] at h02
    rcases h02 with h|h <;> [left; right] <;> (split_ifs at h <;> omega)
  have hnp : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  have ibd : ∀ (x lo hi : ℤ), lo * n < x * n → x * n < hi * n → lo < x ∧ x < hi :=
    fun _ _ _ h1 h2 => ⟨lt_of_mul_lt_mul_right h1 hnp, lt_of_mul_lt_mul_right h2 hnp⟩
  have n2 : ∀ {u : ℕ} {k : ℤ}, u < n → 2 * (u : ℤ) = k * n → u = 0 ∨ 2 * u = n :=
    fun {_ k} hu he => by
      have := ibd k (-1) 2 (by omega) (by omega)
      rcases (by omega : k = 0 ∨ k = 1) with rfl|rfl <;> omega
  have k4 : ∀ {x k r : ℤ}, (r = 1 ∨ r = 3) → -8 * n < x → x < 8 * n → x = (4 * k + r) * n →
      x = r * n ∨ x = (r - 4) * n ∨ x = (r + 4) * n ∨ x = (r - 8) * n :=
    fun {_ k r} hr l1 l2 he => by
      have := ibd (4 * k + r) (-8) 8 (by rwa [← he]) (by rwa [← he])
      rcases (by omega : k = 0 ∨ k = -1 ∨ k = 1 ∨ k = -2) with rfl|rfl|rfl|rfl
      exacts [Or.inl (by rw [he]; ring), Or.inr (Or.inl (by rw [he]; ring)),
        Or.inr (Or.inr (Or.inl (by rw [he]; ring))),
        Or.inr (Or.inr (Or.inr (by rw [he]; ring)))]
  have k2 : ∀ {x k : ℤ}, -4 * n < x → x < 4 * n → x = (2 * k + 1) * n →
      x = -3 * n ∨ x = -n ∨ x = n ∨ x = 3 * n := fun {_ k} l1 l2 he => by
    have := ibd (2 * k + 1) (-4) 4 (by rwa [← he]) (by rwa [← he])
    rcases (by omega : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1) with rfl|rfl|rfl|rfl
    exacts [Or.inl (by rw [he]; ring), Or.inr (Or.inl (by rw [he]; ring)),
      Or.inr (Or.inr (Or.inl (by rw [he]; ring))),
      Or.inr (Or.inr (Or.inr (by rw [he]; ring)))]
  rcases hfs with ⟨⟨kz, hkz⟩, hxy⟩|⟨hx1, hy1⟩|⟨hx2, hy2⟩|hs1|hs2
  · have hZi : 2 * ((a : ℤ) + c - b) = kz * n := by
      simp only [triZ] at hkz; rw [div_eq_iff hnr] at hkz
      exact_mod_cast (show (2 * ((a : ℤ) + c - b) : ℚ) = kz * n by push_cast; linarith)
    rcases hxy with ⟨k, hk⟩|⟨k, hk⟩
    · have hXY : 2 * (b : ℤ) = k * n := by
        have hk := congr_arg (· * (n : ℚ)) hk
        simp only [triX, triY, add_mul, sub_mul, div_mul_cancel₀ _ hnr] at hk
        exact_mod_cast (show (2 * (b : ℤ) : ℚ) = k * n by push_cast; linarith only [hk])
      rcases n2 hb hXY with hb0|hbn
      · have hac : a + c = n := by
          have hb1 := ibd kz 1 3 (by clear * - h02l ha hb hc hZi hb0; omega)
            (by clear * - h02l ha hb hc hZi hb0; omega)
          rw [show kz = 2 by clear * - hb1; omega] at hZi; clear * - hZi hb0; omega
        right; left; refine ⟨hb0, hac, ?_⟩
        clear * - h01 hb0; dsimp only [AjO, AiC, aoA, aoB] at h01; split_ifs at h01 <;> omega
      · have hac : a + c = n := by
          have hb1 := ibd kz 0 2 (by clear * - h02l ha hb hc hZi hbn; omega)
            (by clear * - h02l ha hb hc hZi hbn; omega)
          rw [show kz = 1 by clear * - hb1; omega] at hZi; clear * - hZi hbn; omega
        left; refine ⟨hbn, hac, ?_, ?_, ?_⟩ <;>
          (clear * - h01 h02l hbn hac; dsimp only [AjO, AiC, aoA, aoB] at h01;
           split_ifs at h01 <;> omega)
    · have hca : 8 * ((c : ℤ) - a) = (4 * k + 3) * n := by
        have hk := congr_arg (· * (n : ℚ)) hk
        simp only [triX, triY, add_mul, sub_mul, div_mul_cancel₀ _ hnr] at hk
        exact_mod_cast (show (8 * ((c : ℤ) - a) : ℚ) = (4 * k + 3) * n by
          push_cast; linarith only [hk])
      have h8 : n % 8 = 0 := dvd8o (by clear * -; omega) ⟨(c : ℤ) - a, hca.symm⟩
      set m := n / 8
      have hnm : (n : ℤ) = 8 * m := by exact_mod_cast emd h8
      have hcam : (c : ℤ) - a = (4 * k + 3) * m := by rw [hnm] at hca; linarith only [hca]
      have hk01 : k = 0 ∨ k = -1 := by
        have hbd : -4 * (m : ℤ) < (c : ℤ) - a ∧ (c : ℤ) - a < 4 * m := by
          clear_value m; clear * - hnm h02l; omega
        have hm0 : (0 : ℤ) < m := by clear_value m; clear * - hn hnm; omega
        have h1 : -4 < 4 * k + 3 :=
          lt_of_mul_lt_mul_right (by linarith only [hbd.1, hcam] : (-4 : ℤ) * m < (4 * k + 3) * m)
            hm0.le
        have h2 : 4 * k + 3 < 4 :=
          lt_of_mul_lt_mul_right (by linarith only [hbd.2, hcam] : (4 * k + 3) * m < 4 * m) hm0.le
        clear * - h1 h2; omega
      have hkz_b := ibd kz (-2) 4 (by rw [← hZi]; clear * - ha hb hc; omega)
        (by rw [← hZi]; clear * - ha hb hc; omega)
      have hcm2 : (c : ℤ) - a = 3 * m ∨ (c : ℤ) - a = -m :=
        hk01.imp (fun e => by rw [e] at hcam; linarith only [hcam])
          (fun e => by rw [e] at hcam; linarith only [hcam])
      have hZl : 2 * ((a : ℤ) + c - b) = -n ∨ 2 * ((a : ℤ) + c - b) = 0 ∨
          2 * ((a : ℤ) + c - b) = n ∨ 2 * ((a : ℤ) + c - b) = 2 * n ∨
          2 * ((a : ℤ) + c - b) = 3 * n := by
        rcases (by omega : kz = -1 ∨ kz = 0 ∨ kz = 1 ∨ kz = 2 ∨ kz = 3) with
          rfl|rfl|rfl|rfl|rfl
        exacts [Or.inl (by rw [hZi]; ring), Or.inr (Or.inl (by rw [hZi]; ring)),
          Or.inr (Or.inr (Or.inl (by rw [hZi]; ring))),
          Or.inr (Or.inr (Or.inr (Or.inl hZi))),
          Or.inr (Or.inr (Or.inr (Or.inr hZi)))]
      clear hca hcam hZi hk01 hkz_b
      by_cases h2b : 2 * b = n
      · left; simp only [TrD, AjO, AiC, aoA, aoB] at h01 ⊢
        clear_value m; clear h8 h02 hc0 hc1 hc2 ibd n2 k4 k2
        have hbn : b = 4 * m := by clear h01 h02l hcm2 hZl; omega
        have hac : (m < a ∧ a < 4 * m ∧ c = a + 3 * m) ∨ (4 * m < a ∧ a < 5 * m ∧ c = a - m) := by
          clear h01 hZl; rcases h02l with g|g <;> rcases hcm2 with c1|c1 <;> omega
        clear h02l hcm2
        have haz : 2 * a = 5 * m ∨ 2 * a = 9 * m := by
          clear h01; rcases hac with g|g <;> rcases hZl with z|z|z|z|z <;> omega
        clear hZl; rcases h01 with ⟨q1, q2, q3⟩|⟨q1, q2, q3, q4, q5, _, q7, _⟩
        · exfalso; clear hac haz; rcases q2 with q2|q2 <;> omega
        · have h7 := q7 h2b; clear q7
          rcases hac with g|g <;> rcases haz with z|z <;> omega
      · right; right; left
        simp only [q19, AjO, AiC, aoA, aoB] at h01 ⊢; refine ⟨h8, ?_⟩
        have hmod1 : ∀ {x y : ℕ}, (y = x ∨ y + n = x) → y < n → y = x % n :=
          fun {x y} hy hylt => by
            rcases hy with rfl|hsum
            · exact (Nat.mod_eq_of_lt hylt).symm
            · rw [← hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hylt]
        have hb_ok :
            (m < a ∧ a < 4 * m ∧ a ≠ 2 * m ∧ a ≠ 3 * m ∧
              (b = 2 * a + 3 * m ∨ b + n = 2 * a + 3 * m) ∧ c = a + 3 * m) ∨
            (4 * m < a ∧ a < 5 * m ∧ 2 * a ≠ 9 * m ∧ b = 2 * a - 5 * m ∧ c = a - m) := by
          have hc15 : 8 * b ≠ 5 * n := hc1.2
          clear_value m; clear h8 hmod1 hc0 hc1 hc2 hpos hnr h02 ibd n2 k4 k2
          rcases hcm2 with hca'|hca'
          · left
            have h02a : m < a ∧ a < 4 * m ∧ a ≠ 2 * m ∧ a ≠ 3 * m ∧ c = a + 3 * m := by
              clear h01 hZl; rcases h02l with g|g <;> omega
            clear h02l
            refine ⟨h02a.1, h02a.2.1, h02a.2.2.1, h02a.2.2.2.1, ?_, h02a.2.2.2.2⟩
            have h01s : (8 * a < 3 * n ∧ 5 * n < 8 * b ∧ 8 * b < 8 * a + 6 * n) ∨
                (8 * a < 3 * n ∧ 8 * b < n ∧ 8 * b + 2 * n < 8 * a) ∨
                (3 * n < 8 * a ∧ n < 8 * b ∧ 8 * b < 5 * n ∧ 8 * a < 8 * b + 2 * n) := by
              clear hZl hca' h2b; rcases h01 with ⟨q1, q2, q3⟩|q
              · rcases q1 with q1|q1 <;> rcases q2 with q2|q2 <;> (split_ifs at q3 <;> omega)
              · exact Or.inr (Or.inr ⟨q.1, q.2.2.1, q.2.2.2.1, by have := q.2.2.2.2.1; omega⟩)
            clear h01; by_cases hlt : 2 * a + 3 * m < n
            · left; rcases hZl with z|z|z|z|z <;> omega
            · right; rcases hZl with z|z|z|z|z <;> omega
          · right
            have h02a : 4 * m < a ∧ a < 5 * m ∧ c = a - m := by
              clear h01 hZl; rcases h02l with g|g <;> omega
            clear h02l
            rcases h01 with ⟨q1, q2, q3⟩|q
            · exfalso; have a1 := h02a.1; have a2 := h02a.2.1
              clear * - hnm a1 a2 q1; rcases q1 with q1|q1 <;> omega
            · obtain ⟨q1, q2, q3, q4, _, _, _, q8⟩ := q
              have hb' : b = 2 * a - 5 * m := by clear q8; rcases hZl with z|z|z|z|z <;> omega
              exact ⟨h02a.1, h02a.2.1, fun e => by have := q8 (by omega); omega, hb', h02a.2.2⟩
        rcases hb_ok with ⟨p1, p2, p3, p4, p5, p6⟩|h2
        · exact Or.inl ⟨p1, p2, p3, p4, hmod1 p5 hb, p6⟩
        · exact Or.inr h2
  · have hba : 8 * ((b : ℤ) - a) = 3 * n ∨ 8 * ((b : ℤ) - a) = -(n : ℤ) ∨
        8 * ((b : ℤ) - a) = -5 * n ∨ 8 * ((b : ℤ) - a) = 7 * n := by
      rcases hx1 with ⟨k, hk⟩|⟨k, hk⟩
      · exfalso
        have h2c : 2 * (c : ℤ) = k * n := by
          have hk := congr_arg (· * (n : ℚ)) hk
          simp only [triX, triZ, add_mul, sub_mul, div_mul_cancel₀ _ hnr] at hk
          have h4 : 4 * (c : ℤ) = 2 * k * n := by
            exact_mod_cast (show (4 * (c : ℤ) : ℚ) = 2 * k * n by push_cast; linarith only [hk])
          linarith only [h4]
        have := n2 hc h2c; clear ibd n2 k4 k2 h01; omega
      · have heq : 8 * ((b : ℤ) - a) = (4 * k + 3) * n := by
          have hk := congr_arg (· * (n : ℚ)) hk
          simp only [triX, triZ, add_mul, sub_mul, div_mul_cancel₀ _ hnr] at hk
          exact_mod_cast (show (8 * ((b : ℤ) - a) : ℚ) = (4 * k + 3) * n by
            push_cast; linarith only [hk])
        rcases k4 (Or.inr rfl) (by clear * - ha hb; omega) (by clear * - ha hb; omega) heq
          with h|h|h|h
        exacts [Or.inl h, Or.inr (Or.inl (by rw [h]; ring)),
          Or.inr (Or.inr (Or.inr (by rw [h]; ring))),
          Or.inr (Or.inr (Or.inl (by rw [h]; ring)))]
    have h8 : n % 8 = 0 ∧
        (8 * ((b : ℤ) - c) = n ∨ 8 * ((b : ℤ) - c) = -3 * n ∨
         8 * ((b : ℤ) - c) = 5 * n ∨ 8 * ((b : ℤ) - c) = -7 * n) := by
      rcases hy1 with ⟨k, hk⟩|⟨k, hk⟩
      · exfalso
        have h2a : 2 * (a : ℤ) = k * n := by
          have hk := congr_arg (· * (n : ℚ)) hk
          simp only [triY, triZ, add_mul, sub_mul, div_mul_cancel₀ _ hnr] at hk
          have h4 : 4 * (a : ℤ) = 2 * k * n := by
            exact_mod_cast (show (4 * (a : ℤ) : ℚ) = 2 * k * n by push_cast; linarith only [hk])
          linarith only [h4]
        have := n2 ha h2a; clear ibd n2 k4 k2 h01 hba; omega
      · have heq : 8 * ((b : ℤ) - c) = (4 * k + 1) * n := by
          have hk := congr_arg (· * (n : ℚ)) hk
          simp only [triY, triZ, add_mul, sub_mul, div_mul_cancel₀ _ hnr] at hk
          exact_mod_cast (show (8 * ((b : ℤ) - c) : ℚ) = (4 * k + 1) * n by
            push_cast; linarith only [hk])
        refine ⟨dvd8o (by clear * -; omega) ⟨(b : ℤ) - c, heq.symm⟩, ?_⟩
        simpa only [one_mul, show (1 : ℤ) - 4 = -3 from rfl, show (1 : ℤ) + 4 = 5 from rfl,
          show (1 : ℤ) - 8 = -7 from rfl] using
          k4 (Or.inl rfl) (by clear * - hb hc; omega) (by clear * - hb hc; omega) heq
    exact Or.inr (Or.inr (Or.inr (Or.inl (tm_b2 ha hb hc h8.1 h02l h01 hba h8.2))))
  · have hx2' : 8 * c = n ∨ 4 * ((b : ℤ) - a) = -3 * n ∨ 4 * ((b : ℤ) - a) = -n ∨
        4 * ((b : ℤ) - a) = n ∨ 4 * ((b : ℤ) - a) = 3 * n := by
      rcases hx2 with ⟨k, hk⟩|⟨k, hk⟩
      · have heq : 8 * (c : ℤ) = (4 * k + 1) * n := by
          have hk := congr_arg (· * (n : ℚ)) hk
          simp only [triX, triZ, add_mul, sub_mul, div_mul_cancel₀ _ hnr] at hk
          exact_mod_cast (show (8 * (c : ℤ) : ℚ) = (4 * k + 1) * n by push_cast; linarith only [hk])
        have hb1 := ibd (4 * k + 1) 0 8 (by clear * - h02l hc hpos heq; omega)
          (by clear * - hc heq; omega)
        have hc5 : 8 * c ≠ 5 * n := hc2.2; clear * - hb1 hc5 heq
        exact Or.inl (by rcases (by omega : k = 0 ∨ k = 1) with rfl|rfl <;> omega)
      · have heq : 4 * ((b : ℤ) - a) = (2 * k + 1) * n := by
          have hk := congr_arg (· * (n : ℚ)) hk
          simp only [triX, triZ, sub_mul, div_mul_cancel₀ _ hnr] at hk
          exact_mod_cast (show (4 * ((b : ℤ) - a) : ℚ) = (2 * k + 1) * n by
            push_cast; linarith only [hk])
        exact Or.inr (k2 (by clear * - ha hb; omega) (by clear * - ha hb; omega) heq)
    have hy2' : 8 * a = 3 * n ∨ 8 * a = 7 * n ∨ 4 * ((b : ℤ) - c) = -3 * n ∨
        4 * ((b : ℤ) - c) = -n ∨ 4 * ((b : ℤ) - c) = n ∨ 4 * ((b : ℤ) - c) = 3 * n := by
      rcases hy2 with ⟨k, hk⟩|⟨k, hk⟩
      · have heq : 8 * (a : ℤ) = (4 * k - 1) * n := by
          have hk := congr_arg (· * (n : ℚ)) hk
          simp only [triY, triZ, add_mul, div_mul_cancel₀ _ hnr] at hk
          exact_mod_cast (show (8 * (a : ℤ) : ℚ) = (4 * k - 1) * n by push_cast; linarith only [hk])
        have hb1 := ibd (4 * k - 1) 0 8 (by clear * - h02l ha hpos heq; omega)
          (by clear * - ha heq; omega)
        clear * - hb1 heq; rcases (by omega : k = 1 ∨ k = 2) with rfl|rfl <;> omega
      · have heq : 4 * ((b : ℤ) - c) = (2 * k + 1) * n := by
          have hk := congr_arg (· * (n : ℚ)) hk
          simp only [triY, triZ, add_mul, sub_mul, div_mul_cancel₀ _ hnr] at hk
          exact_mod_cast (show (4 * ((b : ℤ) - c) : ℚ) = (2 * k + 1) * n by
            push_cast; linarith only [hk])
        exact Or.inr (Or.inr (k2 (by clear * - hb hc; omega) (by clear * - hb hc; omega) heq))
    exact tm_b3 hn ha hb hc hc1.2 h02l h01 hx2' hy2'
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (tm_s1 hn k₀ k₁ k₂ hc1 h02 h01 hs1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (tm_s2 hn k₀ k₁ k₂ hc1 h02 h01 hs2)))))
private lemma mf_gm {n m w A B C : ℕ} (hw : 0 < w) (hn : n = 8 * m * w)
    (k₀ k₁ k₂ : Fin n) (hA : k₀.val = A * w) (hB : k₁.val = B * w) (hC : k₂.val = C * w)
    (hg : A ≠ 4 * m ∧ A ≠ 5 * m ∧ B ≠ 5 * m ∧ C ≠ 4 * m ∧ C ≠ 5 * m ∧
      ((0 < A ∧ A < 4 * m ∧ 4 * m < C ∧ A ≠ 3 * m ∧ C < 4 * m + A) ∨
       (0 < C ∧ C < 4 * m ∧ 4 * m < A ∧ C ≠ 3 * m ∧ A < 4 * m + C)) ∧
      ((A < 3 * m ∧ 5 * m < B ∧ B < A + 6 * m) ∨
       (3 * m < A ∧ A < 7 * m ∧ m < B ∧ B < 5 * m ∧ A < B + 2 * m ∧ B ≠ 4 * m ∧ B ≠ 3 * m))) :
    Cp n (0, k₀) ∧ Cp n (1, k₁) ∧ Cp n (2, k₂) ∧
      (AUp n k₀ k₂ ∨ AUp n k₂ k₀) ∧
      (AjO n k₀ k₁ ∨ AiC n k₀ k₁) := by
  have lt2 : ∀ {x y : ℕ}, x < y → 2 * (x * w) < 2 * (y * w) := fun h =>
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h hw) (Nat.ble_eq.mp rfl)
  have lt8 : ∀ {x y : ℕ}, x < y → 8 * (x * w) < 8 * (y * w) := fun h =>
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h hw) (Nat.ble_eq.mp rfl)
  have ne2 : ∀ {x : ℕ}, x ≠ 4 * m → 2 * (x * w) ≠ n := fun {x} h e =>
    h (Nat.eq_of_mul_eq_mul_left (Nat.ble_eq.mp rfl : 0 < 2) (Nat.eq_of_mul_eq_mul_right hw
      (show 2 * x * w = 2 * (4 * m) * w by rw [hn] at e; linarith)))
  have ne8 : ∀ {x d : ℕ}, x ≠ d * m → 8 * (x * w) ≠ d * n := fun {x d} h e =>
    h (Nat.eq_of_mul_eq_mul_left (Nat.ble_eq.mp rfl : 0 < 8) (Nat.eq_of_mul_eq_mul_right hw
      (show 8 * x * w = 8 * (d * m) * w by rw [hn] at e; linarith)))
  have m8 : ∀ d : ℕ, d * (8 * m * w) = 8 * (d * m * w) := fun _ => by ring
  have aup : ∀ {u v : Fin n} {U V : ℕ}, u.val = U * w → v.val = V * w → V ≠ 5 * m →
      0 < U ∧ U < 4 * m ∧ 4 * m < V ∧ U ≠ 3 * m ∧ V < 4 * m + U → AUp n u v :=
    fun hU hV nV ⟨p1, p2, p3, p4, p5⟩ => by
      dsimp only [AUp]; rw [hU, hV, if_neg (ne8 p4)]
      refine ⟨Nat.mul_pos p1 hw, ?_, ?_, ne8 nV, ?_⟩
      · simpa only [hn, show 2 * (4 * m * w) = 8 * m * w by ring] using lt2 p2
      · simpa only [hn, show 2 * (4 * m * w) = 8 * m * w by ring] using lt2 p3
      · simpa only [hn, add_mul, mul_add, show 2 * (4 * m * w) = 8 * m * w by ring] using lt2 p5
  obtain ⟨na4, na5, nb5, nc4, nc5, h02, h01⟩ := hg
  refine ⟨⟨fun h => ne2 na4 (hA ▸ h.1), hA ▸ ne8 na5⟩,
    ⟨fun h => Bool.false_ne_true (Nat.ble_eq.mpr h.2), hB ▸ ne8 nb5⟩,
    ⟨fun h => ne2 nc4 (hC ▸ h.1), hC ▸ ne8 nc5⟩,
    h02.imp (aup hA hC nc5) (aup hC hA na5), ?_⟩
  have sb : ∀ x y : ℕ, 8 * (x * w) - 8 * (y * w) = 8 * ((x - y) * w) := fun x y => by
    rw [← Nat.mul_sub, Nat.sub_mul]
  rcases h01 with ⟨q1, q2, q3⟩|⟨q1, q2, q3, q4, q5, q6, q7⟩
  · left; dsimp only [AjO, aoA, aoB]; rw [hA, hB, hn]; simp only [m8]
    rw [if_pos (lt8 q1), if_pos (lt8 q2)]
    refine ⟨Or.inl (lt8 q1), Or.inl (lt8 q2), ?_⟩
    rw [sb, sb, ← mul_add, ← add_mul]
    exact lt8 (by clear * - q1 q2 q3; omega)
  · right; dsimp only [AiC]; rw [hA, hB]; refine ⟨?_, ?_, ?_, ?_, ?_,
      fun e => absurd e (ne2 na4), fun e => absurd e (ne2 q6), fun e => absurd e (ne8 q7)⟩
    · rw [hn, m8]; exact lt8 q1
    · rw [hn, m8]; exact lt8 q2
    · rw [hn, mul_assoc]; exact lt8 q3
    · rw [hn, m8]; exact lt8 q4
    · rw [hn]; simp only [m8, sb, ← mul_add, ← add_mul]
      exact lt8 (by clear * - q1 q4 q5; omega)
private def mfB (m A B C : ℕ) : Bool :=
  !(A == 4 * m) && !(A == 5 * m) && !(B == 5 * m) && !(C == 4 * m) && !(C == 5 * m) &&
  ((Nat.ble 1 A && Nat.ble (A + 1) (4 * m) && Nat.ble (4 * m + 1) C &&
      !(A == 3 * m) && Nat.ble (C + 1) (4 * m + A)) ||
   (Nat.ble 1 C && Nat.ble (C + 1) (4 * m) && Nat.ble (4 * m + 1) A &&
      !(C == 3 * m) && Nat.ble (A + 1) (4 * m + C))) &&
  ((Nat.ble (A + 1) (3 * m) && Nat.ble (5 * m + 1) B && Nat.ble (B + 1) (A + 6 * m)) ||
   (Nat.ble (3 * m + 1) A && Nat.ble (A + 1) (7 * m) && Nat.ble (m + 1) B &&
      Nat.ble (B + 1) (5 * m) && Nat.ble (A + 1) (B + 2 * m) &&
      !(B == 4 * m) && !(B == 3 * m)))
private lemma mfB_ok {m A B C : ℕ} (h : mfB m A B C = true) :
    A ≠ 4 * m ∧ A ≠ 5 * m ∧ B ≠ 5 * m ∧ C ≠ 4 * m ∧ C ≠ 5 * m ∧
      ((0 < A ∧ A < 4 * m ∧ 4 * m < C ∧ A ≠ 3 * m ∧ C < 4 * m + A) ∨
       (0 < C ∧ C < 4 * m ∧ 4 * m < A ∧ C ≠ 3 * m ∧ A < 4 * m + C)) ∧
      ((A < 3 * m ∧ 5 * m < B ∧ B < A + 6 * m) ∨
       (3 * m < A ∧ A < 7 * m ∧ m < B ∧ B < 5 * m ∧ A < B + 2 * m ∧ B ≠ 4 * m ∧ B ≠ 3 * m)) := by
  simp only [mfB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    Nat.ble_eq, Nat.succ_le_iff] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    h.1.2.imp (fun g => ⟨g.1.1.1.1, g.1.1.1.2, g.1.1.2, g.1.2, g.2⟩)
      (fun g => ⟨g.1.1.1.1, g.1.1.1.2, g.1.1.2, g.1.2, g.2⟩),
    h.2.imp (fun g => ⟨g.1.1, g.1.2, g.2⟩)
      (fun g => ⟨g.1.1.1.1.1.1, g.1.1.1.1.1.2, g.1.1.1.1.2, g.1.1.1.2, g.1.1.2, g.1.2, g.2⟩)⟩
private lemma mfs2 {n : ℕ} (hn : 3 ≤ n) (k₀ k₁ k₂ : Fin n) (A B C : ℕ)
    (hmem : (A, B, C) ∈ s2T) (h24 : n % 24 = 0)
    (hA : k₀.val = A * (n / 24)) (hB : k₁.val = B * (n / 24))
    (hC : k₂.val = C * (n / 24)) : TM012 n k₀ k₁ k₂ := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  rw [q28 hpos]
  have hnr : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  set a := k₀.val; set b := k₁.val; set c := k₂.val
  set u := n / 24
  have hnu : n = 24 * u := emd h24
  have hur : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx_eq : triX n k₀ k₁ k₂ = ((B : ℚ) + C - A) / 12 - 1 / 4 := by
    simp only [triX]; change 2 * ((b : ℚ) + c - a) / n - 1 / 4 = _
    apply mul_right_cancel₀ hnr; simp only [sub_mul, div_mul_cancel₀ _ hnr]
    rw [hA, hB, hC, hnu]; push_cast; ring
  have hy_eq : triY n k₀ k₁ k₂ = ((B : ℚ) + A - C) / 12 + 1 / 4 := by
    simp only [triY]; change 2 * ((b : ℚ) + a - c) / n + 1 / 4 = _
    apply mul_right_cancel₀ hnr; simp only [add_mul, div_mul_cancel₀ _ hnr]
    rw [hA, hB, hC, hnu]; push_cast; ring
  have hz_eq : triZ n k₀ k₁ k₂ = ((A : ℚ) + C - B) / 12 := by
    simp only [triZ]; change 2 * ((a : ℚ) + c - b) / n = _
    apply mul_right_cancel₀ hnr; rw [div_mul_cancel₀ _ hnr]
    rw [hA, hB, hC, hnu]; push_cast; ring
  have spX := sin_sp (triX n k₀ k₁ k₂)
  have spY := sin_sp (triY n k₀ k₁ k₂)
  have spZ := sin_sp (triZ n k₀ k₁ k₂)
  have hgp : A ≠ 4 * 3 ∧ A ≠ 5 * 3 ∧ B ≠ 5 * 3 ∧ C ≠ 4 * 3 ∧ C ≠ 5 * 3 ∧
      ((0 < A ∧ A < 4 * 3 ∧ 4 * 3 < C ∧ A ≠ 3 * 3 ∧ C < 4 * 3 + A) ∨
       (0 < C ∧ C < 4 * 3 ∧ 4 * 3 < A ∧ C ≠ 3 * 3 ∧ A < 4 * 3 + C)) ∧
      ((A < 3 * 3 ∧ 5 * 3 < B ∧ B < A + 6 * 3) ∨
       (3 * 3 < A ∧ A < 7 * 3 ∧ 3 < B ∧ B < 5 * 3 ∧ A < B + 2 * 3 ∧ B ≠ 4 * 3 ∧ B ≠ 3 * 3)) := by
    have hb : (s2T.all fun t => mfB 3 t.1 t.2.1 t.2.2) = true := rfl
    exact mfB_ok (List.all_eq_true.mp hb (A, B, C) hmem)
  obtain ⟨g1, g2, g3, g4, g5⟩ := mf_gm (m := 3) (by omega) (by omega) k₀ k₁ k₂ hA hB hC hgp
  refine ⟨g1, g2, g3, g4, g5, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  clear hgp g1 g2 g3 g4 g5 hpos hnr hnu hur hA hB hC h24 hn
  set X := triX n k₀ k₁ k₂; set Y := triY n k₀ k₁ k₂; set Z := triZ n k₀ k₁ k₂
  have qe : ∀ {u v : ℕ}, u = v → (u : ℚ) = v := fun e => by exact_mod_cast e
  have pos : ∀ kz kx ky : ℕ,
      ((A + C = B + 24 * kz + 3 ∨ A + C = B + 24 * kz + 9) ∧
       (B + C = A + 24 * kx + 1 ∨ B + C + 7 = A + 24 * kx) ∧
       (B + A + 5 = C + 24 * ky ∨ B + A + 13 = C + 24 * ky)) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Real.sin (π * Z) = s * (√2 / 2) ∧
        Real.sin (π * X) = -(s / 2) ∧ Real.sin (π * Y) = -(s / 2) :=
    fun kz kx ky ⟨hz, hx, hy⟩ => ⟨1, Or.inl rfl,
      by rw [one_mul]; exact spZ.2.2.2.1.mpr ⟨kz, hz.imp
          (fun e => by have := qe e; push_cast at this ⊢; linear_combination 4 * hz_eq + this / 3)
          (fun e => by have := qe e; push_cast at this ⊢; linear_combination 4 * hz_eq + this / 3)⟩,
      spX.2.2.1.mpr ⟨kx, hx.imp
          (fun e => by have := qe e; push_cast at this ⊢; linear_combination 6 * hx_eq + this / 2)
          (fun e => by have := qe e; push_cast at this ⊢; linear_combination 6 * hx_eq + this / 2)⟩,
      spY.2.2.1.mpr ⟨ky, hy.imp
          (fun e => by have := qe e; push_cast at this ⊢; linear_combination 6 * hy_eq + this / 2)
          (fun e => by have := qe e; push_cast at this ⊢; linear_combination 6 * hy_eq + this / 2)⟩⟩
  have neg : ∀ kz kx ky : ℕ,
      ((A + C + 3 = B + 24 * kz ∨ A + C + 9 = B + 24 * kz) ∧
       (B + C = A + 24 * kx + 5 ∨ B + C = A + 24 * kx + 13) ∧
       (B + A + 1 = C + 24 * ky ∨ B + A = C + 24 * ky + 7)) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Real.sin (π * Z) = s * (√2 / 2) ∧
        Real.sin (π * X) = -(s / 2) ∧ Real.sin (π * Y) = -(s / 2) :=
    fun kz kx ky ⟨hz, hx, hy⟩ => ⟨-1, Or.inr rfl,
      by rw [neg_one_mul]; exact spZ.2.2.2.2.mpr ⟨kz, hz.imp
          (fun e => by have := qe e; push_cast at this ⊢; linear_combination 4 * hz_eq + this / 3)
          (fun e => by have := qe e; push_cast at this ⊢; linear_combination 4 * hz_eq + this / 3)⟩,
      by rw [neg_div, neg_neg]; exact spX.2.1.mpr ⟨kx, hx.imp
          (fun e => by have := qe e; push_cast at this ⊢; linear_combination 6 * hx_eq + this / 2)
          (fun e => by have := qe e; push_cast at this ⊢; linear_combination 6 * hx_eq + this / 2)⟩,
      by rw [neg_div, neg_neg]; exact spY.2.1.mpr ⟨ky, hy.imp
          (fun e => by have := qe e; push_cast at this ⊢; linear_combination 6 * hy_eq + this / 2)
          (fun e => by have := qe e; push_cast at this ⊢; linear_combination 6 * hy_eq + this / 2)⟩⟩
  clear qe spX spY spZ hx_eq hy_eq hz_eq
  simp only [s2T, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [neg 0 1 0 ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl⟩,
    pos 0 1 1 ⟨Or.inl rfl, Or.inl rfl, Or.inr rfl⟩,
    neg 1 0 0 ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl⟩,
    pos 1 1 0 ⟨Or.inl rfl, Or.inr rfl, Or.inl rfl⟩,
    pos 0 1 1 ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
    neg 1 0 0 ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl⟩,
    pos 0 0 1 ⟨Or.inr rfl, Or.inl rfl, Or.inl rfl⟩,
    neg 1 0 1 ⟨Or.inr rfl, Or.inl rfl, Or.inl rfl⟩]
private lemma mfs1 {n : ℕ} (hn : 3 ≤ n) (k₀ k₁ k₂ : Fin n) (A B C : ℕ)
    (hmem : (A, B, C) ∈ s1T) (h48 : n % 48 = 0)
    (hA : k₀.val = A * (n / 48)) (hB : k₁.val = B * (n / 48))
    (hC : k₂.val = C * (n / 48)) : TM012 n k₀ k₁ k₂ := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  rw [q28 hpos]
  have hnr : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  set a := k₀.val; set b := k₁.val; set c := k₂.val
  set w := n / 48
  have hnw : n = 48 * w := emd h48
  have hwr : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx_eq : triX n k₀ k₁ k₂ = ((B : ℚ) + C - A) / 24 - 1 / 4 := by
    simp only [triX]; change 2 * ((b : ℚ) + c - a) / n - 1 / 4 = _
    apply mul_right_cancel₀ hnr; simp only [sub_mul, div_mul_cancel₀ _ hnr]
    rw [hA, hB, hC, hnw]; push_cast; ring
  have hy_eq : triY n k₀ k₁ k₂ = ((B : ℚ) + A - C) / 24 + 1 / 4 := by
    simp only [triY]; change 2 * ((b : ℚ) + a - c) / n + 1 / 4 = _
    apply mul_right_cancel₀ hnr; simp only [add_mul, div_mul_cancel₀ _ hnr]
    rw [hA, hB, hC, hnw]; push_cast; ring
  have hz_eq : triZ n k₀ k₁ k₂ = ((A : ℚ) + C - B) / 24 := by
    simp only [triZ]; change 2 * ((a : ℚ) + c - b) / n = _
    apply mul_right_cancel₀ hnr; rw [div_mul_cancel₀ _ hnr]
    rw [hA, hB, hC, hnw]; push_cast; ring
  have spX := sin_sp (triX n k₀ k₁ k₂)
  have spY := sin_sp (triY n k₀ k₁ k₂)
  have spZ := sin_sp (triZ n k₀ k₁ k₂)
  have hgp : A ≠ 4 * 6 ∧ A ≠ 5 * 6 ∧ B ≠ 5 * 6 ∧ C ≠ 4 * 6 ∧ C ≠ 5 * 6 ∧
      ((0 < A ∧ A < 4 * 6 ∧ 4 * 6 < C ∧ A ≠ 3 * 6 ∧ C < 4 * 6 + A) ∨
       (0 < C ∧ C < 4 * 6 ∧ 4 * 6 < A ∧ C ≠ 3 * 6 ∧ A < 4 * 6 + C)) ∧
      ((A < 3 * 6 ∧ 5 * 6 < B ∧ B < A + 6 * 6) ∨
       (3 * 6 < A ∧ A < 7 * 6 ∧ 6 < B ∧ B < 5 * 6 ∧ A < B + 2 * 6 ∧ B ≠ 4 * 6 ∧ B ≠ 3 * 6)) := by
    have hb : (s1T.all fun t => mfB 6 t.1 t.2.1 t.2.2) = true := rfl
    exact mfB_ok (List.all_eq_true.mp hb (A, B, C) hmem)
  obtain ⟨g1, g2, g3, g4, g5⟩ := mf_gm (m := 6) (by omega) (by omega) k₀ k₁ k₂ hA hB hC hgp
  refine ⟨g1, g2, g3, g4, g5, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
  clear hgp g1 g2 g3 g4 g5 hpos hnr hnw hwr hA hB hC h48 hn
  set X := triX n k₀ k₁ k₂; set Y := triY n k₀ k₁ k₂; set Z := triZ n k₀ k₁ k₂
  let G : Prop := ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Real.sin (π * Z) = s / 2 ∧
    ((Real.sin (π * X) = 0 ∧ Real.sin (π * Y) = -(s * (√2 / 2))) ∨
     (Real.sin (π * Y) = 0 ∧ Real.sin (π * X) = -(s * (√2 / 2))))
  have qe : ∀ {u v : ℕ}, u = v → (u : ℚ) = v := fun e => by exact_mod_cast e
  have zp : ∀ k : ℕ, A + C = B + 48 * k + 4 ∨ A + C = B + 48 * k + 20 →
      Real.sin (π * Z) = 1 / 2 := fun k h => spZ.2.1.mpr ⟨k, h.imp
    (fun e => by have := qe e; push_cast at this ⊢; linear_combination 6 * hz_eq + this / 4)
    (fun e => by have := qe e; push_cast at this ⊢; linear_combination 6 * hz_eq + this / 4)⟩
  have zn : ∀ k : ℕ, A + C + 4 = B + 48 * k ∨ A + C + 20 = B + 48 * k →
      Real.sin (π * Z) = -(1 / 2) := fun k h => spZ.2.2.1.mpr ⟨k, h.imp
    (fun e => by have := qe e; push_cast at this ⊢; linear_combination 6 * hz_eq + this / 4)
    (fun e => by have := qe e; push_cast at this ⊢; linear_combination 6 * hz_eq + this / 4)⟩
  have x0 : ∀ k : ℕ, B + C = A + 24 * k + 6 → Real.sin (π * X) = 0 := fun k e =>
    spX.1.mpr ⟨k, by have := qe e; push_cast at this ⊢; linear_combination hx_eq + this / 24⟩
  have y0 : ∀ k : ℕ, B + A + 6 = C + 24 * k → Real.sin (π * Y) = 0 := fun k e =>
    spY.1.mpr ⟨k, by have := qe e; push_cast at this ⊢; linear_combination hy_eq + this / 24⟩
  have pl : ∀ kz kx ky : ℕ, ((A + C = B + 48 * kz + 4 ∨ A + C = B + 48 * kz + 20) ∧
      B + C = A + 24 * kx + 6 ∧ (B + A + 12 = C + 48 * ky ∨ B + A + 24 = C + 48 * ky)) → G :=
    fun kz kx ky ⟨hz, hx, hy⟩ => ⟨1, Or.inl rfl, zp kz hz, Or.inl ⟨x0 kx hx, by
      simpa only [one_mul] using spY.2.2.2.2.mpr ⟨ky, hy.imp
        (fun e => by have := qe e; push_cast at this ⊢; linear_combination 4 * hy_eq + this / 6)
        (fun e => by have := qe e; push_cast at this ⊢; linear_combination 4 * hy_eq + this / 6)⟩⟩⟩
  have pr : ∀ kz ky kx : ℕ, ((A + C = B + 48 * kz + 4 ∨ A + C = B + 48 * kz + 20) ∧
      B + A + 6 = C + 24 * ky ∧ (B + C = A + 48 * kx ∨ B + C + 12 = A + 48 * kx)) → G :=
    fun kz ky kx ⟨hz, hy, hx⟩ => ⟨1, Or.inl rfl, zp kz hz, Or.inr ⟨y0 ky hy, by
      simpa only [one_mul] using spX.2.2.2.2.mpr ⟨kx, hx.imp
        (fun e => by have := qe e; push_cast at this ⊢; linear_combination 4 * hx_eq + this / 6)
        (fun e => by have := qe e; push_cast at this ⊢; linear_combination 4 * hx_eq + this / 6)⟩⟩⟩
  have nl : ∀ kz kx ky : ℕ, ((A + C + 4 = B + 48 * kz ∨ A + C + 20 = B + 48 * kz) ∧
      B + C = A + 24 * kx + 6 ∧ (B + A = C + 48 * ky ∨ B + A = C + 48 * ky + 12)) → G :=
    fun kz kx ky ⟨hz, hx, hy⟩ => ⟨-1, Or.inr rfl, by simpa only [neg_div] using zn kz hz,
      Or.inl ⟨x0 kx hx, by simpa only [neg_one_mul, neg_neg] using spY.2.2.2.1.mpr ⟨ky, hy.imp
        (fun e => by have := qe e; push_cast at this ⊢; linear_combination 4 * hy_eq + this / 6)
        (fun e => by have := qe e; push_cast at this ⊢; linear_combination 4 * hy_eq + this / 6)⟩⟩⟩
  have nr : ∀ kz ky kx : ℕ, ((A + C + 4 = B + 48 * kz ∨ A + C + 20 = B + 48 * kz) ∧
      B + A + 6 = C + 24 * ky ∧ (B + C = A + 48 * kx + 12 ∨ B + C = A + 48 * kx + 24)) → G :=
    fun kz ky kx ⟨hz, hy, hx⟩ => ⟨-1, Or.inr rfl, by simpa only [neg_div] using zn kz hz,
      Or.inr ⟨y0 ky hy, by simpa only [neg_one_mul, neg_neg] using spX.2.2.2.1.mpr ⟨kx, hx.imp
        (fun e => by have := qe e; push_cast at this ⊢; linear_combination 4 * hx_eq + this / 6)
        (fun e => by have := qe e; push_cast at this ⊢; linear_combination 4 * hx_eq + this / 6)⟩⟩⟩
  dsimp only [G] at pl pr nl nr; clear G qe zp zn x0 y0 spX spY spZ hx_eq hy_eq hz_eq
  simp only [s1T, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩|⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  exacts [nl 0 2 0 ⟨Or.inl rfl, rfl, Or.inr rfl⟩,
    nr 0 1 1 ⟨Or.inl rfl, rfl, Or.inl rfl⟩,
    pr 0 1 1 ⟨Or.inl rfl, rfl, Or.inl rfl⟩,
    pl 0 2 1 ⟨Or.inl rfl, rfl, Or.inr rfl⟩,
    pr 0 1 1 ⟨Or.inr rfl, rfl, Or.inr rfl⟩,
    nr 1 0 0 ⟨Or.inl rfl, rfl, Or.inr rfl⟩,
    nl 1 1 0 ⟨Or.inr rfl, rfl, Or.inr rfl⟩,
    pl 1 1 0 ⟨Or.inl rfl, rfl, Or.inl rfl⟩,
    pl 0 1 1 ⟨Or.inr rfl, rfl, Or.inr rfl⟩,
    nl 1 1 0 ⟨Or.inl rfl, rfl, Or.inl rfl⟩,
    nr 1 1 0 ⟨Or.inr rfl, rfl, Or.inr rfl⟩,
    pr 1 0 1 ⟨Or.inl rfl, rfl, Or.inr rfl⟩,
    pl 0 0 1 ⟨Or.inr rfl, rfl, Or.inl rfl⟩,
    pr 0 2 0 ⟨Or.inr rfl, rfl, Or.inl rfl⟩,
    nr 1 2 0 ⟨Or.inr rfl, rfl, Or.inl rfl⟩,
    nl 1 0 1 ⟨Or.inr rfl, rfl, Or.inl rfl⟩]
private lemma q13 {n : ℕ} (hn : 3 ≤ n) (k₀ k₁ k₂ : Fin n) :
    TM012 n k₀ k₁ k₂ ↔
      TrD n k₀.val k₁.val k₂.val ∨ Td n k₀.val k₁.val k₂.val := by
  refine ⟨tm_mp hn k₀ k₁ k₂, ?_⟩
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  have hnr : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [q28 hpos]
  set a := k₀.val; set b := k₁.val; set c := k₂.val
  have ha : a < n := k₀.isLt; have hb : b < n := k₁.isLt; have hc : c < n := k₂.isLt
  have cp : ∀ {j : Fin 4} {k : Fin n}, 2 * k.val ≠ n → 8 * k.val ≠ 5 * n → Cp n (j, k) :=
    fun h2 h5 => ⟨fun h => h2 h.1, h5⟩
  have cp1 : 8 * b ≠ 5 * n → Cp n (1, k₁) :=
    fun h5 => ⟨fun ⟨_, h⟩ => Bool.false_ne_true (Nat.ble_eq.mpr h), h5⟩
  have aic8 : ∀ {m : ℕ}, n = 8 * m →
      (3 * m < a ∧ a < 7 * m ∧ m < b ∧ b < 5 * m ∧ a < b + 2 * m ∧
        (a = 4 * m → 3 * m < b) ∧ (b = 4 * m → a < 5 * m) ∧ (b = 3 * m → a < 4 * m)) →
      AiC n k₀ k₁ := fun hnm ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ => by
    clear cp cp1 hnr hpos; subst hnm
    exact mac (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun e => by have := p6 (by omega); omega) (fun e => by have := p7 (by omega); omega)
      (fun e => by have := p8 (by omega); omega)
  have c3 : (2 * a ≠ n ∧ 8 * a ≠ 5 * n ∧ 8 * b ≠ 5 * n ∧ 2 * c ≠ n ∧ 8 * c ≠ 5 * n) →
      Cp n (0, k₀) ∧ Cp n (1, k₁) ∧ Cp n (2, k₂) :=
    fun ⟨p1, p2, p3, p4, p5⟩ => ⟨cp p1 p2, cp1 p3, cp p4 p5⟩
  have eZ : ∀ k : ℤ, 2 * ((a : ℤ) + c - b) = k * n → ∃ q : ℤ, triZ n k₀ k₁ k₂ = q :=
    fun k h => ⟨k, by
      simp only [triZ]; rw [div_eq_iff hnr]
      exact_mod_cast h⟩
  have eXYp : ∀ k : ℤ, 2 * (b : ℤ) = k * n →
      ∃ q : ℤ, triX n k₀ k₁ k₂ + triY n k₀ k₁ k₂ = 2 * q := fun k h => ⟨k, by
    apply mul_right_cancel₀ hnr; simp only [triX, triY, add_mul, sub_mul, div_mul_cancel₀ _ hnr]
    have hq : 2 * (b : ℚ) = k * n := by exact_mod_cast h
    linarith only [hq]⟩
  have eXYm : ∀ k : ℤ, 8 * ((c : ℤ) - a) = (4 * k + 3) * n →
      ∃ q : ℤ, triX n k₀ k₁ k₂ - triY n k₀ k₁ k₂ = 2 * q + 1 := fun k h => ⟨k, by
    apply mul_right_cancel₀ hnr; simp only [triX, triY, add_mul, sub_mul, div_mul_cancel₀ _ hnr]
    have hq : 8 * ((c : ℚ) - a) = (4 * k + 3) * n := by exact_mod_cast h
    linarith only [hq]⟩
  have eXZm : ∀ k : ℤ, 8 * ((b : ℤ) - a) = (4 * k + 3) * n →
      ∃ q : ℤ, triX n k₀ k₁ k₂ - (triZ n k₀ k₁ k₂ + 1 / 4) = 2 * q + 1 := fun k h => ⟨k, by
    apply mul_right_cancel₀ hnr; simp only [triX, triZ, add_mul, sub_mul, div_mul_cancel₀ _ hnr]
    have hq : 8 * ((b : ℚ) - a) = (4 * k + 3) * n := by exact_mod_cast h
    linarith only [hq]⟩
  have eYZm : ∀ k : ℤ, 8 * ((b : ℤ) - c) = (4 * k + 1) * n →
      ∃ q : ℤ, triY n k₀ k₁ k₂ - (triZ n k₀ k₁ k₂ - 1 / 4) = 2 * q + 1 := fun k h => ⟨k, by
    apply mul_right_cancel₀ hnr; simp only [triY, triZ, add_mul, sub_mul, div_mul_cancel₀ _ hnr]
    have hq : 8 * ((b : ℚ) - c) = (4 * k + 1) * n := by exact_mod_cast h
    linarith only [hq]⟩
  clear hnr
  rintro (hd | ha' | hv | hu | ⟨h24, ⟨A, B, C⟩, hm, hA, hB, hC⟩ | ⟨h48, ⟨A, B, C⟩, hm, hA, hB, hC⟩)
  · rcases hd with ⟨h2b, hac, h1, h2, h3⟩
    obtain ⟨i1, i2, i3⟩ := c3 (by clear * - h2b hac h1 h2 h3; omega)
    exact ⟨i1, i2, i3,
      by dsimp only [AUp]; clear * - h2b hac h1 h2 h3; split_ifs <;> omega,
      Or.inr (by
        clear * - h2b hac h1 h2 h3
        exact mac (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun e => (h3 e).elim) (fun _ => by omega) (by omega)),
      Or.inl ⟨eZ 1 (by clear * - h2b hac; omega),
        Or.inl (eXYp 1 (by rw [one_mul]; exact_mod_cast h2b))⟩⟩
  · rcases ha' with ⟨hb0, hac, h1, h2⟩
    obtain ⟨i1, i2, i3⟩ := c3 (by clear * - hb0 hac h1 h2; omega)
    exact ⟨i1, i2, i3,
      Or.inl (by dsimp only [AUp]; clear * - hb0 hac h1 h2; split_ifs <;> omega),
      Or.inl (by
        change (8 * a < 3 * n ∨ 7 * n < 8 * a) ∧ (5 * n < 8 * b ∨ 8 * b < n) ∧
          aoA n a + aoB n b < 4 * n
        dsimp only [aoA, aoB]; clear * - hpos hb0 hac h1 h2; split_ifs <;> omega),
      Or.inl ⟨eZ 2 (by clear * - hb0 hac; omega),
        Or.inl (eXYp 0 (by rw [hb0, Nat.cast_zero, mul_zero, zero_mul]))⟩⟩
  · rcases hv with ⟨h8, hv1|hv2⟩
    · set m := n / 8; have hnm : n = 8 * m := emd h8; clear_value m; clear h8
      have hbe : (2 * a < 5 * m ∧ b = 2 * a + 3 * m) ∨
          (5 * m ≤ 2 * a ∧ b = 2 * a - 5 * m) := by
        by_cases hlt : 2 * a < 5 * m
        · exact Or.inl ⟨hlt, hv1.2.2.2.2.1.trans
            (Nat.mod_eq_of_lt (by clear * - hnm hlt; omega))⟩
        · refine Or.inr ⟨by clear * - hlt; omega, hv1.2.2.2.2.1.trans ?_⟩
          have hv2' := hv1.2.1
          rw [show 2 * a + 3 * m = (2 * a - 5 * m) + n by clear * - hnm hlt; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by clear * - hnm hlt hv2'; omega)]
      obtain ⟨i1, i2, i3⟩ := c3 (by clear * - hnm hv1 hbe; omega)
      refine ⟨i1, i2, i3,
        Or.inl (by dsimp only [AUp]; clear * - hnm hv1; split_ifs <;> omega), ?_,
        Or.inl ⟨hbe.elim
            (fun ⟨_, h⟩ => eZ 0 (by have h6 := hv1.2.2.2.2.2; clear * - hnm h h6; omega))
            (fun ⟨hl, h⟩ => eZ 2 (by have h6 := hv1.2.2.2.2.2; clear * - hnm hl h h6; omega)),
          Or.inr (eXYm 0 (by have h6 := hv1.2.2.2.2.2; clear * - hnm h6; omega))⟩⟩
      rcases hbe with ⟨hl, hb1⟩|⟨hl, hb2⟩
      · left; dsimp only [AjO, aoA, aoB]; clear * - hnm hv1 hl hb1
        rw [if_pos (by omega), if_pos (by omega)]; omega
      · by_cases ha3 : a < 3 * m
        · left; dsimp only [AjO, aoA, aoB]; clear * - hnm hv1 hl hb2 ha3
          rw [if_pos (by omega), if_neg (by omega)]; omega
        · exact Or.inr (aic8 hnm (by clear * - hnm hv1 hl hb2 ha3; omega))
    · set m := n / 8; have hnm : n = 8 * m := emd h8
      change 4 * m < a ∧ a < 5 * m ∧ 2 * a ≠ 9 * m ∧ b = 2 * a - 5 * m ∧ c = a - m at hv2
      clear_value m; clear h8
      obtain ⟨i1, i2, i3⟩ := c3 (by clear * - hnm hv2; omega)
      exact ⟨i1, i2, i3,
        Or.inr (by dsimp only [AUp]; clear * - hnm hv2; split_ifs <;> omega),
        Or.inr (aic8 hnm (by clear * - hv2; omega)),
        Or.inl ⟨eZ 1 (by clear * - hnm hv2; omega),
          Or.inr (eXYm (-1) (by clear * - hnm hv2; omega))⟩⟩
  · rcases hu with ⟨h8, h1, h2, h3, h4, h5, hb', hc'⟩
    set m := n / 8; have hnm : n = 8 * m := emd h8
    change 2 * m < a at h1; change a < 6 * m at h2
    change a ≠ 3 * m at h3; change a ≠ 4 * m at h4; change a ≠ 5 * m at h5
    change b = if a < 3 * m then a + 3 * m else a - m at hb'
    change c = if a < 4 * m then a + 2 * m else a - 2 * m at hc'
    clear_value m; clear h8
    have hb2 : (a < 3 * m ∧ b = a + 3 * m) ∨ (3 * m ≤ a ∧ b = a - m) := by
      split_ifs at hb' <;> omega
    have hc2 : (a < 4 * m ∧ c = a + 2 * m) ∨ (4 * m ≤ a ∧ c = a - 2 * m) := by
      split_ifs at hc' <;> omega
    obtain ⟨i1, i2, i3⟩ := c3 (by clear eZ eXYp eXYm eXZm eYZm cp cp1 aic8 c3; omega)
    refine ⟨i1, i2, i3,
      by dsimp only [AUp]; clear eZ eXYp eXYm eXZm eYZm cp cp1 aic8 c3 i1 i2 i3
         split_ifs <;> omega, ?_, Or.inr (Or.inl
        ⟨Or.inr (hb2.elim (fun _ => eXZm 0 (by omega)) (fun _ => eXZm (-1) (by omega))),
         Or.inr ?_⟩)⟩
    · rcases hb2 with ⟨_, hb1⟩|⟨_, hb2⟩
      · left; dsimp only [AjO, aoA, aoB]; rw [if_pos (by omega), if_pos (by omega)]; omega
      · exact Or.inr (aic8 hnm (by clear eZ eXYp eXYm eXZm eYZm cp cp1 aic8 hb' hc'; omega))
    · clear eZ eXYp eXYm eXZm cp cp1 aic8 hb2 hc2
      split_ifs at hb' hc'
      exacts [eYZm 0 (by omega), by omega, eYZm (-1) (by omega), eYZm 0 (by omega)]
  · exact (q28 hpos k₀ k₁ k₂).mp (mfs2 hn k₀ k₁ k₂ A B C hm h24 hA hB hC)
  · exact (q28 hpos k₀ k₁ k₂).mp (mfs1 hn k₀ k₁ k₂ A B C hm h48 hA hB hC)
private lemma tnh {n a b c : ℕ} (hn : 3 ≤ n) (h : Td n a b c) :
    a < n ∧ b < n ∧ c < n ∧ 2 * a ≠ n ∧ 2 * b ≠ n ∧ 2 * c ≠ n := by
  rcases h with h|h|h|⟨h24, t, ht, rfl, rfl, rfl⟩|⟨h48, t, ht, rfl, rfl, rfl⟩
  · simp only [TrA] at h; omega
  · simp only [q19] at h
    rcases h with ⟨h8, hv⟩
    set m := n / 8; have hnm : n = 8 * m := emd h8; clear_value m; clear h8
    rcases hv with ⟨h1, h2, h3, h4, rfl, h6⟩|h
    · refine ⟨by omega, Nat.mod_lt _ (by omega), by omega, by omega, ?_, by omega⟩
      by_cases hlt : 2 * a < 5 * m
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show 2 * a + 3 * m = (2 * a + 3 * m - n) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · omega
  · rcases h with ⟨h8, h⟩; dsimp only at h; set m := n / 8
    have hnm : n = 8 * m := emd h8; clear_value m; clear h8; split_ifs at h <;> omega
  · obtain ⟨_, l1, _, l2, _, l3, n1, n2, n3, _⟩ := s2Ti ht
    set u := n / 24; have hu : 0 < u := dvp (Nat.zero_lt_of_lt hn) h24
    have hn' : n = 24 * u := by omega
    refine ⟨hn' ▸ Nat.mul_lt_mul_of_pos_right l1 hu, hn' ▸ Nat.mul_lt_mul_of_pos_right l2 hu,
      hn' ▸ Nat.mul_lt_mul_of_pos_right l3 hu,
      fun e => n1 (Nat.eq_of_mul_eq_mul_right hu (by linarith)),
      fun e => n2 (Nat.eq_of_mul_eq_mul_right hu (by linarith)),
      fun e => n3 (Nat.eq_of_mul_eq_mul_right hu (by linarith))⟩
  · obtain ⟨_, l1, _, l2, _, l3, n1, n2, n3, _⟩ := s1Ti ht
    set w := n / 48; have hw : 0 < w := dvp (Nat.zero_lt_of_lt hn) h48
    have hn' : n = 48 * w := by omega
    refine ⟨hn' ▸ Nat.mul_lt_mul_of_pos_right l1 hw, hn' ▸ Nat.mul_lt_mul_of_pos_right l2 hw,
      hn' ▸ Nat.mul_lt_mul_of_pos_right l3 hw,
      fun e => n1 (Nat.eq_of_mul_eq_mul_right hw (by linarith)),
      fun e => n2 (Nat.eq_of_mul_eq_mul_right hw (by linarith)),
      fun e => n3 (Nat.eq_of_mul_eq_mul_right hw (by linarith))⟩
private lemma td_dj {n a b c : ℕ} (hn : 3 ≤ n) :
    ¬ (TrD n a b c ∧ Td n a b c) := fun ⟨hd, hnd⟩ =>
  (tnh hn hnd).2.2.2.2.1 hd.1
open scoped Classical in
private lemma q33 {n : ℕ} (hn : 3 ≤ n) :
    tC n =
      4 * ((Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun k : Fin n × Fin n × Fin n =>
          Td n k.1.val k.2.1.val k.2.2.val).card +
      2 * ((Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun k : Fin n × Fin n × Fin n =>
          TrD n k.1.val k.2.1.val k.2.2.val).card := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  let triJ (j : Fin 4) : Finset (Fin n × Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun k =>
      Cp n (j, k.1) ∧ Cp n (rt j, k.2.1) ∧
      Cp n (rt (rt j), k.2.2) ∧
      ∃ z : ℂ, z ∈ trace j k.1 \ Set.range source ∧
        z ∈ trace (rt j) k.2.1 \ Set.range source ∧
        z ∈ trace (rt (rt j)) k.2.2 \ Set.range source
  let imgJ (j : Fin 4) : Finset (Finset (Fin 4 × Fin n)) :=
    (triJ j).image fun k => {(j, k.1), (rt j, k.2.1), (rt (rt j), k.2.2)}
  have hrot_ne : ∀ j : Fin 4, j ≠ rt j ∧ j ≠ rt (rt j) ∧ rt j ≠ rt (rt j) := fun j => by
    have := j.isLt; simp only [ne_eq, Fin.ext_iff, rt]; exact ⟨by omega, by omega, by omega⟩
  have hcard_img : ∀ j : Fin 4, (imgJ j).card = (triJ j).card := by
    intro j
    obtain ⟨h01, h02, h12⟩ := hrot_ne j
    refine Finset.card_image_of_injOn fun a _ b _ heq => ?_
    have m0 : (j, a.1) ∈ ({(j, b.1), (rt j, b.2.1), (rt (rt j), b.2.2)} : Finset _) :=
      heq ▸ Finset.mem_insert_self _ _
    have m1 : (rt j, a.2.1) ∈ ({(j, b.1), (rt j, b.2.1), (rt (rt j), b.2.2)} : Finset _) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have m2 : (rt (rt j), a.2.2) ∈
        ({(j, b.1), (rt j, b.2.1), (rt (rt j), b.2.2)} : Finset _) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h01, h01.symm, h02,
      h02.symm, h12, h12.symm, false_and, true_and, or_false, false_or] at m0 m1 m2
    exact Prod.ext m0 (Prod.ext m1 m2)
  have hdisj : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint imgJ := by
    intro i _ j _ hij; refine Finset.disjoint_left.mpr fun A hAi hAj => hij ?_
    simp only [imgJ, Finset.mem_image] at hAi hAj
    rcases hAi with ⟨ka, _, rfl⟩; rcases hAj with ⟨kb, _, heq⟩
    have himg : ({i, rt i, rt (rt i)} : Finset (Fin 4)) = {j, rt j, rt (rt j)} := by
      have hi := congr_arg (fun S : Finset (Fin 4 × Fin n) => S.image Prod.fst) heq
      simpa only [Finset.image_insert, Finset.image_singleton] using hi.symm
    have hmiss : rt (rt (rt i)) ∉ ({j, rt j, rt (rt j)} : Finset (Fin 4)) := by
      rw [← himg]; have := i.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, rt]; omega
    exact Fin.ext (by
      have := i.isLt; have := j.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, rt] at hmiss; omega)
  have hbiU : ((cP n).powersetCard 3 |>.filter fun A =>
      ∃ z : ℂ, ∀ p ∈ A, z ∈ trace p.1 p.2 \ Set.range source) =
      Finset.univ.biUnion imgJ := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion, Finset.mem_univ,
      true_and, imgJ, Finset.mem_image, triJ, Finset.mem_product]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, z, hz⟩; rw [Finset.card_eq_three] at hcard
      rcases hcard with ⟨p, q, r, hpq, hpr, hqr, rfl⟩
      have hp : p ∈ cP n := hsub (Finset.mem_insert_self _ _)
      have hq : q ∈ cP n := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hr : r ∈ cP n := hsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))
      have hzp := hz p (Finset.mem_insert_self _ _); have hzq := hz q (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _))
      have hzr := hz r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _)))
      have hij := ctsi hpos hp hq hpq hzp hzq
      have hik := ctsi hpos hp hr hpr hzp hzr
      have hjk := ctsi hpos hq hr hqr hzq hzr
      have hpc := (Finset.mem_filter.mp hp).2
      have hqc := (Finset.mem_filter.mp hq).2
      have hrc := (Finset.mem_filter.mp hr).2
      have hcov : ∃ j : Fin 4, ({p.1, q.1, r.1} : Finset (Fin 4)) =
          {j, rt j, rt (rt j)} := by
        let S : Finset (Fin 4) := {p.1, q.1, r.1}
        have hSc : S.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton,
            hij, hik, or_self, not_false_eq_true]),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, hjk,
              not_false_eq_true]), Finset.card_singleton]
        have hcmp : (Finset.univ \ S).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hSc]
        obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcmp
        refine ⟨rt m, ?_⟩
        have hSm : S = Finset.univ.erase m := by
          ext x; have hx : x ∈ Finset.univ \ S ↔ x = m := by rw [hm, Finset.mem_singleton]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]; tauto
        change S = _; rw [hSm]; ext x; have := m.isLt; have := x.isLt
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
          Finset.mem_singleton, ne_eq, Fin.ext_iff, rt]; omega
      obtain ⟨j, hjset⟩ := hcov
      have pick : ∀ s : Fin 4, s ∈ ({j, rt j, rt (rt j)} : Finset (Fin 4)) →
          ∃ x ∈ ({p, q, r} : Finset (Fin 4 × Fin n)), x.1 = s := by
        intro s hs; rw [← hjset] at hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl|rfl|rfl
        · exact ⟨p, Finset.mem_insert_self _ _, rfl⟩
        · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
        · exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self
          _)), rfl⟩
      obtain ⟨x₀, hx₀, hx₀1⟩ := pick j (Finset.mem_insert_self _ _)
      obtain ⟨x₁, hx₁,
        hx₁1⟩ := pick (rt j) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      obtain ⟨x₂, hx₂,
        hx₂1⟩ := pick (rt (rt j)) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)))
      have hsub_x : ∀ x ∈ ({p, q, r} : Finset (Fin 4 × Fin n)),
          Cp n x ∧ z ∈ trace x.1 x.2 \ Set.range source := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> exact ⟨‹_›, ‹_›⟩
      have hx0e : x₀ = (j, x₀.2) := Prod.ext hx₀1 rfl
      have hx1e : x₁ = (rt j, x₁.2) := Prod.ext hx₁1 rfl
      have hx2e : x₂ = (rt (rt j), x₂.2) := Prod.ext hx₂1 rfl
      refine ⟨j, (x₀.2, x₁.2, x₂.2),
        ⟨hx0e ▸ (hsub_x x₀ hx₀).1, hx1e ▸ (hsub_x x₁ hx₁).1, hx2e ▸ (hsub_x x₂ hx₂).1,
         z, hx0e ▸ (hsub_x x₀ hx₀).2, hx1e ▸ (hsub_x x₁ hx₁).2, hx2e ▸ (hsub_x x₂ hx₂).2⟩, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl|rfl|rfl
        · exact hx0e ▸ hx₀
        · exact hx1e ▸ hx₁
        · exact hx2e ▸ hx₂
      · obtain ⟨h01, h02, h12⟩ := hrot_ne j
        rw [Finset.card_insert_of_notMem (fun e => (Finset.mem_insert.mp e).elim
            (fun h => hij (congr_arg Prod.fst h))
            (fun h => hik (congr_arg Prod.fst (Finset.mem_singleton.mp h)))),
          Finset.card_insert_of_notMem (fun e => hjk (congr_arg Prod.fst
            (Finset.mem_singleton.mp e))),
          Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, h01, h02, false_and, or_self, not_false_eq_true]),
          Finset.card_insert_of_notMem (fun e => h12 (congr_arg Prod.fst
            (Finset.mem_singleton.mp e))), Finset.card_singleton, Finset.card_singleton]
    · rintro ⟨j, ⟨k₀, k₁, k₂⟩, ⟨hc0, hc1, hc2, z, hz0, hz1, hz2⟩, rfl⟩
      obtain ⟨h01, h02, h12⟩ := hrot_ne j
      refine ⟨⟨?_, ?_⟩, z, ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
      · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, h01, h02, false_and, or_self, not_false_eq_true]),
          Finset.card_insert_of_notMem (fun e => h12 (congr_arg Prod.fst
            (Finset.mem_singleton.mp e))), Finset.card_singleton]
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> assumption
  change ((cP n).powersetCard 3 |>.filter _).card = _
  rw [hbiU, Finset.card_biUnion hdisj]
  simp_rw [hcard_img]
  let Snd := (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun k : Fin n × Fin n × Fin n =>
    Td n k.1.val k.2.1.val k.2.2.val
  let Sd := (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun k : Fin n × Fin n × Fin n =>
    TrD n k.1.val k.2.1.val k.2.2.val
  have hrot_ex : ∀ j : Fin 4, ∀ k₀ k₁ k₂ : Fin n,
      (∃ z : ℂ, z ∈ trace j k₀ \ Set.range source ∧
        z ∈ trace (rt j) k₁ \ Set.range source ∧
        z ∈ trace (rt (rt j)) k₂ \ Set.range source) ↔
      (∃ z : ℂ, z ∈ trace 0 k₀ \ Set.range source ∧
        z ∈ trace 1 k₁ \ Set.range source ∧
        z ∈ trace 2 k₂ \ Set.range source) := by
    have step : ∀ j : Fin 4, ∀ k₀ k₁ k₂ : Fin n,
        (∃ z : ℂ, z ∈ trace (rt j) k₀ \ Set.range source ∧
          z ∈ trace (rt (rt j)) k₁ \ Set.range source ∧
          z ∈ trace (rt (rt (rt j))) k₂ \ Set.range source) ↔
        (∃ z : ℂ, z ∈ trace j k₀ \ Set.range source ∧
          z ∈ trace (rt j) k₁ \ Set.range source ∧
          z ∈ trace (rt (rt j)) k₂ \ Set.range source) := fun j k₀ k₁ k₂ => by
      constructor
      · rintro ⟨z, h0, h1, h2⟩
        have hz : z = Complex.I * (-Complex.I * z) := by
            rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
        rw [hz, tdsr hpos] at h0 h1 h2; exact ⟨-Complex.I * z, h0, h1, h2⟩
      · rintro ⟨z, h0, h1, h2⟩; exact ⟨Complex.I * z, (tdsr hpos _ _ _).mpr h0,
          (tdsr hpos _ _ _).mpr h1,
          (tdsr hpos _ _ _).mpr h2⟩
    intro j k₀ k₁ k₂; fin_cases j
    · rfl
    · exact step 0 k₀ k₁ k₂
    · exact (step 1 k₀ k₁ k₂).trans (step 0 k₀ k₁ k₂)
    · exact (step 2 k₀ k₁ k₂).trans ((step 1 k₀ k₁ k₂).trans (step 0 k₀ k₁ k₂))
  have htJe : ∀ j : Fin 4, (triJ j).card =
      Snd.card + (if (rt j).val < 2 then Sd.card else 0) := by
    intro j
    have heq : triJ j = Snd ∪ (if (rt j).val < 2 then Sd else ∅) := by
      ext ⟨k₀, k₁, k₂⟩
      simp only [triJ, Snd, Sd, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and, hrot_ex j k₀ k₁ k₂]
      constructor
      · rintro ⟨hc0, hc1, hc2, hex⟩
        have h2k2_ne : 2 * k₂.val ≠ n := by
          intro h2
          rcases hex with ⟨z, hz0, _, hz2⟩
          have h2k0_ne : 2 * k₀.val ≠ n := fun h20 => by
            have : 2 ≤ (rt (rt j)).val ∨ 2 ≤ j.val := by simp only [rt]; omega
            rcases this with h|h <;> [exact hc2.1 ⟨h2, h⟩; exact hc0.1 ⟨h20, h⟩]
          have hz0' : z ∈ trace 0 k₂ \ Set.range source := by
            rwa [← q20 hpos 0 k₂ h2]
          have hz2' : Complex.I * (Complex.I * z) ∈ trace 2 k₀ \ Set.range source :=
            (tdsr hpos 1 k₀ _).mpr ((tdsr hpos 0 k₀ z).mpr
              hz0)
          have hnegz : -z ∈ trace 2 k₀ \ Set.range source := by
            rw [← mul_assoc, Complex.I_mul_I, neg_one_mul] at hz2'; exact hz2'
          have hneg0 : -z ∈ trace 0 k₂ \ Set.range source := by
            rcases (Set.ext_iff.mp (tds hpos 0 k₂) z).mp hz0' with ⟨t, ht, rfl⟩
            simp only [oR, if_pos h2] at ht; rw [tds hpos]
            have hdir : direction 0 k₂ = -1 := by
              have hθ : 2 * π * (k₂.val : ℝ) / n = π := by
                rw [div_eq_iff (Nat.cast_ne_zero.mpr hpos.ne')]
                have : 2 * (k₂.val : ℝ) = n := by exact_mod_cast h2
                linear_combination π * this
              simp [direction, source, hθ, mul_comm Complex.I]
            refine ⟨2 - t, by
              simp only [oR, if_pos h2]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
            have hs0 : source 0 = 1 := rfl
            rw [hs0, hdir]; push_cast; ring
          have hfalse := (an_p hpos k₂ k₀).mp
            ⟨⟨fun h => absurd h.2 (by dsimp only; omega), hc2.2⟩,
             ⟨fun h => absurd h.1 h2k0_ne, hc0.2⟩, -z, hneg0, hnegz⟩
          simp only [AUp] at hfalse; omega
        have h2k0_ne : 2 * k₀.val ≠ n := fun h20 => by
          rcases hex with ⟨z, hz0, _, hz2⟩
          have hfalse := (an_p hpos k₀ k₂).mp
            ⟨⟨fun h => absurd h.2 (by dsimp only; omega), hc0.2⟩,
             ⟨fun h => absurd h.1 h2k2_ne, hc2.2⟩, z, hz0, hz2⟩
          simp only [AUp] at hfalse; omega
        have htm : TM012 n k₀ k₁ k₂ :=
          ⟨⟨fun h => absurd h.1 h2k0_ne, hc0.2⟩,
           ⟨fun h => absurd h.2 (by dsimp only; omega), hc1.2⟩,
           ⟨fun h => absurd h.1 h2k2_ne, hc2.2⟩, hex⟩
        rcases (q13 hn k₀ k₁ k₂).mp htm with hd|hnd
        · right; split_ifs with hlt
          · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hd⟩
          · exfalso; exact hc1.1 ⟨hd.1, show 2 ≤ (rt j).val by clear * - hlt; omega⟩
        · exact Or.inl hnd
      · intro h
        have hsplit : (TrD n k₀.val k₁.val k₂.val ∧ (rt j).val < 2) ∨
            Td n k₀.val k₁.val k₂.val := by
          rcases h with hnd|hd
          · exact Or.inr hnd
          · split_ifs at hd with hlt
            · exact Or.inl ⟨(Finset.mem_filter.mp hd).2, hlt⟩
            · exact (Finset.notMem_empty _ hd).elim
        rcases hsplit with ⟨hd, hlt⟩|hnd
        · obtain ⟨hc0, hc1, hc2, hex⟩ := (q13 hn k₀ k₁ k₂).mpr (Or.inl hd)
          have hnd2 : 2 * k₂.val ≠ n := by dsimp only [TrD] at hd; omega
          exact ⟨⟨fun h => hd.2.2.2.2 h.1, hc0.2⟩,
            ⟨fun h => absurd h.2 (not_le.mpr hlt), hc1.2⟩,
            ⟨fun h => hnd2 h.1, hc2.2⟩, hex⟩
        · obtain ⟨hc0, hc1, hc2, hex⟩ := (q13 hn k₀ k₁ k₂).mpr (Or.inr hnd)
          have hnh := tnh hn hnd
          exact ⟨⟨fun h => hnh.2.2.2.1 h.1, hc0.2⟩, ⟨fun h => hnh.2.2.2.2.1 h.1, hc1.2⟩,
            ⟨fun h => hnh.2.2.2.2.2 h.1, hc2.2⟩, hex⟩
    have hdj : Disjoint Snd (if (rt j).val < 2 then Sd else ∅) := by
      split_ifs
      · exact Finset.disjoint_left.mpr fun k h1 h2 =>
          td_dj hn ⟨(Finset.mem_filter.mp h2).2, (Finset.mem_filter.mp h1).2⟩
      · exact Finset.disjoint_empty_right _
    rw [heq, Finset.card_union_of_disjoint hdj]; split_ifs <;>
      [rfl; rw [Finset.card_empty]]
  rw [Fin.sum_univ_four, htJe, htJe, htJe, htJe,
    if_pos (show (rt (0 : Fin 4)).val < 2 from Nat.lt_of_succ_le (Nat.ble_eq.mp rfl)),
    if_neg (show ¬(rt (1 : Fin 4)).val < 2 from
      fun h => Bool.false_ne_true (Nat.ble_eq.mpr (Nat.succ_le_of_lt h))),
    if_neg (show ¬(rt (2 : Fin 4)).val < 2 from
      fun h => Bool.false_ne_true (Nat.ble_eq.mpr (Nat.succ_le_of_lt h))),
    if_pos (show (rt (3 : Fin 4)).val < 2 from Nat.lt_of_succ_le (Nat.ble_eq.mp rfl))]
  ring
private lemma cer3 {k m : ℕ} (hm : 0 < m) :
    (((Finset.Ioo (k * m) ((k + 4) * m)).erase ((k + 1) * m) |>.erase ((k + 2) * m)).erase
      ((k + 3) * m)).card = 4 * m - 4 := by
  have : k * m < (k + 1) * m ∧ (k + 1) * m < (k + 2) * m ∧ (k + 2) * m < (k + 3) * m ∧
      (k + 3) * m < (k + 4) * m ∧ (k + 4) * m = k * m + 4 * m :=
    ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by ring⟩
  rw [Finset.card_erase_of_mem (by simp only [Finset.mem_erase, Finset.mem_Ioo, ne_eq]; omega),
    Finset.card_erase_of_mem (by simp only [Finset.mem_erase, Finset.mem_Ioo, ne_eq]; omega),
    Finset.card_erase_of_mem (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩), Nat.card_Ioo]; omega
private def ndB : List ℕ → Bool
  | [] => true
  | a :: t => (t.all fun b => !(a == b)) && ndB t
private lemma ndB_ok : ∀ {l : List ℕ}, ndB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, h => by
    simp only [ndB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    exact List.nodup_cons.mpr ⟨fun m => h.1 _ m rfl, ndB_ok h.2⟩
open scoped Classical in
private lemma q25 {n : ℕ} (hn : 3 ≤ n) :
    tC n =
      if n % 8 = 1 then (n - 1) / 2
      else if n % 8 = 3 then (n + 5) / 2
      else if n % 8 = 5 then (n - 5) / 2
      else if n % 8 = 7 then (n + 1) / 2
      else if n % 4 = 2 then n - 2
      else if n % 8 = 4 then n - 4
      else 5 * n - 40 - (if n % 16 = 0 then 8 else 0) +
        (if n % 24 = 0 then 32 else 0) + (if n % 48 = 0 then 64 else 0) := by
  rw [q33 hn]
  let mkFin (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P] : Finset (Fin n × Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ).filter fun k => P (k.1.val, k.2.1.val, k.2.2.val)
  let Sd := mkFin fun t => TrD n t.1 t.2.1 t.2.2
  let Sax := mkFin fun t => TrA n t.1 t.2.1 t.2.2
  let Svc := mkFin fun t => q19 n t.1 t.2.1 t.2.2 ∧ ¬ TrA n t.1 t.2.1 t.2.2
  let Suc := mkFin fun t => q09 n t.1 t.2.1 t.2.2
  let Ss2 := mkFin fun t => q42 n t.1 t.2.1 t.2.2
  let Ss1 := mkFin fun t => q43 n t.1 t.2.1 t.2.2
  have hnde : (mkFin fun t => Td n t.1 t.2.1 t.2.2) =
      Sax ∪ (Svc ∪ (Suc ∪ (Ss2 ∪ Ss1))) := by
    ext ⟨k₀, k₁, k₂⟩
    have mf : ∀ {P : ℕ × ℕ × ℕ → Prop} (i : DecidablePred P),
        (k₀, k₁, k₂) ∈ @mkFin P i ↔ P (k₀.val, k₁.val, k₂.val) := fun _ => by
      rw [Finset.mem_filter]; exact ⟨And.right, fun h =>
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, h⟩⟩
    simp only [Sax, Svc, Suc, Ss2, Ss1, Finset.mem_union, mf]; dsimp only [Td]
    by_cases ha : TrA n k₀.val k₁.val k₂.val
    · exact ⟨fun _ => Or.inl ha, fun _ => Or.inl ha⟩
    · exact ⟨fun h => h.elim (fun g => (ha g).elim) fun h =>
          Or.inr (h.imp_left fun g => ⟨g, ha⟩),
        fun h => h.imp_right fun h => h.imp_left And.left⟩
  have hdu : Disjoint (Sax ∪ Svc) Suc := Finset.disjoint_left.mpr fun k h1 h2 => by
    simp only [Sax, Svc, Suc, mkFin, Finset.mem_union] at h1 h2
    rw [Finset.mem_filter] at h2; rcases h2 with ⟨_, h8, h2⟩; dsimp only at h2
    set m := n / 8; have hnm : n = 8 * m := emd h8; clear_value m; clear h8
    rcases h1 with h1|h1 <;> rw [Finset.mem_filter] at h1 <;> rcases h1 with ⟨_, h1⟩
    · dsimp only [TrA] at h1; split_ifs at h2 <;> omega
    · rcases h1.1 with ⟨_, h1'⟩; dsimp only at h1'
      rcases h1' with h1'|h1' <;> (split_ifs at h2 <;> omega)
  have hdj2 : Disjoint (Sax ∪ (Svc ∪ Suc)) Ss2 :=
    Finset.disjoint_left.mpr fun k h1 h2 => by
      rcases k with ⟨k₀, k₁, k₂⟩
      simp only [Sax, Svc, Suc, Ss2, mkFin, Finset.mem_union] at h1 h2
      rw [Finset.mem_filter] at h2; have h2 := h2.2
      have h1 : TrA n k₀.val k₁.val k₂.val ∨ q19 n k₀.val k₁.val k₂.val ∨
          q09 n k₀.val k₁.val k₂.val := by
        rcases h1 with h|h|h <;> rw [Finset.mem_filter] at h
        · exact Or.inl h.2
        · exact Or.inr (Or.inl h.2.1)
        · exact Or.inr (Or.inr h.2)
      dsimp only [TrA, q19, q09, q42] at h1 h2
      rcases h2 with ⟨h24, t, ht, hA, hB, hC⟩
      obtain ⟨_, _, p2, _, _, _, _, _, _, d1, d2, d3, d4, _⟩ := s2Ti ht
      set u := n / 24; have hu : 0 < u := dvp (Nat.zero_lt_of_lt hn) h24
      have hm8 : n / 8 = 3 * u := by omega
      rcases h1 with h|⟨_, h|h⟩|h
      · have := Nat.mul_pos p2 hu; omega
      · have q := h.2.2.2.2.2; rw [hm8, hA, hC] at q
        exact d1 (Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul]; omega))
      · have q := h.2.2.2.2; have h1 := h.1; rw [hm8, hA, hC] at q; rw [hm8, hA] at h1
        exact d2 (Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul]; omega))
      · have q := h.2.2.2.2.2.2.2; rw [hm8, hA, hC] at q; split_ifs at q with hlt
        · exact d3 (Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul]; omega))
        · exact d4 (Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul]; omega))
  have hdj1 : Disjoint (Sax ∪ (Svc ∪ (Suc ∪ Ss2))) Ss1 :=
    Finset.disjoint_left.mpr fun k h1 h2 => by
      rcases k with ⟨k₀, k₁, k₂⟩
      simp only [Sax, Svc, Suc, Ss2, Ss1, mkFin, Finset.mem_union] at h1 h2
      rw [Finset.mem_filter] at h2; have h2 := h2.2
      have h1 : TrA n k₀.val k₁.val k₂.val ∨ q19 n k₀.val k₁.val k₂.val ∨
          q09 n k₀.val k₁.val k₂.val ∨ q42 n k₀.val k₁.val k₂.val := by
        rcases h1 with h|h|h|h <;> rw [Finset.mem_filter] at h
        · exact Or.inl h.2
        · exact Or.inr (Or.inl h.2.1)
        · exact Or.inr (Or.inr (Or.inl h.2))
        · exact Or.inr (Or.inr (Or.inr h.2))
      dsimp only [TrA, q19, q09, q42, q43] at h1 h2
      rcases h2 with ⟨h48, t, ht, hA, hB, _⟩
      obtain ⟨_, _, p2, _, _, _, _, _, _, m1, m2, _⟩ := s1Ti ht
      set w := n / 48; have hw : 0 < w := dvp (Nat.zero_lt_of_lt hn) h48
      have hn' : n = 48 * w := emd h48
      clear hnde hdu hdj2; clear_value Sd Sax Svc Suc Ss2 Ss1 mkFin
      have hm8 : n / 8 = 6 * w := by clear_value w; clear * - hn'; omega
      rcases h1 with h|⟨_, h|h⟩|h|⟨_, s, _, _, gB, _⟩
      · have hp := Nat.mul_pos p2 hw; clear_value w; clear * - h hB hp; omega
      · have p := h.2.2.2.2.1; rw [hm8, hA, hB] at p
        rw [hn', show 2 * (t.1 * w) + 3 * (6 * w) = (2 * t.1 + 18) * w by ring,
          Nat.mul_mod_mul_right] at p
        have he : t.2.1 = (2 * t.1 + 18) % 48 := Nat.eq_of_mul_eq_mul_right hw p
        clear_value w; clear * - he m1 m2; omega
      · have p := h.2.2.2.1; have h1 := h.1; rw [hm8, hA, hB] at p; rw [hm8, hA] at h1
        have he : t.2.1 + 30 = 2 * t.1 := Nat.eq_of_mul_eq_mul_right hw
          (by rw [add_mul, mul_assoc]; clear_value w; clear * - p h1; omega)
        clear_value w; clear * - he m1 m2; omega
      · have p := h.2.2.2.2.2.2.1; rw [hm8, hA, hB] at p; split_ifs at p with hlt
        · have he : t.2.1 = t.1 + 18 :=
            Nat.eq_of_mul_eq_mul_right hw (by rw [add_mul]; clear_value w; clear * - p; omega)
          clear_value w; clear * - he m1 m2; omega
        · have he : t.2.1 + 6 = t.1 :=
            Nat.eq_of_mul_eq_mul_right hw (by rw [add_mul]; clear_value w; clear * - p hlt; omega)
          clear_value w; clear * - he m1 m2; omega
      · have hm24 : n / 24 = 2 * w := by clear_value w; clear * - hn'; omega
        rw [hm24] at gB
        have he : t.2.1 = 2 * s.2.1 :=
          Nat.eq_of_mul_eq_mul_right hw (by rw [← hB, gB]; ring)
        clear_value w; clear * - he m2; omega
  have hnd_card : (mkFin fun t => Td n t.1 t.2.1 t.2.2).card =
      Sax.card + Svc.card + Suc.card + Ss2.card + Ss1.card := by
    have hdj_av : Disjoint Sax Svc := Finset.disjoint_left.mpr fun k h1 h2 =>
      (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
    have d1 : Disjoint Sax (Svc ∪ (Suc ∪ (Ss2 ∪ Ss1))) := by
      simp only [Finset.disjoint_union_right]
      refine ⟨hdj_av, Finset.disjoint_of_subset_left Finset.subset_union_left hdu,
        Finset.disjoint_of_subset_left Finset.subset_union_left hdj2,
        Finset.disjoint_of_subset_left Finset.subset_union_left hdj1⟩
    have d2 : Disjoint Svc (Suc ∪ (Ss2 ∪ Ss1)) := by
      simp only [Finset.disjoint_union_right]
      refine ⟨Finset.disjoint_of_subset_left Finset.subset_union_right hdu,
        Finset.disjoint_of_subset_left
          (Finset.subset_union_left.trans Finset.subset_union_right)
          hdj2,
        Finset.disjoint_of_subset_left
          (Finset.subset_union_left.trans Finset.subset_union_right) hdj1⟩
    have d3 : Disjoint Suc (Ss2 ∪ Ss1) := by
      simp only [Finset.disjoint_union_right]; refine ⟨Finset.disjoint_of_subset_left
          (Finset.subset_union_right.trans Finset.subset_union_right) hdj2,
        Finset.disjoint_of_subset_left
          (Finset.subset_union_left.trans (Finset.subset_union_right.trans
            Finset.subset_union_right))
          hdj1⟩
    have d4 : Disjoint Ss2 Ss1 := Finset.disjoint_of_subset_left
      (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
      hdj1
    rw [hnde, Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d2,
      Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d4]; ring
  have cba : ∀ (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P] (A₀ : Finset ℕ),
      (∀ t, P t → t.1 ∈ A₀) →
      (∀ t₁ t₂, P t₁ → P t₂ → t₁.1 = t₂.1 → t₁ = t₂) →
      (∀ a ∈ A₀, ∃ b < n, ∃ c < n, a < n ∧ P (a, b, c)) →
      (mkFin P).card = A₀.card := by
    intro P _ A₀ hto hinj hsurj; refine Finset.card_bij (fun k _ => k.1.val)
      (fun k hk => hto _ (Finset.mem_filter.mp hk).2)
      (fun k₁ h1 k₂ h2 he => by
        have := hinj _ _ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 he
        exact Prod.ext (Fin.ext he) (Prod.ext (Fin.ext (congr_arg (fun t => t.2.1) this))
          (Fin.ext (congr_arg (fun t => t.2.2) this))))
      (fun a ha => by
        obtain ⟨b, hb, c, hc, han, hp⟩ := hsurj a ha
        exact ⟨(⟨a, han⟩, ⟨b, hb⟩, ⟨c, hc⟩), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, hp⟩, rfl⟩)
  have hcdg : Sd.card =
      if n % 2 = 1 then 0 else ((Finset.range n).filter fun a =>
        3 * n < 8 * a ∧ 8 * a < 5 * n ∧ 2 * a ≠ n).card := by
    split_ifs with hodd
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _; dsimp only [TrD]; clear_value Sd Sax Svc Suc Ss2 Ss1 mkFin; clear * - hodd; omega
    · exact cba (fun t => TrD n t.1 t.2.1 t.2.2)
        ((Finset.range n).filter fun a => 3 * n < 8 * a ∧ 8 * a < 5 * n ∧ 2 * a ≠ n)
        (fun t h => by
          dsimp only [TrD] at h; rw [Finset.mem_filter, Finset.mem_range]
          clear_value Sd Sax Svc Suc Ss2 Ss1 mkFin; clear * - h; omega)
        (fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ ⟨hb1, hc1, _⟩ ⟨hb2, hc2, _⟩ he => by
          dsimp only at hb1 hc1 hb2 hc2 he; clear_value Sd Sax Svc Suc Ss2 Ss1 mkFin
          clear * - he hb1 hc1 hb2 hc2
          exact Prod.ext he (Prod.ext (show b₁ = b₂ by omega) (show c₁ = c₂ by omega)))
        (fun a ha => by
          simp only [Finset.mem_filter, Finset.mem_range] at ha
          clear_value Sd Sax Svc Suc Ss2 Ss1 mkFin; clear * - hn hodd ha
          exact ⟨n / 2, by omega, n - a, by omega, ha.1, by dsimp only [TrD]; omega⟩)
  have hcax : Sax.card =
      ((Finset.range n).filter fun a => n < 4 * a ∧ 8 * a < 3 * n).card :=
    cba (fun t => TrA n t.1 t.2.1 t.2.2) _
      (fun t h => by
        dsimp only [TrA] at h; rw [Finset.mem_filter, Finset.mem_range]
        clear_value Sd Sax Svc Suc Ss2 Ss1 mkFin; clear * - h; omega)
      (fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h1 h2 he => by
        dsimp only [TrA] at h1 h2; dsimp only at he; clear_value Sd Sax Svc Suc Ss2 Ss1 mkFin
        clear * - h1 h2 he
        exact Prod.ext he (Prod.ext (show b₁ = b₂ by omega) (show c₁ = c₂ by omega)))
      (fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        clear_value Sd Sax Svc Suc Ss2 Ss1 mkFin; clear * - hn ha
        exact ⟨0, by omega, n - a, by omega, ha.1, by dsimp only [TrA]; omega⟩)
  have hcvc : Svc.card =
      if n % 8 = 0 then 4 * (n / 8) - 4 - (if n % 16 = 0 then 2 else 0) else 0 := by
    by_cases h8 : n % 8 = 0 <;> [rw [if_pos h8]; rw [if_neg h8]] <;>
      clear hnde hdu hdj2 hdj1 hcdg hcax hnd_card
    · set m := n / 8; have hnm : n = 8 * m := emd h8
      let Avc := (Finset.range n).filter fun a =>
        (m < a ∧ a < 4 * m ∧ a ≠ 2 * m ∧ a ≠ 3 * m ∧ 2 * a ≠ 5 * m) ∨
        (4 * m < a ∧ a < 5 * m ∧ 2 * a ≠ 9 * m)
      change (mkFin fun t => q19 n t.1 t.2.1 t.2.2 ∧ ¬ TrA n t.1 t.2.1 t.2.2).card = _
      rw [cba (fun t => q19 n t.1 t.2.1 t.2.2 ∧ ¬ TrA n t.1 t.2.1 t.2.2) Avc
        (fun ⟨a, b, c⟩ ⟨hv, hna⟩ => by
          dsimp only [q19, TrA] at hv hna; simp only [Avc, Finset.mem_filter, Finset.mem_range]
          rcases hv with ⟨_, ⟨h1, h2, h3, h4, hb, hc⟩ | h⟩
          · refine ⟨by clear_value m; clear * - hnm h2; omega,
              Or.inl ⟨h1, h2, h3, h4, fun e5 => hna ⟨?_, ?_, ?_, ?_⟩⟩⟩
            · rw [hb, show 2 * a + 3 * (n / 8) = n by clear * - hnm e5; omega, Nat.mod_self]
            · rw [hc]; clear * - hnm e5; omega
            · clear * - hnm h1 e5; omega
            · clear * - hnm h1 e5; omega
          · clear_value m; clear * - hnm h; omega)
        (fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ ⟨h1, _⟩ ⟨h2, _⟩ he => by
          dsimp only [q19] at h1 h2; dsimp only at he; subst he; rw [Prod.mk.injEq, Prod.mk.injEq]
          rcases h1 with ⟨_, h1|h1⟩ <;> rcases h2 with ⟨_, h2|h2⟩
          · exact ⟨rfl, h1.2.2.2.2.1.trans h2.2.2.2.2.1.symm, h1.2.2.2.2.2.trans h2.2.2.2.2.2.symm⟩
          · exfalso; clear_value m; clear * - h1 h2; omega
          · exfalso; clear_value m; clear * - h1 h2; omega
          · exact ⟨rfl, h1.2.2.2.1.trans h2.2.2.2.1.symm, h1.2.2.2.2.trans h2.2.2.2.2.symm⟩)
        (fun a ha => by
          simp only [Avc, Finset.mem_filter, Finset.mem_range] at ha
          rcases ha.2 with h|h
          · refine ⟨(2 * a + 3 * m) % n, Nat.mod_lt _ (by clear * - hn; omega), a + 3 * m,
              by clear_value m; clear * - hnm h; omega, ha.1,
              ⟨h8, Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, rfl, rfl⟩⟩, ?_⟩
            dsimp only [TrA]; clear_value m; clear * - hnm h; omega
          · refine ⟨2 * a - 5 * m, by clear_value m; clear * - hnm h; omega, a - m,
              by clear_value m; clear * - hnm h; omega, ha.1,
              ⟨h8, Or.inr ⟨h.1, h.2.1, h.2.2, rfl, rfl⟩⟩, ?_⟩
            dsimp only [TrA]; clear_value m; clear * - hnm h; omega)]
      clear_value m; clear h8 cba
      let Base := ((Finset.Ioo m (5 * m)).erase (2 * m) |>.erase (3 * m)).erase (4 * m)
      have hm1 : 1 ≤ m := by clear * - hn hnm; omega
      have hBc : Base.card = 4 * m - 4 := by
        simpa only [one_mul, Nat.reduceAdd] using cer3 (k := 1) (m := m) hm1
      split_ifs with h16
      · set q := m / 2; have hmq : m = 2 * q := by clear * - hnm h16; omega
        clear_value q; clear h16
        have : Avc = (Base.erase (5 * q)).erase (9 * q) := by
          ext a; simp only [Avc, Base, Finset.mem_filter, Finset.mem_range, Finset.mem_erase,
            Finset.mem_Ioo]; clear * - hnm hmq hm1; omega
        rw [this, Finset.card_erase_of_mem
          (by simp only [Base, Finset.mem_Ioo, Finset.mem_erase, ne_eq]; clear * - hmq hm1; omega),
          Finset.card_erase_of_mem
          (by simp only [Base, Finset.mem_Ioo, Finset.mem_erase, ne_eq]; clear * - hmq hm1; omega),
          hBc]; rfl
      · have hmo : m % 2 = 1 := by clear * - hnm h16; omega
        have : Avc = Base := by
          ext a; simp only [Avc, Base, Finset.mem_filter, Finset.mem_range, Finset.mem_erase,
            Finset.mem_Ioo]; clear * - hnm hmo; omega
        rw [this, hBc]; rfl
    · dsimp only [Svc, mkFin]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ h => h8 h.1.1
  have hcuc : Suc.card = if n % 8 = 0 then 4 * (n / 8) - 4 else 0 := by
    split_ifs with h8 <;> clear hnde hdu hdj2 hdj1 hcdg hcax hcvc hnd_card
    · set m := n / 8; have hnm : n = 8 * m := emd h8
      let Auc := ((Finset.Ioo (2 * m) (6 * m)).erase (3 * m) |>.erase (4 * m)).erase (5 * m)
      change (mkFin fun t => q09 n t.1 t.2.1 t.2.2).card = _
      rw [cba (fun t => q09 n t.1 t.2.1 t.2.2) Auc
        (fun ⟨a, b, c⟩ ⟨_, h⟩ => by
          simp only [Auc, Finset.mem_erase, Finset.mem_Ioo]; clear * - h; omega)
        (fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ ⟨_, h1⟩ ⟨_, h2⟩ he => by
          dsimp only at he; subst he; rw [Prod.mk.injEq, Prod.mk.injEq]
          exact ⟨rfl, h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1.symm,
            h1.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.symm⟩)
        (fun a ha => by
          simp only [Auc, Finset.mem_erase, Finset.mem_Ioo] at ha
          refine ⟨if a < 3 * m then a + 3 * m else a - m,
            by clear * - hnm ha; split_ifs <;> omega,
            if a < 4 * m then a + 2 * m else a - 2 * m,
            by clear * - hnm ha; split_ifs <;> omega,
            by clear * - hnm ha; omega, h8, ?_⟩
          clear * - ha; exact ⟨by omega, by omega, by omega, by omega, by omega, rfl, rfl⟩)]
      simpa only [Nat.reduceAdd] using cer3 (k := 2) (m := m) (by clear * - hn hnm; omega)
    · dsimp only [Suc, mkFin]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ h => h8 h.1
  have hc_s2 : Ss2.card = if n % 24 = 0 then 8 else 0 := by
    split_ifs with h24
    · set u := n / 24
      have hu : 0 < u := dvp (Nat.zero_lt_of_lt hn) h24
      let L := s2T.toFinset
      have hLc : L.card = 8 := by
        rw [List.toFinset_card_of_nodup]; · rfl
        · exact List.Nodup.of_map (fun t : ℕ × ℕ × ℕ => 24 * t.1 + t.2.1) (ndB_ok rfl)
      rw [← hLc]
      have hn' : n = 24 * u := by omega
      refine (Finset.card_bij (fun t (ht : t ∈ L) =>
        (⟨t.1 * u, hn' ▸ Nat.mul_lt_mul_of_pos_right
            (s2Ti (List.mem_toFinset.mp ht)).2.1 hu⟩,
         ⟨t.2.1 * u, hn' ▸ Nat.mul_lt_mul_of_pos_right
            (s2Ti (List.mem_toFinset.mp ht)).2.2.2.1 hu⟩,
         ⟨t.2.2 * u, hn' ▸ Nat.mul_lt_mul_of_pos_right
            (s2Ti (List.mem_toFinset.mp ht)).2.2.2.2.2.1 hu⟩))
        ?_ ?_ ?_).symm
      · intro t ht; exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
          h24, t, List.mem_toFinset.mp ht, rfl, rfl, rfl⟩
      · intro ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ he; simp only [Prod.mk.injEq, Fin.ext_iff] at he
        exact Prod.ext (Nat.eq_of_mul_eq_mul_right hu he.1)
          (Prod.ext (Nat.eq_of_mul_eq_mul_right hu he.2.1) (Nat.eq_of_mul_eq_mul_right hu he.2.2))
      · intro ⟨k₀, k₁, k₂⟩ hk
        obtain ⟨_, t, ht, h1, h2, h3⟩ := (Finset.mem_filter.mp hk).2
        exact ⟨t, List.mem_toFinset.mpr ht,
          Prod.ext (Fin.ext h1.symm) (Prod.ext (Fin.ext h2.symm) (Fin.ext h3.symm))⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ h => h24 h.1
  have hc_s1 : Ss1.card = if n % 48 = 0 then 16 else 0 := by
    split_ifs with h48
    · set w := n / 48
      have hw : 0 < w := dvp (Nat.zero_lt_of_lt hn) h48
      let L := s1T.toFinset
      have hLc : L.card = 16 := (List.toFinset_card_of_nodup
        (List.Nodup.of_map (fun t : ℕ × ℕ × ℕ => 48 * t.1 + t.2.1) (ndB_ok rfl))).trans rfl
      rw [← hLc]
      have hn' : n = 48 * w := by omega
      refine (Finset.card_bij (fun t (ht : t ∈ L) =>
        (⟨t.1 * w, hn' ▸ Nat.mul_lt_mul_of_pos_right
            (s1Ti (List.mem_toFinset.mp ht)).2.1 hw⟩,
         ⟨t.2.1 * w, hn' ▸ Nat.mul_lt_mul_of_pos_right
            (s1Ti (List.mem_toFinset.mp ht)).2.2.2.1 hw⟩,
         ⟨t.2.2 * w, hn' ▸ Nat.mul_lt_mul_of_pos_right
            (s1Ti (List.mem_toFinset.mp ht)).2.2.2.2.2.1 hw⟩))
        (fun t ht => Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
          h48, t, List.mem_toFinset.mp ht, rfl, rfl, rfl⟩)
        (fun ⟨a₁, b₁, c₁⟩ _ ⟨a₂, b₂, c₂⟩ _ he => by
          simp only [Prod.mk.injEq, Fin.ext_iff] at he
          exact Prod.ext (Nat.eq_of_mul_eq_mul_right hw he.1)
            (Prod.ext (Nat.eq_of_mul_eq_mul_right hw he.2.1)
              (Nat.eq_of_mul_eq_mul_right hw he.2.2)))
        (fun ⟨k₀, k₁, k₂⟩ hk => by
          obtain ⟨_, t, ht, h1, h2, h3⟩ := (Finset.mem_filter.mp hk).2
          exact ⟨t, List.mem_toFinset.mpr ht,
            Prod.ext (Fin.ext h1.symm) (Prod.ext (Fin.ext h2.symm) (Fin.ext h3.symm))⟩)).symm
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ h => h48 h.1
  change 4 * (mkFin fun t => Td n t.1 t.2.1 t.2.2).card + 2 * Sd.card = _
  rw [hnd_card, hcax, hcvc, hcuc, hc_s2, hc_s1, hcdg]
  clear hnde hdu hdj2 hdj1 hnd_card cba hcax hcvc hcuc hc_s2 hc_s1 hcdg
  clear_value Sd Sax Svc Suc Ss2 Ss1 mkFin
  have hax_eq : ((Finset.range n).filter fun a => n < 4 * a ∧ 8 * a < 3 * n).card =
      (3 * n - 1) / 8 - n / 4 := by
    have : ((Finset.range n).filter fun a => n < 4 * a ∧ 8 * a < 3 * n) =
        Finset.Ico (n / 4 + 1) ((3 * n - 1) / 8 + 1) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; clear * - hn; omega
    rw [this, Nat.card_Ico]; clear * -; omega
  have hdg_eq : n % 2 = 0 → ((Finset.range n).filter fun a =>
      3 * n < 8 * a ∧ 8 * a < 5 * n ∧ 2 * a ≠ n).card =
      (5 * n - 1) / 8 - (3 * n) / 8 - 1 := fun hev => by
    have : ((Finset.range n).filter fun a => 3 * n < 8 * a ∧ 8 * a < 5 * n ∧ 2 * a ≠ n) =
        (Finset.Ico ((3 * n) / 8 + 1) ((5 * n - 1) / 8 + 1)).erase (n / 2) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Finset.mem_Ico]
      clear * - hn hev; omega
    rw [this, Finset.card_erase_of_mem (Finset.mem_Ico.mpr
      ⟨by clear * - hn hev; omega, by clear * - hn hev; omega⟩), Nat.card_Ico]; clear * -; omega
  rw [hax_eq]
  have no24 : ∀ {r : ℕ}, n % 8 = r → r ≠ 0 → n % 24 ≠ 0 ∧ n % 48 ≠ 0 :=
    fun h r0 => ⟨fun e => r0 (h.symm.trans (mdvd (d := 8) ⟨3, rfl⟩ e)),
      fun e => r0 (h.symm.trans (mdvd (d := 8) ⟨6, rfl⟩ e))⟩
  have hq_odd : ∀ {r : ℕ}, n % 8 = r → (r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7) →
      4 * ((3 * n - 1) / 8 - n / 4) =
        if r = 1 then (n - 1) / 2 else if r = 3 then (n + 5) / 2
        else if r = 5 then (n - 5) / 2 else (n + 1) / 2 := fun h hr => by
    have hnq := edma h; set q := n / 8; clear_value q; clear * - hn hnq hr
    rcases hr with rfl|rfl|rfl|rfl <;>
      (norm_num only [Nat.reduceMod, if_true, if_false]; omega)
  have hq_ev : ∀ {r : ℕ}, n % 8 = r → (r = 2 ∨ r = 4 ∨ r = 6) →
      4 * ((3 * n - 1) / 8 - n / 4) + 2 * ((5 * n - 1) / 8 - 3 * n / 8 - 1) =
        if r = 4 then n - 4 else n - 2 := fun h hr => by
    have hnq := edma h; set q := n / 8; clear_value q; clear * - hn hnq hr
    rcases hr with rfl|rfl|rfl <;> (simp only [Nat.reduceEqDiff, if_true, if_false]; omega)
  have m8o : n % 8 = 0 ∨ (n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7) ∨
      (n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 6) := by have := m8c n; omega
  rcases m8o with h|ho|he
  · have h2 : n % 2 = 0 := mdvd (d := 2) ⟨4, rfl⟩ h
    have h4 : n % 4 = 0 := mdvd (d := 4) ⟨2, rfl⟩ h
    rw [if_neg (by omega : ¬ n % 2 = 1), hdg_eq h2]
    simp only [h4, h]; norm_num only [if_true, if_false, add_zero]
    have hnq : n = 8 * (n / 8) := by have := edma h; omega
    set q := n / 8; clear_value q
    have hq1 : 1 ≤ q := by clear * - hn hnq; omega
    have hbase : 4 * ((3 * n - 1) / 8 - n / 4 + (4 * q - 4) + (4 * q - 4)) +
        2 * ((5 * n - 1) / 8 - 3 * n / 8 - 1) = 5 * n - 40 := by clear * - hnq hq1; omega
    have hbase16 : 2 ≤ q → 4 * ((3 * n - 1) / 8 - n / 4 + (4 * q - 4 - 2) + (4 * q - 4)) +
        2 * ((5 * n - 1) / 8 - 3 * n / 8 - 1) = 5 * n - 40 - 8 := fun h2 => by
      clear * - hnq h2; omega
    by_cases h16 : n % 16 = 0
    · have hb := hbase16 (by have := emd h16; clear * - hn hnq this; omega)
      simp only [h16, ite_true]; clear * - hb; split_ifs <;> omega
    · simp only [h16, ite_false]; clear * - hbase; split_ifs <;> omega
  · rcases ho with h|h|h|h <;> (
      obtain ⟨n24, n48⟩ := no24 h (fun e => nomatch e)
      have h' := hq_odd h (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))
      rw [if_neg n24, if_neg n48, mdvd (d := 2) ⟨4, rfl⟩ h, h]
      norm_num only [Nat.reduceMod, if_true, if_false] at h' ⊢; exact h')
  · rcases he with h|h|h <;> (
      obtain ⟨n24, n48⟩ := no24 h (fun e => nomatch e)
      have h2 : n % 2 = 0 := mdvd (d := 2) ⟨4, rfl⟩ h
      have h' := hq_ev h (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr rfl))
      rw [if_neg (show ¬ n % 2 = 1 by rw [h2]; exact fun e => nomatch e), hdg_eq h2,
        if_neg n24, if_neg n48, mdvd (d := 4) ⟨2, rfl⟩ h]
      rw [h]; norm_num only [Nat.reduceMod, if_true, if_false] at h' ⊢; exact h')
private def s2Qs : List (ℕ × ℕ × ℕ × ℕ) :=
  [(5, 19, 14, 10), (19, 14, 10, 5), (14, 10, 5, 19), (10, 5, 19, 14),
   (10, 14, 13, 11), (14, 13, 11, 10), (13, 11, 10, 14), (11, 10, 14, 13)]
private def s2qB (q : ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.ble (q.1 + 1) 24 && Nat.ble (q.2.1 + 1) 24 && Nat.ble (q.2.2.1 + 1) 24 &&
    Nat.ble (q.2.2.2 + 1) 24 && !(q.2.2.1 == q.1 + 6) && !(q.1 == q.2.2.1 + 6)
private lemma s2Qi {q : ℕ × ℕ × ℕ × ℕ} (hq : q ∈ s2Qs) :
    q.1 < 24 ∧ q.2.1 < 24 ∧ q.2.2.1 < 24 ∧ q.2.2.2 < 24 ∧
      q.2.2.1 ≠ q.1 + 6 ∧ q.1 ≠ q.2.2.1 + 6 := by
  have hb : s2qB q = true := List.all_eq_true.mp (rfl : s2Qs.all s2qB = true) q hq
  simpa only [s2qB, Bool.and_eq_true, Bool.not_eq_true',
    Nat.ble_eq, Nat.succ_le_iff, beq_eq_false_iff_ne, and_assoc] using hb
private lemma nuc_q {n a b c : ℕ} (hn : 3 ≤ n) (h24 : n % 24 = 0)
    (hu : q09 n a b c) {t : ℕ × ℕ × ℕ × ℕ} (ht : t ∈ s2Qs)
    (e1 : a = t.1 * (n / 24)) (e3 : c = t.2.2.1 * (n / 24)) : False := by
  have hk : 0 < n / 24 := by omega
  have hm8 : n / 8 = 3 * (n / 24) := by omega
  have hi := s2Qi ht
  have p := hu.2.2.2.2.2.2.2; rw [hm8, e1, e3] at p; split_ifs at p with hlt
  · exact hi.2.2.2.2.1 (Nat.eq_of_mul_eq_mul_right hk (by rw [add_mul]; omega))
  · exact hi.2.2.2.2.2 (Nat.eq_of_mul_eq_mul_right hk (by rw [add_mul]; omega))
private lemma tvc_e {n u v w : ℕ} (h : q19 n u v w) :
    n % 8 = 0 ∧
    ((n / 8 < u ∧ u < 4 * (n / 8) ∧ u ≠ 2 * (n / 8) ∧ u ≠ 3 * (n / 8) ∧
        ((2 * u < 5 * (n / 8) ∧ v = 2 * u + 3 * (n / 8)) ∨
          (5 * (n / 8) ≤ 2 * u ∧ v = 2 * u - 5 * (n / 8))) ∧
        w = u + 3 * (n / 8)) ∨
     (4 * (n / 8) < u ∧ u < 5 * (n / 8) ∧ 2 * u ≠ 9 * (n / 8) ∧
        v = 2 * u - 5 * (n / 8) ∧ w = u - n / 8)) := by
  rcases h with ⟨h8, ⟨h1, h2, h3, h4, h5, h6⟩|h2⟩
  · refine ⟨h8, Or.inl ⟨h1, h2, h3, h4, ?_, h6⟩⟩
    by_cases hlt : 2 * u < 5 * (n / 8)
    · left; exact ⟨hlt, by rw [h5, Nat.mod_eq_of_lt (by omega)]⟩
    · right; refine ⟨by omega, ?_⟩
      rw [h5, show 2 * u + 3 * (n / 8) = (2 * u - 5 * (n / 8)) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact ⟨h8, Or.inr h2⟩
private lemma q31 {t : ℕ × ℕ × ℕ} (ht : t ∈ s1T) :
    0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 % 3 ≠ 0 ∧ t.2.1 % 3 = 0 ∧ t.2.2 % 3 ≠ 0 := by
  have h := s1Ti ht
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    by have := h.2.2.2.2.2.2.2.2.2.2.1; omega, h.2.2.2.2.2.2.2.2.2.2.2⟩
private def q44B (s : ℕ × ℕ × ℕ) : Bool := !(s.1 % 3 == 0) && !(s.2.2 % 3 == 0)
private lemma q44 {s : ℕ × ℕ × ℕ} (hs : s ∈ s2T) :
    s.1 % 3 ≠ 0 ∧ s.2.2 % 3 ≠ 0 := by
  have hb : q44B s = true := List.all_eq_true.mp (rfl : s2T.all q44B = true) s hs
  simpa only [q44B, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] using hb
private lemma qnl {n u v w z : ℕ} (hn : 3 ≤ n)
    (h1 : q43 n u v w) (h2 : Td n v w z) : False := by
  rcases h1 with ⟨h48, t, ht, rfl, rfl, rfl⟩
  obtain ⟨_, _, hp3, _, hm2, hm3⟩ := q31 ht
  set k := n / 48
  have hk : 0 < k := by omega
  have h8k : n / 8 = 6 * k := by omega
  have h24k : n / 24 = 2 * k := by omega
  rcases h2 with g|g|g|⟨_, s, hs, g1, _, _⟩|⟨_, s, hs, g1, _, _⟩
  · simp only [TrA] at g; have := Nat.mul_pos hp3 hk; omega
  · rcases tvc_e g with ⟨_, ⟨_, _, _, _, ⟨_, p⟩|⟨h5, p⟩, _⟩|⟨h1, _, _, p, _⟩⟩ <;>
      rw [h8k] at p
    · have : t.2.2 = 2 * t.2.1 + 18 :=
        Nat.eq_of_mul_eq_mul_right hk (by rw [add_mul, mul_assoc]; omega)
      omega
    · rw [h8k] at h5
      have : t.2.2 + 30 = 2 * t.2.1 :=
        Nat.eq_of_mul_eq_mul_right hk (by rw [add_mul, mul_assoc]; omega)
      omega
    · rw [h8k] at h1
      have : t.2.2 + 30 = 2 * t.2.1 :=
        Nat.eq_of_mul_eq_mul_right hk (by rw [add_mul, mul_assoc]; omega)
      omega
  · simp only [q09] at g
    have p := g.2.2.2.2.2.2.1; rw [h8k] at p; split_ifs at p with hp
    · have : t.2.2 = t.2.1 + 18 := Nat.eq_of_mul_eq_mul_right hk (by rw [add_mul]; omega); omega
    · have : t.2.2 + 6 = t.2.1 := Nat.eq_of_mul_eq_mul_right hk (by rw [add_mul]; omega); omega
  · rw [h24k] at g1
    have : t.2.1 = 2 * s.1 := Nat.eq_of_mul_eq_mul_right hk (by linarith)
    have := (q44 hs).1; omega
  · have : t.2.1 = s.1 := Nat.eq_of_mul_eq_mul_right hk g1
    have := (q31 hs).2.2.2.1; omega
private lemma qnr {n u v w z : ℕ} (hn : 3 ≤ n)
    (h1 : Td n u v w) (h2 : q43 n v w z) : False := by
  rcases h2 with ⟨h48, t, ht, hv, hw, _⟩
  obtain ⟨hp1, _, _, hm1, hm2, _⟩ := q31 ht
  set k := n / 48
  have hk : 0 < k := by omega
  have h8k : n / 8 = 6 * k := by omega
  have h24k : n / 24 = 2 * k := by omega
  rcases h1 with g|g|g|⟨_, s, hs, _, _, g2⟩|g
  · simp only [TrA] at g; have := Nat.mul_pos hp1 hk; omega
  · rcases tvc_e g with ⟨_, ⟨_, _, _, _, ⟨_, p⟩|⟨h5, p⟩, q⟩|⟨h1, _, _, p, q⟩⟩ <;>
      (rw [h8k, hv] at p; rw [h8k, hw] at q)
    · have : t.1 + 18 = 2 * t.2.1 :=
        Nat.eq_of_mul_eq_mul_right hk (by rw [add_mul, mul_assoc]; omega)
      omega
    · rw [h8k] at h5
      have : t.1 + 66 = 2 * t.2.1 :=
        Nat.eq_of_mul_eq_mul_right hk (by rw [add_mul, mul_assoc]; omega)
      omega
    · rw [h8k] at h1
      have : t.1 + 18 = 2 * t.2.1 :=
        Nat.eq_of_mul_eq_mul_right hk (by rw [add_mul, mul_assoc]; omega)
      omega
  · simp only [q09] at g
    have p := g.2.2.2.2.2.2.1; have q := g.2.2.2.2.2.2.2; rw [h8k, hv] at p; rw [h8k, hw] at q
    split_ifs at p with hp <;> split_ifs at q with hq
    · have : t.1 = t.2.1 + 6 := Nat.eq_of_mul_eq_mul_right hk (by rw [add_mul]; omega); omega
    · omega
    · have : t.1 + 18 = t.2.1 := Nat.eq_of_mul_eq_mul_right hk (by rw [add_mul]; omega); omega
    · have : t.1 = t.2.1 + 6 := Nat.eq_of_mul_eq_mul_right hk (by rw [add_mul]; omega); omega
  · rw [h24k] at g2
    have : t.2.1 = 2 * s.2.2 := Nat.eq_of_mul_eq_mul_right hk (by linarith)
    have := (q44 hs).2; omega
  · exact qnl hn g (Or.inr (Or.inr (Or.inr (Or.inr ⟨h48, t, ht, hv, hw, rfl⟩))))
private lemma iq4_i {n : ℕ} (hn : 3 ≤ n) (a b c d : ℕ) :
    (Td n a b c ∧ Td n b c d) ↔
      (q09 n a b c ∧ d = (if a < 5 * (n / 8) then a + n / 8 else a - 3 * (n / 8))) ∨
      (n % 24 = 0 ∧ ∃ q ∈ s2Qs,
        a = q.1 * (n / 24) ∧ b = q.2.1 * (n / 24) ∧
        c = q.2.2.1 * (n / 24) ∧ d = q.2.2.2 * (n / 24)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with f|f|f|⟨h24, t, ht, fa, fb, fc⟩|f
    · exfalso
      rcases h2 with g|g|g|⟨_, s, hs, g1, _⟩|g
      · simp only [TrA] at f g; omega
      · simp only [TrA] at f; obtain ⟨h8, gv⟩ := tvc_e g; clear g
        set m := n / 8; have hnm : n = 8 * m := emd h8; clear_value m; clear h8
        rcases gv with ⟨_, _, _, _, ⟨_, _⟩|⟨_, _⟩, _⟩|⟨_, _, _, _, _⟩ <;> omega
      · simp only [TrA, q09] at f g; omega
      · have := Nat.mul_pos (s2Ti hs).1 (by omega : 0 < n / 24)
        simp only [TrA] at f; omega
      · exact qnr hn (Or.inl f) g
    · have fv := tvc_e f
      rcases h2 with g|g|g|⟨h24, s, hs, g1, g2, g3⟩|g
      · exfalso; rcases fv with ⟨h8, fv⟩; set m := n / 8
        have hnm : n = 8 * m := emd h8; clear_value m; clear h8 f
        simp only [TrA] at g; omega
      · clear f; have gv := tvc_e g; clear g
        rcases fv with ⟨h8, fv⟩; rcases gv with ⟨_, gv⟩
        set m := n / 8; have hnm : n = 8 * m := emd h8; clear_value m; clear h8
        have m24 : m % 3 = 0 → ∃ u, n % 24 = 0 ∧ m = 3 * u ∧ n / 24 = u :=
          fun _ => ⟨n / 24, by omega, by omega, rfl⟩
        rcases fv with fv1|fv2 <;> rcases gv with gv1|gv2
        · rcases fv1.2.2.2.2.1 with p|p <;> rcases gv1.2.2.2.2.1 with q|q
          · exfalso; clear m24; omega
          · exfalso; clear m24; omega
          · obtain ⟨u, h24, hmu, hu⟩ := m24 (by clear m24; omega); clear m24; rw [hu]; clear hu
            obtain ⟨ea, eb, ec, ed⟩ :
              a = 10 * u ∧ b = 5 * u ∧ c = 19 * u ∧ d = 14 * u := by omega
            exact Or.inr ⟨h24, (10, 5, 19, 14),
              by simp only [s2Qs, List.mem_cons, true_or, or_true], ea, eb, ec, ed⟩
          · exfalso; clear m24; omega
        · exfalso; clear m24; omega
        · exfalso; clear m24; omega
        · obtain ⟨u, h24, hmu, hu⟩ := m24 (by clear m24; omega); clear m24; rw [hu]; clear hu
          obtain ⟨ea, eb, ec, ed⟩ :
            a = 14 * u ∧ b = 13 * u ∧ c = 11 * u ∧ d = 10 * u := by omega
          exact Or.inr ⟨h24, (14, 13, 11, 10),
            by simp only [s2Qs, List.mem_cons, true_or, or_true], ea, eb, ec, ed⟩
      · exfalso; clear f; rcases fv with ⟨h8, fv⟩; rcases g with ⟨_, g⟩; dsimp only at fv g
        set m := n / 8; have hnm : n = 8 * m := emd h8; clear_value m; clear h8
        obtain ⟨g1, g2, g3, g4, g5, gb, gc⟩ := g
        rcases fv with ⟨_, _, _, _, ⟨_, _⟩|⟨_, _⟩, _⟩|⟨_, _, _, _, _⟩ <;>
          (split_ifs at gb gc <;> omega)
      · right; refine ⟨h24, ?_⟩; clear f
        set u := n / 24; have hnu : n = 24 * u := emd h24
        have hm8 : n / 8 = 3 * u := by omega
        rw [hm8] at fv; clear_value u; clear h24 hm8
        have hfv : (3 * u < a ∧
            (b = 2 * a + 9 * u ∨ (15 * u ≤ 2 * a ∧ b + 15 * u = 2 * a)) ∧ c = a + 9 * u) ∨
            (12 * u < a ∧ a < 15 * u ∧ b + 15 * u = 2 * a ∧ c + 3 * u = a) := by
          clear * - hnu fv
          rcases fv with ⟨_, ⟨l0, _, _, _, ⟨_, p⟩|⟨h5, p⟩, q⟩|⟨l1, l2, _, p, q⟩⟩ <;> omega
        clear fv
        have hu : 0 < u := by clear * - hn hnu; omega
        rcases hfv with ⟨l0, p | ⟨_, p⟩, q⟩ | ⟨_, l2, p, q⟩
        · have he : s.1 + 9 = 2 * s.2.1 :=
            Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul, mul_assoc]; clear * - g1 g2 p q; omega)
          have h13 : Nat.ble 13 s.2.1 = true := Nat.ble_eq.mpr
            (Nat.lt_of_mul_lt_mul_right (a := u) (by clear * - l0 q g2; omega))
          have hb := List.all_eq_true.mp (rfl : s2T.all (fun s =>
            !(s.1 + 9 == 2 * s.2.1 && Nat.ble 13 s.2.1) ||
              (s.1 == 19 && s.2.1 == 14 && s.2.2 == 10)) = true) s hs
          simp only [he, h13, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
            Bool.and_eq_true, beq_iff_eq] at hb
          exact ⟨(5, 19, 14, 10), List.mem_cons_self,
            by have g2' := hb.1.2 ▸ g2; clear * - q g2'; omega,
            hb.1.1 ▸ g1, hb.1.2 ▸ g2, hb.2 ▸ g3⟩
        · have he : s.1 + 33 = 2 * s.2.1 :=
            Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul, mul_assoc]; clear * - g1 g2 p q; omega)
          have hb := List.all_eq_true.mp
            (rfl : s2T.all (fun s => !(s.1 + 33 == 2 * s.2.1)) = true) s hs
          rw [he, beq_self_eq_true] at hb; cases hb
        · have he : s.1 + 9 = 2 * s.2.1 :=
            Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul, mul_assoc]; clear * - g1 g2 p q; omega)
          have h12 : Nat.ble s.2.1 12 = true := Nat.ble_eq.mpr (Nat.le_of_lt
            (Nat.lt_of_mul_lt_mul_right (a := u) (by clear * - l2 q g2; omega)))
          have hb := List.all_eq_true.mp (rfl : s2T.all (fun s =>
            !(s.1 + 9 == 2 * s.2.1 && Nat.ble s.2.1 12) ||
              (s.1 == 11 && s.2.1 == 10 && s.2.2 == 14)) = true) s hs
          simp only [he, h12, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
            Bool.and_eq_true, beq_iff_eq] at hb
          exact ⟨(13, 11, 10, 14), by simp only [s2Qs, List.mem_cons, true_or, or_true],
            by have g2' := hb.1.2 ▸ g2; clear * - q g2'; omega,
            hb.1.1 ▸ g1, hb.1.2 ▸ g2, hb.2 ▸ g3⟩
      · exact (qnr hn (Or.inr (Or.inl f)) g).elim
    · left; refine ⟨f, ?_⟩
      rcases h2 with g|g|g|⟨h24, s, hs, g1, g2, _⟩|g
      · exfalso; rcases f with ⟨h8, f⟩; dsimp only at f; set m := n / 8
        have hnm : n = 8 * m := emd h8; clear_value m; clear h8
        simp only [TrA] at g; split_ifs at f <;> omega
      · exfalso; have gv := tvc_e g; clear g; rcases f with ⟨h8, f⟩
        rcases gv with ⟨_, gv⟩; dsimp only at f gv; set m := n / 8
        have hnm : n = 8 * m := emd h8; clear_value m; clear h8
        obtain ⟨f1, f2, f3, f4, f5, fb, fc⟩ := f
        rcases gv with ⟨_, _, _, _, ⟨_, _⟩|⟨_, _⟩, _⟩|⟨_, _, _, _, _⟩ <;>
          (split_ifs at fb fc <;> omega)
      · rcases f with ⟨h8, f⟩; rcases g with ⟨_, g⟩; dsimp only at f g ⊢
        set m := n / 8; have hnm : n = 8 * m := emd h8; clear_value m; clear h8
        obtain ⟨f1, f2, f3, f4, f5, fb, fc⟩ := f
        obtain ⟨g1, g2, g3, g4, g5, gb, gc⟩ := g
        clear * - f1 f2 f3 f4 f5 fb fc g1 g2 g3 g4 g5 gb gc
        split_ifs at fb fc <;> (subst fb fc; split_ifs at gb gc ⊢ <;> omega)
      · exfalso
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2, _⟩ := s2Ti hs
        have hu : 0 < n / 24 := dvp (Nat.zero_lt_of_lt hn) h24
        have hm8 : n / 8 = 3 * (n / 24) := by omega
        have p := f.2.2.2.2.2.2.1; have q := f.2.2.2.2.2.2.2; rw [hm8, g1] at p; rw [hm8, g2] at q
        split_ifs at p with hp <;> split_ifs at q with hq
        · exact e2 (Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul]; omega))
        · omega
        · exact e1 (Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul]; omega))
        · exact e2 (Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul]; omega))
      · exact (qnr hn (Or.inr (Or.inr (Or.inl f))) g).elim
    · right; refine ⟨h24, ?_⟩
      have h1' : Td n a b c := Or.inr (Or.inr (Or.inr (Or.inl ⟨h24, t, ht, fa, fb, fc⟩)))
      rcases h2 with g|g|g|⟨_, s, hs, g1, g2, g3⟩|g
      · exfalso; have := Nat.mul_pos (s2Ti ht).2.2.2.2.1 (by omega : 0 < n / 24)
        simp only [TrA] at g; omega
      · have gv := tvc_e g; clear g h1'
        set u := n / 24; have hnu : n = 24 * u := emd h24
        have hm8 : n / 8 = 3 * u := by omega
        rw [hm8] at gv; clear_value u; clear h24 hm8
        have hgv : (3 * u < b ∧ b < 12 * u ∧
            (c = 2 * b + 9 * u ∨ (15 * u ≤ 2 * b ∧ c + 15 * u = 2 * b)) ∧ d = b + 9 * u) ∨
            (12 * u < b ∧ b < 15 * u ∧ c + 15 * u = 2 * b ∧ d + 3 * u = b) := by
          clear * - hnu gv
          rcases gv with ⟨_, ⟨l0, l9, _, _, ⟨_, p⟩|⟨h5, p⟩, q⟩|⟨l1, l2, _, p, q⟩⟩ <;> omega
        clear gv
        have hu : 0 < u := by clear * - hn hnu; omega
        rcases hgv with ⟨_, l9, p | ⟨_, p⟩, q⟩ | ⟨l1, _, p, q⟩
        · have he : t.2.2 = 2 * t.2.1 + 9 :=
            Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul, mul_assoc]; clear * - fb fc p; omega)
          have hb := List.all_eq_true.mp
            (rfl : s2T.all (fun t => !(t.2.2 == 2 * t.2.1 + 9)) = true) t ht
          rw [he, beq_self_eq_true] at hb; cases hb
        · have he : t.2.2 + 15 = 2 * t.2.1 :=
            Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul, mul_assoc]; clear * - fb fc p; omega)
          have h12 : Nat.ble t.2.1 12 = true := Nat.ble_eq.mpr (Nat.le_of_lt
            (Nat.lt_of_mul_lt_mul_right (a := u) (by clear * - l9 fb; omega)))
          have hb := List.all_eq_true.mp (rfl : s2T.all (fun t =>
            !(t.2.2 + 15 == 2 * t.2.1 && Nat.ble t.2.1 12) ||
              (t.1 == 14 && t.2.1 == 10 && t.2.2 == 5)) = true) t ht
          simp only [he, h12, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
            Bool.and_eq_true, beq_iff_eq] at hb
          exact ⟨(14, 10, 5, 19), by simp only [s2Qs, List.mem_cons, true_or, or_true],
            hb.1.1 ▸ fa, hb.1.2 ▸ fb, hb.2 ▸ fc,
            by dsimp only; have e := hb.1.2; rw [e] at fb; clear * - q fb; omega⟩
        · have he : t.2.2 + 15 = 2 * t.2.1 :=
            Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul, mul_assoc]; clear * - fb fc p; omega)
          have h13 : Nat.ble 13 t.2.1 = true := Nat.ble_eq.mpr
            (Nat.lt_of_mul_lt_mul_right (a := u) (by clear * - l1 fb; omega))
          have hb := List.all_eq_true.mp (rfl : s2T.all (fun t =>
            !(t.2.2 + 15 == 2 * t.2.1 && Nat.ble 13 t.2.1) ||
              (t.1 == 10 && t.2.1 == 14 && t.2.2 == 13)) = true) t ht
          simp only [he, h13, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
            Bool.and_eq_true, beq_iff_eq] at hb
          exact ⟨(10, 14, 13, 11), by simp only [s2Qs, List.mem_cons, true_or, or_true],
            hb.1.1 ▸ fa, hb.1.2 ▸ fb, hb.2 ▸ fc,
            by dsimp only; have e := hb.1.2; rw [e] at fb; clear * - q fb; omega⟩
      · exfalso
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2⟩ := s2Ti ht
        have hu : 0 < n / 24 := dvp (Nat.zero_lt_of_lt hn) h24
        have hm8 : n / 8 = 3 * (n / 24) := by clear * - h24; omega
        have p := g.2.2.2.2.2.2.1; rw [hm8, fb, fc] at p; split_ifs at p with hp
        · exact e1 (Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul]; clear * - p; omega))
        · exact e2 (Nat.eq_of_mul_eq_mul_right hu (by rw [add_mul]; clear * - p hp; omega))
      · have hu : 0 < n / 24 := dvp (Nat.zero_lt_of_lt hn) h24
        have e1 : t.2.1 = s.1 := Nat.eq_of_mul_eq_mul_right hu (fb.symm.trans g1)
        have e2 : t.2.2 = s.2.1 := Nat.eq_of_mul_eq_mul_right hu (fc.symm.trans g2)
        have hok := List.all_eq_true.mp (List.all_eq_true.mp (rfl : s2T.all (fun t =>
          s2T.all (fun s => !(t.2.1 == s.1 && t.2.2 == s.2.1) ||
            (t.1 == 11 && t.2.1 == 10 && t.2.2 == 14 && s.2.2 == 13) ||
            (t.1 == 19 && t.2.1 == 14 && t.2.2 == 10 && s.2.2 == 5))) = true) t ht) s hs
        simp only [e1, e2, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
          Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
        rcases hok with ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ | ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩
        · exact ⟨(11, 10, 14, 13), by simp only [s2Qs, List.mem_cons, true_or, or_true],
            q1 ▸ fa, (e1.trans q2) ▸ fb, (e2.trans q3) ▸ fc, q4 ▸ g3⟩
        · exact ⟨(19, 14, 10, 5), by simp only [s2Qs, List.mem_cons, true_or, or_true],
            q1 ▸ fa, (e1.trans q2) ▸ fb, (e2.trans q3) ▸ fc, q4 ▸ g3⟩
      · exact (qnr hn h1' g).elim
    · exact (qnl hn f h2).elim
  · rintro (⟨hu, rfl⟩ | ⟨h24, q, hq, rfl, rfl, rfl, rfl⟩)
    · refine ⟨Or.inr (Or.inr (Or.inl hu)), Or.inr (Or.inr (Or.inl ?_))⟩
      obtain ⟨h8, a1, a2, a3, a4, a5, hb, hc⟩ := hu
      refine ⟨h8, ?_⟩; set m := n / 8; have hnm : n = 8 * m := emd h8
      clear_value m; clear h8
      split_ifs at hb <;>
        exact ⟨by omega, by omega, by omega, by omega, by omega,
          by split_ifs at hc ⊢ <;> omega, by split_ifs <;> omega⟩
    · simp only [s2Qs, List.mem_cons, List.not_mem_nil, or_false] at hq
      have h8 : n % 8 = 0 := mdvd (d := 8) ⟨3, rfl⟩ h24
      have mk_s2 : ∀ A B C, (A, B, C) ∈ s2T →
          Td n (A * (n / 24)) (B * (n / 24)) (C * (n / 24)) := fun A B C hm =>
        Or.inr (Or.inr (Or.inr (Or.inl ⟨h24, (A, B, C), hm, rfl, rfl, rfl⟩)))
      set u := n / 24; have hnu : n = 24 * u := emd h24
      have hm8 : n / 8 = 3 * u := (by omega); clear_value u
      have hu : 0 < u := by omega
      have ml : ∀ {x y : ℕ}, Nat.ble (x + 1) y = true → x * u < y * u :=
        fun h => Nat.mul_lt_mul_of_pos_right (Nat.ble_eq.mp h) hu
      have mn : ∀ {x y : ℕ}, (x == y) = false → x * u ≠ y * u :=
        fun h e => by rw [Nat.eq_of_mul_eq_mul_right hu e, beq_self_eq_true] at h; cases h
      have vc_5 : Td n (5 * u) (19 * u) (14 * u) := Or.inr (Or.inl ⟨h8, Or.inl <| by
        rw [hm8]; simp only [← mul_assoc]; exact ⟨ml rfl, ml rfl, mn rfl, mn rfl, by
          rw [show 2 * 5 * u + 3 * 3 * u = 19 * u by ring, hnu,
            Nat.mod_eq_of_lt (ml rfl)], by ring⟩⟩)
      have vc_10 : Td n (10 * u) (5 * u) (19 * u) := Or.inr (Or.inl ⟨h8, Or.inl <| by
        rw [hm8]; simp only [← mul_assoc]; exact ⟨ml rfl, ml rfl, mn rfl, mn rfl, by
          rw [show 2 * 10 * u + 3 * 3 * u = 5 * u + n by rw [hnu]; ring,
            Nat.add_mod_right, hnu, Nat.mod_eq_of_lt (ml rfl)], by ring⟩⟩)
      have vc_14 : Td n (14 * u) (13 * u) (11 * u) := Or.inr (Or.inl ⟨h8, Or.inr <| by
        rw [hm8]; simp only [← mul_assoc]
        exact ⟨ml rfl, ml rfl, mn rfl, by omega, by omega⟩⟩)
      have vc_13 : Td n (13 * u) (11 * u) (10 * u) := Or.inr (Or.inl ⟨h8, Or.inr <| by
        rw [hm8]; simp only [← mul_assoc]
        exact ⟨ml rfl, ml rfl, mn rfl, by omega, by omega⟩⟩)
      clear ml mn
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨vc_5, mk_s2 19 14 10 (by
          simp only [s2T, List.mem_cons, true_or, or_true])⟩
      · exact ⟨mk_s2 19 14 10 (by
          simp only [s2T, List.mem_cons, true_or, or_true]), mk_s2 14 10 5 (by
          simp only [s2T, List.mem_cons, true_or, or_true])⟩
      · exact ⟨mk_s2 14 10 5 (by
          simp only [s2T, List.mem_cons, true_or, or_true]), vc_10⟩
      · exact ⟨vc_10, vc_5⟩
      · exact ⟨mk_s2 10 14 13 (by
          simp only [s2T, List.mem_cons, true_or, or_true]), vc_14⟩
      · exact ⟨vc_14, vc_13⟩
      · exact ⟨vc_13, mk_s2 11 10 14 (by
          simp only [s2T, List.mem_cons, true_or, or_true])⟩
      · exact ⟨mk_s2 11 10 14 (by
          simp only [s2T, List.mem_cons, true_or, or_true]), mk_s2 10 14 13 (by
          simp only [s2T, List.mem_cons, true_or, or_true])⟩
open scoped Classical in
private lemma cQ4 {n : ℕ} (hn : 3 ≤ n) :
    (((Finset.range n ×ˢ Finset.range n) ×ˢ (Finset.range n ×ˢ Finset.range n)).filter
      fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
        Td n q.1.1 q.1.2 q.2.1 ∧ Td n q.1.2 q.2.1 q.2.2).card =
      (if n % 8 = 0 then n / 2 - 4 + (if n % 24 = 0 then 8 else 0) else 0) := by
  let Q4 : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((Finset.range n ×ˢ Finset.range n) ×ˢ (Finset.range n ×ˢ Finset.range n)).filter
      fun q => Td n q.1.1 q.1.2 q.2.1 ∧ Td n q.1.2 q.2.1 q.2.2
  have hQ4 := iq4_i hn
  change Q4.card = _
  by_cases h8 : n % 8 = 0
  · rw [if_pos h8]
    set m := n / 8; have hnm : n = 8 * m := emd h8
    let Quc := Q4.filter fun q => q09 n q.1.1 q.1.2 q.2.1
    have hc1 : Quc.card = n / 2 - 4 := by
      let Auc := ((Finset.Ioo (2 * m) (6 * m)).erase (3 * m) |>.erase (4 * m)).erase (5 * m)
      have hAc : Auc.card = n / 2 - 4 := by
        have hd2 : n / 2 = 4 * m := by omega
        clear_value m; clear h8 hQ4
        rw [hd2]; simpa only [Nat.reduceAdd] using cer3 (k := 2) (m := m) (by omega)
      rw [← hAc]; refine Finset.card_bij (fun q _ => q.1.1)
        (fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ h => by
          rcases (Finset.mem_filter.mp h).2 with ⟨_, hu⟩; dsimp only at hu
          clear_value m; clear h8 hQ4
          simp only [Auc, Finset.mem_erase, Finset.mem_Ioo]; omega)
        (fun ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ h1 ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ h2 he => by
          dsimp only at he; subst he
          have u1 := (Finset.mem_filter.mp h1).2; have u2 := (Finset.mem_filter.mp h2).2
          have nd : ∀ b c d, Td n a₁ b c ∧ Td n b c d →
              q09 n a₁ b c → d = if a₁ < 5 * m then a₁ + m else a₁ - 3 * m :=
            fun b c d hq u => ((hQ4 _ _ _ _).mp hq).elim And.right
              fun ⟨h24, t, ht, e1, _, e3, _⟩ => (nuc_q hn h24 u ht e1 e3).elim
          have d12 := (nd b₁ c₁ d₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 u1).trans
            (nd b₂ c₂ d₂ (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 u2).symm
          exact Prod.ext (Prod.ext rfl (u1.2.2.2.2.2.2.1.trans u2.2.2.2.2.2.2.1.symm))
            (Prod.ext (u1.2.2.2.2.2.2.2.trans u2.2.2.2.2.2.2.2.symm) d12))
        (fun a ha => by
          simp only [Auc, Finset.mem_erase, Finset.mem_Ioo] at ha
          let b := if a < 3 * m then a + 3 * m else a - m
          let c := if a < 4 * m then a + 2 * m else a - 2 * m
          let d := if a < 5 * m then a + m else a - 3 * m
          have hu : q09 n a b c := by
            have hm : n / 8 = m := rfl
            exact ⟨h8, by rw [hm]; clear_value m; omega, by rw [hm]; clear_value m; omega,
              by rw [hm]; clear_value m; omega, by rw [hm]; clear_value m; omega,
              by rw [hm]; clear_value m; omega, rfl, rfl⟩
          have hr : ((a, b), (c, d)) ∈ (Finset.range n ×ˢ Finset.range n) ×ˢ
              (Finset.range n ×ˢ Finset.range n) := by
            simp only [Finset.mem_product, Finset.mem_range, b, c, d]
            clear_value m; clear h8 hQ4 hu
            exact ⟨⟨by omega, by split_ifs <;> omega⟩,
              by split_ifs <;> omega, by split_ifs <;> omega⟩
          exact ⟨((a, b), (c, d)), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hr, (hQ4 a b c d).mpr (Or.inl ⟨hu, rfl⟩)⟩, hu⟩, rfl⟩)
    split_ifs with h24
    · set u := n / 24
      let Qs2 := Q4.filter fun q => ∃ t ∈ s2Qs,
        q.1.1 = t.1 * u ∧ q.1.2 = t.2.1 * u ∧ q.2.1 = t.2.2.1 * u ∧ q.2.2 = t.2.2.2 * u
      have hun : Q4 = Quc ∪ Qs2 := by
        ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        simp only [Quc, Qs2, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => ((hQ4 a b c d).mp (Finset.mem_filter.mp h).2).imp
            (fun g => ⟨h, g.1⟩) (fun g => ⟨h, g.2⟩),
          fun h => h.elim And.left And.left⟩
      have hdj : Disjoint Quc Qs2 := Finset.disjoint_left.mpr fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ h1 h2 => by
        obtain ⟨t, ht, e1, _, e3, _⟩ := (Finset.mem_filter.mp h2).2
        exact nuc_q hn h24 (Finset.mem_filter.mp h1).2 ht e1 e3
      have hc2 : Qs2.card = 8 := by
        have huN : 0 < u := by omega
        have hn' : n = 24 * u := by omega
        let L := s2Qs.toFinset
        have hLc : L.card = 8 :=
          (List.toFinset_card_of_nodup (List.Nodup.of_map
            (fun t : ℕ × ℕ × ℕ × ℕ => 24 * t.1 + t.2.1)
            (ndB_ok rfl))).trans rfl
        rw [← hLc]
        refine (Finset.card_bij (fun t _ => ((t.1 * u, t.2.1 * u), (t.2.2.1 * u, t.2.2.2 * u)))
          (fun t ht => by
            have hm := List.mem_toFinset.mp ht
            obtain ⟨l1, l2, l3, l4, _⟩ := s2Qi hm
            have hbd : t.1 * u < n ∧ t.2.1 * u < n ∧ t.2.2.1 * u < n ∧ t.2.2.2 * u < n :=
              ⟨hn' ▸ Nat.mul_lt_mul_of_pos_right l1 huN, hn' ▸ Nat.mul_lt_mul_of_pos_right l2 huN,
               hn' ▸ Nat.mul_lt_mul_of_pos_right l3 huN, hn' ▸ Nat.mul_lt_mul_of_pos_right l4 huN⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨by simp [hbd], (hQ4 _ _ _ _).mpr (Or.inr ⟨h24, t, hm, rfl, rfl, rfl, rfl⟩)⟩,
              t, hm, rfl, rfl, rfl, rfl⟩)
          (fun ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ he => by
            simp only [Prod.mk.injEq] at he ⊢
            exact ⟨Nat.eq_of_mul_eq_mul_right huN he.1.1, Nat.eq_of_mul_eq_mul_right huN he.1.2,
              Nat.eq_of_mul_eq_mul_right huN he.2.1, Nat.eq_of_mul_eq_mul_right huN he.2.2⟩)
          (fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ h => by
            obtain ⟨t, ht, e1, e2, e3, e4⟩ := (Finset.mem_filter.mp h).2
            exact ⟨t, List.mem_toFinset.mpr ht,
              Prod.ext (Prod.ext e1.symm e2.symm) (Prod.ext e3.symm e4.symm)⟩)).symm
      rw [hun, Finset.card_union_of_disjoint hdj, hc1, hc2]
    · have : Q4 = Quc := by
        ext ⟨⟨a, b⟩, ⟨c, d⟩⟩; simp only [Quc, Finset.mem_filter]
        exact ⟨fun h => ⟨h, (((hQ4 a b c d).mp (Finset.mem_filter.mp h).2).resolve_right
          fun g => h24 g.1).1⟩, And.left⟩
      rw [this, hc1, add_zero]
  · rw [if_neg h8, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _; rw [hQ4]
    rintro (⟨hu, _⟩ | ⟨h24, _⟩); exacts [h8 hu.1, h8 (mdvd (by omega) h24)]
open scoped Classical in
private lemma c4e {n : ℕ} (hn : 3 ≤ n) :
    crossingMultCount n 4 =
      if n % 8 = 0 then n / 2 - 4 + (if n % 24 = 0 then 8 else 0) else 0 := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  rw [q21 hpos]
  let Q4 : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((Finset.range n ×ˢ Finset.range n) ×ˢ (Finset.range n ×ˢ Finset.range n)).filter
      fun q => Td n q.1.1 q.1.2 q.2.1 ∧ Td n q.1.2 q.2.1 q.2.2
  have hbij_Q4 : ((vF n hpos).filter fun z => mult n z = 4).card = Q4.card := by
    apply le_antisymm
    · have hex_q : ∀ z ∈ (vF n hpos).filter (fun z => mult n z = 4),
          ∃ k : Fin 4 → Fin n, (∀ j, (j, k j) ∈ cP n ∧
            z ∈ trace j (k j) \ Set.range source) ∧
            (((k 0).val, (k 1).val), ((k 2).val, (k 3).val)) ∈ Q4 := by
        intro z hz
        have hm4 : mult n z = 4 := (Finset.mem_filter.mp hz).2
        let Sz := (cP n).filter fun p => z ∈ trace p.1 p.2 \ Set.range source
        have hinj : Set.InjOn Prod.fst (Sz : Set (Fin 4 × Fin n)) := fun p hp q hq he => by
          by_contra hne
          exact ctsi hpos (Finset.mem_filter.mp hp).1
            (Finset.mem_filter.mp hq).1 hne (Finset.mem_filter.mp hp).2
            (Finset.mem_filter.mp hq).2 he
        have himg : Sz.image Prod.fst = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_image_of_injOn hinj, Finset.card_fin]; exact hm4.ge)
        have hall : ∀ j : Fin 4, ∃ kj : Fin n, (j, kj) ∈ Sz := fun j => by
          obtain ⟨⟨j', kj⟩, hmem, rfl⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ j)
          exact ⟨kj, hmem⟩
        choose k hk using hall
        have hk' : ∀ j, (j, k j) ∈ cP n ∧ z ∈ trace j (k j) \ Set.range source :=
          fun j => Finset.mem_filter.mp (hk j)
        have hc : ∀ j, Cp n (j, k j) := fun j => (Finset.mem_filter.mp (hk' j).1).2
        have h2k2 : 2 * (k 2).val ≠ n := fun h => (hc 2).1 ⟨h, by norm_num⟩
        have h2k3 : 2 * (k 3).val ≠ n := fun h => (hc 3).1 ⟨h, by norm_num⟩
        have ht012 : TM012 n (k 0) (k 1) (k 2) :=
          ⟨hc 0, hc 1, hc 2, z, (hk' 0).2, (hk' 1).2, (hk' 2).2⟩
        have ht123 : TM012 n (k 1) (k 2) (k 3) := by
          have hz' : z = Complex.I * (-Complex.I * z) := by
            rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
          have r1 := (hk' 1).2; have r2 := (hk' 2).2; have r3 := (hk' 3).2
          change z ∈ trace (rt 0) (k 1) \ _ at r1
          change z ∈ trace (rt 1) (k 2) \ _ at r2
          change z ∈ trace (rt 2) (k 3) \ _ at r3
          rw [hz', tdsr hpos] at r1 r2 r3
          exact ⟨⟨fun h => Bool.false_ne_true (Nat.ble_eq.mpr h.2), (hc 1).2⟩,
            ⟨fun h => Bool.false_ne_true (Nat.ble_eq.mpr h.2), (hc 2).2⟩,
            ⟨fun ⟨h, _⟩ => h2k3 h, (hc 3).2⟩, -Complex.I * z, r1, r2, r3⟩
        have hnd2 : Td n (k 1).val (k 2).val (k 3).val :=
          ((q13 hn _ _ _).mp ht123).resolve_left fun hd => h2k2 hd.1
        have h2k1 : 2 * (k 1).val ≠ n := (tnh hn hnd2).2.2.2.1
        have hnd1 : Td n (k 0).val (k 1).val (k 2).val :=
          ((q13 hn _ _ _).mp ht012).resolve_left fun hd => h2k1 hd.1
        refine ⟨k, hk', Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (k 0).isLt,
            Finset.mem_range.mpr (k 1).isLt⟩,
           Finset.mem_product.mpr ⟨Finset.mem_range.mpr (k 2).isLt,
            Finset.mem_range.mpr (k 3).isLt⟩⟩, hnd1, hnd2⟩⟩
      choose kf hkf using fun z hz => hex_q z hz
      refine Finset.card_le_card_of_injOn
        (fun z => if hz : z ∈ (vF n hpos).filter (fun z => mult n z = 4) then
          (((kf z hz 0).val, (kf z hz 1).val), ((kf z hz 2).val, (kf z hz 3).val)) else ((0, 0),
            (0, 0)))
        (fun z hz => by
          have hz' : z ∈ (vF n hpos).filter (fun z => mult n z = 4) := Finset.mem_coe.mp hz
          change (if hz : z ∈ (vF n hpos).filter (fun z => mult n z = 4) then
            (((kf z hz 0).val, (kf z hz 1).val), ((kf z hz 2).val, (kf z hz 3).val))
            else ((0, 0), (0, 0))) ∈ (Q4 : Set _)
          rw [dif_pos hz']; exact Finset.mem_coe.mpr (hkf z hz').2)
        (fun z₁ hz₁ z₂ hz₂ heq => by
          dsimp only at heq; rw [Finset.mem_coe] at hz₁ hz₂; rw [dif_pos hz₁, dif_pos hz₂] at heq
          simp only [Prod.mk.injEq] at heq
          have hk0 : kf z₁ hz₁ 0 = kf z₂ hz₂ 0 := Fin.ext heq.1.1
          have hk1 : kf z₁ hz₁ 1 = kf z₂ hz₂ 1 := Fin.ext heq.1.2
          have p0 := (hkf z₁ hz₁).1 0; have p1 := (hkf z₁ hz₁).1 1
          have q0 := (hkf z₂ hz₂).1 0; have q1 := (hkf z₂ hz₂).1 1
          rw [← hk0] at q0; rw [← hk1] at q1
          have hnp := coinp hpos p0.1 p1.1 (by intro h; cases h) p0.2 p1.2
          have a0 := (Set.ext_iff.mp (tds hpos 0 _) z₁).mp p0.2
          have a1 := (Set.ext_iff.mp (tds hpos 1 _) z₁).mp p1.2
          have b0 := (Set.ext_iff.mp (tds hpos 0 _) z₂).mp q0.2
          have b1 := (Set.ext_iff.mp (tds hpos 1 _) z₂).mp q1.2
          rcases a0 with ⟨t₁, _, ea0⟩; rcases a1 with ⟨s₁, _, ea1⟩
          rcases b0 with ⟨t₂, _, eb0⟩; rcases b1 with ⟨s₂, _, eb1⟩
          dsimp only at ea0 ea1 eb0 eb1
          rw [← ea0, ← eb0, (liu hnp (ea0.trans ea1.symm) (eb0.trans eb1.symm)).1])
    · have hex_z : ∀ (q : (ℕ × ℕ) × (ℕ × ℕ)) (hq : q ∈ Q4),
          ∃ z ∈ (vF n hpos).filter (fun z => mult n z = 4),
          z ∈ trace 0 ⟨q.1.1,
            (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp hq).1).1).1)⟩ \
            Set.range source ∧
          z ∈ trace 1 ⟨q.1.2,
            (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp hq).1).1).2)⟩ \
            Set.range source ∧
          z ∈ trace 2 ⟨q.2.1,
            (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp hq).1).2).1)⟩ \
            Set.range source ∧
          z ∈ trace 3 ⟨q.2.2,
            (Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp hq).1).2).2)⟩ \
            Set.range source := by
        intro q hq
        obtain ⟨hnd1, hnd2⟩ := (Finset.mem_filter.mp hq).2
        have b1 := tnh hn hnd1
        have b2 := tnh hn hnd2
        let k₀ : Fin n := ⟨q.1.1, b1.1⟩
        let k₁ : Fin n := ⟨q.1.2, b1.2.1⟩
        let k₂ : Fin n := ⟨q.2.1, b1.2.2.1⟩
        let k₃ : Fin n := ⟨q.2.2, b2.2.2.1⟩
        obtain ⟨hc0, hc1, hc2, z, hz0, hz1, hz2⟩ :=
          (q13 hn k₀ k₁ k₂).mpr (Or.inr hnd1)
        obtain ⟨_, _, hc3', w, hw0, hw1, hw2⟩ :=
          (q13 hn k₁ k₂ k₃).mpr (Or.inr hnd2)
        have hiw1 : Complex.I * w ∈ trace 1 k₁ \ Set.range source :=
          (tdsr hpos 0 k₁ w).mpr hw0
        have hiw2 : Complex.I * w ∈ trace 2 k₂ \ Set.range source :=
          (tdsr hpos 1 k₂ w).mpr hw1
        have hiw3 : Complex.I * w ∈ trace 3 k₃ \ Set.range source :=
          (tdsr hpos 2 k₃ w).mpr hw2
        have hzeq : z = Complex.I * w := by
          have p1 : ((1 : Fin 4), k₁) ∈ cP n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩
          have p2 : ((2 : Fin 4), k₂) ∈ cP n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩
          have hnp := coinp hpos p1 p2 (fun h => by cases h) hz1 hz2
          rcases (Set.ext_iff.mp (tds hpos 1 k₁) z).mp hz1 with ⟨t₁, _, he₁⟩
          rcases (Set.ext_iff.mp (tds hpos 2 k₂) z).mp hz2 with ⟨s₁, _, hf₁⟩
          rcases (Set.ext_iff.mp (tds hpos 1 k₁) _).mp hiw1 with ⟨t₂, _, he₂⟩
          rcases (Set.ext_iff.mp (tds hpos 2 k₂) _).mp hiw2 with ⟨s₂, _, hf₂⟩
          dsimp only at he₁ hf₁ he₂ hf₂
          rw [← he₁, ← he₂, (liu hnp (he₁.trans hf₁.symm) (he₂.trans hf₂.symm)).1]
        have hz3 : z ∈ trace 3 k₃ \ Set.range source := hzeq ▸ hiw3
        have hc3 : Cp n (3, k₃) := ⟨fun h => b2.2.2.2.2.2 h.1, hc3'.2⟩
        have hzv : z ∈ vF n hpos :=
          (Set.Finite.mem_toFinset (q04 n hpos)).mpr
          ((m_nsv hpos z).mpr
            ⟨(0, k₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩,
             (1, k₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩,
             fun h => Fin.zero_ne_one (congr_arg Prod.fst h), hz0, hz1⟩)
        have hsub4 : ({(0, k₀), (1, k₁), (2, k₂), (3, k₃)} : Finset (Fin 4 × Fin n)) ⊆
            (cP n).filter fun p => z ∈ trace p.1 p.2 \ Set.range source := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl|rfl|rfl|rfl <;>
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩, ‹_›⟩
        have hge4 : 4 ≤ mult n z := by
          have hc4 : ({(0, k₀), (1, k₁), (2, k₂), (3, k₃)} : Finset (Fin 4 × Fin n)).card = 4 := by
            simp
          exact hc4 ▸ Finset.card_le_card hsub4
        have hm4 : mult n z = 4 := by
          rcases m234 hpos hzv with h|h|h <;> omega
        exact ⟨z, Finset.mem_filter.mpr ⟨hzv, hm4⟩, hz0, hz1, hz2, hz3⟩
      choose zf hzf using fun q hq => hex_z q hq
      refine Finset.card_le_card_of_injOn
        (fun q => if hq : q ∈ Q4 then zf q hq else 0)
        (fun q hq => by
          have hq' : q ∈ Q4 := Finset.mem_coe.mp hq
          change (if h : q ∈ Q4 then zf q h else 0) ∈ (_ : Set ℂ)
          rw [dif_pos hq']; exact Finset.mem_coe.mpr (hzf q hq').1)
        (fun q₁ hq₁ q₂ hq₂ heq => by
          dsimp only at heq; rw [Finset.mem_coe] at hq₁ hq₂; rw [dif_pos hq₁, dif_pos hq₂] at heq
          have eq_j : ∀ (j : Fin 4) (ka kb : Fin n),
              Cp n (j, ka) → Cp n (j, kb) →
              zf q₁ hq₁ ∈ trace j ka \ Set.range source →
              zf q₁ hq₁ ∈ trace j kb \ Set.range source → ka.val = kb.val := by
            intro j ka kb ca cb za zb
            by_contra hne
            exact ctsi hpos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ca⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, cb⟩)
              (fun h => hne (by cases h; rfl)) za zb rfl
          have cp : ∀ (j : Fin 4) (k : Fin n), 2 * k.val ≠ n → 8 * k.val ≠ 5 * n →
              Cp n (j, k) := fun j k h2 h5 => ⟨fun h => h2 h.1, h5⟩
          have no5 : ∀ {a b c}, Td n a b c →
              8 * a ≠ 5 * n ∧ 8 * b ≠ 5 * n ∧ 8 * c ≠ 5 * n := fun h => by
            have bn := tnh hn h
            obtain ⟨c0, c1, c2, _⟩ := (q13 hn ⟨_, bn.1⟩ ⟨_, bn.2.1⟩
              ⟨_, bn.2.2.1⟩).mpr (Or.inr h)
            exact ⟨c0.2, c1.2, c2.2⟩
          obtain ⟨d1a, d1b⟩ := (Finset.mem_filter.mp hq₁).2
          obtain ⟨d2a, d2b⟩ := (Finset.mem_filter.mp hq₂).2
          have n1a := tnh hn d1a; have n1b := tnh hn d1b
          have n2a := tnh hn d2a; have n2b := tnh hn d2b
          have f1a := no5 d1a; have f1b := no5 d1b; have f2a := no5 d2a; have f2b := no5 d2b
          obtain ⟨_, u0, u1, u2, u3⟩ := hzf q₁ hq₁
          obtain ⟨_, v0, v1, v2, v3⟩ := hzf q₂ hq₂
          rw [← heq] at v0 v1 v2 v3; exact Prod.ext
            (Prod.ext
              (eq_j 0 _ _ (cp 0 _ n1a.2.2.2.1 f1a.1) (cp 0 _ n2a.2.2.2.1 f2a.1) u0 v0)
              (eq_j 1 _ _ (cp 1 _ n1a.2.2.2.2.1 f1a.2.1) (cp 1 _ n2a.2.2.2.2.1 f2a.2.1) u1 v1))
            (Prod.ext
              (eq_j 2 _ _ (cp 2 _ n1a.2.2.2.2.2 f1a.2.2) (cp 2 _ n2a.2.2.2.2.2 f2a.2.2) u2 v2)
              (eq_j 3 _ _ (cp 3 _ n1b.2.2.2.2.2 f1b.2.2) (cp 3 _ n2b.2.2.2.2.2 f2b.2.2) u3 v3)))
  rw [hbij_Q4]
  clear hbij_Q4; exact cQ4 hn

/-! ## Section 5. Main theorems: exact edge, vertex, region, and multiplicity formulas for all
`n ≥ 3` -/

/-- Exact number of unbounded ray edges (outer clipping polygon sides) for every `n ≥ 3`:
`4 n` if `n` is odd, `4 n - 4` if `n` is even and `8 ∤ n`, and `4 n - 12` if `8 ∣ n`. -/
public theorem unboundedEdgeCount_eq (n : ℕ) (hn : 3 ≤ n) :
    unboundedEdgeCount n =
      if n % 2 = 1 then 4 * n else if n % 8 = 0 then 4 * n - 12 else 4 * n - 4 := by
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  rw [(ev_dc hpos).2.1, (ccu hpos).2]
private lemma q34 {n : ℕ} (hn : 3 ≤ n) :
    ((cP n).card : ℤ) =
      (if n % 2 = 1 then 4 * (n : ℤ) else if n % 8 = 0 then 4 * (n : ℤ) - 6 else 4 * (n : ℤ) - 2) ∧
    ((uP n).card : ℤ) =
      (if n % 2 = 1 then 4 * (n : ℤ)
       else if n % 8 = 0 then 4 * (n : ℤ) - 12 else 4 * (n : ℤ) - 4) ∧
    2 * (crossingMultCount n 4 : ℤ) =
      (if n % 8 = 0 then (n : ℤ) - 8 + (if n % 24 = 0 then 16 else 0) else 0) ∧
    2 * (tC n : ℤ) =
      (if n % 8 = 1 then (n : ℤ) - 1
       else if n % 8 = 3 then (n : ℤ) + 5
       else if n % 8 = 5 then (n : ℤ) - 5
       else if n % 8 = 7 then (n : ℤ) + 1
       else if n % 4 = 2 then 2 * n - 4
       else if n % 8 = 4 then 2 * n - 8
       else 10 * n - 80 - (if n % 16 = 0 then 16 else 0) +
         (if n % 24 = 0 then 64 else 0) + (if n % 48 = 0 then 128 else 0)) := by
  obtain ⟨hM, hE⟩ := ccu (Nat.zero_lt_of_lt hn)
  refine ⟨by rw [hM]; by_cases u : n % 2 = 1
             · simp only [u, ite_true, Nat.cast_mul, Nat.cast_ofNat]
             · rw [if_neg u, if_neg u]; by_cases v : n % 8 = 0
               · have he := edma v; rw [if_pos v, if_pos v]; clear * - hn he; omega
               · rw [if_neg v, if_neg v]; clear * - hn; omega,
    by rw [hE]; by_cases u : n % 2 = 1
       · simp only [u, ite_true, Nat.cast_mul, Nat.cast_ofNat]
       · rw [if_neg u, if_neg u]; by_cases v : n % 8 = 0
         · have he := edma v; rw [if_pos v, if_pos v]; clear * - hn he; omega
         · rw [if_neg v, if_neg v]; clear * - hn; omega,
    by rw [c4e hn]; clear hM hE; split_ifs with u v
       · have he := edma u; clear * - hn he; omega
       · have he := edma u; clear * - hn he; omega
       · rfl,
    by rw [q25 hn]; clear hM hE
       by_cases h16 : n % 16 = 0
       · have h8 : n % 8 = 0 := mdvd (d := 8) ⟨2, rfl⟩ h16
         have h4 : n % 4 = 0 := mdvd (d := 4) ⟨4, rfl⟩ h16
         have he := edma h16
         by_cases h24 : n % 24 = 0 <;> by_cases h48 : n % 48 = 0 <;>
           (simp only [h16, h8, h4, h24, h48, Nat.reduceEqDiff, ite_true, ite_false]
            clear * - hn he; omega)
       · simp only [if_neg h16]; split_ifs with h1 h3 h5 h7 h42 h84
         · have he := edma h1; clear * - hn he; omega
         · have he := edma h3; clear * - hn he; omega
         · have he := edma h5; clear * - hn he; omega
         · have he := edma h7; clear * - hn he; omega
         · clear * - hn h42; omega
         · clear * - hn h84; omega
         all_goals
           have h8 : n % 8 = 0 := by have hm := m8c n; clear * - hm h1 h3 h5 h7 h42 h84; omega
           have he := edma h8; clear * - hn he; omega⟩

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
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  have hdc := dci hpos
  have hv4 := c4e hn
  have ht3 := q25 hn
  have hv3 : crossingMultCount n 3 =
      (if n % 8 = 1 then (n - 1) / 2
       else if n % 8 = 3 then (n + 5) / 2
       else if n % 8 = 5 then (n - 5) / 2
       else if n % 8 = 7 then (n + 1) / 2
       else if n % 4 = 2 then n - 2
       else if n % 8 = 4 then n - 4
       else 3 * n - 24 - (if n % 16 = 0 then 8 else 0) + (if n % 48 = 0 then 64 else 0)) := by
    have h34 := hdc.2.2.1; rw [ht3, hv4] at h34; clear hdc ht3 hv4
    rcases m8c n with h|h|h|h|h|h|h|h
    · have h4 : n % 4 = 0 := mdvd (d := 4) ⟨2, rfl⟩ h
      set q := n / 8; set v := crossingMultCount n 3; clear_value v
      have hnq : n = 8 * q := by have := edma h; rwa [add_zero] at this
      simp only [h4, h, Nat.reduceEqDiff, ite_true, ite_false] at h34 ⊢
      rw [dlin (q := 4 * q) (r := 0) (Nat.ble_eq.mp rfl) (Nat.ble_eq.mp rfl)
        (by rw [hnq]; ring)] at h34
      set b16 := if n % 16 = 0 then 8 else 0
      set b24 := if n % 24 = 0 then 8 else 0
      set b48 := if n % 48 = 0 then 64 else 0
      have e24 : (if n % 24 = 0 then 32 else 0) = 4 * b24 := by dsimp only [b24]; split_ifs <;> rfl
      have h16b : b16 ≤ 8 * q - 8 := by
        dsimp only [b16]; split_ifs with g
        · have := edma g; clear * - this hnq hpos; omega
        · clear * - hnq hn; omega
      rw [e24] at h34; clear * - h34 h16b hnq hn; omega
    all_goals
      simp only [mdvd (d := 4) ⟨2, rfl⟩ h, h, Nat.reduceMod] at h34 ⊢
      norm_num only [if_true, if_false] at h34 ⊢
      linarith
  refine ⟨hv4, hv3, ?_⟩
  have hI2 := pc2_e hn
  obtain ⟨_, _, hV4z, hT3z⟩ := q34 hn
  have h2v2 : 2 * (crossingMultCount n 2 : ℤ) =
      2 * (pC n : ℤ) - 3 * (2 * (tC n : ℤ)) +
        6 * (2 * (crossingMultCount n 4 : ℤ)) := by
    have e1 : (pC n : ℤ) = crossingMultCount n 2 + 3 * crossingMultCount n 3 +
        6 * crossingMultCount n 4 := by exact_mod_cast hdc.2.2.2.1
    have e2 : (tC n : ℤ) = crossingMultCount n 3 +
        4 * crossingMultCount n 4 := by exact_mod_cast hdc.2.2.1
    linarith
  rw [h2v2, hI2, hT3z, hV4z]; clear hpos hdc hv4 ht3 hv3 hI2 hV4z hT3z h2v2; dsimp only
  rcases m48p n with h7|h8
  · rcases h7 with h|h|h|h|h|h|h <;> (
      rw [mdvd (d := 4) ⟨2, rfl⟩ h, h]
      norm_num only [Nat.reduceMod, if_true, if_false, true_or, or_true, or_self]; ring)
  · rcases h8 with h|h|h|h|h|h <;> (
      obtain ⟨_, s4, s8, s16, s24⟩ := m48s h; rw [s4, s8, s16, s24, h]
      norm_num only [Nat.reduceMod, if_true, if_false, true_or, or_true, or_self]; ring)

/-- **Unconditional Resolution of OEIS A338423 (all `n ≥ 3`)**: Blomberg's mod-`48`
quasipolynomial edge formula holds for every integer `n ≥ 3`. -/
public theorem oeis_a338423_all :
    ∀ n : ℕ, 3 ≤ n →
      let (numerator, denominator) := conjecturedEdgeFormula n
      denominator * (edgeCount n : ℤ) = numerator := by
  intro n hn
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  obtain ⟨_, _, hedge, _⟩ := ev_dc hpos
  obtain ⟨hM, hE, hV4, hT3⟩ := q34 hn
  have hdc := (dci hpos).2.2.2.2.1
  have hI2 := pc2_e hn
  have h2E : 2 * (edgeCount n : ℤ) =
      2 * ((cP n).card : ℤ) + 2 * ((uP n).card : ℤ) +
      2 * (2 * (pC n : ℤ)) - 3 * (2 * (tC n : ℤ)) +
      4 * (2 * (crossingMultCount n 4 : ℤ)) := by
    have : (edgeCount n : ℤ) = (cP n).card + (uP n).card +
        (∑ z ∈ vF n hpos, mult n z : ℤ) := by exact_mod_cast hedge
    linarith only [this, hdc]
  rw [hM, hE, hI2, hT3, hV4] at h2E; clear hedge hM hE hdc hI2 hT3 hV4
  dsimp only [conjecturedEdgeFormula] at h2E ⊢
  rcases m48p n with h7|h8
  · rcases h7 with h|h|h|h|h|h|h
    all_goals
      rw [mdvd (d := 2) ⟨4, rfl⟩ h, mdvd (d := 4) ⟨2, rfl⟩ h, h] at h2E
      rw [mdvd (d := 4) ⟨2, rfl⟩ h]
      norm_num only [Nat.reduceMod, if_true, if_false, true_or, or_true, or_self] at h2E ⊢
      first | (rw [h]; norm_num only [if_true, if_false]
               first | linear_combination h2E |
                 exact mul_left_cancel₀ two_ne_zero (by linear_combination h2E)) |
        exact mul_left_cancel₀ two_ne_zero (by linear_combination h2E)
  · rcases h8 with h|h|h|h|h|h <;> (
      obtain ⟨s2, s4, s8, s16, s24⟩ := m48s h
      rw [s2, s4, s8, s16, s24, h] at h2E; rw [s4, s8, h]
      norm_num only [Nat.reduceMod, if_true, if_false, true_or, or_true, or_self] at h2E ⊢
      first | exact mul_left_cancel₀ two_ne_zero (by linear_combination h2E) |
        (change 1 * (edgeCount n : ℤ) = 3 * (n : ℤ) ^ 2 - 35 * n + 96
         exact mul_left_cancel₀ two_ne_zero (by linear_combination h2E)))

/-- **OEIS A338423 (conjectured range `3 ≤ n ≤ 642`)**: immediate specialization of
`oeis_a338423_all`. -/
public theorem oeis_a338423 :
    ∀ n : ℕ, 3 ≤ n → n ≤ 642 →
      let (numerator, denominator) := conjecturedEdgeFormula n
      denominator * (edgeCount n : ℤ) = numerator :=
  fun n hn _ => oeis_a338423_all n hn

/-- **Unconditional Resolution of OEIS A338422 (all `n ≥ 3`)**: Blomberg's mod-`48`
quasipolynomial vertex formula holds for every integer `n ≥ 3`. -/
public theorem oeis_a338422_all :
    ∀ n : ℕ, 3 ≤ n →
      let (numerator, denominator) := conjecturedVertexFormula n
      denominator * (clippedVertexCount n : ℤ) = numerator := by
  intro n hn
  have hpos : 0 < n := Nat.zero_lt_of_lt hn
  obtain ⟨_, hunb, _, hvert⟩ := ev_dc hpos
  obtain ⟨_, hE, hV4, hT3⟩ := q34 hn
  have hdc := (dci hpos).2.2.2.2.2
  have hI2 := pc2_e hn
  have h2V : 2 * (clippedVertexCount n : ℤ) =
      8 + 2 * ((uP n).card : ℤ) + 2 * (pC n : ℤ) -
      2 * (2 * (tC n : ℤ)) + 3 * (2 * (crossingMultCount n 4 : ℤ)) := by
    have hvz : (clippedVertexCount n : ℤ) =
        4 + ((vF n hpos).card : ℤ) + ((uP n).card : ℤ) := by
      simp only [clippedVertexCount, hvert, hunb]; push_cast; ring
    linarith only [hvz, hdc]
  rw [hE, hI2, hT3, hV4] at h2V; clear hunb hvert hE hdc hI2 hT3 hV4
  dsimp only [conjecturedVertexFormula] at h2V ⊢
  rcases m48p n with h7|h8
  · rcases h7 with h|h|h|h|h|h|h
    all_goals
      rw [mdvd (d := 2) ⟨4, rfl⟩ h, mdvd (d := 4) ⟨2, rfl⟩ h, h] at h2V
      rw [mdvd (d := 4) ⟨2, rfl⟩ h]
      norm_num only [Nat.reduceMod, if_true, if_false, true_or, or_true, or_self] at h2V ⊢
      first | linear_combination h2V |
        (rw [h]; norm_num only [if_true, if_false]; linear_combination h2V)
  · rcases h8 with h|h|h|h|h|h <;> (
      obtain ⟨s2, s4, s8, s16, s24⟩ := m48s h
      rw [s2, s4, s8, s16, s24, h] at h2V; rw [s4, s8, h]
      norm_num only [Nat.reduceMod, if_true, if_false, true_or, or_true, or_self] at h2V ⊢
      first | linear_combination h2V |
        (change 2 * (clippedVertexCount n : ℤ) = 3 * (n : ℤ) ^ 2 - 39 * n + 114
         linear_combination h2V))

/-- **Unconditional Euler-Characteristic Resolution of OEIS A338421 (all `n ≥ 3`)**: Blomberg's
mod-`48` quasipolynomial region formula equals `1 + edgeCount n - clippedVertexCount n` for every
integer `n ≥ 3`. -/
public theorem oeis_a338421_euler_all :
    ∀ n : ℕ, 3 ≤ n →
      let (numerator, denominator) := conjecturedRegionFormula n
      denominator * eulerRegionCount n = numerator := by
  intro n hn
  have hE := oeis_a338423_all n hn
  have hV := oeis_a338422_all n hn
  simp only [eulerRegionCount]
  dsimp only [conjecturedEdgeFormula, conjecturedVertexFormula, conjecturedRegionFormula] at hE hV ⊢
  rcases m48p n with h7|h8
  · rcases h7 with h|h|h|h|h|h|h
    all_goals
      rw [mdvd (d := 4) ⟨2, rfl⟩ h] at hE hV ⊢
      norm_num only [Nat.reduceMod, if_true, if_false] at hE hV ⊢
      first | linear_combination 2 * hE - hV |
        (rw [h] at hE ⊢; norm_num only [if_true, if_false] at hE ⊢
         first | linear_combination hE - hV |
           (rw [h] at hV; norm_num only [if_true, if_false] at hV
            first | linear_combination hE - hV | linear_combination 2 * hE - hV))
  · rcases h8 with h|h|h|h|h|h <;> (
      obtain ⟨_, s4, s8, _, _⟩ := m48s h; rw [s4, s8, h] at hE hV ⊢
      norm_num only [Nat.reduceMod, if_true, if_false] at hE hV ⊢
      first | linear_combination 2 * hE - hV |
        (change 1 * _ = 3 * (n : ℤ) ^ 2 - 35 * n + 96 at hE
         change 2 * _ = 3 * (n : ℤ) ^ 2 - 39 * n + 114 at hV
         change 2 * _ = 3 * (n : ℤ) ^ 2 - 31 * n + 80; linear_combination 2 * hE - hV))

end OeisA338423
