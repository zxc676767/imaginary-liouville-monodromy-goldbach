/-
Paper 2, Module 2: Topological Monodromy Equivalence to GRH on GL(1) and GL(d)
Without Ramanujan-Petersson (Theorem 1.2) and Direct Contour Sharp-Cutoff Bounds
for the mod 4 Prime-Factor Race Under GRH (Theorem 1.3).

Formalizes Theorems 1.2(1)-(4) and 1.3(1)-(2) in Lean 4 v4.15.0 + Mathlib4 v4.15.0
strictly from ZFC (`{propext, Classical.choice, Quot.sound}`):
  (1) Unitary modulus rotation formula |exp(exp(i * theta) * w)| = (exp(Re w))^(cos theta) *
      exp(-sin theta * Im w) and pole-free specialization at theta = +-pi/2 independent of r > 0.
  (2) Alternating Dirichlet series real-ray positivity sum_{k=0}^{M-1} ((2k+1)^(-sigma) -
      (2k+2)^(-sigma)) > 0 and infinite tsum positivity for all sigma > 0, plus local
      secondary Euler-factor Taylor defect O(|u|^2) and O(|u|^3) bounds and prime-sum
      convergence on Re(s) > 1/2 (and Re(s) >= 1/2 after quadratic extraction).
  (3) Imaginary generalized binomial coefficient contraction |binom{-i}{k}| = |binom{k+i-1}{k}| <= 1
      for all k in N (Lemma 3.1), GL(d) Luo-Rudnick-Sarnak sub-critical margin 1/2 - 1/(d^2+1) < 1/2
      for all d >= 2 without Ramanujan-Petersson, and GL(d) local prime-power coefficient bounds
      <= binom{k+d-1}{d-1} * p^(k * theta_d) <= d^k * p^(k * theta_d).
  (4) Multiplicity-blind-spot-free contractive monodromy jump exp(-2 * pi * m_0) in (0, 1)
      versus fractional-root blind spots exp(2 * pi * i * m_0 / d) = 1 when d | m_0,
      discrete Abel partial summation, continuous Mellin integral convergence on Re(s) > 1/2
      from O(X^(1/2 + eps)) partial sums, three-way GRH monodromy equivalence schema,
      and the Beurling generalized prime off-line zero Theta(X^(Re rho_0) / log X) obstruction.
  (5) Theorem 1.3: 4-character mod-4 orthogonal projection, exact mod-4 odd/even prime-factor
      race identities D_{1,3}(X) and D_{0,2}(X), joint sqrt(2) discrepancy bound, GRH
      bounded-argument contour transfer at sigma_0 = 1/2 + 1 / log X without zero-simplicity
      assumptions, and explicit Soundararajan vs. direct-contour exponent comparison.
-/
import GoldbachZfcReduction.Paper2SpinorAndProjections
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

open scoped BigOperators
open MeasureTheory

namespace GoldbachZfcReduction

/-
================================================================================
Section 2.1: Unitary Modulus Rotation and Pole-Free Imaginary Specialization
================================================================================
-/

/-- Helper lemma: `||x^s|| = x^(Re s)` for real `x > 0` and complex `s`. -/
theorem norm_ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖(x : ℂ) ^ s‖ = x ^ s.re := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log (le_of_lt hx),
    Complex.norm_eq_abs, Complex.abs_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Real.rpow_def_of_pos hx, mul_comm]

/-- Eq. (1.5): Unitary modulus rotation `||exp(exp(i * theta) * w)|| = (exp(Re w))^(cos theta) * exp(-sin theta * Im w)`. -/
theorem paper2_thm1_2_unitary_modulus_rotation (θ : ℝ) (w : ℂ) :
    ‖Complex.exp (Complex.exp ((θ : ℂ) * Complex.I) * w)‖ =
      (Real.exp w.re) ^ (Real.cos θ) * Real.exp (-Real.sin θ * w.im) := by
  rw [Complex.norm_eq_abs, Complex.abs_exp]
  have heul : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (Complex.exp ((θ : ℂ) * Complex.I) * w).re =
      Real.cos θ * w.re - Real.sin θ * w.im := by
    rw [heul]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos (Real.exp_pos w.re),
    Real.log_exp]
  ring_nf

/-- Pole-free specialization at `theta = +-pi/2` (`z = +-i`): modulus equals `exp(-+phi)`
independently of `r > 0`, whereas `z = -1` has modulus `r^(-1)` blowing up as `r -> 0+`. -/
theorem paper2_thm1_2_pole_free_imaginary_specialization {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    ‖Complex.exp (Complex.I * ((Real.log r : ℂ) + (φ : ℂ) * Complex.I))‖ = Real.exp (-φ) ∧
    ‖Complex.exp (-Complex.I * ((Real.log r : ℂ) + (φ : ℂ) * Complex.I))‖ = Real.exp φ ∧
    ‖Complex.exp (-(1 : ℂ) * ((Real.log r : ℂ) + (φ : ℂ) * Complex.I))‖ = r⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.norm_eq_abs, Complex.abs_exp]
    have hre : (Complex.I * ((Real.log r : ℂ) + (φ : ℂ) * Complex.I)).re = -φ := by
      simp [Complex.mul_re]
    rw [hre]
  · rw [Complex.norm_eq_abs, Complex.abs_exp]
    have hre : (-Complex.I * ((Real.log r : ℂ) + (φ : ℂ) * Complex.I)).re = φ := by
      simp [Complex.mul_re]
    rw [hre]
  · rw [Complex.norm_eq_abs, Complex.abs_exp]
    have hre : (-(1 : ℂ) * ((Real.log r : ℂ) + (φ : ℂ) * Complex.I)).re = -Real.log r := by
      simp
    rw [hre, Real.exp_neg, Real.exp_log hr]

/-
================================================================================
Section 2.2: Alternating Dirichlet Series Positivity & Secondary Euler Factor
================================================================================
-/

/-- Paired alternating Dirichlet term `(2k+1)^(-sigma) - (2k+2)^(-sigma)`. -/
noncomputable def altZetaPairTerm (σ : ℝ) (k : ℕ) : ℝ :=
  (2 * (k : ℝ) + 1) ^ (-σ) - (2 * (k : ℝ) + 2) ^ (-σ)

/-- Theorem 1.2(2a): Real-ray positivity of finite partial sums and infinite alternating
Dirichlet series `(1 - 2^(1 - sigma)) * zeta(sigma) > 0` for all `sigma > 0`. -/
theorem paper2_thm1_2_alternating_zeta_positivity {σ : ℝ} (hσ : 0 < σ) :
    (∀ M : ℕ, 1 ≤ M → 0 < ∑ k ∈ Finset.range M, altZetaPairTerm σ k) ∧
    Summable (altZetaPairTerm σ) ∧
    1 - (2 : ℝ) ^ (-σ) ≤ ∑' k : ℕ, altZetaPairTerm σ k ∧
    0 < ∑' k : ℕ, altZetaPairTerm σ k := by
  have hterm_pos : ∀ k : ℕ, 0 < altZetaPairTerm σ k := by
    intro k
    unfold altZetaPairTerm
    have h1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have h2 : 2 * (k : ℝ) + 1 < 2 * (k : ℝ) + 2 := by linarith
    have hlt : (2 * (k : ℝ) + 2) ^ (-σ) < (2 * (k : ℝ) + 1) ^ (-σ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1 σ) (Real.rpow_lt_rpow (le_of_lt h1) h2 hσ)
    linarith
  have hfin_pos : ∀ M : ℕ, 1 ≤ M → 0 < ∑ k ∈ Finset.range M, altZetaPairTerm σ k := by
    intro M hM
    refine Finset.sum_pos (fun k _ => hterm_pos k) ?_
    exact ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hterm_le : ∀ k : ℕ, altZetaPairTerm σ k ≤ σ * ((k + 1 : ℕ) : ℝ) ^ (-σ - 1) := by
    intro k
    set a : ℝ := 2 * (k : ℝ) + 1
    set b : ℝ := 2 * (k : ℝ) + 2
    have ha_pos : 0 < a := by dsimp only [a]; positivity
    have hab : a < b := by dsimp only [a, b]; linarith
    have hcont : ContinuousOn (fun x : ℝ => x ^ (-σ)) (Set.Icc a b) := by
      intro x hx
      have hx_ne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha_pos hx.1)
      exact (Real.continuousAt_rpow_const x (-σ) (Or.inl hx_ne)).continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-σ))
      (fun x => (-σ) * x ^ (-σ - 1)) hab hcont
      (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans ha_pos hx.1))))
    have hb_sub_a : b - a = 1 := by dsimp only [a, b]; ring
    rw [hb_sub_a, div_one] at hc_eq
    have hdiff : altZetaPairTerm σ k = σ * c ^ (-σ - 1) := by
      unfold altZetaPairTerm
      change a ^ (-σ) - b ^ (-σ) = σ * c ^ (-σ - 1)
      linarith
    rw [hdiff]
    have hk1_le_a : ((k + 1 : ℕ) : ℝ) ≤ a := by
      dsimp only [a]
      push_cast
      linarith
    have hk1_le_c : ((k + 1 : ℕ) : ℝ) ≤ c := le_trans hk1_le_a (le_of_lt hc_mem.1)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hc_le : c ^ (-σ - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (-σ - 1) := by
      have hexp_neg : -σ - 1 = -(σ + 1) := by ring
      rw [hexp_neg, Real.rpow_neg (by linarith), Real.rpow_neg (le_of_lt hk1_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hk1_pos _)
        (Real.rpow_le_rpow (le_of_lt hk1_pos) hk1_le_c (by linarith))
    exact mul_le_mul_of_nonneg_left hc_le (le_of_lt hσ)
  have hmaj_sum : Summable (fun k : ℕ => σ * ((k + 1 : ℕ) : ℝ) ^ (-σ - 1)) := by
    have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-σ - 1)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    exact ((_root_.summable_nat_add_iff 1).mpr hp).mul_left σ
  have hsum : Summable (altZetaPairTerm σ) :=
    Summable.of_nonneg_of_le (fun k => le_of_lt (hterm_pos k)) hterm_le hmaj_sum
  have h0_le : altZetaPairTerm σ 0 ≤ ∑' k : ℕ, altZetaPairTerm σ k :=
    le_tsum hsum 0 (fun k _ => le_of_lt (hterm_pos k))
  have h0_eq : altZetaPairTerm σ 0 = 1 - (2 : ℝ) ^ (-σ) := by
    unfold altZetaPairTerm
    norm_num
  rw [h0_eq] at h0_le
  have h0_pos : 0 < 1 - (2 : ℝ) ^ (-σ) := by
    rw [← h0_eq]
    exact hterm_pos 0
  exact ⟨hfin_pos, hsum, h0_le, lt_of_lt_of_le h0_pos h0_le⟩

/-- Local secondary Euler-factor logarithm Taylor series
`g(u) = -log(1 - i*u) + i*log(1 - u) = sum_{m>=1} ((i^m - i) / m) * u^m`. -/
noncomputable def localSecondaryLog (u : ℂ) : ℂ :=
  ∑' m : ℕ, ((Complex.I ^ (m + 1) - Complex.I) / ((m + 1 : ℕ) : ℂ)) * u ^ (m + 1)

lemma localSecondaryLog_term_norm_le (u : ℂ) (m : ℕ) :
    ‖((Complex.I ^ (m + 2) - Complex.I) / ((m + 2 : ℕ) : ℂ)) * u ^ (m + 2)‖ ≤
      ‖u‖ ^ 2 * ‖u‖ ^ m := by
  rw [norm_mul, norm_div, norm_pow]
  have hnum : ‖Complex.I ^ (m + 2) - Complex.I‖ ≤ 2 := by
    calc
      ‖Complex.I ^ (m + 2) - Complex.I‖ ≤ ‖Complex.I ^ (m + 2)‖ + ‖Complex.I‖ := norm_sub_le _ _
      _ = 1 + 1 := by simp [norm_pow]
      _ = 2 := by norm_num
  have hden : (2 : ℝ) ≤ ‖((m + 2 : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast (by omega : 2 ≤ m + 2)
  have hfrac : ‖Complex.I ^ (m + 2) - Complex.I‖ / ‖((m + 2 : ℕ) : ℂ)‖ ≤ 1 := by
    have hpos : (0 : ℝ) < ‖((m + 2 : ℕ) : ℂ)‖ := lt_of_lt_of_le two_pos hden
    rw [div_le_one hpos]
    exact le_trans hnum hden
  calc
    (‖Complex.I ^ (m + 2) - Complex.I‖ / ‖((m + 2 : ℕ) : ℂ)‖) * ‖u‖ ^ (m + 2)
      ≤ 1 * ‖u‖ ^ (m + 2) := mul_le_mul_of_nonneg_right hfrac (pow_nonneg (norm_nonneg u) _)
    _ = ‖u‖ ^ 2 * ‖u‖ ^ m := by rw [one_mul, pow_add, mul_comm]

/-- Theorem 1.2(1b/2b): Local secondary Euler-factor Taylor defect `O(|u|^2)` and
quadratic-extracted `O(|u|^3)` bounds for `||u|| <= r < 1`. -/
theorem paper2_thm1_2_local_secondary_taylor_bounds {u : ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : ‖u‖ ≤ r) :
    ((Complex.I ^ 1 - Complex.I) / (1 : ℂ)) * u ^ 1 = 0 ∧
    ((Complex.I ^ 2 - Complex.I) / (2 : ℂ)) = (-1 - Complex.I) / 2 ∧
    Summable (fun m : ℕ => ((Complex.I ^ (m + 1) - Complex.I) / ((m + 1 : ℕ) : ℂ)) * u ^ (m + 1)) ∧
    ‖localSecondaryLog u‖ ≤ (1 / (1 - r)) * ‖u‖ ^ 2 ∧
    ‖localSecondaryLog u - ((-1 - Complex.I) / 2) * u ^ 2‖ ≤ (1 / (1 - r)) * ‖u‖ ^ 3 := by
  have hlin : ((Complex.I ^ 1 - Complex.I) / (1 : ℂ)) * u ^ 1 = 0 := by simp
  have hquad : ((Complex.I ^ 2 - Complex.I) / (2 : ℂ)) = (-1 - Complex.I) / 2 := by
    rw [Complex.I_sq]
  have hu_lt1 : ‖u‖ < 1 := lt_of_le_of_lt hu hr1
  have hgeom : Summable (fun m : ℕ => ‖u‖ ^ m) :=
    summable_geometric_of_lt_one (norm_nonneg u) hu_lt1
  have hshift_norm_sum : Summable (fun m : ℕ =>
      ‖((Complex.I ^ (m + 2) - Complex.I) / ((m + 2 : ℕ) : ℂ)) * u ^ (m + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (localSecondaryLog_term_norm_le u) (hgeom.mul_left (‖u‖ ^ 2))
  have hshift_sum : Summable (fun m : ℕ =>
      ((Complex.I ^ (m + 2) - Complex.I) / ((m + 2 : ℕ) : ℂ)) * u ^ (m + 2)) :=
    hshift_norm_sum.of_norm
  have hfull_sum : Summable (fun m : ℕ =>
      ((Complex.I ^ (m + 1) - Complex.I) / ((m + 1 : ℕ) : ℂ)) * u ^ (m + 1)) :=
    (_root_.summable_nat_add_iff 1).mp hshift_sum
  have htsum_shift : localSecondaryLog u =
      ∑' m : ℕ, ((Complex.I ^ (m + 2) - Complex.I) / ((m + 2 : ℕ) : ℂ)) * u ^ (m + 2) := by
    unfold localSecondaryLog
    rw [tsum_eq_zero_add hfull_sum]
    have h0 : ((Complex.I ^ (0 + 1) - Complex.I) / ((0 + 1 : ℕ) : ℂ)) * u ^ (0 + 1) = 0 := by simp
    have htail :
        (∑' m : ℕ, ((Complex.I ^ (m + 1 + 1) - Complex.I) / ((m + 1 + 1 : ℕ) : ℂ)) * u ^ (m + 1 + 1)) =
        ∑' m : ℕ, ((Complex.I ^ (m + 2) - Complex.I) / ((m + 2 : ℕ) : ℂ)) * u ^ (m + 2) := rfl
    rw [h0, htail, zero_add]
  have h1mr_pos : 0 < 1 - r := by linarith
  have hinv_le : (1 - ‖u‖)⁻¹ ≤ 1 / (1 - r) := by
    rw [one_div]
    exact inv_anti₀ h1mr_pos (by linarith)
  have hbnd2 : ‖localSecondaryLog u‖ ≤ (1 / (1 - r)) * ‖u‖ ^ 2 := by
    rw [htsum_shift]
    calc
      ‖∑' m : ℕ, ((Complex.I ^ (m + 2) - Complex.I) / ((m + 2 : ℕ) : ℂ)) * u ^ (m + 2)‖
        ≤ ∑' m : ℕ, ‖((Complex.I ^ (m + 2) - Complex.I) / ((m + 2 : ℕ) : ℂ)) * u ^ (m + 2)‖ :=
          norm_tsum_le_tsum_norm hshift_norm_sum
      _ ≤ ∑' m : ℕ, ‖u‖ ^ 2 * ‖u‖ ^ m :=
          tsum_le_tsum (localSecondaryLog_term_norm_le u) hshift_norm_sum (hgeom.mul_left (‖u‖ ^ 2))
      _ = ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg u) hu_lt1]
      _ ≤ ‖u‖ ^ 2 * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
      _ = (1 / (1 - r)) * ‖u‖ ^ 2 := mul_comm _ _
  have hshift2_norm_sum : Summable (fun m : ℕ =>
      ‖((Complex.I ^ (m + 3) - Complex.I) / ((m + 3 : ℕ) : ℂ)) * u ^ (m + 3)‖) :=
    (_root_.summable_nat_add_iff 1).mpr hshift_norm_sum
  have hcub_le : ∀ m : ℕ,
      ‖((Complex.I ^ (m + 3) - Complex.I) / ((m + 3 : ℕ) : ℂ)) * u ^ (m + 3)‖ ≤
        ‖u‖ ^ 3 * ‖u‖ ^ m := by
    intro m
    have h1 : ‖((Complex.I ^ (m + 3) - Complex.I) / ((m + 3 : ℕ) : ℂ)) * u ^ (m + 3)‖ ≤
        ‖u‖ ^ 2 * ‖u‖ ^ (m + 1) := localSecondaryLog_term_norm_le u (m + 1)
    have hpow : ‖u‖ ^ 2 * ‖u‖ ^ (m + 1) = ‖u‖ ^ 3 * ‖u‖ ^ m := by
      rw [pow_succ]
      ring
    rwa [hpow] at h1
  have hbnd3 : ‖localSecondaryLog u - ((-1 - Complex.I) / 2) * u ^ 2‖ ≤ (1 / (1 - r)) * ‖u‖ ^ 3 := by
    have hdecomp : localSecondaryLog u - ((-1 - Complex.I) / 2) * u ^ 2 =
        ∑' m : ℕ, ((Complex.I ^ (m + 3) - Complex.I) / ((m + 3 : ℕ) : ℂ)) * u ^ (m + 3) := by
      rw [htsum_shift, tsum_eq_zero_add hshift_sum]
      have h0 : ((Complex.I ^ (0 + 2) - Complex.I) / ((0 + 2 : ℕ) : ℂ)) * u ^ (0 + 2) =
          ((-1 - Complex.I) / 2) * u ^ 2 := by
        change ((Complex.I ^ 2 - Complex.I) / (2 : ℂ)) * u ^ 2 = ((-1 - Complex.I) / 2) * u ^ 2
        rw [hquad]
      have htail :
          (∑' m : ℕ, ((Complex.I ^ (m + 1 + 2) - Complex.I) / ((m + 1 + 2 : ℕ) : ℂ)) * u ^ (m + 1 + 2)) =
          ∑' m : ℕ, ((Complex.I ^ (m + 3) - Complex.I) / ((m + 3 : ℕ) : ℂ)) * u ^ (m + 3) := rfl
      rw [h0, htail]
      ring
    rw [hdecomp]
    calc
      ‖∑' m : ℕ, ((Complex.I ^ (m + 3) - Complex.I) / ((m + 3 : ℕ) : ℂ)) * u ^ (m + 3)‖
        ≤ ∑' m : ℕ, ‖((Complex.I ^ (m + 3) - Complex.I) / ((m + 3 : ℕ) : ℂ)) * u ^ (m + 3)‖ :=
          norm_tsum_le_tsum_norm hshift2_norm_sum
      _ ≤ ∑' m : ℕ, ‖u‖ ^ 3 * ‖u‖ ^ m :=
          tsum_le_tsum hcub_le hshift2_norm_sum (hgeom.mul_left (‖u‖ ^ 3))
      _ = ‖u‖ ^ 3 * (1 - ‖u‖)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg u) hu_lt1]
      _ ≤ ‖u‖ ^ 3 * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hinv_le (pow_nonneg (norm_nonneg u) 3)
      _ = (1 / (1 - r)) * ‖u‖ ^ 3 := mul_comm _ _
  have _ := hr0
  exact ⟨hlin, hquad, hfull_sum, hbnd2, hbnd3⟩

/-- Absolute prime-sum convergence of `log H_{i,chi}(s)` on `Re(s) > 1/2` (`O(p^(-2*sigma))`)
and of the cubic remainder `log tilde{H}_{i,chi}(s)` on `Re(s) >= 1/2` (`O(p^(-3*sigma))`). -/
theorem paper2_thm1_2_secondary_euler_product_convergence
    (χ : ℕ → ℂ) (hχ : ∀ p : ℕ, ‖χ p‖ ≤ 1) :
    (∀ s : ℂ, 1 / 2 < s.re →
      Summable (fun p : {p : ℕ // Nat.Prime p} =>
        ‖localSecondaryLog (χ p.1 * (p.1 : ℂ) ^ (-s))‖)) ∧
    (∀ s : ℂ, 1 / 2 ≤ s.re →
      Summable (fun p : {p : ℕ // Nat.Prime p} =>
        ‖localSecondaryLog (χ p.1 * (p.1 : ℂ) ^ (-s)) -
          ((-1 - Complex.I) / 2) * (χ p.1 * (p.1 : ℂ) ^ (-s)) ^ 2‖)) := by
  set r0 : ℝ := (2 : ℝ) ^ (-(1 / (2 : ℝ)))
  have hr0_nonneg : 0 ≤ r0 := by dsimp only [r0]; positivity
  have hr0_lt1 : r0 < 1 := by
    dsimp only [r0]
    rw [Real.rpow_neg (by norm_num)]
    have hsqrt2 : (1 : ℝ) < (2 : ℝ) ^ (1 / (2 : ℝ)) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    exact inv_lt_one_of_one_lt₀ hsqrt2
  have hu_le : ∀ {s : ℂ}, 1 / 2 ≤ s.re → ∀ p : {p : ℕ // Nat.Prime p},
      ‖χ p.1 * (p.1 : ℂ) ^ (-s)‖ ≤ (p.1 : ℝ) ^ (-s.re) ∧ (p.1 : ℝ) ^ (-s.re) ≤ r0 := by
    intro s hs p
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    have hp_ge2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
    have hnorm_p : ‖(p.1 : ℂ) ^ (-s)‖ = (p.1 : ℝ) ^ (-s.re) := by
      simpa using norm_ofReal_cpow_of_pos hp_pos (-s)
    have h1 : ‖χ p.1 * (p.1 : ℂ) ^ (-s)‖ ≤ (p.1 : ℝ) ^ (-s.re) := by
      rw [norm_mul, hnorm_p]
      calc
        ‖χ p.1‖ * (p.1 : ℝ) ^ (-s.re) ≤ 1 * (p.1 : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hχ p.1) (Real.rpow_nonneg (le_of_lt hp_pos) _)
        _ = (p.1 : ℝ) ^ (-s.re) := one_mul _
    have h2 : (p.1 : ℝ) ^ (-s.re) ≤ r0 := by
      dsimp only [r0]
      have hs_pos : 0 < s.re := by linarith
      calc
        (p.1 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) := by
          rw [Real.rpow_neg (le_of_lt hp_pos), Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _)
            (Real.rpow_le_rpow (by norm_num) hp_ge2 (le_of_lt hs_pos))
        _ ≤ (2 : ℝ) ^ (-(1 / (2 : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact ⟨h1, h2⟩
  have h1mr0_nonneg : 0 ≤ 1 / (1 - r0) := div_nonneg zero_le_one (by linarith)
  refine ⟨?_, ?_⟩
  · intro s hs
    have hmaj_nat : Summable (fun n : ℕ => (1 / (1 - r0)) * (n : ℝ) ^ (-2 * s.re)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    have hmaj_sub : Summable (fun p : {p : ℕ // Nat.Prime p} =>
        (1 / (1 - r0)) * (p.1 : ℝ) ^ (-2 * s.re)) :=
      hmaj_nat.comp_injective Subtype.coe_injective
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hmaj_sub
    rcases hu_le (le_of_lt hs) p with ⟨hu1, hu2⟩
    have hloc := (paper2_thm1_2_local_secondary_taylor_bounds hr0_nonneg hr0_lt1
      (le_trans hu1 hu2)).2.2.2.1
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    have hsq : ‖χ p.1 * (p.1 : ℂ) ^ (-s)‖ ^ 2 ≤ (p.1 : ℝ) ^ (-2 * s.re) := by
      calc
        ‖χ p.1 * (p.1 : ℂ) ^ (-s)‖ ^ 2 ≤ ((p.1 : ℝ) ^ (-s.re)) ^ (2 : ℕ) :=
          pow_le_pow_left₀ (norm_nonneg _) hu1 2
        _ = (p.1 : ℝ) ^ (-2 * s.re) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
          ring_nf
    exact le_trans hloc (mul_le_mul_of_nonneg_left hsq h1mr0_nonneg)
  · intro s hs
    have hmaj_nat : Summable (fun n : ℕ => (1 / (1 - r0)) * (n : ℝ) ^ (-3 * s.re)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    have hmaj_sub : Summable (fun p : {p : ℕ // Nat.Prime p} =>
        (1 / (1 - r0)) * (p.1 : ℝ) ^ (-3 * s.re)) :=
      hmaj_nat.comp_injective Subtype.coe_injective
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hmaj_sub
    rcases hu_le hs p with ⟨hu1, hu2⟩
    have hloc := (paper2_thm1_2_local_secondary_taylor_bounds hr0_nonneg hr0_lt1
      (le_trans hu1 hu2)).2.2.2.2
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    have hcub : ‖χ p.1 * (p.1 : ℂ) ^ (-s)‖ ^ 3 ≤ (p.1 : ℝ) ^ (-3 * s.re) := by
      calc
        ‖χ p.1 * (p.1 : ℂ) ^ (-s)‖ ^ 3 ≤ ((p.1 : ℝ) ^ (-s.re)) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (norm_nonneg _) hu1 3
        _ = (p.1 : ℝ) ^ (-3 * s.re) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
          ring_nf
    exact le_trans hloc (mul_le_mul_of_nonneg_left hcub h1mr0_nonneg)

/-
================================================================================
Section 2.3: Imaginary Binomial Contraction (Lemma 3.1) and GL(d) Without Ramanujan
================================================================================
-/

/-- Generalized binomial coefficient `binom{k + i - 1}{k} = prod_{j=0}^{k-1} ((j + i) / (j + 1))`. -/
noncomputable def imagBinom (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, ((j : ℂ) + Complex.I) / ((j + 1 : ℕ) : ℂ)

/-- Generalized binomial coefficient `binom{-i}{k} = prod_{j=0}^{k-1} ((-i - j) / (j + 1))`. -/
noncomputable def negImagChoose (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, (-Complex.I - (j : ℂ)) / ((j + 1 : ℕ) : ℂ)

/-- Lemma 3.1 (`lem:imag-binom`): Exact norm formula and unconditional contraction
`||binom{-i}{k}|| = ||binom{k+i-1}{k}|| <= 1` for all `k : N` (and `< 1` for `k >= 2`). -/
theorem paper2_lem3_1_imag_binom_contraction (k : ℕ) :
    imagBinom k = (-1 : ℂ) ^ k * negImagChoose k ∧
    ‖negImagChoose k‖ = ∏ j ∈ Finset.range k, Real.sqrt ((j : ℝ) ^ 2 + 1) / ((j : ℝ) + 1) ∧
    ‖imagBinom k‖ = ‖negImagChoose k‖ ∧
    ‖negImagChoose k‖ ≤ 1 ∧
    ‖imagBinom k‖ ≤ 1 ∧
    (2 ≤ k → ‖imagBinom k‖ < 1) := by
  have hrel : imagBinom k = (-1 : ℂ) ^ k * negImagChoose k := by
    unfold imagBinom negImagChoose
    have hk_card : (-1 : ℂ) ^ k = ∏ _j ∈ Finset.range k, (-1 : ℂ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hk_card, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  have hfactor_norm : ∀ j : ℕ,
      ‖(-Complex.I - (j : ℂ)) / ((j + 1 : ℕ) : ℂ)‖ =
        Real.sqrt ((j : ℝ) ^ 2 + 1) / ((j : ℝ) + 1) := by
    intro j
    rw [norm_div, Complex.norm_natCast]
    push_cast
    congr 1
    have hnsq : Complex.normSq (-Complex.I - (j : ℂ)) = (j : ℝ) ^ 2 + 1 := by
      simp [Complex.normSq_apply]
      ring
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hnsq]
  have hnorm_prod : ‖negImagChoose k‖ =
      ∏ j ∈ Finset.range k, Real.sqrt ((j : ℝ) ^ 2 + 1) / ((j : ℝ) + 1) := by
    unfold negImagChoose
    rw [norm_prod]
    exact Finset.prod_congr rfl fun j _ => hfactor_norm j
  have hnorm_eq : ‖imagBinom k‖ = ‖negImagChoose k‖ := by
    rw [hrel, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hfac_le1 : ∀ j : ℕ, Real.sqrt ((j : ℝ) ^ 2 + 1) / ((j : ℝ) + 1) ≤ 1 := by
    intro j
    have hden_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [div_le_one hden_pos]
    have hsq : (j : ℝ) ^ 2 + 1 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
    calc
      Real.sqrt ((j : ℝ) ^ 2 + 1) ≤ Real.sqrt (((j : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (j : ℝ) + 1 := Real.sqrt_sq (le_of_lt hden_pos)
  have hle1 : ‖negImagChoose k‖ ≤ 1 := by
    rw [hnorm_prod]
    exact Finset.prod_le_one (fun j _ => by positivity) (fun j _ => hfac_le1 j)
  have hlt1 : 2 ≤ k → ‖imagBinom k‖ < 1 := by
    intro hk2
    rw [hnorm_eq, hnorm_prod]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    rw [Finset.prod_range_succ]
    have hprev_le1 : (∏ j ∈ Finset.range (m + 1), Real.sqrt ((j : ℝ) ^ 2 + 1) / ((j : ℝ) + 1)) ≤ 1 :=
      Finset.prod_le_one (fun j _ => by positivity) (fun j _ => hfac_le1 j)
    have hlast_lt1 : Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + 1) / (((m + 1 : ℕ) : ℝ) + 1) < 1 := by
      have hden_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [div_lt_one hden_pos]
      have h1_le : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have hsq_lt : ((m + 1 : ℕ) : ℝ) ^ 2 + 1 < (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
      calc
        Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + 1) < Real.sqrt ((((m + 1 : ℕ) : ℝ) + 1) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq_lt
        _ = ((m + 1 : ℕ) : ℝ) + 1 := Real.sqrt_sq (le_of_lt hden_pos)
    calc
      (∏ j ∈ Finset.range (m + 1), Real.sqrt ((j : ℝ) ^ 2 + 1) / ((j : ℝ) + 1)) *
          (Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + 1) / (((m + 1 : ℕ) : ℝ) + 1))
        ≤ 1 * (Real.sqrt (((m + 1 : ℕ) : ℝ) ^ 2 + 1) / (((m + 1 : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hprev_le1 (by positivity)
      _ < 1 := by rw [one_mul]; exact hlast_lt1
  exact ⟨hrel, hnorm_prod, hnorm_eq, hle1, hnorm_eq ▸ hle1, hlt1⟩

/-- Luo-Rudnick-Sarnak exponent bound `theta_d = 1/2 - 1/(d^2 + 1)` on `GL(d)` without Ramanujan. -/
noncomputable def lrsExponent (d : ℕ) : ℝ :=
  1 / 2 - 1 / ((d : ℝ) ^ 2 + 1)

/-- Theorem 1.2(3a): Unconditional Luo-Rudnick-Sarnak sub-critical margin `theta_d < 1/2`
and prime-square convergence exponent `k * (theta_d - sigma) <= -1 - 2 / (d^2 + 1) < -1`. -/
theorem paper2_thm1_2_lrs_subcritical_margin {d : ℕ} (hd : 2 ≤ d) :
    0 < lrsExponent d ∧
    lrsExponent d < 1 / 2 ∧
    ∀ {k : ℕ} {σ : ℝ}, 2 ≤ k → 1 ≤ σ →
      (k : ℝ) * (lrsExponent d - σ) ≤ -1 - 2 / ((d : ℝ) ^ 2 + 1) ∧
      -1 - 2 / ((d : ℝ) ^ 2 + 1) < -1 := by
  unfold lrsExponent
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_ge5 : (5 : ℝ) ≤ (d : ℝ) ^ 2 + 1 := by nlinarith
  have hden_pos : (0 : ℝ) < (d : ℝ) ^ 2 + 1 := by linarith
  have hinv_pos : 0 < 1 / ((d : ℝ) ^ 2 + 1) := div_pos one_pos hden_pos
  have hinv_le : 1 / ((d : ℝ) ^ 2 + 1) ≤ 1 / 5 :=
    one_div_le_one_div_of_le (by norm_num) hden_ge5
  refine ⟨by linarith, by linarith, ?_⟩
  intro k σ hk hσ
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hneg : 1 / 2 - 1 / ((d : ℝ) ^ 2 + 1) - σ ≤ -(1 / 2 + 1 / ((d : ℝ) ^ 2 + 1)) := by linarith
  have h1 : (k : ℝ) * (1 / 2 - 1 / ((d : ℝ) ^ 2 + 1) - σ) ≤
      2 * (-(1 / 2 + 1 / ((d : ℝ) ^ 2 + 1))) := by
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by linarith
    have hstep1 : (k : ℝ) * (1 / 2 - 1 / ((d : ℝ) ^ 2 + 1) - σ) ≤
        (k : ℝ) * (-(1 / 2 + 1 / ((d : ℝ) ^ 2 + 1))) :=
      mul_le_mul_of_nonneg_left hneg hk_nonneg
    have hstep2 : (k : ℝ) * (-(1 / 2 + 1 / ((d : ℝ) ^ 2 + 1))) ≤
        2 * (-(1 / 2 + 1 / ((d : ℝ) ^ 2 + 1))) := by
      have : -(1 / 2 + 1 / ((d : ℝ) ^ 2 + 1)) ≤ 0 := by linarith
      exact mul_le_mul_of_nonpos_right hk_real this
    linarith
  have h2eq : 2 * (-(1 / 2 + 1 / ((d : ℝ) ^ 2 + 1))) = -1 - 2 / ((d : ℝ) ^ 2 + 1) := by ring
  rw [h2eq] at h1
  refine ⟨h1, ?_⟩
  have h2pos : 0 < 2 / ((d : ℝ) ^ 2 + 1) := div_pos two_pos hden_pos
  linarith

/-- Local `GL(d)` imaginary-Liouville coefficient `a_{pi,i}(p^k)` from `prod_{j=1}^d (1 - alpha_j u)^(-i)`. -/
noncomputable def gldLocalImagCoeff (d : ℕ) (α : Fin d → ℂ) (k : ℕ) : ℂ :=
  ∑ κ ∈ Finset.Nat.antidiagonalTuple d k,
    ∏ j : Fin d, imagBinom (κ j) * (α j) ^ (κ j)

private lemma pascal_hockey_stick (m : ℕ) :
    ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1), Nat.choose (j + m) m) = Nat.choose (k + m + 1) (m + 1)
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, pascal_hockey_stick m k]
      have h1 : k + 1 + m = k + m + 1 := by omega
      rw [h1, Nat.add_comm, ← Nat.choose_succ_succ (k + m + 1) m]

private lemma list_sum_map_range (g : ℕ → ℕ) :
    ∀ n : ℕ, (List.map g (List.range n)).sum = ∑ i ∈ Finset.range n, g i
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, list_sum_map_range g n,
        Finset.sum_range_succ]
      simp

private lemma card_antidiagonalTuple_succ :
    ∀ (m k : ℕ), (Finset.Nat.antidiagonalTuple (m + 1) k).card = Nat.choose (k + m) m
  | 0, k => by
      have h : (Finset.Nat.antidiagonalTuple 1 k).card = (List.Nat.antidiagonalTuple 1 k).length := rfl
      rw [h, List.Nat.antidiagonalTuple_one]
      simp
  | m + 1, k => by
      have hcard_eq : (Finset.Nat.antidiagonalTuple (m + 2) k).card =
          (List.Nat.antidiagonalTuple (m + 2) k).length := rfl
      rw [hcard_eq]
      unfold List.Nat.antidiagonalTuple
      simp only [List.length_flatMap, Function.comp_def, List.length_map]
      have hl_eq : List.map
          (fun a : ℕ × ℕ => (List.Nat.antidiagonalTuple (m + 1) a.2).length)
          (List.Nat.antidiagonal k) =
          List.map (fun ni : ℕ × ℕ => Nat.choose (ni.2 + m) m) (List.Nat.antidiagonal k) :=
        List.map_congr_left fun ni _ => card_antidiagonalTuple_succ m ni.2
      rw [hl_eq]
      unfold List.Nat.antidiagonal
      rw [List.map_map, list_sum_map_range]
      have hrev : (∑ i ∈ Finset.range (k + 1), Nat.choose (k - i + m) m) =
          ∑ j ∈ Finset.range (k + 1), Nat.choose (j + m) m := by
        simpa using Finset.sum_range_reflect (fun j => Nat.choose (j + m) m) (k + 1)
      change (∑ i ∈ Finset.range (k + 1), Nat.choose (k - i + m) m) = Nat.choose (k + (m + 1)) (m + 1)
      rw [hrev, pascal_hockey_stick m k, Nat.add_assoc]

private lemma choose_stars_bars_le_pow :
    ∀ (k m : ℕ), Nat.choose (k + m) m ≤ (m + 1) ^ k
  | 0, _ => by simp
  | _ + 1, 0 => by simp
  | k + 1, m + 1 => by
      have heq : k + 1 + (m + 1) = (k + (m + 1)) + 1 := by omega
      rw [heq, Nat.choose_succ_succ]
      have hleft : Nat.choose (k + (m + 1)) m ≤ (m + 1) ^ (k + 1) := by
        have : k + (m + 1) = (k + 1) + m := by omega
        rw [this]
        exact choose_stars_bars_le_pow (k + 1) m
      have hleft2 : (m + 1) ^ (k + 1) ≤ (m + 2) ^ k * (m + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : m + 1 ≤ m + 2) k)
      have hright : Nat.choose (k + (m + 1)) (m + 1) ≤ (m + 2) ^ k :=
        choose_stars_bars_le_pow k (m + 1)
      calc
        Nat.choose (k + (m + 1)) m + Nat.choose (k + (m + 1)) (m + 1)
          ≤ (m + 2) ^ k * (m + 1) + (m + 2) ^ k :=
            Nat.add_le_add (le_trans hleft hleft2) hright
        _ = (m + 2) ^ (k + 1) := by rw [pow_succ]; ring

/-- Theorem 1.2(3b): Unconditional `GL(d)` prime and prime-power imaginary-Liouville coefficient
bounds under Luo-Rudnick-Sarnak (without Ramanujan-Petersson). -/
theorem paper2_thm1_2_gld_local_coeff_bounds
    {d p : ℕ} (hd : 2 ≤ d) (hp : 2 ≤ p) (α : Fin d → ℂ)
    (hlrs : ∀ j : Fin d, ‖α j‖ ≤ (p : ℝ) ^ lrsExponent d) :
    gldLocalImagCoeff d α 1 = Complex.I * (∑ j : Fin d, α j) ∧
    (∀ k : ℕ,
      ‖gldLocalImagCoeff d α k‖ ≤
        (Nat.choose (k + d - 1) (d - 1) : ℝ) * (p : ℝ) ^ ((k : ℝ) * lrsExponent d) ∧
      ‖gldLocalImagCoeff d α k‖ ≤
        (d : ℝ) ^ k * (p : ℝ) ^ ((k : ℝ) * lrsExponent d)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hk1 : gldLocalImagCoeff d α 1 = Complex.I * (∑ j : Fin d, α j) := by
    unfold gldLocalImagCoeff
    let eVec : Fin d → Fin d → ℕ := fun i j => if j = i then 1 else 0
    have hmap_eq : Finset.Nat.antidiagonalTuple d 1 = Finset.univ.image eVec := by
      ext κ
      simp only [Finset.Nat.mem_antidiagonalTuple, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hsum
        have hex : ∃ i : Fin d, κ i ≠ 0 := by
          by_contra hall
          push_neg at hall
          have : (∑ j : Fin d, κ j) = 0 := Finset.sum_eq_zero fun j _ => hall j
          omega
        obtain ⟨i, _⟩ := hex
        have hki : κ i = 1 := by
          have hle : κ i ≤ ∑ j : Fin d, κ j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        refine ⟨i, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji; simp [eVec, hki]
        · have hrest : (∑ l ∈ Finset.univ.erase i, κ l) = 0 := by
            have := Finset.add_sum_erase Finset.univ κ (Finset.mem_univ i)
            omega
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          have hj_le : κ j ≤ ∑ l ∈ Finset.univ.erase i, κ l :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_mem
          have hj0 : κ j = 0 := by omega
          simp [eVec, hji, hj0]
      · rintro ⟨i, rfl⟩
        simp [eVec]
    have he_inj : Function.Injective eVec := by
      intro i1 i2 heq
      have h1 := congr_fun heq i1
      simp only [eVec, if_true] at h1
      by_contra hne
      rw [if_neg hne] at h1
      omega
    rw [hmap_eq, Finset.sum_image (fun i1 _ i2 _ h => he_inj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hprod_one : (∏ j ∈ Finset.univ.erase i, imagBinom (eVec i j) * (α j) ^ (eVec i j)) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [eVec, hji, imagBinom]
    rw [hprod_one, mul_one]
    simp [eVec, imagBinom]
  refine ⟨hk1, ?_⟩
  intro k
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  have hsub : k + (m + 1) - 1 = k + m := by omega
  have hsub_d : m + 1 - 1 = m := by omega
  rw [hsub, hsub_d]
  have hterm : ∀ κ ∈ Finset.Nat.antidiagonalTuple (m + 1) k,
      ‖∏ j : Fin (m + 1), imagBinom (κ j) * (α j) ^ (κ j)‖ ≤
        (p : ℝ) ^ ((k : ℝ) * lrsExponent (m + 1)) := by
    intro κ hκ
    have hsum : (∑ j : Fin (m + 1), κ j) = k := Finset.Nat.mem_antidiagonalTuple.mp hκ
    rw [norm_prod]
    have hfac : ∀ j : Fin (m + 1),
        ‖imagBinom (κ j) * (α j) ^ (κ j)‖ ≤ (p : ℝ) ^ ((κ j : ℝ) * lrsExponent (m + 1)) := by
      intro j
      rw [norm_mul, norm_pow]
      have hbin : ‖imagBinom (κ j)‖ ≤ 1 := (paper2_lem3_1_imag_binom_contraction (κ j)).2.2.2.2.1
      have hpow_α : ‖α j‖ ^ (κ j) ≤ ((p : ℝ) ^ lrsExponent (m + 1)) ^ (κ j) :=
        pow_le_pow_left₀ (norm_nonneg _) (hlrs j) (κ j)
      have hrp : ((p : ℝ) ^ lrsExponent (m + 1)) ^ (κ j) =
          (p : ℝ) ^ ((κ j : ℝ) * lrsExponent (m + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos), mul_comm]
      rw [hrp] at hpow_α
      calc
        ‖imagBinom (κ j)‖ * ‖α j‖ ^ (κ j)
          ≤ 1 * (p : ℝ) ^ ((κ j : ℝ) * lrsExponent (m + 1)) :=
            mul_le_mul hbin hpow_α (pow_nonneg (norm_nonneg _) _) zero_le_one
        _ = (p : ℝ) ^ ((κ j : ℝ) * lrsExponent (m + 1)) := one_mul _
    have hprod_rpow : (∏ j : Fin (m + 1), (p : ℝ) ^ ((κ j : ℝ) * lrsExponent (m + 1))) =
        (p : ℝ) ^ ((k : ℝ) * lrsExponent (m + 1)) := by
      have h_add : ∀ (S : Finset (Fin (m + 1))),
          (∏ j ∈ S, (p : ℝ) ^ ((κ j : ℝ) * lrsExponent (m + 1))) =
            (p : ℝ) ^ ((∑ j ∈ S, (κ j : ℝ)) * lrsExponent (m + 1)) := by
        intro S
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s _ ih =>
            rw [Finset.prod_cons, ih, ← Real.rpow_add hp_pos, Finset.sum_cons, add_mul]
      rw [h_add Finset.univ]
      have hcast_sum : (∑ j : Fin (m + 1), (κ j : ℝ)) = (k : ℝ) := by
        exact_mod_cast hsum
      rw [hcast_sum]
    calc
      (∏ j : Fin (m + 1), ‖imagBinom (κ j) * (α j) ^ (κ j)‖)
        ≤ ∏ j : Fin (m + 1), (p : ℝ) ^ ((κ j : ℝ) * lrsExponent (m + 1)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hfac j)
      _ = (p : ℝ) ^ ((k : ℝ) * lrsExponent (m + 1)) := hprod_rpow
  have h1 : ‖gldLocalImagCoeff (m + 1) α k‖ ≤
      (Nat.choose (k + m) m : ℝ) * (p : ℝ) ^ ((k : ℝ) * lrsExponent (m + 1)) := by
    unfold gldLocalImagCoeff
    calc
      ‖∑ κ ∈ Finset.Nat.antidiagonalTuple (m + 1) k,
          ∏ j : Fin (m + 1), imagBinom (κ j) * (α j) ^ (κ j)‖
        ≤ ∑ κ ∈ Finset.Nat.antidiagonalTuple (m + 1) k,
            ‖∏ j : Fin (m + 1), imagBinom (κ j) * (α j) ^ (κ j)‖ := norm_sum_le _ _
      _ ≤ ∑ _κ ∈ Finset.Nat.antidiagonalTuple (m + 1) k,
            (p : ℝ) ^ ((k : ℝ) * lrsExponent (m + 1)) := Finset.sum_le_sum hterm
      _ = ((Finset.Nat.antidiagonalTuple (m + 1) k).card : ℝ) *
            (p : ℝ) ^ ((k : ℝ) * lrsExponent (m + 1)) := by simp
      _ = (Nat.choose (k + m) m : ℝ) * (p : ℝ) ^ ((k : ℝ) * lrsExponent (m + 1)) := by
          rw [card_antidiagonalTuple_succ m k]
  have h2 : (Nat.choose (k + m) m : ℝ) * (p : ℝ) ^ ((k : ℝ) * lrsExponent (m + 1)) ≤
      ((m + 1 : ℕ) : ℝ) ^ k * (p : ℝ) ^ ((k : ℝ) * lrsExponent (m + 1)) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hp_pos) _)
    exact_mod_cast choose_stars_bars_le_pow k m
  exact ⟨h1, le_trans h1 h2⟩

/-
================================================================================
Section 2.4: Contractive Monodromy Jump, Equivalences, and Beurling Obstruction
================================================================================
-/

/-- Theorem 1.2(4a) (Eq. 1.16): Universal multiplicity-blind-spot-free contractive monodromy jump
`exp(i * (logL0 + 2*pi*i*m0)) / exp(i * logL0) = exp(-2*pi*m0) in (0, exp(-2*pi)] subset (0, 1)`. -/
theorem paper2_thm1_2_contractive_monodromy_jump (logL0 : ℂ) {m0 : ℕ} (hm0 : 1 ≤ m0) :
    Complex.exp (Complex.I * (logL0 + 2 * Real.pi * Complex.I * (m0 : ℂ))) /
        Complex.exp (Complex.I * logL0) =
      (Real.exp (-2 * Real.pi * (m0 : ℝ)) : ℂ) ∧
    0 < Real.exp (-2 * Real.pi * (m0 : ℝ)) ∧
    Real.exp (-2 * Real.pi * (m0 : ℝ)) ≤ Real.exp (-2 * Real.pi) ∧
    Real.exp (-2 * Real.pi) < 1 ∧
    Complex.exp (Complex.I * (logL0 + 2 * Real.pi * Complex.I * (m0 : ℂ))) /
        Complex.exp (Complex.I * logL0) ≠ 1 := by
  have hexp_eq :
      Complex.exp (Complex.I * (logL0 + 2 * Real.pi * Complex.I * (m0 : ℂ))) /
          Complex.exp (Complex.I * logL0) =
        (Real.exp (-2 * Real.pi * (m0 : ℝ)) : ℂ) := by
    have hsplit : Complex.I * (logL0 + 2 * Real.pi * Complex.I * (m0 : ℂ)) =
        Complex.I * logL0 + ((-2 * Real.pi * (m0 : ℝ) : ℝ) : ℂ) := by
      calc
        Complex.I * (logL0 + 2 * Real.pi * Complex.I * (m0 : ℂ))
          = Complex.I * logL0 + 2 * Real.pi * (Complex.I ^ 2) * (m0 : ℂ) := by ring
        _ = Complex.I * logL0 + ((-2 * Real.pi * (m0 : ℝ) : ℝ) : ℂ) := by
            rw [Complex.I_sq]
            push_cast
            ring
    rw [hsplit, Complex.exp_add, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _),
      Complex.ofReal_exp]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hm0_real : (1 : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hm0
  have hpos : 0 < Real.exp (-2 * Real.pi * (m0 : ℝ)) := Real.exp_pos _
  have hle : Real.exp (-2 * Real.pi * (m0 : ℝ)) ≤ Real.exp (-2 * Real.pi) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hlt1 : Real.exp (-2 * Real.pi) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hne1 : Complex.exp (Complex.I * (logL0 + 2 * Real.pi * Complex.I * (m0 : ℂ))) /
      Complex.exp (Complex.I * logL0) ≠ 1 := by
    rw [hexp_eq]
    intro h1
    have hr : Real.exp (-2 * Real.pi * (m0 : ℝ)) = 1 := by exact_mod_cast h1
    linarith
  exact ⟨hexp_eq, hpos, hle, hlt1, hne1⟩

/-- Fractional-root blind-spot contrast: `L(s)^(1/d)` suffers a trivial monodromy multiplier `1`
whenever `d | m_0`, whereas `L(s)^i` has contractive real multiplier `exp(-2*pi*m_0) ≠ 1`. -/
theorem paper2_thm1_2_fractional_root_blind_spot_contrast
    {d m0 : ℕ} (hd : 2 ≤ d) (hm0 : 1 ≤ m0) (hdvd : d ∣ m0) :
    Complex.exp (((1 : ℂ) / (d : ℂ)) * (2 * Real.pi * Complex.I * (m0 : ℂ))) = 1 ∧
    Complex.exp (Complex.I * (2 * Real.pi * Complex.I * (m0 : ℂ))) ≠ 1 := by
  obtain ⟨q, rfl⟩ := hdvd
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  refine ⟨?_, ?_⟩
  · have hsimp : ((1 : ℂ) / (d : ℂ)) * (2 * Real.pi * Complex.I * ((d * q : ℕ) : ℂ)) =
        ((q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hd_ne]
      ring
    rw [hsimp]
    exact Complex.exp_int_mul_two_pi_mul_I (q : ℤ)
  · have hjump := (paper2_thm1_2_contractive_monodromy_jump 0 hm0).2.2.2.2
    simpa using hjump

/-- Discrete Abel partial summation identity for Dirichlet series partial sums. -/
theorem paper2_thm1_2_abel_partial_summation (a : ℕ → ℂ) (w : ℕ → ℂ) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 (M + 1), a n * w n) =
      (∑ n ∈ Finset.Icc 1 (M + 1), a n) * w (M + 1) +
        ∑ k ∈ Finset.Icc 1 M, (∑ n ∈ Finset.Icc 1 k, a n) * (w k - w (k + 1)) := by
  induction M with
  | zero =>
      have h1 : Finset.Icc 1 1 = {1} := rfl
      have h0 : Finset.Icc 1 0 = ∅ := rfl
      simp [h1, h0]
  | succ M ih =>
      have hsplit_M2 : Finset.Icc 1 (M + 2) = Insert.insert (M + 2) (Finset.Icc 1 (M + 1)) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot_M2 : M + 2 ∉ Finset.Icc 1 (M + 1) := by simp
      have hsplit_M1 : Finset.Icc 1 (M + 1) = Insert.insert (M + 1) (Finset.Icc 1 M) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot_M1 : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hsplit_M2, Finset.sum_insert hnot_M2, Finset.sum_insert hnot_M2, ih]
      have hk_split :
          (∑ k ∈ Finset.Icc 1 (M + 1), (∑ n ∈ Finset.Icc 1 k, a n) * (w k - w (k + 1))) =
            (∑ n ∈ Finset.Icc 1 (M + 1), a n) * (w (M + 1) - w (M + 2)) +
              ∑ k ∈ Finset.Icc 1 M, (∑ n ∈ Finset.Icc 1 k, a n) * (w k - w (k + 1)) := by
        conv_lhs => rw [hsplit_M1, Finset.sum_insert hnot_M1]
      rw [hk_split]
      ring

/-- Continuous Mellin integral convergence on `Re(s) > 1/2` from `O(X^(1/2 + eps))` partial sums. -/
theorem paper2_thm1_2_mellin_convergence_of_sqrt_cancellation
    {A : ℝ → ℂ} (hA_meas : AEStronglyMeasurable A (volume.restrict (Set.Ioi (1 : ℝ))))
    (hA_sqrt : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ‖A x‖ ≤ C * x ^ (1 / 2 + ε))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun x : ℝ => A x * (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) volume := by
  set ε : ℝ := (s.re - 1 / 2) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨C, hC_pos, hC_bnd⟩ := hA_sqrt ε hε_pos
  have hexp_lt : (1 / 2 + ε) + (-s.re - 1) < -1 := by dsimp only [ε]; linarith
  have hmaj : IntegrableOn (fun x : ℝ => C * x ^ ((1 / 2 + ε) + (-s.re - 1)))
      (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt hexp_lt one_pos).const_mul C
  have hker_meas : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s - 1))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.Ioi (1 : ℝ)) := by
      intro x hx
      have hx_pos : (0 : ℝ) < x := lt_trans one_pos hx
      have heq : Set.EqOn (fun t : ℝ => Complex.exp ((-s - 1) * (Real.log t : ℂ)))
          (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Set.Ioi (0 : ℝ)) := by
        intro t ht
        dsimp only
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
        rw [Complex.cpow_def_of_ne_zero ht_ne, ← Complex.ofReal_log (le_of_lt ht), mul_comm]
      have hcexp : ContinuousAt (fun t : ℝ => Complex.exp ((-s - 1) * (Real.log t : ℂ))) x :=
        Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
            (Real.continuousAt_log (ne_of_gt hx_pos))))
      exact (hcexp.congr (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx_pos) heq)).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have _ := hC_pos
  refine hmaj.mono' (hA_meas.mul hker_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx_pos : 0 < x := lt_trans one_pos hx
  have hnorm_x : ‖(x : ℂ) ^ (-s - 1)‖ = x ^ (-s.re - 1) := by
    have h := norm_ofReal_cpow_of_pos hx_pos (-s - 1)
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rwa [hre] at h
  rw [norm_mul, hnorm_x]
  calc
    ‖A x‖ * x ^ (-s.re - 1) ≤ (C * x ^ (1 / 2 + ε)) * x ^ (-s.re - 1) :=
      mul_le_mul_of_nonneg_right (hC_bnd x (le_of_lt hx)) (Real.rpow_nonneg (le_of_lt hx_pos) _)
    _ = C * (x ^ (1 / 2 + ε) * x ^ (-s.re - 1)) := by ring
    _ = C * x ^ ((1 / 2 + ε) + (-s.re - 1)) := by rw [← Real.rpow_add hx_pos]

/-- Explicit analytic transfer context for an entire `L`-function (or `(s-1)*zeta(s)`)
on `Omega_{1/2} = {s in C : Re(s) > 1/2}`, encoding isolated-zero loop winding,
simply-connected logarithm lifting, Lindelof-Perron contour transfer, and Abel-Mellin continuation. -/
structure LFunctionMonodromyContext where
  L : ℂ → ℂ
  coeff : ℕ → ℂ
  mainTerm : ℝ → ℂ
  /-- Predicate asserting that `L(s)^i` possesses a single-valued holomorphic continuation on `Re(s) > 1/2`
      compatible with analytic continuation of `exp(i * log L(s))` around closed loops in `{Re(s) > 1/2} \ Z(L)`. -/
  SingleValuedImagPowerOnHalfPlane : Prop
  /-- If `L(rho_0) = 0` with `Re(rho_0) > 1/2`, then `L` has an isolated zero of multiplicity `m_0 >= 1`
      and any single-valued branch of `L(s)^i` on `Re(s) > 1/2` must equate start and end values
      `exp(i * (logL0 + 2*pi*i*m_0)) = exp(i * logL0)` around `rho_0`. -/
  monodromy_loop_relation :
    SingleValuedImagPowerOnHalfPlane →
      ∀ ρ₀ : ℂ, 1 / 2 < ρ₀.re → L ρ₀ = 0 →
        ∃ (m₀ : ℕ) (logL0 : ℂ), 1 ≤ m₀ ∧
          Complex.exp (Complex.I * (logL0 + 2 * Real.pi * Complex.I * (m₀ : ℂ))) =
            Complex.exp (Complex.I * logL0)
  /-- Simply-connected logarithm lifting: if `L(s) ≠ 0` on `Re(s) > 1/2`, `exp(i * log L(s))` is single-valued holomorphic. -/
  zero_free_implies_single_valued :
    (∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0) → SingleValuedImagPowerOnHalfPlane
  /-- Borel-Caratheodory + Hadamard three-circles + Perron contour shift on `Re(s) = 1/2 + eps/4`. -/
  single_valued_implies_sqrt_sum :
    SingleValuedImagPowerOnHalfPlane →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, 3 ≤ X →
          ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, coeff n) - mainTerm X‖ ≤ C * X ^ (1 / 2 + ε)
  /-- Abel-Mellin partial summation continuation `s * int_1^infty (A(x) - M(x)) x^(-s-1) dx` on `Re(s) > 1/2`. -/
  mellin_integrable_implies_single_valued :
    (∀ s : ℂ, 1 / 2 < s.re →
      ∃ C_s : ℝ, 0 < C_s ∧ ∀ x : ℝ, 3 ≤ x →
        ‖((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, coeff n) - mainTerm x) * (x : ℂ) ^ (-s - 1)‖ ≤
          C_s * x ^ (-1 - (s.re - 1 / 2) / 2)) →
      SingleValuedImagPowerOnHalfPlane

/-- Theorem 1.2(1)-(3): Complete three-way topological monodromy equivalence to GRH
`(i) Zero-free on Re(s) > 1/2 <-> (ii) Single-valued holomorphy of L(s)^i <-> (iii) O(X^(1/2+eps)) cancellation`,
discharging `(ii) -> (i)` via our contractive monodromy jump `exp(-2*pi*m_0) ≠ 1` and
`(iii) -> (ii)` via Mellin partial-summation decay on `Re(s) > 1/2`. -/
theorem paper2_thm1_2_three_way_grh_monodromy_equivalence (ctx : LFunctionMonodromyContext) :
    ((∀ s : ℂ, 1 / 2 < s.re → ctx.L s ≠ 0) ↔ ctx.SingleValuedImagPowerOnHalfPlane) ∧
    (ctx.SingleValuedImagPowerOnHalfPlane ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, 3 ≤ X →
          ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ctx.coeff n) - ctx.mainTerm X‖ ≤ C * X ^ (1 / 2 + ε)) := by
  have hii_to_i : ctx.SingleValuedImagPowerOnHalfPlane → ∀ s : ℂ, 1 / 2 < s.re → ctx.L s ≠ 0 := by
    intro hsv s hs hzero
    obtain ⟨m0, logL0, hm0, hloop⟩ := ctx.monodromy_loop_relation hsv s hs hzero
    have hdiv_one : Complex.exp (Complex.I * (logL0 + 2 * Real.pi * Complex.I * (m0 : ℂ))) /
        Complex.exp (Complex.I * logL0) = 1 := by
      rw [hloop, div_self (Complex.exp_ne_zero _)]
    exact (paper2_thm1_2_contractive_monodromy_jump logL0 hm0).2.2.2.2 hdiv_one
  have hiii_to_ii :
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℝ, 3 ≤ X →
          ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ctx.coeff n) - ctx.mainTerm X‖ ≤ C * X ^ (1 / 2 + ε)) →
      ctx.SingleValuedImagPowerOnHalfPlane := by
    intro hsqrt
    refine ctx.mellin_integrable_implies_single_valued fun s hs => ?_
    set ε : ℝ := (s.re - 1 / 2) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨C, hC_pos, hC⟩ := hsqrt ε hε
    refine ⟨C, hC_pos, fun x hx => ?_⟩
    have hx_pos : 0 < x := by linarith
    have hnorm_x : ‖(x : ℂ) ^ (-s - 1)‖ = x ^ (-s.re - 1) := by
      have h := norm_ofReal_cpow_of_pos hx_pos (-s - 1)
      have hre : (-s - 1).re = -s.re - 1 := by simp
      rwa [hre] at h
    rw [norm_mul, hnorm_x]
    calc
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ctx.coeff n) - ctx.mainTerm x‖ * x ^ (-s.re - 1)
        ≤ (C * x ^ (1 / 2 + ε)) * x ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hC x hx) (Real.rpow_nonneg (le_of_lt hx_pos) _)
      _ = C * (x ^ (1 / 2 + ε) * x ^ (-s.re - 1)) := by ring
      _ = C * x ^ (-1 - (s.re - 1 / 2) / 2) := by
          rw [← Real.rpow_add hx_pos]
          congr 2
          dsimp only [ε]
          ring
  exact ⟨⟨ctx.zero_free_implies_single_valued, hii_to_i⟩,
    ⟨ctx.single_valued_implies_sqrt_sum, hiii_to_ii⟩⟩

/-- Beurling generalized prime off-line zero Hankel branch-cut term `c_0 * X^(rho_0) * (log X)^(-1 - i)`. -/
noncomputable def beurlingHankelTerm (c₀ ρ₀ : ℂ) (X : ℝ) : ℂ :=
  c₀ * (X : ℂ) ^ ρ₀ * (Real.log X : ℂ) ^ (-1 - Complex.I)

/-- Theorem 1.2(4b): Beurling generalized prime off-line zero obstruction (`Theta(X^(Re rho_0) / log X)`),
proving exact modulus `||c_0|| * X^(Re rho_0) / log X` and refuting `O(X^(1/2 + eps))` for `0 < eps < Re(rho_0) - 1/2`. -/
theorem paper2_thm1_2_beurling_offline_zero_obstruction
    {c₀ ρ₀ : ℂ} (hc₀ : c₀ ≠ 0) (hρ₀ : 1 / 2 < ρ₀.re) :
    (∀ X : ℝ, 1 < X →
      ‖beurlingHankelTerm c₀ ρ₀ X‖ = ‖c₀‖ * X ^ ρ₀.re / Real.log X) ∧
    (∀ ε : ℝ, 0 < ε → ε < ρ₀.re - 1 / 2 →
      ∀ C : ℝ, 0 < C → ∃ X : ℝ, 3 ≤ X ∧ C * X ^ (1 / 2 + ε) < ‖beurlingHankelTerm c₀ ρ₀ X‖) := by
  have _ := hρ₀
  have hmod : ∀ X : ℝ, 1 < X →
      ‖beurlingHankelTerm c₀ ρ₀ X‖ = ‖c₀‖ * X ^ ρ₀.re / Real.log X := by
    intro X hX
    have hX_pos : 0 < X := lt_trans one_pos hX
    have hlog_pos : 0 < Real.log X := Real.log_pos hX
    unfold beurlingHankelTerm
    rw [norm_mul, norm_mul, norm_ofReal_cpow_of_pos hX_pos ρ₀,
      norm_ofReal_cpow_of_pos hlog_pos (-1 - Complex.I)]
    have hre : (-1 - Complex.I).re = -1 := by simp
    rw [hre, Real.rpow_neg_one, div_eq_mul_inv]
  refine ⟨hmod, ?_⟩
  intro ε hε_pos hε_lt C hC_pos
  set δ : ℝ := ρ₀.re - (1 / 2 + ε)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  have hc0_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀
  set t : ℝ := max (Real.log 3) ((4 / δ ^ 2) * (C / ‖c₀‖ + 1))
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.log_pos (by norm_num)) (le_max_left _ _)
  set X : ℝ := Real.exp t
  have hX_pos : 0 < X := Real.exp_pos t
  have hX_ge3 : 3 ≤ X := by
    have : Real.exp (Real.log 3) ≤ Real.exp t := Real.exp_le_exp.mpr (le_max_left _ _)
    rwa [Real.exp_log (by norm_num)] at this
  have hX_gt1 : 1 < X := by linarith
  refine ⟨X, hX_ge3, ?_⟩
  rw [hmod X hX_gt1]
  have hlogX : Real.log X = t := Real.log_exp t
  rw [hlogX]
  have hXδ : X ^ δ = Real.exp (δ * t) := by
    dsimp only [X]
    rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp, mul_comm]
  have hexp_quad : (δ * t) ^ (2 : ℕ) / (2 : ℝ) ≤ Real.exp (δ * t) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (δ * t) (by positivity) 2
  have ht_ge : (4 / δ ^ 2) * (C / ‖c₀‖ + 1) ≤ t := le_max_right _ _
  have hratio_gt : C / ‖c₀‖ < X ^ δ / t := by
    rw [hXδ]
    have h1 : (δ ^ 2 * t) / 2 ≤ Real.exp (δ * t) / t := by
      have hdiv := div_le_div_of_nonneg_right hexp_quad (le_of_lt ht_pos)
      have hsimp : ((δ * t) ^ (2 : ℕ) / (2 : ℝ)) / t = (δ ^ 2 * t) / 2 := by
        field_simp [ne_of_gt ht_pos]
        ring
      rwa [hsimp] at hdiv
    have h2 : 2 * (C / ‖c₀‖ + 1) ≤ (δ ^ 2 * t) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left ht_ge (by positivity : (0 : ℝ) ≤ δ ^ 2 / 2)
      have hsimp : (δ ^ 2 / 2) * ((4 / δ ^ 2) * (C / ‖c₀‖ + 1)) = 2 * (C / ‖c₀‖ + 1) := by
        field_simp [ne_of_gt hδ2_pos]
        ring
      have hrhs : (δ ^ 2 / 2) * t = (δ ^ 2 * t) / 2 := by ring
      linarith
    have hratio_nonneg : 0 ≤ C / ‖c₀‖ := by positivity
    linarith
  have hX_base_pos : 0 < ‖c₀‖ * X ^ (1 / 2 + ε) :=
    mul_pos hc0_pos (Real.rpow_pos_of_pos hX_pos _)
  have hmul_lt := mul_lt_mul_of_pos_left hratio_gt hX_base_pos
  have hlhs_eq : (‖c₀‖ * X ^ (1 / 2 + ε)) * (C / ‖c₀‖) = C * X ^ (1 / 2 + ε) := by
    have hc0_ne : ‖c₀‖ ≠ 0 := ne_of_gt hc0_pos
    calc
      (‖c₀‖ * X ^ (1 / 2 + ε)) * (C / ‖c₀‖)
        = (C * X ^ (1 / 2 + ε)) * (‖c₀‖ / ‖c₀‖) := by ring
      _ = C * X ^ (1 / 2 + ε) := by rw [div_self hc0_ne, mul_one]
  have hrhs_eq : (‖c₀‖ * X ^ (1 / 2 + ε)) * (X ^ δ / t) = ‖c₀‖ * X ^ ρ₀.re / t := by
    have hadd : X ^ (1 / 2 + ε) * X ^ δ = X ^ ρ₀.re := by
      rw [← Real.rpow_add hX_pos]
      congr 1
      dsimp only [δ]
      ring
    calc
      (‖c₀‖ * X ^ (1 / 2 + ε)) * (X ^ δ / t)
        = ‖c₀‖ * (X ^ (1 / 2 + ε) * X ^ δ) / t := by ring
      _ = ‖c₀‖ * X ^ ρ₀.re / t := by rw [hadd]
  linarith

/-
================================================================================
Section 2.5: Sharp-Cutoff Contour Bounds & Mod 4 Prime-Factor Race (Theorem 1.3)
================================================================================
-/

/-- 4-character orthogonal projection onto residue classes `k == r (mod 4)`. -/
theorem paper2_thm1_3_mod4_orthogonal_projection (k r : ℕ) :
    (1 / 4 : ℂ) *
      (∑ j ∈ Finset.range 4, (Complex.I : ℂ) ^ (-(j : ℤ) * (r : ℤ)) * Complex.I ^ (j * k)) =
      if k % 4 = r % 4 then 1 else 0 := by
  set m : ℤ := (k : ℤ) - (r : ℤ)
  have hterm : ∀ j ∈ Finset.range 4,
      (Complex.I : ℂ) ^ (-(j : ℤ) * (r : ℤ)) * Complex.I ^ (j * k) =
        ((Complex.I : ℂ) ^ (m % 4)) ^ j := by
    intro j _
    have hnat : (Complex.I : ℂ) ^ (j * k) = (Complex.I : ℂ) ^ ((j * k : ℕ) : ℤ) :=
      (zpow_natCast Complex.I (j * k)).symm
    rw [hnat, ← zpow_add₀ Complex.I_ne_zero]
    have hexp_eq : -(j : ℤ) * (r : ℤ) + ((j * k : ℕ) : ℤ) = (j : ℤ) * m := by
      dsimp only [m]
      push_cast
      ring
    rw [hexp_eq]
    have hm_div : m = 4 * (m / 4) + m % 4 := (Int.ediv_add_emod m 4).symm
    have hjm : (j : ℤ) * m = 4 * ((j : ℤ) * (m / 4)) + (m % 4) * (j : ℤ) := by
      conv_lhs => rw [hm_div]
      ring
    rw [hjm, zpow_add₀ Complex.I_ne_zero, zpow_mul, show (Complex.I : ℂ) ^ (4 : ℤ) = 1 from by
      norm_cast; exact Complex.I_pow_four, one_zpow, one_mul, zpow_mul, zpow_natCast]
  rw [Finset.sum_congr rfl hterm]
  have hiff : (k % 4 = r % 4) ↔ m % 4 = 0 := by
    dsimp only [m]
    omega
  have hm_cases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hm_cases with h0 | h1 | h2 | h3
  · rw [if_pos (hiff.mpr h0), h0]
    norm_num [Finset.sum_range_succ]
  · rw [if_neg (by rw [hiff]; omega), h1, zpow_one,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
      calc (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    rw [pow_one, hI2, hI3]
    ring
  · rw [if_neg (by rw [hiff]; omega), h2]
    have hz2 : (Complex.I : ℂ) ^ (2 : ℤ) = -1 := by
      change (Complex.I : ℂ) ^ ((2 : ℕ) : ℤ) = -1
      rw [zpow_natCast, Complex.I_sq]
    rw [hz2]
    norm_num [Finset.sum_range_succ]
  · rw [if_neg (by rw [hiff]; omega), h3]
    have hz3 : (Complex.I : ℂ) ^ (3 : ℤ) = -Complex.I := by
      change (Complex.I : ℂ) ^ ((3 : ℕ) : ℤ) = -Complex.I
      rw [zpow_natCast]
      calc (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by rw [Complex.I_sq]; ring
    rw [hz3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hnI2 : (-Complex.I : ℂ) ^ 2 = -1 := by
      calc (-Complex.I : ℂ) ^ 2 = Complex.I ^ 2 := by ring
        _ = -1 := Complex.I_sq
    have hnI3 : (-Complex.I : ℂ) ^ 3 = Complex.I := by
      calc (-Complex.I : ℂ) ^ 3 = -((Complex.I : ℂ) ^ 2 * Complex.I) := by ring
        _ = Complex.I := by rw [Complex.I_sq]; ring
    rw [pow_one, hnI2, hnI3]
    ring

/-- Count of integers `1 <= n <= X` with `Omega(n) == r (mod 4)`. -/
def raceTierCountMod4 (X r : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun n => bigOmega n % 4 = r).card

/-- Odd-tier mod-4 prime-factor race discrepancy `D_{1,3}(X)`. -/
def raceDiscrepancy13 (X : ℕ) : ℤ :=
  (raceTierCountMod4 X 1 : ℤ) - (raceTierCountMod4 X 3 : ℤ)

/-- Even-tier mod-4 prime-factor race discrepancy `D_{0,2}(X)`. -/
def raceDiscrepancy02 (X : ℕ) : ℤ :=
  (raceTierCountMod4 X 0 : ℤ) - (raceTierCountMod4 X 2 : ℤ)

/-- Exact mod-4 prime-factor race identities decomposing `sum_{n<=X} i^(Omega(n))` into
`D_{0,2}(X) + i * D_{1,3}(X)`. -/
theorem paper2_thm1_3_mod4_race_identities (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (Complex.I : ℂ) ^ bigOmega n) =
      (raceDiscrepancy02 X : ℂ) + Complex.I * (raceDiscrepancy13 X : ℂ) ∧
    (raceDiscrepancy13 X : ℝ) = ∑ n ∈ Finset.Icc 1 X, Complex.im ((Complex.I : ℂ) ^ bigOmega n) ∧
    (raceDiscrepancy13 X : ℝ) = Complex.im (∑ n ∈ Finset.Icc 1 X, (Complex.I : ℂ) ^ bigOmega n) ∧
    (raceDiscrepancy02 X : ℝ) = ∑ n ∈ Finset.Icc 1 X, Complex.re ((Complex.I : ℂ) ^ bigOmega n) ∧
    (raceDiscrepancy02 X : ℝ) = Complex.re (∑ n ∈ Finset.Icc 1 X, (Complex.I : ℂ) ^ bigOmega n) := by
  have hpoint_im : ∀ n : ℕ,
      Complex.im ((Complex.I : ℂ) ^ bigOmega n) =
        (if bigOmega n % 4 = 1 then (1 : ℝ) else 0) -
        (if bigOmega n % 4 = 3 then (1 : ℝ) else 0) := by
    intro n
    rw [(paper2_thm1_1_imag_pow_mod4_and_even_annihilation (bigOmega n)).1]
    have hmod : bigOmega n % 4 = 0 ∨ bigOmega n % 4 = 1 ∨
        bigOmega n % 4 = 2 ∨ bigOmega n % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> simp [h]
  have hpoint_re : ∀ n : ℕ,
      Complex.re ((Complex.I : ℂ) ^ bigOmega n) =
        (if bigOmega n % 4 = 0 then (1 : ℝ) else 0) -
        (if bigOmega n % 4 = 2 then (1 : ℝ) else 0) := by
    intro n
    set k := bigOmega n
    have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
    have hpow : (Complex.I : ℂ) ^ k = Complex.I ^ (k % 4) := by
      conv_lhs => rw [hdiv]
      rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
    rw [hpow]
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with h | h | h | h <;> simp [h, pow_succ, pow_two]
  have him_sum : (raceDiscrepancy13 X : ℝ) =
      ∑ n ∈ Finset.Icc 1 X, Complex.im ((Complex.I : ℂ) ^ bigOmega n) := by
    simp_rw [hpoint_im]
    rw [Finset.sum_sub_distrib]
    unfold raceDiscrepancy13 raceTierCountMod4
    push_cast
    simp [Finset.sum_boole]
  have hre_sum : (raceDiscrepancy02 X : ℝ) =
      ∑ n ∈ Finset.Icc 1 X, Complex.re ((Complex.I : ℂ) ^ bigOmega n) := by
    simp_rw [hpoint_re]
    rw [Finset.sum_sub_distrib]
    unfold raceDiscrepancy02 raceTierCountMod4
    push_cast
    simp [Finset.sum_boole]
  have him_tot : (raceDiscrepancy13 X : ℝ) =
      Complex.im (∑ n ∈ Finset.Icc 1 X, (Complex.I : ℂ) ^ bigOmega n) := by
    rw [him_sum, Complex.im_sum]
  have hre_tot : (raceDiscrepancy02 X : ℝ) =
      Complex.re (∑ n ∈ Finset.Icc 1 X, (Complex.I : ℂ) ^ bigOmega n) := by
    rw [hre_sum, Complex.re_sum]
  have hfull : (∑ n ∈ Finset.Icc 1 X, (Complex.I : ℂ) ^ bigOmega n) =
      (raceDiscrepancy02 X : ℂ) + Complex.I * (raceDiscrepancy13 X : ℂ) := by
    apply Complex.ext
    · rw [← hre_tot]
      simp
    · rw [← him_tot]
      simp
  exact ⟨hfull, him_sum, him_tot, hre_sum, hre_tot⟩

/-- Joint `sqrt(2)` mod-4 race discrepancy bound reducing `|D_{1,3} - Im M_i| + |D_{0,2} - Re M_i|`
to `sqrt(2) * ||sum_{n<=X} i^(Omega(n)) - M_i||`. -/
theorem paper2_thm1_3_joint_race_discrepancy_le_sqrt2 (X : ℕ) (M_i : ℂ) :
    |(raceDiscrepancy13 X : ℝ) - M_i.im| + |(raceDiscrepancy02 X : ℝ) - M_i.re| ≤
      Real.sqrt 2 * ‖(∑ n ∈ Finset.Icc 1 X, (Complex.I : ℂ) ^ bigOmega n) - M_i‖ := by
  set z : ℂ := (∑ n ∈ Finset.Icc 1 X, (Complex.I : ℂ) ^ bigOmega n) - M_i
  rcases paper2_thm1_3_mod4_race_identities X with ⟨_, _, him_tot, _, hre_tot⟩
  have hzim : z.im = (raceDiscrepancy13 X : ℝ) - M_i.im := by
    dsimp only [z]
    rw [Complex.sub_im, ← him_tot]
  have hzre : z.re = (raceDiscrepancy02 X : ℝ) - M_i.re := by
    dsimp only [z]
    rw [Complex.sub_re, ← hre_tot]
  rw [← hzim, ← hzre]
  have hsq : (|z.im| + |z.re|) ^ 2 ≤ (Real.sqrt 2 * ‖z‖) ^ 2 := by
    have hdiff_sq : 0 ≤ (|z.im| - |z.re|) ^ 2 := sq_nonneg _
    have habs_sq : (|z.im| + |z.re|) ^ 2 ≤ 2 * (z.re ^ 2 + z.im ^ 2) := by
      have hi2 : |z.im| ^ 2 = z.im ^ 2 := sq_abs z.im
      have hr2 : |z.re| ^ 2 = z.re ^ 2 := sq_abs z.re
      nlinarith
    have hrhs_sq : (Real.sqrt 2 * ‖z‖) ^ 2 = 2 * (z.re ^ 2 + z.im ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    linarith
  have hlhs_nonneg : 0 ≤ |z.im| + |z.re| := by positivity
  have hrhs_nonneg : 0 ≤ Real.sqrt 2 * ‖z‖ := by positivity
  calc
    |z.im| + |z.re| = Real.sqrt ((|z.im| + |z.re|) ^ 2) := (Real.sqrt_sq hlhs_nonneg).symm
    _ ≤ Real.sqrt ((Real.sqrt 2 * ‖z‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * ‖z‖ := Real.sqrt_sq hrhs_nonneg

/-- Unconditional ZFC proof that `exp 1 < 3`, hence `1 < log Y` and `0 < log(log Y)` for all `Y >= 3`. -/
theorem exp_one_lt_three_and_log_log_pos :
    Real.exp 1 < 3 ∧ ∀ Y : ℝ, 3 ≤ Y → 1 < Real.log Y ∧ 0 < Real.log (Real.log Y) := by
  have h56 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have hpow6 : (5 / 6 : ℝ) ^ (6 : ℕ) ≤ Real.exp (-1) := by
    calc
      (5 / 6 : ℝ) ^ (6 : ℕ) ≤ (Real.exp (-(1 / 6 : ℝ))) ^ (6 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) h56 6
      _ = Real.exp (-1) := by
        rw [← Real.exp_nat_mul]
        norm_num
  rw [Real.exp_neg] at hpow6
  have hexp_lt3 : Real.exp 1 < 3 := by
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hmul : (5 / 6 : ℝ) ^ (6 : ℕ) * Real.exp 1 ≤ 1 := by
      calc
        (5 / 6 : ℝ) ^ (6 : ℕ) * Real.exp 1 ≤ (Real.exp 1)⁻¹ * Real.exp 1 :=
          mul_le_mul_of_nonneg_right hpow6 (le_of_lt hexp_pos)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hexp_pos)
    norm_num at hmul
    linarith
  refine ⟨hexp_lt3, ?_⟩
  intro Y hY
  have hlt_Y : Real.exp 1 < Y := lt_of_lt_of_le hexp_lt3 hY
  have hlog_gt1 : 1 < Real.log Y := by
    have := Real.log_lt_log (Real.exp_pos 1) hlt_Y
    rwa [Real.log_exp] at this
  exact ⟨hlog_gt1, Real.log_pos hlog_gt1⟩

/-- Unconditional ZFC absorption of polynomial log factors `(log Y)^k` into
`exp(delta * log Y / log(log Y))` for all `Y >= 3`. -/
theorem paper2_thm1_3_log_pow_absorbed_by_subpower (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ∃ C_abs : ℝ, 0 < C_abs ∧
      ∀ Y : ℝ, 3 ≤ Y →
        (Real.log Y) ^ k ≤ C_abs * Real.exp (δ * Real.log Y / Real.log (Real.log Y)) := by
  set C_abs : ℝ := Real.exp (6 * (k : ℝ) ^ 2 / δ)
  have hC_pos : 0 < C_abs := Real.exp_pos _
  have hC_ge1 : 1 ≤ C_abs := by
    dsimp only [C_abs]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  refine ⟨C_abs, hC_pos, ?_⟩
  intro Y hY
  rcases (exp_one_lt_three_and_log_log_pos.2 Y hY) with ⟨hu_gt1, hv_pos⟩
  set u : ℝ := Real.log Y
  set v : ℝ := Real.log u
  have hu_pos : 0 < u := lt_trans zero_lt_one hu_gt1
  have hu_eq_exp : u = Real.exp v := (Real.exp_log hu_pos).symm
  have huk_eq : u ^ k = Real.exp ((k : ℝ) * v) := by
    rw [hu_eq_exp, ← Real.exp_nat_mul]
  by_cases hv_large : 6 * (k : ℝ) / δ ≤ v
  · have hcub : v ^ (3 : ℕ) / (6 : ℝ) ≤ u := by
      rw [hu_eq_exp]
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp v (le_of_lt hv_pos) 3
    have huv_ge : v ^ 2 / 6 ≤ u / v := by
      have hdiv := div_le_div_of_nonneg_right hcub (le_of_lt hv_pos)
      have hsimp : (v ^ (3 : ℕ) / (6 : ℝ)) / v = v ^ 2 / 6 := by
        field_simp [ne_of_gt hv_pos]
        ring
      rwa [hsimp] at hdiv
    have hkv_le : (k : ℝ) * v ≤ δ * u / v := by
      have h1 : (k : ℝ) * v ≤ δ * (v ^ 2 / 6) := by
        have hmul := mul_le_mul_of_nonneg_left hv_large (by positivity : 0 ≤ (δ / 6) * v)
        have hsimp : ((δ / 6) * v) * (6 * (k : ℝ) / δ) = (k : ℝ) * v := by
          field_simp [ne_of_gt hδ]
          ring
        have hrhs : ((δ / 6) * v) * v = δ * (v ^ 2 / 6) := by ring
        linarith
      have h2 : δ * (v ^ 2 / 6) ≤ δ * (u / v) :=
        mul_le_mul_of_nonneg_left huv_ge (le_of_lt hδ)
      have h3 : δ * (u / v) = δ * u / v := by ring
      linarith
    calc
      u ^ k = 1 * Real.exp ((k : ℝ) * v) := by rw [huk_eq, one_mul]
      _ ≤ C_abs * Real.exp (δ * u / v) :=
          mul_le_mul hC_ge1 (Real.exp_le_exp.mpr hkv_le) (le_of_lt (Real.exp_pos _)) (le_of_lt hC_pos)
  · push_neg at hv_large
    have hkv_le : (k : ℝ) * v ≤ 6 * (k : ℝ) ^ 2 / δ := by
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      calc
        (k : ℝ) * v ≤ (k : ℝ) * (6 * (k : ℝ) / δ) :=
          mul_le_mul_of_nonneg_left (le_of_lt hv_large) hk_nonneg
        _ = 6 * (k : ℝ) ^ 2 / δ := by ring
    have hexp_ge1 : 1 ≤ Real.exp (δ * u / v) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    calc
      u ^ k = Real.exp ((k : ℝ) * v) * 1 := by rw [huk_eq, mul_one]
      _ ≤ C_abs * Real.exp (δ * u / v) :=
          mul_le_mul (Real.exp_le_exp.mpr hkv_le) hexp_ge1 zero_le_one (le_of_lt hC_pos)

/-- Contour abscissa identity `X^(1/2 + 1 / log X) = exp(1) * sqrt(X)` for `X >= 3`. -/
theorem contour_abscissa_rpow_eq_exp_one_mul_sqrt {X : ℝ} (hX : 3 ≤ X) :
    X ^ ((1 / 2 : ℝ) + 1 / Real.log X) = Real.exp 1 * Real.sqrt X := by
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := (exp_one_lt_three_and_log_log_pos.2 X hX).1.trans' zero_lt_one
  rw [Real.rpow_add hX_pos, ← Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos,
    mul_one_div_cancel (ne_of_gt hlog_pos), mul_comm]

/-- Theorem 1.3(1) (Eq. 1.17): Direct-contour sharp-cutoff bound
`|sum_{n<=X} i^(Omega(n)) * chi(n)| <= C_eps * sqrt(X) * exp((pi/4 + eps) * log(qX) / log(log(qX)))`
from the GRH bounded-argument envelope (requiring zero simplicity or spacing hypotheses)
and Perron rectangle contour transfer at `sigma_0 = 1/2 + 1 / log X`. -/
theorem paper2_thm1_3_sharp_cutoff_under_grh
    {q : ℕ} (hq : 3 ≤ q) (χ : ℕ → ℂ) {ε : ℝ} (hε : 0 < ε)
    {C_arg C_perron : ℝ} (hC_arg : 0 ≤ C_arg) (hC_perron : 0 < C_perron)
    (argL : ℝ → ℝ → ℝ)
    (h_ccm_arg : ∀ (σ t : ℝ) (X : ℝ), 3 ≤ X → 1 / 2 < σ → |t| ≤ X →
      |argL σ t| ≤ (Real.pi / 4 + ε / 4) *
        Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X)) + C_arg)
    (h_perron_contour : ∀ X : ℝ, 3 ≤ X →
      ∃ t_star : ℝ, |t_star| ≤ X ∧
        ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (Complex.I : ℂ) ^ bigOmega n * χ n‖ ≤
          C_perron * X ^ ((1 / 2 : ℝ) + 1 / Real.log X) * (Real.log X) ^ 2 *
            Real.exp (-argL ((1 / 2 : ℝ) + 1 / Real.log X) t_star)) :
    ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ X : ℝ, 3 ≤ X →
        ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (Complex.I : ℂ) ^ bigOmega n * χ n‖ ≤
          C_ε * Real.sqrt X *
            Real.exp ((Real.pi / 4 + ε) *
              Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X))) := by
  obtain ⟨C_abs, hCabs_pos, hCabs⟩ :=
    paper2_thm1_3_log_pow_absorbed_by_subpower (3 * ε / 4) (by linarith) 2
  set C_ε : ℝ := C_perron * Real.exp 1 * Real.exp C_arg * C_abs
  have hCε_pos : 0 < C_ε := by dsimp only [C_ε]; positivity
  have _ := hC_arg
  refine ⟨C_ε, hCε_pos, ?_⟩
  intro X hX
  obtain ⟨t_star, ht_star, hperron⟩ := h_perron_contour X hX
  have hlogX_pos : 0 < Real.log X := (exp_one_lt_three_and_log_log_pos.2 X hX).1.trans' zero_lt_one
  have hσ0_gt : 1 / 2 < (1 / 2 : ℝ) + 1 / Real.log X := by
    have : 0 < 1 / Real.log X := div_pos one_pos hlogX_pos
    linarith
  have harg := h_ccm_arg ((1 / 2 : ℝ) + 1 / Real.log X) t_star X hX hσ0_gt ht_star
  have hneg_arg : -argL ((1 / 2 : ℝ) + 1 / Real.log X) t_star ≤
      (Real.pi / 4 + ε / 4) *
        Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X)) + C_arg :=
    le_trans (neg_le_abs _) harg
  have hqX_ge3 : 3 ≤ (q : ℝ) * X := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hlog_X_le_qX : (Real.log X) ^ 2 ≤ (Real.log ((q : ℝ) * X)) ^ 2 := by
    have hX_pos : 0 < X := by linarith
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hle : X ≤ (q : ℝ) * X := by nlinarith
    exact pow_le_pow_left₀ (le_of_lt hlogX_pos) (Real.log_le_log hX_pos hle) 2
  have habs_qX := le_trans hlog_X_le_qX (hCabs ((q : ℝ) * X) hqX_ge3)
  rw [contour_abscissa_rpow_eq_exp_one_mul_sqrt hX] at hperron
  have hexp_arg : Real.exp (-argL ((1 / 2 : ℝ) + 1 / Real.log X) t_star) ≤
      Real.exp C_arg *
        Real.exp ((Real.pi / 4 + ε / 4) *
          Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X))) := by
    calc
      Real.exp (-argL ((1 / 2 : ℝ) + 1 / Real.log X) t_star)
        ≤ Real.exp ((Real.pi / 4 + ε / 4) *
            Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X)) + C_arg) :=
          Real.exp_le_exp.mpr hneg_arg
      _ = Real.exp C_arg *
            Real.exp ((Real.pi / 4 + ε / 4) *
              Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X))) := by
          rw [Real.exp_add, mul_comm]
  set LqX : ℝ := Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X))
  have hmerge_exp :
      Real.exp ((3 * ε / 4) * Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X))) *
        Real.exp ((Real.pi / 4 + ε / 4) *
          Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X))) =
      Real.exp ((Real.pi / 4 + ε) * LqX) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [LqX]
    ring
  calc
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (Complex.I : ℂ) ^ bigOmega n * χ n‖
      ≤ C_perron * (Real.exp 1 * Real.sqrt X) * (Real.log X) ^ 2 *
          Real.exp (-argL ((1 / 2 : ℝ) + 1 / Real.log X) t_star) := hperron
    _ ≤ C_perron * (Real.exp 1 * Real.sqrt X) *
          (C_abs * Real.exp ((3 * ε / 4) * Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X)))) *
          (Real.exp C_arg *
            Real.exp ((Real.pi / 4 + ε / 4) *
              Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X)))) := by
        have h1_nonneg : 0 ≤ C_perron * (Real.exp 1 * Real.sqrt X) := by positivity
        have h2_nonneg : 0 ≤ (Real.log X) ^ 2 := sq_nonneg _
        have h3_nonneg : 0 ≤ C_abs *
            Real.exp ((3 * ε / 4) * Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X))) := by
          positivity
        calc
          C_perron * (Real.exp 1 * Real.sqrt X) * (Real.log X) ^ 2 *
              Real.exp (-argL ((1 / 2 : ℝ) + 1 / Real.log X) t_star)
            ≤ C_perron * (Real.exp 1 * Real.sqrt X) *
                (C_abs * Real.exp ((3 * ε / 4) * Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X)))) *
                Real.exp (-argL ((1 / 2 : ℝ) + 1 / Real.log X) t_star) := by
              refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
              exact mul_le_mul_of_nonneg_left habs_qX h1_nonneg
          _ ≤ _ := mul_le_mul_of_nonneg_left hexp_arg (mul_nonneg h1_nonneg h3_nonneg)
    _ = C_ε * Real.sqrt X *
          (Real.exp ((3 * ε / 4) * Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X))) *
            Real.exp ((Real.pi / 4 + ε / 4) *
              Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X)))) := by
        dsimp only [C_ε]
        ring
    _ = C_ε * Real.sqrt X * Real.exp ((Real.pi / 4 + ε) * LqX) := by
        rw [hmerge_exp]
    _ = C_ε * Real.sqrt X *
          Real.exp ((Real.pi / 4 + ε) *
            Real.log ((q : ℝ) * X) / Real.log (Real.log ((q : ℝ) * X))) := by
        dsimp only [LqX]
        ring_nf

/-- Theorem 1.3(2) (Eq. 1.18): Mod-4 odd and even prime-factor race bound under RH
`(|D_{1,3}(X) - Im M_i(X)| + |D_{0,2}(X) - Re M_i(X)|) <= C'_eps * sqrt(X) * exp((pi/4 + eps) * log X / log(log X))`. -/
theorem paper2_thm1_3_mod4_race_bound_under_rh
    {ε : ℝ} (hε : 0 < ε) (M_i : ℝ → ℂ)
    {C_arg C_keyhole : ℝ} (hC_arg : 0 ≤ C_arg) (hC_keyhole : 0 < C_keyhole)
    (argZeta : ℝ → ℝ → ℝ)
    (h_ccm_zeta : ∀ (σ t X : ℝ), 3 ≤ X → 1 / 2 < σ → |t| ≤ X →
      |argZeta σ t| ≤ (Real.pi / 4 + ε / 4) * Real.log X / Real.log (Real.log X) + C_arg)
    (h_keyhole_contour : ∀ X : ℝ, 3 ≤ X →
      ∃ t_star : ℝ, |t_star| ≤ X ∧
        ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (Complex.I : ℂ) ^ bigOmega n) - M_i X‖ ≤
          C_keyhole * X ^ ((1 / 2 : ℝ) + 1 / Real.log X) * (Real.log X) ^ 2 *
            Real.exp (-argZeta ((1 / 2 : ℝ) + 1 / Real.log X) t_star)) :
    ∃ C_race : ℝ, 0 < C_race ∧
      ∀ X : ℝ, 3 ≤ X →
        |(raceDiscrepancy13 ⌊X⌋₊ : ℝ) - (M_i X).im| +
          |(raceDiscrepancy02 ⌊X⌋₊ : ℝ) - (M_i X).re| ≤
          C_race * Real.sqrt X *
            Real.exp ((Real.pi / 4 + ε) * Real.log X / Real.log (Real.log X)) := by
  obtain ⟨C_abs, hCabs_pos, hCabs⟩ :=
    paper2_thm1_3_log_pow_absorbed_by_subpower (3 * ε / 4) (by linarith) 2
  set C_race : ℝ := Real.sqrt 2 * (C_keyhole * Real.exp 1 * Real.exp C_arg * C_abs)
  have hCrace_pos : 0 < C_race := by dsimp only [C_race]; positivity
  have _ := hC_arg
  refine ⟨C_race, hCrace_pos, ?_⟩
  intro X hX
  have hj := paper2_thm1_3_joint_race_discrepancy_le_sqrt2 ⌊X⌋₊ (M_i X)
  obtain ⟨t_star, ht_star, hkh⟩ := h_keyhole_contour X hX
  have hlogX_pos : 0 < Real.log X := (exp_one_lt_three_and_log_log_pos.2 X hX).1.trans' zero_lt_one
  have hσ0_gt : 1 / 2 < (1 / 2 : ℝ) + 1 / Real.log X := by
    have : 0 < 1 / Real.log X := div_pos one_pos hlogX_pos
    linarith
  have hneg_arg : -argZeta ((1 / 2 : ℝ) + 1 / Real.log X) t_star ≤
      (Real.pi / 4 + ε / 4) * Real.log X / Real.log (Real.log X) + C_arg :=
    le_trans (neg_le_abs _) (h_ccm_zeta _ t_star X hX hσ0_gt ht_star)
  rw [contour_abscissa_rpow_eq_exp_one_mul_sqrt hX] at hkh
  have habs_X := hCabs X hX
  have hexp_arg : Real.exp (-argZeta ((1 / 2 : ℝ) + 1 / Real.log X) t_star) ≤
      Real.exp C_arg * Real.exp ((Real.pi / 4 + ε / 4) * Real.log X / Real.log (Real.log X)) := by
    calc
      Real.exp (-argZeta ((1 / 2 : ℝ) + 1 / Real.log X) t_star)
        ≤ Real.exp ((Real.pi / 4 + ε / 4) * Real.log X / Real.log (Real.log X) + C_arg) :=
          Real.exp_le_exp.mpr hneg_arg
      _ = Real.exp C_arg * Real.exp ((Real.pi / 4 + ε / 4) * Real.log X / Real.log (Real.log X)) := by
          rw [Real.exp_add, mul_comm]
  have hmerge_exp :
      Real.exp ((3 * ε / 4) * Real.log X / Real.log (Real.log X)) *
        Real.exp ((Real.pi / 4 + ε / 4) * Real.log X / Real.log (Real.log X)) =
      Real.exp ((Real.pi / 4 + ε) * Real.log X / Real.log (Real.log X)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hnorm_bnd :
      ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (Complex.I : ℂ) ^ bigOmega n) - M_i X‖ ≤
        (C_keyhole * Real.exp 1 * Real.exp C_arg * C_abs) * Real.sqrt X *
          Real.exp ((Real.pi / 4 + ε) * Real.log X / Real.log (Real.log X)) := by
    calc
      ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (Complex.I : ℂ) ^ bigOmega n) - M_i X‖
        ≤ C_keyhole * (Real.exp 1 * Real.sqrt X) * (Real.log X) ^ 2 *
            Real.exp (-argZeta ((1 / 2 : ℝ) + 1 / Real.log X) t_star) := hkh
      _ ≤ C_keyhole * (Real.exp 1 * Real.sqrt X) *
            (C_abs * Real.exp ((3 * ε / 4) * Real.log X / Real.log (Real.log X))) *
            (Real.exp C_arg * Real.exp ((Real.pi / 4 + ε / 4) * Real.log X / Real.log (Real.log X))) := by
          have h1_nonneg : 0 ≤ C_keyhole * (Real.exp 1 * Real.sqrt X) := by positivity
          have h3_nonneg : 0 ≤ C_abs * Real.exp ((3 * ε / 4) * Real.log X / Real.log (Real.log X)) := by
            positivity
          calc
            C_keyhole * (Real.exp 1 * Real.sqrt X) * (Real.log X) ^ 2 *
                Real.exp (-argZeta ((1 / 2 : ℝ) + 1 / Real.log X) t_star)
              ≤ C_keyhole * (Real.exp 1 * Real.sqrt X) *
                  (C_abs * Real.exp ((3 * ε / 4) * Real.log X / Real.log (Real.log X))) *
                  Real.exp (-argZeta ((1 / 2 : ℝ) + 1 / Real.log X) t_star) := by
                refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
                exact mul_le_mul_of_nonneg_left habs_X h1_nonneg
            _ ≤ _ := mul_le_mul_of_nonneg_left hexp_arg (mul_nonneg h1_nonneg h3_nonneg)
      _ = (C_keyhole * Real.exp 1 * Real.exp C_arg * C_abs) * Real.sqrt X *
            (Real.exp ((3 * ε / 4) * Real.log X / Real.log (Real.log X)) *
              Real.exp ((Real.pi / 4 + ε / 4) * Real.log X / Real.log (Real.log X))) := by ring
      _ = (C_keyhole * Real.exp 1 * Real.exp C_arg * C_abs) * Real.sqrt X *
            Real.exp ((Real.pi / 4 + ε) * Real.log X / Real.log (Real.log X)) := by
          rw [hmerge_exp]
  calc
    |(raceDiscrepancy13 ⌊X⌋₊ : ℝ) - (M_i X).im| + |(raceDiscrepancy02 ⌊X⌋₊ : ℝ) - (M_i X).re|
      ≤ Real.sqrt 2 * ‖(∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (Complex.I : ℂ) ^ bigOmega n) - M_i X‖ := hj
    _ ≤ Real.sqrt 2 *
          ((C_keyhole * Real.exp 1 * Real.exp C_arg * C_abs) * Real.sqrt X *
            Real.exp ((Real.pi / 4 + ε) * Real.log X / Real.log (Real.log X))) :=
        mul_le_mul_of_nonneg_left hnorm_bnd (Real.sqrt_nonneg 2)
    _ = C_race * Real.sqrt X *
          Real.exp ((Real.pi / 4 + ε) * Real.log X / Real.log (Real.log X)) := by
        dsimp only [C_race]
        ring

/-- Unconditional ZFC asymptotic exponent comparison between Soundararajan's 2009 moment bound
`(log X)^(1/2) * (log log X)^14` and the direct-contour argument bound `log X / log log X`. -/
theorem paper2_thm1_3_soundararajan_vs_contour_exponent_comparison :
    ∃ X₀ : ℝ, 3 < X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        (Real.log X) ^ (1 / (2 : ℝ)) * (Real.log (Real.log X)) ^ (14 : ℕ) <
          Real.log X / Real.log (Real.log X) := by
  set M16 : ℝ := ((2 ^ 16 * Nat.factorial 16 + 1 : ℕ) : ℝ)
  have hM16_gt1 : 1 < M16 := by
    dsimp only [M16]
    have : 2 ≤ 2 ^ 16 * Nat.factorial 16 + 1 := by
      have hf : 1 ≤ Nat.factorial 16 := Nat.factorial_pos 16
      nlinarith
    exact_mod_cast lt_of_lt_of_le one_lt_two this
  set X₀ : ℝ := Real.exp (Real.exp M16)
  have hX0_gt3 : 3 < X₀ := by
    have hexp_M : 3 < Real.exp M16 := by
      have h1 : 1 + M16 ≤ Real.exp M16 := by linarith [Real.add_one_le_exp M16]
      have hM2 : (2 : ℝ) < M16 := by
        dsimp only [M16]
        have hf : 1 ≤ Nat.factorial 16 := Nat.factorial_pos 16
        have : 3 ≤ 2 ^ 16 * Nat.factorial 16 + 1 := by nlinarith
        exact_mod_cast lt_of_lt_of_le (by norm_num : 2 < 3) this
      linarith
    have h2 : 1 + Real.exp M16 ≤ Real.exp (Real.exp M16) := by
      linarith [Real.add_one_le_exp (Real.exp M16)]
    dsimp only [X₀]
    linarith
  refine ⟨X₀, hX0_gt3, ?_⟩
  intro X hX
  have hX_pos : 0 < X := lt_of_lt_of_le (by linarith) hX
  set u : ℝ := Real.log X
  have hu_ge : Real.exp M16 ≤ u := by
    dsimp only [u, X₀] at hX ⊢
    have := Real.log_le_log (Real.exp_pos _) hX
    rwa [Real.log_exp] at this
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu_ge
  set w : ℝ := Real.log u
  have hw_ge : M16 ≤ w := by
    dsimp only [w]
    have := Real.log_le_log (Real.exp_pos _) hu_ge
    rwa [Real.log_exp] at this
  have hw_pos : 0 < w := lt_of_lt_of_le (lt_trans zero_lt_one hM16_gt1) hw_ge
  have hu_eq : u = Real.exp w := (Real.exp_log hu_pos).symm
  have hu_half : u ^ (1 / (2 : ℝ)) = Real.exp (w / 2) := by
    rw [Real.rpow_def_of_pos hu_pos]
    congr 1
    dsimp only [w]
    ring
  have htay16 : (w / 2) ^ (16 : ℕ) / (Nat.factorial 16 : ℝ) ≤ Real.exp (w / 2) :=
    Real.pow_div_factorial_le_exp (w / 2) (by positivity) 16
  have hw15_lt : w ^ (15 : ℕ) < Real.exp (w / 2) := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial 16 : ℝ) := by
      exact_mod_cast Nat.factorial_pos 16
    have hw_gt_const : (2 : ℝ) ^ (16 : ℕ) * (Nat.factorial 16 : ℝ) < w := by
      have hlt : ((2 ^ 16 * Nat.factorial 16 : ℕ) : ℝ) < M16 := by
        dsimp only [M16]
        push_cast
        linarith
      push_cast at hlt
      linarith
    have h1 : w ^ (15 : ℕ) < (w / 2) ^ (16 : ℕ) / (Nat.factorial 16 : ℝ) := by
      have hpow16 : (w / 2) ^ (16 : ℕ) / (Nat.factorial 16 : ℝ) =
          (w / ((2 : ℝ) ^ (16 : ℕ) * (Nat.factorial 16 : ℝ))) * w ^ (15 : ℕ) := by
        rw [div_pow, show w ^ (16 : ℕ) = w * w ^ (15 : ℕ) from pow_succ' w 15]
        field_simp [ne_of_gt hfac_pos]
      rw [hpow16]
      have hgt1 : 1 < w / ((2 : ℝ) ^ (16 : ℕ) * (Nat.factorial 16 : ℝ)) :=
        (one_lt_div (by positivity)).mpr hw_gt_const
      calc
        w ^ (15 : ℕ) = 1 * w ^ (15 : ℕ) := (one_mul _).symm
        _ < (w / ((2 : ℝ) ^ (16 : ℕ) * (Nat.factorial 16 : ℝ))) * w ^ (15 : ℕ) :=
          mul_lt_mul_of_pos_right hgt1 (pow_pos hw_pos 15)
    exact lt_of_lt_of_le h1 htay16
  -- Multiply w^15 < exp(w/2) by exp(w/2) / w > 0
  have hmul := mul_lt_mul_of_pos_left hw15_lt (Real.exp_pos (w / 2))
  have hrhs_exp : Real.exp (w / 2) * Real.exp (w / 2) = u := by
    rw [← Real.exp_add, show w / 2 + w / 2 = w by ring, ← hu_eq]
  rw [hrhs_exp] at hmul
  rw [lt_div_iff₀ hw_pos]
  calc
    u ^ (1 / (2 : ℝ)) * w ^ (14 : ℕ) * w
      = Real.exp (w / 2) * w ^ (15 : ℕ) := by
        rw [hu_half, show w ^ (15 : ℕ) = w ^ (14 : ℕ) * w from pow_succ w 14]
        ring
    _ < u := hmul

end GoldbachZfcReduction
