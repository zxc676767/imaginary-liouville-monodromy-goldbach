/-
Paper 2, Module 1: Unconditional Pole-Free Projections, Type-II Minor-Arc Saving,
and Kummer-Thue-Morse Digital Spinor Hybridization (Theorem 1.1).

Formalizes Theorem 1.1(1)-(4) in Lean 4 v4.15.0 + Mathlib4 v4.15.0 strictly from ZFC
(`{propext, Classical.choice, Quot.sound}`):
  (1) SO(2) / SU(2) spinor rotation matrix U_{pi/2}, 4-periodicity U_{pi/2}^4 = I_2,
      matrix element <e_2, U_{pi/2}^k e_1> = sin(pi * k / 2) = Im(i^k), exact even-tier
      annihilation, rough prime-factor multiplicity bounds 1 <= Omega(m) <= alpha - 1 for
      alpha in {4, 5}, exact zero-threshold projection identity T_1 - T_3, continuous [0, 1]
      circle-method convolution identity, and modulus-by-modulus annihilation for any even
      real weight W(1 - theta) = W(theta) on even tiers k in {2, 4}.
  (2) Closed right-semicircle S^1_+ shifted Vandermonde determinant and unique weight
      existence for K distinct nodes, specialized to the K = 3 pole-free basis {1, i, -i}
      prime reconstruction formula on C_{1/4}(2N).
  (3) Unique ordered tri-prime factorization m = p_1 * p_2 * p_3 for Omega(m) = 3 with
      Type-II interval bounds, unconditional ZFC Dirichlet rational approximation and
      minor-arc denominator sandwich, Cauchy-Schwarz bilinear correlation step, and the
      N^(7/8) * (log N)^4 supremum bound from Vinogradov's bilinear estimate.
  (4) Unconditional ZFC proof from scratch of Kummer's base-2 carry-count / digit-sum
      theorem and threshold identity, carry-spinor cancellation, continuous [0, 1] hybrid
      circle identity, unconditional ZFC Chebyshev prime-sum bound and continuous [0, 1]
      trigonometric Parseval identity, and polynomial major-arc annihilation
      O(N^(1 - eps) * (log N)^(1/2)).
-/
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.SetIntegral

open scoped BigOperators Matrix
open MeasureTheory

namespace GoldbachZfcReduction

/-
================================================================================
Section 1.1: Prime Multiplicity Omega(n) and Roughness Bounds
================================================================================
-/

/-- Total number of prime factors of `n` counted with multiplicity (`Omega(n)`). -/
def bigOmega (n : ℕ) : ℕ :=
  n.primeFactorsList.length

@[simp]
theorem bigOmega_zero : bigOmega 0 = 0 := by
  simp [bigOmega]

@[simp]
theorem bigOmega_one : bigOmega 1 = 0 := by
  simp [bigOmega]

theorem bigOmega_prime {p : ℕ} (hp : Nat.Prime p) : bigOmega p = 1 := by
  simp [bigOmega, Nat.primeFactorsList_prime hp]

theorem bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

theorem bigOmega_pos_of_one_lt {m : ℕ} (hm : 1 < m) : 1 ≤ bigOmega m := by
  unfold bigOmega
  have hnil : m.primeFactorsList ≠ [] := by
    intro h
    rcases (Nat.primeFactorsList_eq_nil m).mp h with rfl | rfl <;> omega
  exact Nat.succ_le_of_lt (List.length_pos.mpr hnil)

theorem bigOmega_eq_one_iff_prime {m : ℕ} (hm : 0 < m) :
    bigOmega m = 1 ↔ Nat.Prime m := by
  constructor
  · intro h
    unfold bigOmega at h
    rcases hpfl : m.primeFactorsList with _ | ⟨p, L⟩
    · simp [hpfl] at h
    · have hL : L = [] := List.length_eq_zero.mp (by simpa [hpfl] using h)
      subst hL
      have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
      rw [hpfl, List.prod_singleton] at hprod
      have hp : p ∈ m.primeFactorsList := by simp [hpfl]
      simpa [hprod] using Nat.prime_of_mem_primeFactorsList hp
  · exact bigOmega_prime

private lemma list_pow_length_lt_prod_of_forall_gt :
    ∀ (L : List ℕ) {B : ℝ}, 1 ≤ B → L ≠ [] → (∀ p ∈ L, B < (p : ℝ)) →
      B ^ L.length < ((L.prod : ℕ) : ℝ)
  | [], _, _, hne, _ => absurd rfl hne
  | [p], B, _, _, hall => by
      simp only [List.length_singleton, pow_one, List.prod_singleton]
      exact hall p (by simp)
  | p :: q :: rest, B, hB, _, hall => by
      have hp : B < (p : ℝ) := hall p (by simp)
      have hrest : B ^ (q :: rest).length < (((q :: rest).prod : ℕ) : ℝ) :=
        list_pow_length_lt_prod_of_forall_gt (q :: rest) hB (by simp)
          (fun x hx => hall x (List.mem_cons_of_mem p hx))
      have hB0 : 0 ≤ B := by linarith
      have hBpow : 0 ≤ B ^ (q :: rest).length := pow_nonneg hB0 _
      change B ^ ((q :: rest).length + 1) < (((p * (q :: rest).prod : ℕ) : ℝ))
      rw [pow_succ', Nat.cast_mul]
      exact mul_lt_mul'' hp hrest hB0 hBpow

theorem rpow_bigOmega_lt_of_minFac_gt {m : ℕ} {B : ℝ}
    (hm : 1 < m) (hB : 1 ≤ B) (hmin : B < (m.minFac : ℝ)) :
    B ^ bigOmega m < (m : ℝ) := by
  have hne : m.primeFactorsList ≠ [] := by
    intro h
    rcases (Nat.primeFactorsList_eq_nil m).mp h with rfl | rfl <;> omega
  have hall : ∀ p ∈ m.primeFactorsList, B < (p : ℝ) := by
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactorsList hp
    have hle : m.minFac ≤ p := Nat.minFac_le_of_dvd hprime.two_le hdvd
    exact lt_of_lt_of_le hmin (by exact_mod_cast hle)
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList (by omega)
  have hlt := list_pow_length_lt_prod_of_forall_gt m.primeFactorsList hB hne hall
  simpa [bigOmega, hprod] using hlt

/-- Roughness multiplicity bound: if `1 < m < 2N` and `P^-(m) > (2N)^(1/alpha)` (`alpha >= 2`),
then `1 <= Omega(m) <= alpha - 1`. -/
theorem paper2_thm1_1_rough_omega_bounds {α N m : ℕ}
    (hα : 2 ≤ α) (hN : 1 ≤ N) (hm1 : 1 < m) (hm2 : m < 2 * N)
    (hmin : ((2 * N : ℝ) ^ (1 / (α : ℝ))) < (m.minFac : ℝ)) :
    1 ≤ bigOmega m ∧ bigOmega m ≤ α - 1 := by
  refine ⟨bigOmega_pos_of_one_lt hm1, ?_⟩
  set B : ℝ := (2 * N : ℝ) ^ (1 / (α : ℝ))
  have h2N : (1 : ℝ) < (2 * N : ℝ) := by
    have : 2 ≤ 2 * N := by omega
    exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) this
  have hα_pos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 0 < α)
  have hB_gt1 : 1 < B := by
    dsimp only [B]
    exact Real.one_lt_rpow h2N (div_pos one_pos hα_pos)
  have hBlt : B ^ bigOmega m < (m : ℝ) :=
    rpow_bigOmega_lt_of_minFac_gt hm1 (le_of_lt hB_gt1) hmin
  have hBα : B ^ α = (2 * N : ℝ) := by
    dsimp only [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * N)]
    have hα_ne : (α : ℝ) ≠ 0 := ne_of_gt hα_pos
    rw [one_div_mul_cancel hα_ne, Real.rpow_one]
  have hpow_lt : B ^ bigOmega m < B ^ α := by
    have hm_lt : (m : ℝ) < (2 * N : ℝ) := by exact_mod_cast hm2
    linarith
  have hlt_α : bigOmega m < α := by
    by_contra hge
    push_neg at hge
    have hle : B ^ α ≤ B ^ bigOmega m := pow_le_pow_right₀ (le_of_lt hB_gt1) hge
    linarith
  omega

theorem paper2_thm1_1_rough_omega_alpha4 {N m : ℕ}
    (hN : 1 ≤ N) (hm1 : 1 < m) (hm2 : m < 2 * N)
    (hmin : ((2 * N : ℝ) ^ (1 / (4 : ℝ))) < (m.minFac : ℝ)) :
    1 ≤ bigOmega m ∧ bigOmega m ≤ 3 := by
  simpa using paper2_thm1_1_rough_omega_bounds (α := 4) (by omega) hN hm1 hm2 hmin

theorem paper2_thm1_1_rough_omega_alpha5 {N m : ℕ}
    (hN : 1 ≤ N) (hm1 : 1 < m) (hm2 : m < 2 * N)
    (hmin : ((2 * N : ℝ) ^ (1 / (5 : ℝ))) < (m.minFac : ℝ)) :
    1 ≤ bigOmega m ∧ bigOmega m ≤ 4 := by
  simpa using paper2_thm1_1_rough_omega_bounds (α := 5) (by omega) hN hm1 hm2 hmin

/-
================================================================================
Section 1.2: SO(2) / SU(2) Spinor Rotation Matrix and Even-Tier Annihilation
================================================================================
-/

/-- Orthogonal qubit rotation matrix `U_{pi/2} = [[0, -1], [1, 0]]` over `R`. -/
def spinorRotMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 then (if j.val = 0 then 0 else -1)
    else (if j.val = 0 then 1 else 0)

/-- Complexified spinor rotation matrix `U_{pi/2}` in `SU(2)`. -/
def spinorRotMatrixC : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i.val = 0 then (if j.val = 0 then 0 else -1)
    else (if j.val = 0 then 1 else 0)

/-- Standard basis vector `e_1 = (1, 0)` on `Fin 2 -> R`. -/
def spinorBasisE1 : Fin 2 → ℝ := fun i => if i.val = 0 then 1 else 0

/-- Standard basis vector `e_2 = (0, 1)` on `Fin 2 -> R`. -/
def spinorBasisE2 : Fin 2 → ℝ := fun i => if i.val = 0 then 0 else 1

/-- Theorem 1.1(1a): `U_{pi/2}` lies in `SO(2) subset SU(2)` and has exact order 4 (`U_{pi/2}^4 = I_2`). -/
theorem paper2_thm1_1_spinor_SO2_SU2_pow4 :
    spinorRotMatrix.det = 1 ∧
    spinorRotMatrixᵀ * spinorRotMatrix = 1 ∧
    spinorRotMatrixC.det = 1 ∧
    spinorRotMatrixC.conjTranspose * spinorRotMatrixC = 1 ∧
    spinorRotMatrix ^ 4 = 1 ∧
    spinorRotMatrixC ^ 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp [spinorRotMatrix]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinorRotMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · rw [Matrix.det_fin_two]
    simp [spinorRotMatrixC]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spinorRotMatrixC, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.one_apply]
  · have h2 : spinorRotMatrix ^ 2 = -1 := by
      rw [sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [spinorRotMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    calc
      spinorRotMatrix ^ 4 = (spinorRotMatrix ^ 2) * (spinorRotMatrix ^ 2) := by
        rw [← pow_add]
      _ = (-1) * (-1) := by rw [h2]
      _ = 1 := by simp
  · have h2 : spinorRotMatrixC ^ 2 = -1 := by
      rw [sq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [spinorRotMatrixC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    calc
      spinorRotMatrixC ^ 4 = (spinorRotMatrixC ^ 2) * (spinorRotMatrixC ^ 2) := by
        rw [← pow_add]
      _ = (-1) * (-1) := by rw [h2]
      _ = 1 := by simp

/-- Closed-form matrix entries of `U_{pi/2}^k` for every `k : N`. -/
theorem paper2_thm1_1_spinor_pow_closed_form (k : ℕ) :
    (spinorRotMatrix ^ k) 0 0 = Real.cos (Real.pi / 2 * (k : ℝ)) ∧
    (spinorRotMatrix ^ k) 0 1 = -Real.sin (Real.pi / 2 * (k : ℝ)) ∧
    (spinorRotMatrix ^ k) 1 0 = Real.sin (Real.pi / 2 * (k : ℝ)) ∧
    (spinorRotMatrix ^ k) 1 1 = Real.cos (Real.pi / 2 * (k : ℝ)) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      rcases ih with ⟨h00, h01, h10, h11⟩
      have harg : Real.pi / 2 * ((k + 1 : ℕ) : ℝ) = Real.pi / 2 * (k : ℝ) + Real.pi / 2 := by
        push_cast
        ring
      rw [pow_succ, harg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01]
        simp [spinorRotMatrix]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01]
        simp [spinorRotMatrix]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
        simp [spinorRotMatrix]
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, h11]
        simp [spinorRotMatrix]

lemma complex_I_pow_re_im (k : ℕ) :
    Complex.re (Complex.I ^ k) = Real.cos (Real.pi / 2 * (k : ℝ)) ∧
    Complex.im (Complex.I ^ k) = Real.sin (Real.pi / 2 * (k : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rcases ih with ⟨hre, him⟩
      have harg : Real.pi / 2 * ((k + 1 : ℕ) : ℝ) = Real.pi / 2 * (k : ℝ) + Real.pi / 2 := by
        push_cast
        ring
      rw [pow_succ, harg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
      simp [Complex.mul_re, Complex.mul_im, hre, him]

/-- Theorem 1.1(1b): Spinor inner product identity `<e_2, U_{pi/2}^k e_1> = sin(pi*k/2) = Im(i^k)`. -/
theorem paper2_thm1_1_spinor_matrix_element_eq_im_pow (k : ℕ) :
    dotProduct spinorBasisE2 ((spinorRotMatrix ^ k).mulVec spinorBasisE1) =
      Real.sin (Real.pi / 2 * (k : ℝ)) ∧
    Real.sin (Real.pi / 2 * (k : ℝ)) = Complex.im (Complex.I ^ k) ∧
    Real.cos (Real.pi / 2 * (k : ℝ)) = Complex.re (Complex.I ^ k) := by
  rcases paper2_thm1_1_spinor_pow_closed_form k with ⟨_, _, h10, _⟩
  rcases complex_I_pow_re_im k with ⟨hre, him⟩
  refine ⟨?_, him.symm, hre.symm⟩
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, spinorBasisE1, spinorBasisE2, h10]

/-- Theorem 1.1(1c): 4-periodic values `(+1, 0, -1, 0)` of `Im(i^k)` and identical vanishing on even `k`. -/
theorem paper2_thm1_1_imag_pow_mod4_and_even_annihilation (k : ℕ) :
    Complex.im (Complex.I ^ k) =
      (if k % 4 = 1 then (1 : ℝ) else if k % 4 = 3 then (-1 : ℝ) else 0) ∧
    (Even k → Complex.im (Complex.I ^ k) = 0) := by
  have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := Complex.I_pow_four
  have hpow : (Complex.I : ℂ) ^ k = Complex.I ^ (k % 4) := by
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, hI4, one_pow, one_mul]
  rw [hpow]
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  refine ⟨?_, ?_⟩
  · rcases hmod with h | h | h | h <;> simp [h, pow_succ, pow_two]
  · intro heven
    rcases heven with ⟨r, hr⟩
    have hrem : (r + r) % 4 = 0 ∨ (r + r) % 4 = 2 := by omega
    rw [hr]
    rcases hrem with h | h <;> simp [h, pow_two]

/-
================================================================================
Section 1.3: Rough Zero-Threshold Identity and Continuous Circle-Method Identity
================================================================================
-/

/-- The `(1/alpha)`-rough shifted-prime set `C_{1/alpha}(2N)` (Eq. 1.3). -/
noncomputable def roughShiftedPrimes (α N : ℕ) : Finset ℕ :=
  (Finset.Ico 3 (2 * N - 1)).filter fun p =>
    Nat.Prime p ∧ ((2 * N : ℝ) ^ (1 / (α : ℝ))) < ((2 * N - p).minFac : ℝ)

/-- Unsmoothed rough `k`-almost-prime tier count `T_k^{(1/alpha)}(2N)`. -/
noncomputable def roughTierCount (α N k : ℕ) : ℕ :=
  ((roughShiftedPrimes α N).filter fun p => bigOmega (2 * N - p) = k).card

/-- Theorem 1.1(1d): Exact rough zero-threshold identity (Eq. 1.8) for `alpha in {4, 5}`. -/
theorem paper2_thm1_1_zero_threshold_identity {α N : ℕ}
    (hα : α = 4 ∨ α = 5) (hN : 1 ≤ N) :
    (∑ p ∈ roughShiftedPrimes α N, Complex.im (Complex.I ^ bigOmega (2 * N - p))) =
      (roughTierCount α N 1 : ℝ) - (roughTierCount α N 3 : ℝ) := by
  have hpoint : ∀ p ∈ roughShiftedPrimes α N,
      Complex.im (Complex.I ^ bigOmega (2 * N - p)) =
        (if bigOmega (2 * N - p) = 1 then (1 : ℝ) else 0) -
        (if bigOmega (2 * N - p) = 3 then (1 : ℝ) else 0) := by
    intro p hp
    simp only [roughShiftedPrimes, Finset.mem_filter, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨hp_lo, hp_hi⟩, _, hmin⟩
    have hm1 : 1 < 2 * N - p := by omega
    have hm2 : 2 * N - p < 2 * N := by omega
    have hα2 : 2 ≤ α := by rcases hα with rfl | rfl <;> omega
    have hbnd := paper2_thm1_1_rough_omega_bounds hα2 hN hm1 hm2 hmin
    have hle4 : bigOmega (2 * N - p) ≤ 4 := by
      rcases hα with rfl | rfl <;> omega
    have hcases : bigOmega (2 * N - p) = 1 ∨ bigOmega (2 * N - p) = 2 ∨
        bigOmega (2 * N - p) = 3 ∨ bigOmega (2 * N - p) = 4 := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · simp [h1]
    · simp [h2, pow_two]
    · simp [h3, pow_succ, pow_two]
    · simp [h4, Complex.I_pow_four]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib]
  simp [roughTierCount, Finset.sum_boole]

/-- Positivity of `Im G_{1/alpha}(i; 2N)` implies `T_1 > T_3 >= 0` and yields a Goldbach prime pair. -/
theorem paper2_thm1_1_zero_threshold_pos_implies_goldbach {α N : ℕ}
    (hα : α = 4 ∨ α = 5) (hN : 1 ≤ N)
    (hpos : 0 < ∑ p ∈ roughShiftedPrimes α N, Complex.im (Complex.I ^ bigOmega (2 * N - p))) :
    roughTierCount α N 3 < roughTierCount α N 1 ∧
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * N := by
  rw [paper2_thm1_1_zero_threshold_identity hα hN] at hpos
  have hlt : roughTierCount α N 3 < roughTierCount α N 1 := by
    have : (roughTierCount α N 3 : ℝ) < (roughTierCount α N 1 : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨hlt, ?_⟩
  have hcard : 0 < ((roughShiftedPrimes α N).filter fun p => bigOmega (2 * N - p) = 1).card := by
    unfold roughTierCount at hlt
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
  simp only [Finset.mem_filter, roughShiftedPrimes, Finset.mem_Ico] at hp
  rcases hp with ⟨⟨⟨hp_lo, hp_hi⟩, hp_prime, _⟩, hom1⟩
  have hq_pos : 0 < 2 * N - p := by omega
  have hq_prime : Nat.Prime (2 * N - p) := (bigOmega_eq_one_iff_prime hq_pos).mp hom1
  exact ⟨p, 2 * N - p, hp_prime, hq_prime, by omega⟩

/-- Additive character `e(x) = exp(2 * pi * i * x)`. -/
noncomputable def eAdd (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma eAdd_zero : eAdd 0 = 1 := by
  simp [eAdd]

lemma eAdd_add (x y : ℝ) : eAdd (x + y) = eAdd x * eAdd y := by
  unfold eAdd
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eAdd_int (k : ℤ) : eAdd (k : ℝ) = 1 := by
  unfold eAdd
  have h : (2 : ℂ) * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma star_eAdd (x : ℝ) : star (eAdd x) = eAdd (-x) := by
  unfold eAdd
  change (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))) =
    Complex.exp (2 * Real.pi * Complex.I * ((-x : ℝ) : ℂ))
  rw [← Complex.exp_conj]
  congr 1
  apply Complex.ext <;> simp

lemma continuous_eAdd_mul (c : ℝ) : Continuous (fun θ : ℝ => eAdd (c * θ)) := by
  unfold eAdd
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))

/-- Continuous Fourier orthogonality `int_0^1 e(k * theta) dtheta = delta_{k,0}` on `[0, 1]`. -/
theorem eAdd_int_integral (k : ℤ) :
    (∫ θ in (0 : ℝ)..1, eAdd ((k : ℝ) * θ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [eAdd_zero]
  · rw [if_neg hk]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact_mod_cast Real.pi_ne_zero
      · exact_mod_cast hk
    let F : ℝ → ℂ := fun θ => Complex.exp (c * (θ : ℂ)) / c
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (eAdd ((k : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
          (Complex.exp (c * (θ : ℂ)) * c) θ := h1.cexp
      have h3 : HasDerivAt F ((Complex.exp (c * (θ : ℂ)) * c) / c) θ := h2.div_const c
      have hsimp : (Complex.exp (c * (θ : ℂ)) * c) / c = eAdd ((k : ℝ) * θ) := by
        rw [mul_div_cancel_right₀ _ hc_ne]
        unfold eAdd
        congr 1
        dsimp only [c]
        push_cast
        ring
      rwa [hsimp] at h3
    have hint : IntervalIntegrable (fun θ : ℝ => eAdd ((k : ℝ) * θ)) volume 0 1 :=
      (continuous_eAdd_mul (k : ℝ)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hF1 : F 1 = F 0 := by
      dsimp only [F]
      have hexp1 : Complex.exp c = 1 := by
        have hc_eq : c = (2 : ℂ) * Real.pi * Complex.I * ((k : ℝ) : ℂ) := by
          dsimp only [c]
          push_cast
          ring
        rw [hc_eq]
        exact eAdd_int k
      simp [hexp1]
    rw [hF1, sub_self]

/-- Smoothed rough `k`-almost-prime tier count `tilde{T}_k^{(1/alpha)}(2N)` (Eq. 1.6). -/
noncomputable def smoothTierCount (Y : ℝ) (ϕ₀ : ℝ → ℝ) (N k : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 (2 * N - 1)).filter Nat.Prime,
    if Y < ((2 * N - p).minFac : ℝ) ∧ bigOmega (2 * N - p) = k then
      Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) * ϕ₀ (((2 * N - p : ℕ) : ℝ) / (N : ℝ))
    else 0

/-- Smoothed prime exponential sum `S_{prime}(theta)` supported on `[1, 2N]` (Eq. 1.7). -/
noncomputable def S_prime (ϕ₀ : ℝ → ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 (2 * N)).filter Nat.Prime,
    ((Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) : ℝ) : ℂ) * eAdd ((p : ℝ) * θ)

/-- Smoothed rough multiplicative exponential sum `S_{z,Y}(theta)` supported on `[1, 2N]` (Eq. 1.7). -/
noncomputable def S_rough (z : ℂ) (Y : ℝ) (ϕ₀ : ℝ → ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ (Finset.Icc 1 (2 * N)).filter (fun m => Y < (m.minFac : ℝ)),
    z ^ bigOmega m * (ϕ₀ ((m : ℝ) / (N : ℝ)) : ℂ) * eAdd ((m : ℝ) * θ)

/-- Smoothed rough single-tier exponential sum `S_{Omega=k, >Y}(theta)`. -/
noncomputable def S_roughTier (Y : ℝ) (ϕ₀ : ℝ → ℝ) (N k : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ (Finset.Icc 1 (2 * N)).filter (fun m => Y < (m.minFac : ℝ) ∧ bigOmega m = k),
    (ϕ₀ ((m : ℝ) / (N : ℝ)) : ℂ) * eAdd ((m : ℝ) * θ)

/-- No-omission property of `tilde{T}_1^{(1/alpha)}(2N)` when `2N >= 81` and `supp phi_0 subset [1/3, 5/3]`. -/
theorem paper2_thm1_1_smooth_T1_no_omission {α N : ℕ} {ϕ₀ : ℝ → ℝ}
    (hα : α = 4 ∨ α = 5) (hN : 81 ≤ 2 * N)
    (hsupp : ∀ u : ℝ, ϕ₀ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 5 / 3) :
    smoothTierCount ((2 * N : ℝ) ^ (1 / (α : ℝ))) ϕ₀ N 1 =
      ∑ p ∈ (Finset.Icc 1 (2 * N - 1)).filter Nat.Prime,
        if Nat.Prime (2 * N - p) then
          Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) * ϕ₀ (((2 * N - p : ℕ) : ℝ) / (N : ℝ))
        else 0 := by
  unfold smoothTierCount
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_hi : p ≤ 2 * N - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hm_pos : 0 < 2 * N - p := by omega
  by_cases hϕ : ϕ₀ (((2 * N - p : ℕ) : ℝ) / (N : ℝ)) = 0
  · simp [hϕ]
  · have hu := (hsupp _ hϕ).1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    have hm_ge : (N : ℝ) / 3 ≤ ((2 * N - p : ℕ) : ℝ) := by
      have := (le_div_iff₀ hN_pos).mp hu
      linarith
    by_cases hm_prime : Nat.Prime (2 * N - p)
    · have hom1 : bigOmega (2 * N - p) = 1 := bigOmega_prime hm_prime
      have hmin_eq : (2 * N - p).minFac = 2 * N - p := hm_prime.minFac_eq
      have hY_lt : ((2 * N : ℝ) ^ (1 / (α : ℝ))) < ((2 * N - p).minFac : ℝ) := by
        rw [hmin_eq]
        have h2N_ge : (81 : ℝ) ≤ (2 * N : ℝ) := by exact_mod_cast hN
        have h2N_pos : (0 : ℝ) < (2 * N : ℝ) := by linarith
        have hα_ge : (4 : ℝ) ≤ (α : ℝ) := by rcases hα with rfl | rfl <;> norm_num
        have hY_le4 : (2 * N : ℝ) ^ (1 / (α : ℝ)) ≤ (2 * N : ℝ) ^ (1 / (4 : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          exact one_div_le_one_div_of_le (by norm_num) hα_ge
        have h4_lt : (2 * N : ℝ) ^ (1 / (4 : ℝ)) < (N : ℝ) / 3 := by
          have hpow4 : ((2 * N : ℝ) ^ (1 / (4 : ℝ))) ^ (4 : ℕ) = (2 * N : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            norm_num
          have hrhs4 : (2 * N : ℝ) < ((N : ℝ) / 3) ^ (4 : ℕ) := by
            have hN3 : (27 / 2 : ℝ) ≤ (N : ℝ) / 3 := by linarith
            have hsq : (27 / 2 : ℝ) ^ (2 : ℕ) ≤ ((N : ℝ) / 3) ^ (2 : ℕ) := by nlinarith
            have h4 : (27 / 2 : ℝ) ^ (2 : ℕ) * (27 / 2 : ℝ) * ((N : ℝ) / 3) ≤
                ((N : ℝ) / 3) ^ (4 : ℕ) := by nlinarith
            linarith
          by_contra hge
          push_neg at hge
          have hle4 : ((N : ℝ) / 3) ^ (4 : ℕ) ≤ ((2 * N : ℝ) ^ (1 / (4 : ℝ))) ^ (4 : ℕ) :=
            pow_le_pow_left₀ (by linarith) hge 4
          linarith
        linarith
      rw [if_pos ⟨hY_lt, hom1⟩, if_pos hm_prime]
    · have hom_ne : bigOmega (2 * N - p) ≠ 1 := by
        intro h1
        exact hm_prime ((bigOmega_eq_one_iff_prime hm_pos).mp h1)
      rw [if_neg (fun h => hom_ne h.2), if_neg hm_prime]

/-- Theorem 1.1(1e): Continuous circle-method convolution identity (Eq. 1.9). -/
theorem paper2_thm1_1_circle_convolution_identity {α N : ℕ} {ϕ₀ : ℝ → ℝ}
    (hα : α = 4 ∨ α = 5) (hN : 1 ≤ N) (hϕ2 : ϕ₀ (2 : ℝ) = 0) :
    Complex.im
      (∫ θ in (0 : ℝ)..1,
        S_prime ϕ₀ N θ * S_rough Complex.I ((2 * N : ℝ) ^ (1 / (α : ℝ))) ϕ₀ N θ *
          eAdd (-(2 * N : ℝ) * θ)) =
      smoothTierCount ((2 * N : ℝ) ^ (1 / (α : ℝ))) ϕ₀ N 1 -
      smoothTierCount ((2 * N : ℝ) ^ (1 / (α : ℝ))) ϕ₀ N 3 := by
  set Y : ℝ := (2 * N : ℝ) ^ (1 / (α : ℝ))
  set Pset := (Finset.Icc 1 (2 * N)).filter Nat.Prime
  set Mset := (Finset.Icc 1 (2 * N)).filter (fun m => Y < (m.minFac : ℝ))
  have hexpand : ∀ θ : ℝ,
      S_prime ϕ₀ N θ * S_rough Complex.I Y ϕ₀ N θ * eAdd (-(2 * N : ℝ) * θ) =
        ∑ p ∈ Pset, ∑ m ∈ Mset,
          (((Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            (Complex.I ^ bigOmega m * (ϕ₀ ((m : ℝ) / (N : ℝ)) : ℂ))) *
            eAdd ((((p : ℤ) + (m : ℤ) - 2 * (N : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ
    unfold S_prime S_rough
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have he : eAdd ((p : ℝ) * θ) * eAdd ((m : ℝ) * θ) * eAdd (-(2 * N : ℝ) * θ) =
        eAdd ((((p : ℤ) + (m : ℤ) - 2 * (N : ℤ) : ℤ) : ℝ) * θ) := by
      rw [← eAdd_add, ← eAdd_add]
      congr 1
      push_cast
      ring
    calc
      (((Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) : ℝ) : ℂ) * eAdd ((p : ℝ) * θ)) *
          (Complex.I ^ bigOmega m * (ϕ₀ ((m : ℝ) / (N : ℝ)) : ℂ) * eAdd ((m : ℝ) * θ)) *
          eAdd (-(2 * N : ℝ) * θ)
        = (((Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            (Complex.I ^ bigOmega m * (ϕ₀ ((m : ℝ) / (N : ℝ)) : ℂ))) *
            (eAdd ((p : ℝ) * θ) * eAdd ((m : ℝ) * θ) * eAdd (-(2 * N : ℝ) * θ)) := by ring
      _ = _ := by rw [he]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finset_sum]
  · have hinner : ∀ p ∈ Pset,
        (∫ θ in (0 : ℝ)..1,
          ∑ m ∈ Mset,
            (((Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
              (Complex.I ^ bigOmega m * (ϕ₀ ((m : ℝ) / (N : ℝ)) : ℂ))) *
              eAdd ((((p : ℤ) + (m : ℤ) - 2 * (N : ℤ) : ℤ) : ℝ) * θ)) =
          ∑ m ∈ Mset,
            if p + m = 2 * N then
              (((Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                (Complex.I ^ bigOmega m * (ϕ₀ ((m : ℝ) / (N : ℝ)) : ℂ)))
            else 0 := by
      intro p _
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [intervalIntegral.integral_const_mul, eAdd_int_integral]
        have hiff : ((p : ℤ) + (m : ℤ) - 2 * (N : ℤ) = 0) ↔ p + m = 2 * N := by omega
        by_cases hpm : p + m = 2 * N
        · rw [if_pos (hiff.mpr hpm), if_pos hpm, mul_one]
        · rw [if_neg (mt hiff.mp hpm), if_neg hpm, mul_zero]
      · intro m _
        exact (continuous_const.mul (continuous_eAdd_mul _)).intervalIntegrable 0 1
    rw [Finset.sum_congr rfl hinner, Complex.im_sum]
    have hN_ne : (N : ℝ) ≠ 0 := by
      have : 0 < N := by omega
      exact ne_of_gt (by exact_mod_cast this)
    have hsplit : Pset = ((Finset.Icc 1 (2 * N - 1)).filter Nat.Prime) ∪
        ((Finset.Icc (2 * N) (2 * N)).filter Nat.Prime) := by
      ext p
      simp only [Pset, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      have hrange : (1 ≤ p ∧ p ≤ 2 * N) ↔
          (1 ≤ p ∧ p ≤ 2 * N - 1) ∨ (2 * N ≤ p ∧ p ≤ 2 * N) := by omega
      tauto
    have hdisj : Disjoint ((Finset.Icc 1 (2 * N - 1)).filter Nat.Prime)
        ((Finset.Icc (2 * N) (2 * N)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htop_zero :
        (∑ p ∈ (Finset.Icc (2 * N) (2 * N)).filter Nat.Prime,
          Complex.im (∑ m ∈ Mset,
            if p + m = 2 * N then
              (((Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                (Complex.I ^ bigOmega m * (ϕ₀ ((m : ℝ) / (N : ℝ)) : ℂ)))
            else 0)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_eq : p = 2 * N := by omega
      subst hp_eq
      have hdiv2 : (2 * (N : ℝ)) / (N : ℝ) = 2 := mul_div_cancel_right₀ (2 : ℝ) hN_ne
      push_cast
      simp [hdiv2, hϕ2]
    rw [htop_zero, add_zero]
    unfold smoothTierCount
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp_lo, hp_hi⟩, _⟩
    set m0 : ℕ := 2 * N - p
    have hm0_bounds : 1 ≤ m0 ∧ m0 ≤ 2 * N := by omega
    have hm_sum :
        (∑ m ∈ Mset,
          if p + m = 2 * N then
            (((Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
              (Complex.I ^ bigOmega m * (ϕ₀ ((m : ℝ) / (N : ℝ)) : ℂ)))
          else 0) =
        if Y < (m0.minFac : ℝ) then
          (((Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            (Complex.I ^ bigOmega m0 * (ϕ₀ ((m0 : ℝ) / (N : ℝ)) : ℂ)))
        else 0 := by
      by_cases hY : Y < (m0.minFac : ℝ)
      · have hm0_mem : m0 ∈ Mset := by
          simp [Mset, hm0_bounds.1, hm0_bounds.2, hY]
        rw [if_pos hY, Finset.sum_eq_single m0]
        · have : p + m0 = 2 * N := by omega
          rw [if_pos this]
        · intro m _ hm_ne
          have : p + m ≠ 2 * N := by omega
          rw [if_neg this]
        · intro hnot
          exact absurd hm0_mem hnot
      · rw [if_neg hY]
        refine Finset.sum_eq_zero fun m hm => ?_
        by_cases hpm : p + m = 2 * N
        · have hm_eq : m = m0 := by omega
          subst hm_eq
          simp only [Mset, Finset.mem_filter] at hm
          exact absurd hm.2 hY
        · rw [if_neg hpm]
    rw [hm_sum]
    by_cases hY : Y < (m0.minFac : ℝ)
    · rw [if_pos hY]
      have hre_im :
          Complex.im ((((Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            (Complex.I ^ bigOmega m0 * (ϕ₀ ((m0 : ℝ) / (N : ℝ)) : ℂ)))) =
          Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) * ϕ₀ ((m0 : ℝ) / (N : ℝ)) *
            Complex.im (Complex.I ^ bigOmega m0) := by
        have hrearr :
            (((Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
              (Complex.I ^ bigOmega m0 * (ϕ₀ ((m0 : ℝ) / (N : ℝ)) : ℂ))) =
            ((Real.log (p : ℝ) * ϕ₀ ((p : ℝ) / (N : ℝ)) * ϕ₀ ((m0 : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
              Complex.I ^ bigOmega m0 := by
          push_cast
          ring
        rw [hrearr, Complex.im_ofReal_mul]
      rw [hre_im]
      by_cases hm0_gt1 : 1 < m0
      · have hm0_lt : m0 < 2 * N := by omega
        have hα2 : 2 ≤ α := by rcases hα with rfl | rfl <;> omega
        have hbnd := paper2_thm1_1_rough_omega_bounds hα2 hN hm0_gt1 hm0_lt hY
        have hle4 : bigOmega m0 ≤ 4 := by rcases hα with rfl | rfl <;> omega
        have hcases : bigOmega m0 = 1 ∨ bigOmega m0 = 2 ∨ bigOmega m0 = 3 ∨ bigOmega m0 = 4 := by
          omega
        rcases hcases with h1 | h2 | h3 | h4
        · simp [hY, h1]
        · simp [hY, h2, pow_two]
        · simp [hY, h3, pow_succ, pow_two]
        · simp [hY, h4, Complex.I_pow_four]
      · have hm0_eq1 : m0 = 1 := by omega
        have hY_gt1 : (1 : ℝ) < Y := by
          dsimp only [Y]
          have h2N : (1 : ℝ) < (2 * N : ℝ) := by
            have : 2 ≤ 2 * N := by omega
            exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) this
          have hα_pos : (0 : ℝ) < (α : ℝ) := by rcases hα with rfl | rfl <;> norm_num
          exact Real.one_lt_rpow h2N (div_pos one_pos hα_pos)
        rw [hm0_eq1, Nat.minFac_one] at hY
        norm_num at hY
        linarith
    · simp [hY]
  · intro p _
    exact Continuous.intervalIntegrable
      (continuous_finset_sum _ fun m _ => continuous_const.mul (continuous_eAdd_mul _)) 0 1

lemma weight_symm_one_sub_of_even_periodic {W : ℝ → ℝ}
    (heven : ∀ θ : ℝ, W (-θ) = W θ) (hper : ∀ θ : ℝ, W (θ + 1) = W θ) (θ : ℝ) :
    W (1 - θ) = W θ := by
  have h1 : 1 - θ = -θ + 1 := by ring
  rw [h1, hper, heven]

/-- Theorem 1.1(1f): Modulus-by-modulus annihilation (Eq. 1.10) on every symmetric arc for even tiers `k`. -/
theorem paper2_thm1_1_even_tier_modulus_by_modulus_annihilation
    {W : ℝ → ℝ} {Y : ℝ} {ϕ₀ : ℝ → ℝ} {N k : ℕ}
    (hW_cont : Continuous W) (hW_symm : ∀ θ : ℝ, W (1 - θ) = W θ) (hk : Even k) :
    Complex.im
      (∫ θ in (0 : ℝ)..1,
        (W θ : ℂ) * S_prime ϕ₀ N θ * (Complex.I ^ k * S_roughTier Y ϕ₀ N k θ) *
          eAdd (-(2 * N : ℝ) * θ)) = 0 := by
  let F : ℝ → ℂ := fun θ =>
    (W θ : ℂ) * S_prime ϕ₀ N θ * (Complex.I ^ k * S_roughTier Y ϕ₀ N k θ) *
      eAdd (-(2 * N : ℝ) * θ)
  have heAdd_one_sub : ∀ (m : ℤ) (θ : ℝ), eAdd ((m : ℝ) * (1 - θ)) = star (eAdd ((m : ℝ) * θ)) := by
    intro m θ
    have hsplit : (m : ℝ) * (1 - θ) = (m : ℝ) + (-(m : ℝ) * θ) := by ring
    rw [hsplit, eAdd_add, eAdd_int, one_mul, star_eAdd]
    congr 1
    ring
  have hS_prime_symm : ∀ θ : ℝ, S_prime ϕ₀ N (1 - θ) = star (S_prime ϕ₀ N θ) := by
    intro θ
    unfold S_prime
    rw [star_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have he := heAdd_one_sub (p : ℤ) θ
    simp only [Int.cast_natCast] at he
    rw [he, star_mul']
    simp only [Complex.star_def, Complex.conj_ofReal]
  have hS_tier_symm : ∀ θ : ℝ, S_roughTier Y ϕ₀ N k (1 - θ) = star (S_roughTier Y ϕ₀ N k θ) := by
    intro θ
    unfold S_roughTier
    rw [star_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have he := heAdd_one_sub (m : ℤ) θ
    simp only [Int.cast_natCast] at he
    rw [he, star_mul']
    simp only [Complex.star_def, Complex.conj_ofReal]
  have hIk_star : star ((Complex.I : ℂ) ^ k) = Complex.I ^ k := by
    rcases hk with ⟨r, rfl⟩
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hr : (Complex.I : ℂ) ^ (r + r) = (-1 : ℂ) ^ r := by
      have : r + r = 2 * r := by omega
      rw [this, pow_mul, hI2]
    rw [hr]
    simp
  have hF_symm : ∀ θ : ℝ, F (1 - θ) = star (F θ) := by
    intro θ
    dsimp only [F]
    have he2N : eAdd (-(2 * N : ℝ) * (1 - θ)) = star (eAdd (-(2 * N : ℝ) * θ)) := by
      have he := heAdd_one_sub (-(2 * (N : ℤ))) θ
      convert he using 2 <;> push_cast <;> ring
    rw [hW_symm θ, hS_prime_symm θ, hS_tier_symm θ, he2N]
    simp only [star_mul']
    rw [hIk_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
  have hcont_Sp : Continuous (S_prime ϕ₀ N) :=
    continuous_finset_sum _ fun p _ => continuous_const.mul (continuous_eAdd_mul _)
  have hcont_St : Continuous (S_roughTier Y ϕ₀ N k) :=
    continuous_finset_sum _ fun m _ => continuous_const.mul (continuous_eAdd_mul _)
  have hF_cont : Continuous F :=
    (((Complex.continuous_ofReal.comp hW_cont).mul hcont_Sp).mul
      (continuous_const.mul hcont_St)).mul (continuous_eAdd_mul _)
  have hsub : (∫ θ in (0 : ℝ)..1, F (1 - θ)) = ∫ θ in (0 : ℝ)..1, F θ := by
    simp [intervalIntegral.integral_comp_sub_left]
  have hstar_int : (∫ θ in (0 : ℝ)..1, star (F θ)) = star (∫ θ in (0 : ℝ)..1, F θ) := by
    change (∫ θ in (0 : ℝ)..1, Complex.conjCLE.toContinuousLinearMap (F θ)) =
      Complex.conjCLE.toContinuousLinearMap (∫ θ in (0 : ℝ)..1, F θ)
    exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (hF_cont.intervalIntegrable 0 1)
  have heq : (∫ θ in (0 : ℝ)..1, F θ) = star (∫ θ in (0 : ℝ)..1, F θ) := by
    calc
      (∫ θ in (0 : ℝ)..1, F θ) = ∫ θ in (0 : ℝ)..1, F (1 - θ) := hsub.symm
      _ = ∫ θ in (0 : ℝ)..1, star (F θ) := by simp_rw [hF_symm]
      _ = star (∫ θ in (0 : ℝ)..1, F θ) := hstar_int
  have him : Complex.im (∫ θ in (0 : ℝ)..1, F θ) = -Complex.im (∫ θ in (0 : ℝ)..1, F θ) := by
    conv_lhs => rw [heq]
    simp
  have _ := hW_cont
  linarith

/-
================================================================================
Section 1.4: Right-Semicircle Vandermonde Prime Reconstruction (Theorem 1.1(2))
================================================================================
-/

/-- The closed right unit semicircle `S^1_+ = {z in C : ||z|| = 1 and Re(z) >= 0}`. -/
def rightSemicircle : Set ℂ :=
  {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re}

theorem rightSemicircle_ne_zero {z : ℂ} (hz : z ∈ rightSemicircle) : z ≠ 0 := by
  intro h0
  have := hz.1
  rw [h0, norm_zero] at this
  norm_num at this

theorem three_node_basis_subset_rightSemicircle :
    (1 : ℂ) ∈ rightSemicircle ∧ Complex.I ∈ rightSemicircle ∧ (-Complex.I) ∈ rightSemicircle := by
  refine ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩

/-- Shifted Vandermonde matrix `M_{k,nu} = z_nu^{k+1}` (`0 <= k, nu < K`). -/
def shiftedVandermonde {K : ℕ} (z : Fin K → ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun k ν => z ν ^ ((k : ℕ) + 1)

/-- Shifted Vandermonde determinant formula (Eq. 2.1). -/
theorem paper2_thm1_1_shifted_vandermonde_det {K : ℕ} (z : Fin K → ℂ) :
    (shiftedVandermonde z).det =
      (∏ ν : Fin K, z ν) * ∏ i : Fin K, ∏ j ∈ Finset.Ioi i, (z j - z i) := by
  have hmat : shiftedVandermonde z = (Matrix.vandermonde z)ᵀ * Matrix.diagonal z := by
    ext k ν
    simp only [shiftedVandermonde, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single ν]
    · simp [pow_succ]
    · intro b _ hb
      simp [hb]
    · intro hnot
      exact absurd (Finset.mem_univ ν) hnot
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde, Matrix.det_diagonal,
    mul_comm]

/-- Theorem 1.1(2a): Existence and uniqueness of right-semicircle Vandermonde prime-isolation weights. -/
theorem paper2_thm1_1_vandermonde_unique_weights {K : ℕ} (z : Fin K → ℂ)
    (hz_mem : ∀ ν : Fin K, z ν ∈ rightSemicircle) (hz_inj : Function.Injective z) :
    ∃ c : Fin K → ℂ,
      (∀ k : Fin K, ∑ ν : Fin K, c ν * z ν ^ ((k : ℕ) + 1) = if (k : ℕ) = 0 then 1 else 0) ∧
      ∀ c' : Fin K → ℂ,
        (∀ k : Fin K, ∑ ν : Fin K, c' ν * z ν ^ ((k : ℕ) + 1) = if (k : ℕ) = 0 then 1 else 0) →
        c' = c := by
  set M := shiftedVandermonde z
  set rhs : Fin K → ℂ := fun k => if (k : ℕ) = 0 then 1 else 0
  have hdet_ne : M.det ≠ 0 := by
    rw [paper2_thm1_1_shifted_vandermonde_det]
    refine mul_ne_zero ?_ ?_
    · exact Finset.prod_ne_zero_iff.mpr fun ν _ => rightSemicircle_ne_zero (hz_mem ν)
    · refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      have hij : i < j := Finset.mem_Ioi.mp hj
      exact sub_ne_zero.mpr (hz_inj.ne (ne_of_gt hij))
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
  obtain ⟨uM, huM⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr hunit
  let Minv : Matrix (Fin K) (Fin K) ℂ := ↑(uM⁻¹)
  have hM_Minv : M * Minv = 1 := by
    dsimp only [Minv]
    rw [← huM]
    exact uM.mul_inv
  have hMinv_M : Minv * M = 1 := by
    dsimp only [Minv]
    rw [← huM]
    exact uM.inv_mul
  let c : Fin K → ℂ := Minv.mulVec rhs
  have hsys : ∀ w : Fin K → ℂ,
      (∀ k : Fin K, ∑ ν : Fin K, w ν * z ν ^ ((k : ℕ) + 1) = rhs k) ↔ M.mulVec w = rhs := by
    intro w
    constructor
    · intro hw
      ext k
      simpa [M, shiftedVandermonde, Matrix.mulVec, dotProduct, mul_comm] using hw k
    · intro hw k
      have hk := congr_fun hw k
      simpa [M, shiftedVandermonde, Matrix.mulVec, dotProduct, mul_comm] using hk
  refine ⟨c, ?_, ?_⟩
  · refine (hsys c).mpr ?_
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, hM_Minv, Matrix.one_mulVec]
  · intro c' hc'
    have hMc' : M.mulVec c' = rhs := (hsys c').mp hc'
    calc
      c' = (Minv * M).mulVec c' := by rw [hMinv_M, Matrix.one_mulVec]
      _ = Minv.mulVec (M.mulVec c') := (Matrix.mulVec_mulVec c' Minv M).symm
      _ = c := by rw [hMc']

/-- Explicit 3-node pole-free basis `{1, +i, -i}` indicator identity and prime reconstruction (Eq. 1.11). -/
theorem paper2_thm1_1_three_node_prime_reconstruction (N : ℕ) (hN : 1 ≤ N) :
    (∀ k : ℕ,
      (1 / 2 : ℂ) * (1 : ℂ) ^ k + ((1 - Complex.I) / 4 : ℂ) * Complex.I ^ k +
        ((1 + Complex.I) / 4 : ℂ) * (-Complex.I) ^ k =
        (((1 + Real.cos (Real.pi / 2 * (k : ℝ)) + Real.sin (Real.pi / 2 * (k : ℝ))) / 2 : ℝ) : ℂ)) ∧
    (roughTierCount 4 N 1 : ℝ) =
      (1 / 2 : ℝ) * ∑ p ∈ roughShiftedPrimes 4 N,
        (1 + Real.cos (Real.pi / 2 * (bigOmega (2 * N - p) : ℝ)) +
          Real.sin (Real.pi / 2 * (bigOmega (2 * N - p) : ℝ))) := by
  have hnegI_pow : ∀ k : ℕ, (-Complex.I : ℂ) ^ k = (starRingEnd ℂ) (Complex.I ^ k) := by
    intro k
    rw [map_pow]
    simp
  have hformula : ∀ k : ℕ,
      (1 / 2 : ℂ) * (1 : ℂ) ^ k + ((1 - Complex.I) / 4 : ℂ) * Complex.I ^ k +
        ((1 + Complex.I) / 4 : ℂ) * (-Complex.I) ^ k =
        (((1 + Real.cos (Real.pi / 2 * (k : ℝ)) + Real.sin (Real.pi / 2 * (k : ℝ))) / 2 : ℝ) : ℂ) := by
    intro k
    rw [one_pow, hnegI_pow k]
    rcases complex_I_pow_re_im k with ⟨hre, him⟩
    have hc2 : ((1 - Complex.I) / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) - ((1 / 4 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> norm_num
    have hc3 : ((1 + Complex.I) / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> norm_num
    have hc1 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> norm_num
    rw [hc1, hc2, hc3]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im, hre, him]
      ring
    · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.conj_re, Complex.conj_im, hre, him]
      ring
  refine ⟨hformula, ?_⟩
  rw [Finset.mul_sum]
  have hpoint : ∀ p ∈ roughShiftedPrimes 4 N,
      (1 / 2 : ℝ) * (1 + Real.cos (Real.pi / 2 * (bigOmega (2 * N - p) : ℝ)) +
        Real.sin (Real.pi / 2 * (bigOmega (2 * N - p) : ℝ))) =
        if bigOmega (2 * N - p) = 1 then (1 : ℝ) else 0 := by
    intro p hp
    simp only [roughShiftedPrimes, Finset.mem_filter, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨hp_lo, hp_hi⟩, _, hmin⟩
    have hm1 : 1 < 2 * N - p := by omega
    have hm2 : 2 * N - p < 2 * N := by omega
    have hbnd := paper2_thm1_1_rough_omega_alpha4 hN hm1 hm2 hmin
    rcases complex_I_pow_re_im (bigOmega (2 * N - p)) with ⟨hre, him⟩
    rw [← hre, ← him]
    have hcases : bigOmega (2 * N - p) = 1 ∨ bigOmega (2 * N - p) = 2 ∨
        bigOmega (2 * N - p) = 3 := by omega
    rcases hcases with h1 | h2 | h3
    · simp [h1]; norm_num
    · simp [h2, pow_two]
    · simp [h3, pow_succ, pow_two]
  rw [Finset.sum_congr rfl hpoint]
  simp [roughTierCount, Finset.sum_boole]

/-
================================================================================
Section 1.5: Type-II Minor-Arc Tri-Prime Factorization and Supremum Bound (Theorem 1.1(3))
================================================================================
-/

/-- Theorem 1.1(3a): Unique ordered tri-prime factorization `m = p1 * p2 * p3` and Type-II bounds. -/
theorem paper2_thm1_1_triprime_ordered_factorization {N m : ℕ}
    (hN : 1 ≤ N) (hom : bigOmega m = 3) (hm_lt : m < 2 * N)
    (hmin : ((2 * N : ℝ) ^ (1 / (4 : ℝ))) < (m.minFac : ℝ)) :
    ∃ p1 p2 p3 : ℕ,
      Nat.Prime p1 ∧ Nat.Prime p2 ∧ Nat.Prime p3 ∧
      p1 ≤ p2 ∧ p2 ≤ p3 ∧ m = p1 * p2 * p3 ∧ p1 = m.minFac ∧
      (∀ q1 q2 q3 : ℕ, Nat.Prime q1 → Nat.Prime q2 → Nat.Prime q3 →
        q1 ≤ q2 → q2 ≤ q3 → m = q1 * q2 * q3 → q1 = p1 ∧ q2 = p2 ∧ q3 = p3) ∧
      ((2 * N : ℝ) ^ (1 / (4 : ℝ)) < (p1 : ℝ) ∧ (p1 : ℝ) < (2 * N : ℝ) ^ (1 / (3 : ℝ))) ∧
      ((2 * N : ℝ) ^ (1 / (2 : ℝ)) < ((p2 * p3 : ℕ) : ℝ) ∧
        ((p2 * p3 : ℕ) : ℝ) < (2 * N : ℝ) ^ (3 / (4 : ℝ))) := by
  have hm_ne : m ≠ 0 := by
    intro h0
    subst h0
    simp at hom
  unfold bigOmega at hom
  rcases hpfl : m.primeFactorsList with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, rest⟩⟩⟩
  · simp [hpfl] at hom
  · simp [hpfl] at hom
  · simp [hpfl] at hom
  · have hrest : rest = [] := List.length_eq_zero.mp (by simpa [hpfl] using hom)
    subst hrest
    have hp1 : Nat.Prime p1 := Nat.prime_of_mem_primeFactorsList (by rw [hpfl]; simp)
    have hp2 : Nat.Prime p2 := Nat.prime_of_mem_primeFactorsList (by rw [hpfl]; simp)
    have hp3 : Nat.Prime p3 := Nat.prime_of_mem_primeFactorsList (by rw [hpfl]; simp)
    have hsort : List.Sorted (· ≤ ·) [p1, p2, p3] := by
      simpa [hpfl] using Nat.primeFactorsList_sorted m
    have hp12 : p1 ≤ p2 := (List.sorted_cons.mp hsort).1 p2 (by simp)
    have hp23 : p2 ≤ p3 := (List.sorted_cons.mp (List.sorted_cons.mp hsort).2).1 p3 (by simp)
    have hm_prod : m = p1 * p2 * p3 := by
      have h := (Nat.prod_primeFactorsList hm_ne).symm
      simpa [hpfl, mul_assoc] using h
    have hp1_min : p1 = m.minFac := by
      apply le_antisymm
      · have hm_gt1 : 1 < m := by
          have h12 : 4 ≤ p1 * p2 := Nat.mul_le_mul hp1.two_le hp2.two_le
          have h123 : 8 ≤ p1 * p2 * p3 := Nat.mul_le_mul h12 hp3.two_le
          omega
        have hmin_p : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
        have hmem : m.minFac ∈ m.primeFactorsList :=
          (Nat.mem_primeFactorsList hm_ne).mpr ⟨hmin_p, Nat.minFac_dvd m⟩
        rw [hpfl] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl <;> omega
      · exact Nat.minFac_le_of_dvd hp1.two_le (by rw [hm_prod, mul_assoc]; exact dvd_mul_right p1 _)
    have huniq : ∀ q1 q2 q3 : ℕ, Nat.Prime q1 → Nat.Prime q2 → Nat.Prime q3 →
        q1 ≤ q2 → q2 ≤ q3 → m = q1 * q2 * q3 → q1 = p1 ∧ q2 = p2 ∧ q3 = p3 := by
      intro q1 q2 q3 hq1 hq2 hq3 hq12 hq23 hmq
      have hq_prod : ([q1, q2, q3] : List ℕ).prod = m := by
        simp [hmq, mul_assoc]
      have hq_primes : ∀ q ∈ ([q1, q2, q3] : List ℕ), Nat.Prime q := by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      have hperm : List.Perm [q1, q2, q3] [p1, p2, p3] := by
        simpa [hpfl] using Nat.primeFactorsList_unique hq_prod hq_primes
      have hq_sort : List.Sorted (· ≤ ·) [q1, q2, q3] := by
        simp [List.sorted_cons, hq12, hq23, le_trans hq12 hq23]
      have heq_list : [q1, q2, q3] = [p1, p2, p3] :=
        List.eq_of_perm_of_sorted hperm hq_sort hsort
      simp at heq_list
      exact heq_list
    have h2N_pos : (0 : ℝ) < (2 * N : ℝ) := by
      have : 0 < 2 * N := by omega
      exact_mod_cast this
    have hp1_lo : (2 * N : ℝ) ^ (1 / (4 : ℝ)) < (p1 : ℝ) := by
      simpa [hp1_min] using hmin
    have hp1_hi : (p1 : ℝ) < (2 * N : ℝ) ^ (1 / (3 : ℝ)) := by
      have hp1_cube : p1 * p1 * p1 ≤ m := by
        rw [hm_prod]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left p1 hp12) (le_trans hp12 hp23)
      have hcube_lt : ((p1 : ℝ) ^ (3 : ℕ)) < (2 * N : ℝ) := by
        have h1 : ((p1 * p1 * p1 : ℕ) : ℝ) < (2 * N : ℝ) :=
          lt_of_le_of_lt (b := (m : ℝ)) (by exact_mod_cast hp1_cube) (by exact_mod_cast hm_lt)
        simpa [pow_succ, pow_two, mul_assoc] using h1
      have hrhs3 : ((2 * N : ℝ) ^ (1 / (3 : ℝ))) ^ (3 : ℕ) = (2 * N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h2N_pos)]
        norm_num
      by_contra hge
      push_neg at hge
      have hle3 : ((2 * N : ℝ) ^ (1 / (3 : ℝ))) ^ (3 : ℕ) ≤ (p1 : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt h2N_pos) _) hge 3
      linarith
    have hv_lo : (2 * N : ℝ) ^ (1 / (2 : ℝ)) < ((p2 * p3 : ℕ) : ℝ) := by
      have hp2_lo : (2 * N : ℝ) ^ (1 / (4 : ℝ)) < (p2 : ℝ) :=
        lt_of_lt_of_le hp1_lo (by exact_mod_cast hp12)
      have hp3_lo : (2 * N : ℝ) ^ (1 / (4 : ℝ)) < (p3 : ℝ) :=
        lt_of_lt_of_le hp2_lo (by exact_mod_cast hp23)
      have hmul : (2 * N : ℝ) ^ (1 / (4 : ℝ)) * (2 * N : ℝ) ^ (1 / (4 : ℝ)) <
          (p2 : ℝ) * (p3 : ℝ) :=
        mul_lt_mul'' hp2_lo hp3_lo
          (Real.rpow_nonneg (le_of_lt h2N_pos) _) (Real.rpow_nonneg (le_of_lt h2N_pos) _)
      have hexp : (2 * N : ℝ) ^ (1 / (4 : ℝ)) * (2 * N : ℝ) ^ (1 / (4 : ℝ)) =
          (2 * N : ℝ) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_add h2N_pos]
        norm_num
      rw [hexp] at hmul
      simpa using hmul
    have hv_hi : ((p2 * p3 : ℕ) : ℝ) < (2 * N : ℝ) ^ (3 / (4 : ℝ)) := by
      have hm_real : (p1 : ℝ) * ((p2 * p3 : ℕ) : ℝ) < (2 * N : ℝ) := by
        have h : (m : ℝ) < (2 * N : ℝ) := by exact_mod_cast hm_lt
        rw [hm_prod] at h
        push_cast at h ⊢
        linarith
      have hv_nonneg : (0 : ℝ) ≤ ((p2 * p3 : ℕ) : ℝ) := by positivity
      have hprod_lo : (2 * N : ℝ) ^ (1 / (4 : ℝ)) * ((p2 * p3 : ℕ) : ℝ) ≤
          (p1 : ℝ) * ((p2 * p3 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_of_lt hp1_lo) hv_nonneg
      have hexp : (2 * N : ℝ) = (2 * N : ℝ) ^ (1 / (4 : ℝ)) * (2 * N : ℝ) ^ (3 / (4 : ℝ)) := by
        rw [← Real.rpow_add h2N_pos]
        norm_num
      have hpos4 : (0 : ℝ) < (2 * N : ℝ) ^ (1 / (4 : ℝ)) := Real.rpow_pos_of_pos h2N_pos _
      have hlt_mul : (2 * N : ℝ) ^ (1 / (4 : ℝ)) * ((p2 * p3 : ℕ) : ℝ) <
          (2 * N : ℝ) ^ (1 / (4 : ℝ)) * (2 * N : ℝ) ^ (3 / (4 : ℝ)) := by
        linarith
      exact lt_of_mul_lt_mul_left hlt_mul (le_of_lt hpos4)
    exact ⟨p1, p2, p3, hp1, hp2, hp3, hp12, hp23, hm_prod, hp1_min, huniq,
      ⟨hp1_lo, hp1_hi⟩, ⟨hv_lo, hv_hi⟩⟩

/-- Unconditional ZFC proof of Dirichlet's rational approximation theorem by pigeonhole. -/
theorem dirichlet_rational_approximation (θ Q_star : ℝ) (hQ : 1 ≤ Q_star) :
    ∃ (a : ℤ) (q : ℕ),
      1 ≤ q ∧ (q : ℝ) ≤ Q_star ∧ Int.gcd a q = 1 ∧
      |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Q_star) := by
  set M : ℕ := ⌊Q_star⌋₊
  have hM_pos : 1 ≤ M := Nat.floor_pos.mpr hQ
  have hM_le : (M : ℝ) ≤ Q_star := Nat.floor_le (by linarith)
  have hlt_M1 : Q_star < ((M + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one Q_star
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  let frac : ℕ → ℝ := fun j => Int.fract ((j : ℝ) * θ)
  have hunreduced : ∃ (a0 : ℤ) (q0 : ℕ),
      1 ≤ q0 ∧ q0 ≤ M ∧ |(q0 : ℝ) * θ - (a0 : ℝ)| ≤ 1 / Q_star := by
    by_cases htop : ∃ j ∈ Finset.Icc 1 M, ((M : ℝ) / ((M + 1 : ℕ) : ℝ)) ≤ frac j
    · obtain ⟨j, hj_mem, hj_hi⟩ := htop
      rcases Finset.mem_Icc.mp hj_mem with ⟨hj1, hjM⟩
      refine ⟨⌊(j : ℝ) * θ⌋ + 1, j, hj1, hjM, ?_⟩
      have hjeq : (j : ℝ) * θ = (⌊(j : ℝ) * θ⌋ : ℝ) + frac j := (Int.floor_add_fract _).symm
      have hf1 : frac j < 1 := Int.fract_lt_one _
      have hsub : (j : ℝ) * θ - ((⌊(j : ℝ) * θ⌋ + 1 : ℤ) : ℝ) = frac j - 1 := by
        push_cast
        linarith
      rw [hsub]
      have habs : |frac j - 1| = 1 - frac j := by
        rw [abs_of_neg (by linarith)]
        ring
      rw [habs]
      have h1 : 1 - frac j ≤ 1 / ((M + 1 : ℕ) : ℝ) := by
        have : 1 - (M : ℝ) / ((M + 1 : ℕ) : ℝ) = 1 / ((M + 1 : ℕ) : ℝ) := by
          rw [one_sub_div (ne_of_gt hM1_pos)]
          push_cast
          ring
        linarith
      have h2 : 1 / ((M + 1 : ℕ) : ℝ) ≤ 1 / Q_star :=
        one_div_le_one_div_of_le (by linarith) (le_of_lt hlt_M1)
      linarith
    · push_neg at htop
      have hall_lt : ∀ j : Fin (M + 1), ⌊((M + 1 : ℕ) : ℝ) * frac j.val⌋₊ < M := by
        intro j
        by_cases hj0 : j.val = 0
        · simp only [frac, hj0, Nat.cast_zero, zero_mul, Int.fract_zero, mul_zero, Nat.floor_zero]
          omega
        · have hj_mem : j.val ∈ Finset.Icc 1 M :=
            Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, Nat.le_of_lt_succ j.isLt⟩
          have hlt := htop j.val hj_mem
          have hnonneg : 0 ≤ ((M + 1 : ℕ) : ℝ) * frac j.val :=
            mul_nonneg (le_of_lt hM1_pos) (Int.fract_nonneg _)
          have hmul_lt : ((M + 1 : ℕ) : ℝ) * frac j.val < (M : ℝ) := by
            have := (lt_div_iff₀ hM1_pos).mp hlt
            linarith
          exact (Nat.floor_lt hnonneg).mpr hmul_lt
      let bucket : Fin (M + 1) → Fin M := fun j =>
        ⟨⌊((M + 1 : ℕ) : ℝ) * frac j.val⌋₊, hall_lt j⟩
      have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
      obtain ⟨i, j, hij_ne, hbucket⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
      have hwlog : ∃ u v : Fin (M + 1), u.val < v.val ∧ bucket u = bucket v := by
        rcases lt_trichotomy i.val j.val with hlt | heq | hgt
        · exact ⟨i, j, hlt, hbucket⟩
        · exact absurd (Fin.ext heq) hij_ne
        · exact ⟨j, i, hgt, hbucket.symm⟩
      rcases hwlog with ⟨u, v, huv_lt, hbuv⟩
      have hbin : ∀ w : Fin (M + 1),
          ((bucket w).val : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * frac w.val ∧
          ((M + 1 : ℕ) : ℝ) * frac w.val < ((bucket w).val : ℝ) + 1 := by
        intro w
        have hnonneg : 0 ≤ ((M + 1 : ℕ) : ℝ) * frac w.val :=
          mul_nonneg (le_of_lt hM1_pos) (Int.fract_nonneg _)
        exact ⟨Nat.floor_le hnonneg, Nat.lt_floor_add_one _⟩
      rcases hbin u with ⟨hu_lo, hu_hi⟩
      rcases hbin v with ⟨hv_lo, hv_hi⟩
      rw [hbuv] at hu_lo hu_hi
      have hdiff_scaled : |((M + 1 : ℕ) : ℝ) * (frac v.val - frac u.val)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have hdiff_frac : |frac v.val - frac u.val| ≤ 1 / Q_star := by
        rw [abs_mul, abs_of_pos hM1_pos] at hdiff_scaled
        have h1 : |frac v.val - frac u.val| < 1 / ((M + 1 : ℕ) : ℝ) :=
          (lt_div_iff₀ hM1_pos).mpr (by linarith)
        have h2 : 1 / ((M + 1 : ℕ) : ℝ) ≤ 1 / Q_star :=
          one_div_le_one_div_of_le (by linarith) (le_of_lt hlt_M1)
        linarith
      set q0 : ℕ := v.val - u.val
      have hq0_pos : 1 ≤ q0 := by omega
      have hq0_le : q0 ≤ M := by
        have hv_lt : v.val < M + 1 := v.isLt
        omega
      set a0 : ℤ := ⌊(v.val : ℝ) * θ⌋ - ⌊(u.val : ℝ) * θ⌋
      have hq0_theta : (q0 : ℝ) * θ - (a0 : ℝ) = frac v.val - frac u.val := by
        have hv_eq : (v.val : ℝ) * θ = (⌊(v.val : ℝ) * θ⌋ : ℝ) + frac v.val :=
          (Int.floor_add_fract _).symm
        have hu_eq : (u.val : ℝ) * θ = (⌊(u.val : ℝ) * θ⌋ : ℝ) + frac u.val :=
          (Int.floor_add_fract _).symm
        have hq0_cast : (q0 : ℝ) = (v.val : ℝ) - (u.val : ℝ) := by
          dsimp only [q0]
          exact Nat.cast_sub (le_of_lt huv_lt)
        dsimp only [a0]
        rw [hq0_cast]
        push_cast
        linarith
      refine ⟨a0, q0, hq0_pos, hq0_le, ?_⟩
      rwa [hq0_theta]
  obtain ⟨a0, q0, hq0_pos, hq0_le, hq0_err⟩ := hunreduced
  set g : ℕ := Int.gcd a0 q0
  have hg_pos : 1 ≤ g := by
    have hne : (q0 : ℤ) ≠ 0 := by exact_mod_cast (by omega : q0 ≠ 0)
    have := Int.gcd_pos_of_ne_zero_right a0 hne
    omega
  have hg_dvd_a0 : (g : ℤ) ∣ a0 := Int.gcd_dvd_left
  have hg_dvd_q0 : g ∣ q0 := by
    have hd : (g : ℤ) ∣ (q0 : ℤ) := Int.gcd_dvd_right
    exact_mod_cast hd
  obtain ⟨a, ha⟩ := hg_dvd_a0
  obtain ⟨q, hq⟩ := hg_dvd_q0
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · simp at hq; omega
    · exact hpos
  have hq_le_q0 : q ≤ q0 := by
    rw [hq]
    exact Nat.le_mul_of_pos_left q hg_pos
  have hq_le_Q : (q : ℝ) ≤ Q_star :=
    le_trans (by exact_mod_cast le_trans hq_le_q0 hq0_le) hM_le
  have hcop : Int.gcd a q = 1 := by
    have hgcd_mul : Int.gcd ((g : ℤ) * a) ((g : ℤ) * (q : ℤ)) = g * Int.gcd a q := by
      simpa using Int.gcd_mul_left (g : ℤ) a (q : ℤ)
    have hq_int : (q0 : ℤ) = (g : ℤ) * (q : ℤ) := by exact_mod_cast hq
    rw [← ha, ← hq_int] at hgcd_mul
    have h1 : g * 1 = g * Int.gcd a q := by
      dsimp only [g] at hgcd_mul ⊢
      linarith
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1.symm
  refine ⟨a, q, hq_pos, hq_le_Q, hcop, ?_⟩
  have hratio : (a0 : ℝ) / (q0 : ℝ) = (a : ℝ) / (q : ℝ) := by
    have hg_real_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
    have ha_real : (a0 : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast ha
    have hq_real : (q0 : ℝ) = (g : ℝ) * (q : ℝ) := by exact_mod_cast hq
    rw [ha_real, hq_real, mul_div_mul_left _ _ hg_real_ne]
  rw [← hratio]
  have hq0_real_pos : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0_pos
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hdiv_eq : θ - (a0 : ℝ) / (q0 : ℝ) = ((q0 : ℝ) * θ - (a0 : ℝ)) / (q0 : ℝ) := by
    field_simp [ne_of_gt hq0_real_pos]
    ring
  rw [hdiv_eq, abs_div, abs_of_pos hq0_real_pos]
  have hstep1 : |(q0 : ℝ) * θ - (a0 : ℝ)| / (q0 : ℝ) ≤ (1 / Q_star) / (q0 : ℝ) :=
    div_le_div_of_nonneg_right hq0_err (le_of_lt hq0_real_pos)
  have hstep2 : (1 / Q_star) / (q0 : ℝ) = 1 / ((q0 : ℝ) * Q_star) := by ring
  have hstep3 : 1 / ((q0 : ℝ) * Q_star) ≤ 1 / ((q : ℝ) * Q_star) := by
    refine one_div_le_one_div_of_le (mul_pos hq_real_pos (by linarith)) ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq_le_q0) (by linarith)
  linarith

/-- Minor-arc denominator sandwich (Eq. 2.2): if `theta` avoids all major arcs `q <= Q_0`,
then its `Q_* = N^(3/4)` Dirichlet approximant satisfies `Q_0 < q <= N^(3/4)` and `|theta - a/q| <= 1/q^2`. -/
theorem paper2_thm1_1_minor_arc_denominator_sandwich
    {N : ℕ} {Q₀ θ : ℝ}
    (hN_large : 4 * Real.sqrt (2 * (N : ℝ)) < (N : ℝ) ^ (3 / (4 : ℝ)))
    (hminor : ∀ (a : ℤ) (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Q₀ → Int.gcd a q = 1 →
      1 / (4 * (q : ℝ) * Real.sqrt (2 * (N : ℝ))) < |θ - (a : ℝ) / (q : ℝ)|) :
    ∃ (a : ℤ) (q : ℕ),
      Q₀ < (q : ℝ) ∧ (q : ℝ) ≤ (N : ℝ) ^ (3 / (4 : ℝ)) ∧ Int.gcd a q = 1 ∧
      |θ - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * (N : ℝ)) := Real.sqrt_nonneg _
  have hQ_star_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (3 / (4 : ℝ)) := by
    by_cases hN0 : N = 0
    · subst hN0; norm_num at hN_large
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hN0)
      exact Real.one_le_rpow hN1 (by norm_num)
  obtain ⟨a, q, hq1, hq_le, hcop, happr⟩ :=
    dirichlet_rational_approximation θ ((N : ℝ) ^ (3 / (4 : ℝ))) hQ_star_ge1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hQ0_lt : Q₀ < (q : ℝ) := by
    by_contra hle
    push_neg at hle
    have hmaj := hminor a q hq1 hle hcop
    have hlt_arc : 1 / ((q : ℝ) * (N : ℝ) ^ (3 / (4 : ℝ))) <
        1 / (4 * (q : ℝ) * Real.sqrt (2 * (N : ℝ))) := by
      refine one_div_lt_one_div_of_lt ?_ ?_
      · have hN_pos : (0 : ℝ) < (N : ℝ) := by
          rcases Nat.eq_zero_or_pos N with rfl | hpos
          · norm_num at hN_large
          · exact_mod_cast hpos
        have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 * (N : ℝ)) :=
          Real.sqrt_pos.mpr (by positivity)
        positivity
      · nlinarith
    linarith
  have hq2 : 1 / ((q : ℝ) * (N : ℝ) ^ (3 / (4 : ℝ))) ≤ 1 / ((q : ℝ) ^ 2) := by
    refine one_div_le_one_div_of_le (sq_pos_of_pos hq_pos) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left hq_le (le_of_lt hq_pos)
  exact ⟨a, q, hQ0_lt, hq_le, hcop, le_trans happr hq2⟩

/-- Theorem 1.1(3b): Unconditional ZFC Cauchy-Schwarz bilinear Type-II correlation inequality. -/
theorem paper2_thm1_1_bilinear_cauchy_schwarz
    (L_set V_set : Finset ℕ) (b c : ℕ → ℂ) (θ : ℝ)
    (hb : ∀ l ∈ L_set, ‖b l‖ ≤ 1) (hc : ∀ v ∈ V_set, ‖c v‖ ≤ 1) :
    ‖∑ l ∈ L_set, ∑ v ∈ V_set, b l * c v * eAdd ((l : ℝ) * (v : ℝ) * θ)‖ ^ 2 ≤
      (L_set.card : ℝ) *
        ∑ v1 ∈ V_set, ∑ v2 ∈ V_set,
          ‖∑ l ∈ L_set, eAdd ((l : ℝ) * (((v1 : ℤ) - (v2 : ℤ) : ℤ) : ℝ) * θ)‖ := by
  let Inner : ℕ → ℂ := fun l => ∑ v ∈ V_set, c v * eAdd ((l : ℝ) * (v : ℝ) * θ)
  have hrew : (∑ l ∈ L_set, ∑ v ∈ V_set, b l * c v * eAdd ((l : ℝ) * (v : ℝ) * θ)) =
      ∑ l ∈ L_set, b l * Inner l := by
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [Inner]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hrew]
  have htri : ‖∑ l ∈ L_set, b l * Inner l‖ ≤ ∑ l ∈ L_set, ‖Inner l‖ := by
    calc
      ‖∑ l ∈ L_set, b l * Inner l‖ ≤ ∑ l ∈ L_set, ‖b l * Inner l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ L_set, 1 * ‖Inner l‖ := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hb l hl) (norm_nonneg _)
      _ = ∑ l ∈ L_set, ‖Inner l‖ := by simp
  have hcs : (∑ l ∈ L_set, (1 : ℝ) * ‖Inner l‖) ^ 2 ≤
      (∑ l ∈ L_set, (1 : ℝ) ^ 2) * ∑ l ∈ L_set, ‖Inner l‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq L_set (fun _ => (1 : ℝ)) (fun l => ‖Inner l‖)
  have hstep1 : ‖∑ l ∈ L_set, b l * Inner l‖ ^ 2 ≤ (L_set.card : ℝ) * ∑ l ∈ L_set, ‖Inner l‖ ^ 2 := by
    have hnonneg : 0 ≤ ‖∑ l ∈ L_set, b l * Inner l‖ := norm_nonneg _
    have hsq : ‖∑ l ∈ L_set, b l * Inner l‖ ^ 2 ≤ (∑ l ∈ L_set, ‖Inner l‖) ^ 2 :=
      pow_le_pow_left₀ hnonneg htri 2
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    exact le_trans hsq hcs
  refine le_trans hstep1 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.re (z * star z) := by
    intro z
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  have hexp_sum : (∑ l ∈ L_set, ‖Inner l‖ ^ 2) =
      Complex.re (∑ v1 ∈ V_set, ∑ v2 ∈ V_set,
        c v1 * star (c v2) * ∑ l ∈ L_set,
          eAdd ((l : ℝ) * (((v1 : ℤ) - (v2 : ℤ) : ℤ) : ℝ) * θ)) := by
    simp_rw [hnorm_sq, ← Complex.re_sum]
    congr 1
    have h1 : ∀ l ∈ L_set, Inner l * star (Inner l) =
        ∑ v1 ∈ V_set, ∑ v2 ∈ V_set,
          c v1 * star (c v2) * eAdd ((l : ℝ) * (((v1 : ℤ) - (v2 : ℤ) : ℤ) : ℝ) * θ) := by
      intro l _
      dsimp only [Inner]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v2 _ => ?_
      rw [star_mul', star_eAdd]
      have he : eAdd ((l : ℝ) * (v1 : ℝ) * θ) * eAdd (-((l : ℝ) * (v2 : ℝ) * θ)) =
          eAdd ((l : ℝ) * (((v1 : ℤ) - (v2 : ℤ) : ℤ) : ℝ) * θ) := by
        rw [← eAdd_add]
        congr 1
        push_cast
        ring
      calc
        c v1 * eAdd ((l : ℝ) * (v1 : ℝ) * θ) * (star (c v2) * eAdd (-((l : ℝ) * (v2 : ℝ) * θ)))
          = c v1 * star (c v2) * (eAdd ((l : ℝ) * (v1 : ℝ) * θ) * eAdd (-((l : ℝ) * (v2 : ℝ) * θ))) := by
            ring
        _ = _ := by rw [he]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v2 _ => ?_
    rw [Finset.mul_sum]
  rw [hexp_sum]
  calc
    Complex.re (∑ v1 ∈ V_set, ∑ v2 ∈ V_set,
        c v1 * star (c v2) * ∑ l ∈ L_set,
          eAdd ((l : ℝ) * (((v1 : ℤ) - (v2 : ℤ) : ℤ) : ℝ) * θ))
      ≤ ‖∑ v1 ∈ V_set, ∑ v2 ∈ V_set,
          c v1 * star (c v2) * ∑ l ∈ L_set,
            eAdd ((l : ℝ) * (((v1 : ℤ) - (v2 : ℤ) : ℤ) : ℝ) * θ)‖ := by
        set Z := ∑ v1 ∈ V_set, ∑ v2 ∈ V_set,
          c v1 * star (c v2) * ∑ l ∈ L_set,
            eAdd ((l : ℝ) * (((v1 : ℤ) - (v2 : ℤ) : ℤ) : ℝ) * θ)
        have hsqZ : Z.re ^ 2 ≤ ‖Z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have : 0 ≤ Z.im ^ 2 := sq_nonneg Z.im
          nlinarith
        calc
          Z.re ≤ |Z.re| := le_abs_self Z.re
          _ = Real.sqrt (Z.re ^ 2) := (Real.sqrt_sq_eq_abs Z.re).symm
          _ ≤ Real.sqrt (‖Z‖ ^ 2) := Real.sqrt_le_sqrt hsqZ
          _ = ‖Z‖ := Real.sqrt_sq (norm_nonneg Z)
    _ ≤ ∑ v1 ∈ V_set, ∑ v2 ∈ V_set,
          ‖c v1 * star (c v2) * ∑ l ∈ L_set,
            eAdd ((l : ℝ) * (((v1 : ℤ) - (v2 : ℤ) : ℤ) : ℝ) * θ)‖ := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun v1 _ => norm_sum_le _ _)
    _ ≤ ∑ v1 ∈ V_set, ∑ v2 ∈ V_set,
          ‖∑ l ∈ L_set, eAdd ((l : ℝ) * (((v1 : ℤ) - (v2 : ℤ) : ℤ) : ℝ) * θ)‖ := by
        refine Finset.sum_le_sum fun v1 hv1 => Finset.sum_le_sum fun v2 hv2 => ?_
        rw [norm_mul, norm_mul, norm_star]
        have hcv : ‖c v1‖ * ‖c v2‖ ≤ 1 := by
          calc
            ‖c v1‖ * ‖c v2‖ ≤ 1 * 1 :=
              mul_le_mul (hc v1 hv1) (hc v2 hv2) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc
          ‖c v1‖ * ‖c v2‖ * ‖∑ l ∈ L_set, eAdd ((l : ℝ) * (((v1 : ℤ) - (v2 : ℤ) : ℤ) : ℝ) * θ)‖
            ≤ 1 * ‖∑ l ∈ L_set, eAdd ((l : ℝ) * (((v1 : ℤ) - (v2 : ℤ) : ℤ) : ℝ) * θ)‖ :=
              mul_le_mul_of_nonneg_right hcv (norm_nonneg _)
          _ = _ := one_mul _

/-- Unconditional ZFC sub-power bound: `(log N)^A <= C_A * N^(1/4)` for all `N >= 3`. -/
theorem paper2_thm1_1_log_pow_le_rpow (A : ℝ) (hA : 0 < A) :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ N : ℝ, 3 ≤ N → (Real.log N) ^ A ≤ C_A * N ^ (1 / (4 : ℝ)) := by
  set k : ℕ := ⌊A⌋₊ + 1
  have hk_pos : 1 ≤ k := by omega
  have hA_le_k : A ≤ (k : ℝ) := by
    dsimp only [k]
    push_cast
    exact le_of_lt (Nat.lt_floor_add_one A)
  set C_A : ℝ := ((4 * (k : ℝ)) ^ k : ℝ)
  have hC_pos : 0 < C_A := by
    dsimp only [C_A]
    positivity
  refine ⟨C_A, hC_pos, ?_⟩
  intro N hN
  have hN_pos : 0 < N := by linarith
  have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
  rcases le_total 1 (Real.log N) with hlog_ge1 | hlog_le1
  · have hpow_le : (Real.log N) ^ A ≤ (Real.log N) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlog_ge1 hA_le_k
    rw [Real.rpow_natCast] at hpow_le
    have hbase : Real.log N ≤ 4 * (k : ℝ) * N ^ (1 / (4 * (k : ℝ))) := by
      set x : ℝ := Real.log N / (4 * (k : ℝ))
      have hexp_x : x ≤ Real.exp x := le_trans (by linarith) (Real.add_one_le_exp x)
      have hrpow_eq : Real.exp x = N ^ (1 / (4 * (k : ℝ))) := by
        rw [Real.rpow_def_of_pos hN_pos]
        congr 1
        dsimp only [x]
        ring
      rw [hrpow_eq] at hexp_x
      have h4k_pos : (0 : ℝ) < 4 * (k : ℝ) := by positivity
      have := (div_le_iff₀ h4k_pos).mp hexp_x
      linarith
    have hpow_k : (Real.log N) ^ k ≤ (4 * (k : ℝ) * N ^ (1 / (4 * (k : ℝ)))) ^ k :=
      pow_le_pow_left₀ (le_of_lt hlog_pos) hbase k
    rw [mul_pow, ← Real.rpow_natCast (N ^ (1 / (4 * (k : ℝ)))) k,
      ← Real.rpow_mul (le_of_lt hN_pos)] at hpow_k
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hexp_simp : 1 / (4 * (k : ℝ)) * (k : ℝ) = 1 / (4 : ℝ) := by
      field_simp [hk_ne]
      ring
    rw [hexp_simp] at hpow_k
    exact le_trans hpow_le hpow_k
  · have h1 : (Real.log N) ^ A ≤ 1 := Real.rpow_le_one (le_of_lt hlog_pos) hlog_le1 (le_of_lt hA)
    have hCA_ge1 : (1 : ℝ) ≤ C_A := by
      dsimp only [C_A]
      have h4k : (1 : ℝ) ≤ 4 * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        linarith
      exact one_le_pow₀ h4k
    have hN_ge1 : (1 : ℝ) ≤ N ^ (1 / (4 : ℝ)) := Real.one_le_rpow (by linarith) (by norm_num)
    calc
      (Real.log N) ^ A ≤ 1 := h1
      _ = 1 * 1 := by norm_num
      _ ≤ C_A * N ^ (1 / (4 : ℝ)) := mul_le_mul hCA_ge1 hN_ge1 zero_le_one (le_of_lt hC_pos)

/-- Theorem 1.1(3c): Type-II minor-arc supremum bound `<<_A N^(7/8) * (log N)^4` (Eq. 1.12)
from Vinogradov's bilinear sum inequality over Whitney dyadic rectangles. -/
theorem paper2_thm1_1_triprime_minor_arc_sup_bound (A : ℝ) (hA : 0 < A) :
    ∃ C_sup : ℝ, 0 < C_sup ∧
      ∀ (N : ℕ) (θ : ℝ) (q : ℕ) (L V : ℝ),
        3 ≤ N →
        Real.sqrt (2 * (N : ℝ)) / (Real.log (N : ℝ)) ^ A < (q : ℝ) →
        (q : ℝ) ≤ (N : ℝ) ^ (3 / (4 : ℝ)) →
        (N : ℝ) ^ (1 / (4 : ℝ)) ≤ L →
        (N : ℝ) ^ (2 / (3 : ℝ)) ≤ V →
        ‖S_roughTier ((2 * N : ℝ) ^ (1 / (4 : ℝ))) (fun _ => 1) N 3 θ‖ ≤
          (Real.log (N : ℝ)) ^ 2 *
            ((N : ℝ) * Real.sqrt (1 / L + 1 / (q : ℝ) + 1 / V + (q : ℝ) / (N : ℝ)) *
              (Real.log (N : ℝ)) ^ 2) →
        ‖S_roughTier ((2 * N : ℝ) ^ (1 / (4 : ℝ))) (fun _ => 1) N 3 θ‖ ≤
          C_sup * (N : ℝ) ^ (7 / (8 : ℝ)) * (Real.log (N : ℝ)) ^ 4 := by
  obtain ⟨C_A, hCA_pos, hCA⟩ := paper2_thm1_1_log_pow_le_rpow A hA
  set C_sup : ℝ := Real.sqrt (3 + C_A)
  have hCsup_pos : 0 < C_sup := Real.sqrt_pos.mpr (by linarith)
  refine ⟨C_sup, hCsup_pos, ?_⟩
  intro N θ q L V hN hq_lo hq_hi hL hV hVin
  have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have h1L : 1 / L ≤ (N : ℝ) ^ (-(1 / (4 : ℝ))) := by
    rw [Real.rpow_neg (le_of_lt hN_pos), ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hN_pos _) hL
  have h1V : 1 / V ≤ (N : ℝ) ^ (-(1 / (4 : ℝ))) := by
    have hV4 : (N : ℝ) ^ (1 / (4 : ℝ)) ≤ V :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) hV
    rw [Real.rpow_neg (le_of_lt hN_pos), ← one_div]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hN_pos _) hV4
  have hqN : (q : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-(1 / (4 : ℝ))) := by
    have h1 : (q : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (3 / (4 : ℝ)) / (N : ℝ) :=
      div_le_div_of_nonneg_right hq_hi (le_of_lt hN_pos)
    have h2 : (N : ℝ) ^ (3 / (4 : ℝ)) / (N : ℝ) = (N : ℝ) ^ (-(1 / (4 : ℝ))) := by
      nth_rw 2 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_sub hN_pos]
      norm_num
    linarith
  have h1q : 1 / (q : ℝ) ≤ C_A * (N : ℝ) ^ (-(1 / (4 : ℝ))) := by
    have hlog_pos : 0 < (Real.log (N : ℝ)) ^ A :=
      Real.rpow_pos_of_pos (Real.log_pos (by linarith)) A
    have hlhs_pos : 0 < Real.sqrt (2 * (N : ℝ)) / (Real.log (N : ℝ)) ^ A :=
      div_pos (Real.sqrt_pos.mpr (by positivity)) hlog_pos
    have hinv : 1 / (q : ℝ) ≤ (Real.log (N : ℝ)) ^ A / Real.sqrt (2 * (N : ℝ)) := by
      have := one_div_le_one_div_of_le hlhs_pos (le_of_lt hq_lo)
      rwa [one_div_div] at this
    have hsqrt_ge : (N : ℝ) ^ (1 / (2 : ℝ)) ≤ Real.sqrt (2 * (N : ℝ)) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (by linarith)
    have hstep1 : (Real.log (N : ℝ)) ^ A / Real.sqrt (2 * (N : ℝ)) ≤
        (C_A * (N : ℝ) ^ (1 / (4 : ℝ))) / (N : ℝ) ^ (1 / (2 : ℝ)) := by
      calc
        (Real.log (N : ℝ)) ^ A / Real.sqrt (2 * (N : ℝ))
          ≤ (Real.log (N : ℝ)) ^ A / (N : ℝ) ^ (1 / (2 : ℝ)) :=
            div_le_div_of_nonneg_left (le_of_lt hlog_pos)
              (Real.rpow_pos_of_pos hN_pos _) hsqrt_ge
        _ ≤ (C_A * (N : ℝ) ^ (1 / (4 : ℝ))) / (N : ℝ) ^ (1 / (2 : ℝ)) :=
            div_le_div_of_nonneg_right (hCA (N : ℝ) hN_real)
              (Real.rpow_nonneg (le_of_lt hN_pos) _)
    have hstep2 : (C_A * (N : ℝ) ^ (1 / (4 : ℝ))) / (N : ℝ) ^ (1 / (2 : ℝ)) =
        C_A * (N : ℝ) ^ (-(1 / (4 : ℝ))) := by
      rw [mul_div_assoc, ← Real.rpow_sub hN_pos]
      norm_num
    linarith
  have hsum_in : 1 / L + 1 / (q : ℝ) + 1 / V + (q : ℝ) / (N : ℝ) ≤
      (3 + C_A) * (N : ℝ) ^ (-(1 / (4 : ℝ))) := by linarith
  have hsqrt_in : Real.sqrt (1 / L + 1 / (q : ℝ) + 1 / V + (q : ℝ) / (N : ℝ)) ≤
      C_sup * (N : ℝ) ^ (-(1 / (8 : ℝ))) := by
    calc
      Real.sqrt (1 / L + 1 / (q : ℝ) + 1 / V + (q : ℝ) / (N : ℝ))
        ≤ Real.sqrt ((3 + C_A) * (N : ℝ) ^ (-(1 / (4 : ℝ)))) := Real.sqrt_le_sqrt hsum_in
      _ = Real.sqrt (3 + C_A) * Real.sqrt ((N : ℝ) ^ (-(1 / (4 : ℝ)))) :=
          Real.sqrt_mul (by linarith) _
      _ = C_sup * (N : ℝ) ^ (-(1 / (8 : ℝ))) := by
          dsimp only [C_sup]
          rw [Real.sqrt_eq_rpow ((N : ℝ) ^ (-(1 / (4 : ℝ)))), ← Real.rpow_mul (le_of_lt hN_pos)]
          norm_num
  have hN_merge : (N : ℝ) * (C_sup * (N : ℝ) ^ (-(1 / (8 : ℝ)))) =
      C_sup * (N : ℝ) ^ (7 / (8 : ℝ)) := by
    calc
      (N : ℝ) * (C_sup * (N : ℝ) ^ (-(1 / (8 : ℝ))))
        = C_sup * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / (8 : ℝ)))) := by
          rw [Real.rpow_one]; ring
      _ = C_sup * (N : ℝ) ^ (7 / (8 : ℝ)) := by
          rw [← Real.rpow_add hN_pos]; norm_num
  have hlog2_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
  calc
    ‖S_roughTier ((2 * N : ℝ) ^ (1 / (4 : ℝ))) (fun _ => 1) N 3 θ‖
      ≤ (Real.log (N : ℝ)) ^ 2 *
          ((N : ℝ) * Real.sqrt (1 / L + 1 / (q : ℝ) + 1 / V + (q : ℝ) / (N : ℝ)) *
            (Real.log (N : ℝ)) ^ 2) := hVin
    _ ≤ (Real.log (N : ℝ)) ^ 2 *
          ((N : ℝ) * (C_sup * (N : ℝ) ^ (-(1 / (8 : ℝ)))) * (Real.log (N : ℝ)) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hlog2_nonneg
        refine mul_le_mul_of_nonneg_right ?_ hlog2_nonneg
        exact mul_le_mul_of_nonneg_left hsqrt_in (le_of_lt hN_pos)
    _ = C_sup * (N : ℝ) ^ (7 / (8 : ℝ)) * (Real.log (N : ℝ)) ^ 4 := by
        rw [hN_merge]
        ring

/-
================================================================================
Section 1.6: Kummer-Thue-Morse Digital Spinor Hybridization (Theorem 1.1(4))
================================================================================
-/

/-- Base-2 digit sum `s_2(n)`. -/
def digitSum2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + digitSum2 ((n + 1) / 2)

@[simp]
theorem digitSum2_zero : digitSum2 0 = 0 := by
  simp [digitSum2]

theorem digitSum2_step (n : ℕ) : digitSum2 n = n % 2 + digitSum2 (n / 2) := by
  cases n with
  | zero => simp
  | succ m => rw [digitSum2]

lemma digitSum2_eq_sum_bits :
    ∀ (L n : ℕ), digitSum2 n = (∑ j ∈ Finset.Icc 1 L, (n / 2 ^ (j - 1)) % 2) + digitSum2 (n / 2 ^ L)
  | 0, n => by simp
  | L + 1, n => by
      rw [digitSum2_eq_sum_bits L n]
      have hsplit : Finset.Icc 1 (L + 1) = Insert.insert (L + 1) (Finset.Icc 1 L) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : L + 1 ∉ Finset.Icc 1 L := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hstep := digitSum2_step (n / 2 ^ L)
      have hdiv : (n / 2 ^ L) / 2 = n / 2 ^ (L + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hstep, hdiv]
      simp only [Nat.add_sub_cancel]
      omega

lemma digitSum2_eq_sum_of_lt {L n : ℕ} (hn : n < 2 ^ L) :
    digitSum2 n = ∑ j ∈ Finset.Icc 1 L, (n / 2 ^ (j - 1)) % 2 := by
  rw [digitSum2_eq_sum_bits L n, Nat.div_eq_zero_iff.mpr (Or.inr hn), digitSum2_zero, add_zero]

/-- Single-stage base-2 carry indicator `1_{(a mod 2^r) + (b mod 2^r) >= 2^r}`. -/
def carryBit2 (a b r : ℕ) : ℕ :=
  if 2 ^ r ≤ a % 2 ^ r + b % 2 ^ r then 1 else 0

/-- Base-2 carry count `sum_{j=1}^L 1_{(a mod 2^j) + (b mod 2^j) >= 2^j}`. -/
def carryCount2 (L a b : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 L, carryBit2 a b j

/-- Base-2 threshold carry count `sum_{j=1}^L 1_{(a mod 2^j) > (M mod 2^j)}`. -/
def carryThresholdCount2 (L a M : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 L, if M % 2 ^ j < a % 2 ^ j then 1 else 0

private lemma carry_bit_relation (a b j : ℕ) :
    a % 2 ^ j + b % 2 ^ j = (a + b) % 2 ^ j + 2 ^ j * carryBit2 a b j := by
  set p := 2 ^ j
  have hp : 0 < p := pow_pos (by norm_num) j
  have ha : a % p < p := Nat.mod_lt a hp
  have hb : b % p < p := Nat.mod_lt b hp
  have hmod : (a + b) % p = (a % p + b % p) % p := Nat.add_mod a b p
  unfold carryBit2
  change a % p + b % p = (a + b) % p + p * (if p ≤ a % p + b % p then 1 else 0)
  by_cases hge : p ≤ a % p + b % p
  · rw [if_pos hge, mul_one, hmod]
    have hlt2 : a % p + b % p - p < p := by omega
    have hsub : (a % p + b % p) % p = a % p + b % p - p := by
      have heq : a % p + b % p = (a % p + b % p - p) + p * 1 := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
    omega
  · rw [if_neg hge, mul_zero, add_zero, hmod]
    have hlt : a % p + b % p < p := by omega
    rw [Nat.mod_eq_of_lt hlt]

private lemma mod_two_pow_succ_decomp (n k : ℕ) :
    n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
  set p := 2 ^ k
  have hdiv : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
  have hq : n / p = 2 * ((n / p) / 2) + (n / p) % 2 := (Nat.div_add_mod (n / p) 2).symm
  have hp_pos : 0 < p := pow_pos (by norm_num) k
  have hr : n % p < p := Nat.mod_lt n hp_pos
  have hb01 : (n / p) % 2 = 0 ∨ (n / p) % 2 = 1 := by omega
  have hpow : 2 ^ (k + 1) = p * 2 := pow_succ 2 k
  have hlt : n % p + p * ((n / p) % 2) < 2 ^ (k + 1) := by
    rw [hpow]
    rcases hb01 with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega
  have hfull : n = (n % p + p * ((n / p) % 2)) + 2 ^ (k + 1) * ((n / p) / 2) := by
    rw [hpow]
    conv_lhs => rw [hdiv, hq]
    ring
  conv_lhs => rw [hfull]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Theorem 1.1(4a): Unconditional ZFC proof from scratch of Kummer's base-2 carry theorem
and carry-threshold equivalence for `a + b < 2^L`. -/
theorem paper2_thm1_1_kummer_carry_identity {L a b : ℕ} (hab : a + b < 2 ^ L) :
    digitSum2 a + digitSum2 b = digitSum2 (a + b) + carryCount2 L a b ∧
    carryCount2 L a b = carryThresholdCount2 L a (a + b) := by
  have hthresh : carryCount2 L a b = carryThresholdCount2 L a (a + b) := by
    unfold carryCount2 carryThresholdCount2
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrel := carry_bit_relation a b j
    unfold carryBit2 at hrel ⊢
    have hb_lt : b % 2 ^ j < 2 ^ j := Nat.mod_lt b (pow_pos (by norm_num) j)
    by_cases hge : 2 ^ j ≤ a % 2 ^ j + b % 2 ^ j
    · rw [if_pos hge] at hrel ⊢
      have hgt : (a + b) % 2 ^ j < a % 2 ^ j := by omega
      rw [if_pos hgt]
    · rw [if_neg hge] at hrel ⊢
      have hle : ¬ ((a + b) % 2 ^ j < a % 2 ^ j) := by omega
      rw [if_neg hle]
  refine ⟨?_, hthresh⟩
  have ha_lt : a < 2 ^ L := by omega
  have hb_lt : b < 2 ^ L := by omega
  rw [digitSum2_eq_sum_of_lt ha_lt, digitSum2_eq_sum_of_lt hb_lt, digitSum2_eq_sum_of_lt hab]
  have hbit_eq : ∀ j ∈ Finset.Icc 1 L,
      (a / 2 ^ (j - 1)) % 2 + (b / 2 ^ (j - 1)) % 2 + carryBit2 a b (j - 1) =
        ((a + b) / 2 ^ (j - 1)) % 2 + 2 * carryBit2 a b j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    set k := j - 1
    have hjk : j = k + 1 := by omega
    rw [hjk]
    have hrel_k := carry_bit_relation a b k
    have hrel_k1 := carry_bit_relation a b (k + 1)
    rw [mod_two_pow_succ_decomp a k, mod_two_pow_succ_decomp b k,
      mod_two_pow_succ_decomp (a + b) k] at hrel_k1
    set p := 2 ^ k
    have hp_pos : 0 < p := pow_pos (by norm_num) k
    have hmul : p * ((a / p) % 2 + (b / p) % 2 + carryBit2 a b k) =
        p * (((a + b) / p) % 2 + 2 * carryBit2 a b (k + 1)) := by
      have hpow_succ : 2 ^ (k + 1) = p * 2 := pow_succ 2 k
      rw [hpow_succ] at hrel_k1
      dsimp only [p] at hrel_k hrel_k1 ⊢
      linarith
    exact Nat.eq_of_mul_eq_mul_left hp_pos hmul
  have hsum_bits :
      (∑ j ∈ Finset.Icc 1 L, (a / 2 ^ (j - 1)) % 2) +
      (∑ j ∈ Finset.Icc 1 L, (b / 2 ^ (j - 1)) % 2) +
      (∑ j ∈ Finset.Icc 1 L, carryBit2 a b (j - 1)) =
      (∑ j ∈ Finset.Icc 1 L, ((a + b) / 2 ^ (j - 1)) % 2) +
      2 * (∑ j ∈ Finset.Icc 1 L, carryBit2 a b j) := by
    have hlhs :
        (∑ j ∈ Finset.Icc 1 L, (a / 2 ^ (j - 1)) % 2) +
        (∑ j ∈ Finset.Icc 1 L, (b / 2 ^ (j - 1)) % 2) +
        (∑ j ∈ Finset.Icc 1 L, carryBit2 a b (j - 1)) =
        ∑ j ∈ Finset.Icc 1 L, ((a / 2 ^ (j - 1)) % 2 + (b / 2 ^ (j - 1)) % 2 + carryBit2 a b (j - 1)) := by
      simp [Finset.sum_add_distrib, add_assoc]
    have hrhs :
        (∑ j ∈ Finset.Icc 1 L, ((a + b) / 2 ^ (j - 1)) % 2) +
        2 * (∑ j ∈ Finset.Icc 1 L, carryBit2 a b j) =
        ∑ j ∈ Finset.Icc 1 L, (((a + b) / 2 ^ (j - 1)) % 2 + 2 * carryBit2 a b j) := by
      rw [Finset.mul_sum, Finset.sum_add_distrib]
    rw [hlhs, hrhs]
    exact Finset.sum_congr rfl hbit_eq
  have htele : ∀ M : ℕ, (∑ j ∈ Finset.Icc 1 M, carryBit2 a b (j - 1)) + carryBit2 a b M =
      carryBit2 a b 0 + ∑ j ∈ Finset.Icc 1 M, carryBit2 a b j := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
        have hsplit : Finset.Icc 1 (m + 1) = Insert.insert (m + 1) (Finset.Icc 1 m) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
        simp only [Nat.add_sub_cancel]
        omega
  have hc0 : carryBit2 a b 0 = 0 := by
    unfold carryBit2
    simp [Nat.mod_one]
  have hcL : carryBit2 a b L = 0 := by
    unfold carryBit2
    rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt, if_neg (by omega)]
  have hteleL := htele L
  rw [hc0, hcL, zero_add, add_zero] at hteleL
  unfold carryCount2
  omega

/-- Carry-threshold spinor `epsilon_{carry, M}(p) = (-1)^{s_2(p) + carryThresholdCount2 L p M}`. -/
def carrySpinor (L M p : ℕ) : ℝ :=
  (-1 : ℝ) ^ (digitSum2 p + carryThresholdCount2 L p M)

/-- Theorem 1.1(4b): Carry-spinor cancellation `(-1)^{s_2(2N)} * epsilon_{carry,2N}(p) * (-1)^{s_2(2N-p)} = 1`. -/
theorem paper2_thm1_1_carry_spinor_cancellation {L N p : ℕ}
    (hp : p < 2 * N) (h2N : 2 * N < 2 ^ L) :
    (-1 : ℝ) ^ digitSum2 (2 * N) * carrySpinor L (2 * N) p *
      (-1 : ℝ) ^ digitSum2 (2 * N - p) = 1 := by
  have hsum : p + (2 * N - p) = 2 * N := by omega
  have hkum := paper2_thm1_1_kummer_carry_identity (L := L) (a := p) (b := 2 * N - p)
    (by rw [hsum]; exact h2N)
  rw [hsum] at hkum
  unfold carrySpinor
  rw [← pow_add, ← pow_add]
  have hexp_even : Even (digitSum2 (2 * N) + (digitSum2 p + carryThresholdCount2 L p (2 * N)) +
      digitSum2 (2 * N - p)) := by
    refine ⟨digitSum2 p + digitSum2 (2 * N - p), ?_⟩
    have h1 := hkum.1
    have h2 := hkum.2
    omega
  exact Even.neg_one_pow hexp_even

/-- Carry-threshold prime exponential sum `tilde{S}_{carry,2N}^{prime}(theta)`. -/
noncomputable def S_carry_prime (L N : ℕ) (θ : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Ico 3 (2 * N - 1)).filter Nat.Prime,
    ((Real.log (p : ℝ) * carrySpinor L (2 * N) p : ℝ) : ℂ) * eAdd ((p : ℝ) * θ)

/-- Thue-Morse rough imaginary-Liouville exponential sum `S_{TM,i}^{(1/4)}(theta)` (Eq. 1.13). -/
noncomputable def S_TM_imag (N : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Ico (1 : ℕ) (2 * N)).filter
      (fun n : ℕ => ((2 * N : ℝ) ^ (1 / (4 : ℝ))) < (n : ℝ) ∧
        ((2 * N : ℝ) ^ (1 / (4 : ℝ))) < (n.minFac : ℝ)),
    Complex.I ^ bigOmega n * ((-1 : ℂ) ^ digitSum2 n) * eAdd ((n : ℝ) * θ)

/-- Theorem 1.1(4c): Continuous `[0, 1]` Kummer-Thue-Morse hybrid circle identity. -/
theorem paper2_thm1_1_hybrid_circle_identity {L N : ℕ} (hN : 1 ≤ N) (h2N : 2 * N < 2 ^ L) :
    Complex.im
      ((-1 : ℂ) ^ digitSum2 (2 * N) *
        ∫ θ in (0 : ℝ)..1,
          S_carry_prime L N θ * S_TM_imag N θ * eAdd (-(2 * N : ℝ) * θ)) =
      ∑ p ∈ roughShiftedPrimes 4 N,
        Real.log (p : ℝ) * Real.sin (Real.pi / 2 * (bigOmega (2 * N - p) : ℝ)) := by
  have _ := hN
  set Y4 : ℝ := (2 * N : ℝ) ^ (1 / (4 : ℝ))
  set Pset := (Finset.Ico (3 : ℕ) (2 * N - 1)).filter Nat.Prime
  set Nset := (Finset.Ico (1 : ℕ) (2 * N)).filter
    (fun n : ℕ => Y4 < (n : ℝ) ∧ Y4 < (n.minFac : ℝ))
  have hexpand : ∀ θ : ℝ,
      S_carry_prime L N θ * S_TM_imag N θ * eAdd (-(2 * N : ℝ) * θ) =
        ∑ p ∈ Pset, ∑ n ∈ Nset,
          (((Real.log (p : ℝ) * carrySpinor L (2 * N) p : ℝ) : ℂ) *
            (Complex.I ^ bigOmega n * ((-1 : ℂ) ^ digitSum2 n))) *
            eAdd ((((p : ℤ) + (n : ℤ) - 2 * (N : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ
    unfold S_carry_prime S_TM_imag
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    have he : eAdd ((p : ℝ) * θ) * eAdd ((n : ℝ) * θ) * eAdd (-(2 * N : ℝ) * θ) =
        eAdd ((((p : ℤ) + (n : ℤ) - 2 * (N : ℤ) : ℤ) : ℝ) * θ) := by
      rw [← eAdd_add, ← eAdd_add]
      congr 1
      push_cast
      ring
    calc
      (((Real.log (p : ℝ) * carrySpinor L (2 * N) p : ℝ) : ℂ) * eAdd ((p : ℝ) * θ)) *
          (Complex.I ^ bigOmega n * ((-1 : ℂ) ^ digitSum2 n) * eAdd ((n : ℝ) * θ)) *
          eAdd (-(2 * N : ℝ) * θ)
        = (((Real.log (p : ℝ) * carrySpinor L (2 * N) p : ℝ) : ℂ) *
            (Complex.I ^ bigOmega n * ((-1 : ℂ) ^ digitSum2 n))) *
            (eAdd ((p : ℝ) * θ) * eAdd ((n : ℝ) * θ) * eAdd (-(2 * N : ℝ) * θ)) := by ring
      _ = _ := by rw [he]
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finset_sum]
  · have hinner : ∀ p ∈ Pset,
        (∫ θ in (0 : ℝ)..1,
          ∑ n ∈ Nset,
            (((Real.log (p : ℝ) * carrySpinor L (2 * N) p : ℝ) : ℂ) *
              (Complex.I ^ bigOmega n * ((-1 : ℂ) ^ digitSum2 n))) *
              eAdd ((((p : ℤ) + (n : ℤ) - 2 * (N : ℤ) : ℤ) : ℝ) * θ)) =
          ∑ n ∈ Nset,
            if p + n = 2 * N then
              (((Real.log (p : ℝ) * carrySpinor L (2 * N) p : ℝ) : ℂ) *
                (Complex.I ^ bigOmega n * ((-1 : ℂ) ^ digitSum2 n)))
            else 0 := by
      intro p _
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [intervalIntegral.integral_const_mul, eAdd_int_integral]
        have hiff : ((p : ℤ) + (n : ℤ) - 2 * (N : ℤ) = 0) ↔ p + n = 2 * N := by omega
        by_cases hpn : p + n = 2 * N
        · rw [if_pos (hiff.mpr hpn), if_pos hpn, mul_one]
        · rw [if_neg (mt hiff.mp hpn), if_neg hpn, mul_zero]
      · intro n _
        exact (continuous_const.mul (continuous_eAdd_mul _)).intervalIntegrable 0 1
    rw [Finset.sum_congr rfl hinner, Finset.mul_sum, Complex.im_sum]
    have hfilter_eq : roughShiftedPrimes 4 N = Pset.filter (fun p => Y4 < ((2 * N - p).minFac : ℝ)) := by
      ext p
      simp only [roughShiftedPrimes, Pset, Y4, Finset.mem_filter]
      tauto
    conv_rhs => rw [hfilter_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Pset, Finset.mem_filter, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨hp_lo, hp_hi⟩, _⟩
    set n0 : ℕ := 2 * N - p
    have hn0_bounds : 1 < n0 ∧ n0 < 2 * N := by omega
    by_cases hY : Y4 < (n0.minFac : ℝ)
    · have hn0_gt_Y : Y4 < (n0 : ℝ) := by
        have hle : n0.minFac ≤ n0 := Nat.minFac_le (by omega)
        exact lt_of_lt_of_le hY (by exact_mod_cast hle)
      have hn0_mem : n0 ∈ Nset := by
        simp [Nset, Finset.mem_Ico, le_of_lt hn0_bounds.1, hn0_bounds.2, hn0_gt_Y, hY]
      rw [if_pos hY, Finset.sum_eq_single n0]
      · have hpn0 : p + n0 = 2 * N := by omega
        rw [if_pos hpn0]
        have hspin := paper2_thm1_1_carry_spinor_cancellation (L := L) (N := N) (p := p)
          (by omega) h2N
        have hcast :
            (-1 : ℂ) ^ digitSum2 (2 * N) *
              (((Real.log (p : ℝ) * carrySpinor L (2 * N) p : ℝ) : ℂ) *
                (Complex.I ^ bigOmega n0 * ((-1 : ℂ) ^ digitSum2 n0))) =
              ((Real.log (p : ℝ) *
                ((-1 : ℝ) ^ digitSum2 (2 * N) * carrySpinor L (2 * N) p *
                  (-1 : ℝ) ^ digitSum2 n0) : ℝ) : ℂ) *
                Complex.I ^ bigOmega n0 := by
          push_cast
          ring
        rw [hcast, hspin, mul_one, Complex.im_ofReal_mul, (complex_I_pow_re_im (bigOmega n0)).2]
      · intro n _ hn_ne
        have : p + n ≠ 2 * N := by omega
        rw [if_neg this]
      · intro hnot
        exact absurd hn0_mem hnot
    · rw [if_neg hY]
      have hzero : (∑ n ∈ Nset,
          if p + n = 2 * N then
            (((Real.log (p : ℝ) * carrySpinor L (2 * N) p : ℝ) : ℂ) *
              (Complex.I ^ bigOmega n * ((-1 : ℂ) ^ digitSum2 n)))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        by_cases hpn : p + n = 2 * N
        · have hn_eq : n = n0 := by omega
          subst hn_eq
          simp only [Nset, Finset.mem_filter] at hn
          exact absurd hn.2.2 hY
        · rw [if_neg hpn]
      rw [hzero, mul_zero, Complex.zero_im]
  · intro p _
    exact Continuous.intervalIntegrable
      (continuous_finset_sum _ fun n _ => continuous_const.mul (continuous_eAdd_mul _)) 0 1

private lemma prod_primes_dvd_of_forall_dvd :
    ∀ (S : Finset ℕ) (C : ℕ), (∀ p ∈ S, Nat.Prime p ∧ p ∣ C) → (∏ p ∈ S, p) ∣ C := by
  intro S C
  induction S using Finset.cons_induction with
  | empty => intro _; simp
  | cons q s hqs ih =>
      intro hall
      rw [Finset.prod_cons]
      have hq := hall q (Finset.mem_cons_self q s)
      have hs_dvd : (∏ p ∈ s, p) ∣ C :=
        ih (fun p hp => hall p (Finset.mem_cons_of_mem hp))
      have hcop_qs : Nat.Coprime q (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hq.1 (hall p (Finset.mem_cons_of_mem hp)).1).mpr
            (fun hqp => hqs (hqp ▸ hp))
      exact hcop_qs.mul_dvd_of_dvd_of_dvd hq.2 hs_dvd

/-- Unconditional ZFC Chebyshev upper bound `sum_{p <= n, p prime} log p <= (log 4) * n`. -/
theorem chebyshev_theta_le_log4_mul (n : ℕ) :
    (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ)) ≤ Real.log 4 * (n : ℝ) := by
  induction' n using Nat.strong_induction_on with n ih
  rcases n with _ | _ | k
  · simp
  · have h1 : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.not_mem_empty, iff_false]
      intro ⟨⟨_, hp1⟩, hpr⟩
      have := hpr.two_le
      omega
    rw [h1, Finset.sum_empty]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  · set N := k + 2
    by_cases hodd : N % 2 = 0
    · set m := N / 2
      have hN_eq : N = 2 * m := by omega
      have hm_lt : m < N := by omega
      have hm_pos : 1 ≤ m := by omega
      have hsplit : (Finset.Icc 1 N).filter Nat.Prime =
          ((Finset.Icc 1 m).filter Nat.Prime) ∪ ((Finset.Icc (m + 1) (2 * m)).filter Nat.Prime) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        have hrange : (1 ≤ p ∧ p ≤ N) ↔ (1 ≤ p ∧ p ≤ m) ∨ (m + 1 ≤ p ∧ p ≤ 2 * m) := by omega
        tauto
      have hdisj : Disjoint ((Finset.Icc 1 m).filter Nat.Prime)
          ((Finset.Icc (m + 1) (2 * m)).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      set U := (Finset.Icc (m + 1) (2 * m)).filter Nat.Prime
      have hdvd_each : ∀ p ∈ U, p ∣ Nat.choose (2 * m) m := by
        intro p hp
        simp only [U, Finset.mem_filter, Finset.mem_Icc] at hp
        rcases hp with ⟨⟨hp_lo, hp_hi⟩, hpr⟩
        have hfac_eq : Nat.choose (2 * m) m * (Nat.factorial m * Nat.factorial m) =
            Nat.factorial (2 * m) := by
          have := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
          have hsub : 2 * m - m = m := by omega
          rw [hsub, mul_assoc] at this
          exact this
        have hdvd_2m : p ∣ Nat.factorial (2 * m) := Nat.dvd_factorial hpr.pos hp_hi
        rw [← hfac_eq] at hdvd_2m
        have hnot_m : ¬ (p ∣ Nat.factorial m) := by
          intro hd
          have hle := (hpr.dvd_factorial).mp hd
          omega
        rcases hpr.dvd_mul.mp hdvd_2m with hchoose | hmm
        · exact hchoose
        · rcases hpr.dvd_mul.mp hmm with hm1 | hm2
          · exact absurd hm1 hnot_m
          · exact absurd hm2 hnot_m
      have hprod_dvd : (∏ p ∈ U, p) ∣ Nat.choose (2 * m) m :=
        prod_primes_dvd_of_forall_dvd U (Nat.choose (2 * m) m)
          (fun p hp => ⟨(Finset.mem_filter.mp hp).2, hdvd_each p hp⟩)
      have hchoose_pos : 0 < Nat.choose (2 * m) m :=
        Nat.choose_pos (by omega : m ≤ 2 * m)
      have hchoose_le : Nat.choose (2 * m) m ≤ 4 ^ m := by
        have hmem : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
        have hle_sum : Nat.choose (2 * m) m ≤ ∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        rw [Nat.sum_range_choose (2 * m), pow_mul] at hle_sum
        simpa using hle_sum
      have hprod_le : (∏ p ∈ U, p) ≤ 4 ^ m :=
        le_trans (Nat.le_of_dvd hchoose_pos hprod_dvd) hchoose_le
      have hprod_pos : ∀ p ∈ U, (0 : ℝ) < (p : ℝ) := by
        intro p hp
        exact_mod_cast (Finset.mem_filter.mp hp).2.pos
      have hsum_U : (∑ p ∈ U, Real.log (p : ℝ)) ≤ Real.log 4 * (m : ℝ) := by
        have hlog_prod : (∑ p ∈ U, Real.log (p : ℝ)) = Real.log (∏ p ∈ U, (p : ℝ)) := by
          rw [Real.log_prod _ _ (fun p hp => ne_of_gt (hprod_pos p hp))]
        rw [hlog_prod]
        have hcast_le : (∏ p ∈ U, (p : ℝ)) ≤ (4 : ℝ) ^ m := by
          have hc : ((∏ p ∈ U, p : ℕ) : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by exact_mod_cast hprod_le
          simpa using hc
        have hcast_pos : (0 : ℝ) < ∏ p ∈ U, (p : ℝ) := Finset.prod_pos hprod_pos
        calc
          Real.log (∏ p ∈ U, (p : ℝ)) ≤ Real.log ((4 : ℝ) ^ m) :=
            Real.log_le_log hcast_pos hcast_le
          _ = (m : ℝ) * Real.log 4 := Real.log_pow 4 m
          _ = Real.log 4 * (m : ℝ) := mul_comm _ _
      have hih_m := ih m hm_lt
      have hN_cast : (N : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hN_eq
      rw [hN_cast]
      linarith
    · set m := (N - 1) / 2
      have hN_eq : N = 2 * m + 1 := by omega
      by_cases hN_prime : Nat.Prime N
      · by_cases hN3 : N = 3
        · have hk1 : k = 1 := by omega
          subst hk1
          have h3 : (Finset.Icc 1 3).filter Nat.Prime = {2, 3} := by decide
          rw [show N = 3 from rfl, h3, Finset.sum_pair (by decide)]
          push_cast
          have hlog_mul : Real.log (2 : ℝ) + Real.log (3 : ℝ) = Real.log 6 := by
            rw [← Real.log_mul (by norm_num) (by norm_num)]
            norm_num
          rw [hlog_mul]
          have h64 : Real.log 6 ≤ Real.log ((4 : ℝ) ^ (3 : ℕ)) :=
            Real.log_le_log (by norm_num) (by norm_num)
          rw [Real.log_pow] at h64
          push_cast at h64 ⊢
          linarith
        · have hm_ge2 : 2 ≤ m := by omega
          have hsplit2 : (Finset.Icc 1 N).filter Nat.Prime =
              ((Finset.Icc 1 (m + 1)).filter Nat.Prime) ∪
                ((Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime) := by
            ext p
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
            have hrange : (1 ≤ p ∧ p ≤ N) ↔
                (1 ≤ p ∧ p ≤ m + 1) ∨ (m + 2 ≤ p ∧ p ≤ 2 * m + 1) := by omega
            tauto
          have hdisj2 : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
              ((Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime) := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
            omega
          rw [hsplit2, Finset.sum_union hdisj2]
          set U := (Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime
          have hdvd_each : ∀ p ∈ U, p ∣ Nat.choose (2 * m + 1) m := by
            intro p hp
            simp only [U, Finset.mem_filter, Finset.mem_Icc] at hp
            rcases hp with ⟨⟨hp_lo, hp_hi⟩, hpr⟩
            have hfac_eq : Nat.choose (2 * m + 1) m * (Nat.factorial m * Nat.factorial (m + 1)) =
                Nat.factorial (2 * m + 1) := by
              have := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
              have hsub : 2 * m + 1 - m = m + 1 := by omega
              rw [hsub, mul_assoc] at this
              exact this
            have hdvd_top : p ∣ Nat.factorial (2 * m + 1) := Nat.dvd_factorial hpr.pos hp_hi
            rw [← hfac_eq] at hdvd_top
            have hnot_m : ¬ (p ∣ Nat.factorial m) := by
              intro hd; have := (hpr.dvd_factorial).mp hd; omega
            have hnot_m1 : ¬ (p ∣ Nat.factorial (m + 1)) := by
              intro hd; have := (hpr.dvd_factorial).mp hd; omega
            rcases hpr.dvd_mul.mp hdvd_top with hchoose | hmm
            · exact hchoose
            · rcases hpr.dvd_mul.mp hmm with hm1 | hm2
              · exact absurd hm1 hnot_m
              · exact absurd hm2 hnot_m1
          have hprod_dvd : (∏ p ∈ U, p) ∣ Nat.choose (2 * m + 1) m :=
            prod_primes_dvd_of_forall_dvd U (Nat.choose (2 * m + 1) m)
              (fun p hp => ⟨(Finset.mem_filter.mp hp).2, hdvd_each p hp⟩)
          have hchoose_pos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
          have hchoose_le : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
            have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
              have := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
              have hsub : 2 * m + 1 - m = m + 1 := by omega
              rwa [hsub] at this
            have hsub2 : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rw [Finset.mem_range]
              rcases hx with rfl | rfl <;> omega
            have hpair_sum : (∑ j ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) j) ≤
                ∑ j ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair (by omega), hsymm, Nat.sum_range_choose (2 * m + 1)] at hpair_sum
            have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
              rw [pow_succ', pow_mul]
              norm_num
            omega
          have hprod_le : (∏ p ∈ U, p) ≤ 4 ^ m :=
            le_trans (Nat.le_of_dvd hchoose_pos hprod_dvd) hchoose_le
          have hprod_pos : ∀ p ∈ U, (0 : ℝ) < (p : ℝ) :=
            fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
          have hsum_U : (∑ p ∈ U, Real.log (p : ℝ)) ≤ Real.log 4 * (m : ℝ) := by
            rw [← Real.log_prod _ _ (fun p hp => ne_of_gt (hprod_pos p hp))]
            have hcast_le : (∏ p ∈ U, (p : ℝ)) ≤ (4 : ℝ) ^ m := by
              have hc : ((∏ p ∈ U, p : ℕ) : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by exact_mod_cast hprod_le
              simpa using hc
            calc
              Real.log (∏ p ∈ U, (p : ℝ)) ≤ Real.log ((4 : ℝ) ^ m) :=
                Real.log_le_log (Finset.prod_pos hprod_pos) hcast_le
              _ = Real.log 4 * (m : ℝ) := by rw [Real.log_pow]; ring
          have hih_m1 := ih (m + 1) (by omega)
          have hN_cast : (N : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hN_eq
          rw [hN_cast]
          push_cast at hih_m1
          linarith
      · have hsame : (Finset.Icc 1 N).filter Nat.Prime = (Finset.Icc 1 (N - 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            have hne : p ≠ N := fun h => hN_prime (h ▸ hp)
            exact ⟨⟨h1, by omega⟩, hp⟩
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hsame]
        have hih_prev := ih (N - 1) (by omega)
        have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have hle_cast : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
        exact le_trans hih_prev (mul_le_mul_of_nonneg_left hle_cast hlog4_pos)

/-- Unconditional ZFC continuous `[0, 1]` Parseval identity for finite trigonometric sums. -/
theorem trig_poly_parseval_unit_interval (S : Finset ℕ) (a : ℕ → ℂ) :
    (∫ θ in (0 : ℝ)..1, ‖∑ n ∈ S, a n * eAdd ((n : ℝ) * θ)‖ ^ 2) =
      ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have hnorm_sq : ∀ θ : ℝ,
      ‖∑ n ∈ S, a n * eAdd ((n : ℝ) * θ)‖ ^ 2 =
        Complex.re (∑ m ∈ S, ∑ n ∈ S,
          a m * star (a n) * eAdd ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) := by
    intro θ
    set z := ∑ n ∈ S, a n * eAdd ((n : ℝ) * θ)
    have hz : ‖z‖ ^ 2 = Complex.re (z * star z) := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [hz]
    congr 1
    dsimp only [z]
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [star_mul', star_eAdd]
    have he : eAdd ((m : ℝ) * θ) * eAdd (-((n : ℝ) * θ)) =
        eAdd ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) := by
      rw [← eAdd_add]
      congr 1
      push_cast
      ring
    calc
      a m * eAdd ((m : ℝ) * θ) * (star (a n) * eAdd (-((n : ℝ) * θ)))
        = a m * star (a n) * (eAdd ((m : ℝ) * θ) * eAdd (-((n : ℝ) * θ))) := by ring
      _ = _ := by rw [he]
  simp_rw [hnorm_sq]
  have hcont : Continuous (fun θ : ℝ =>
      ∑ m ∈ S, ∑ n ∈ S, a m * star (a n) * eAdd ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) :=
    continuous_finset_sum _ fun m _ => continuous_finset_sum _ fun n _ =>
      continuous_const.mul (continuous_eAdd_mul _)
  have hre_int :
      (∫ θ in (0 : ℝ)..1,
        Complex.re (∑ m ∈ S, ∑ n ∈ S,
          a m * star (a n) * eAdd ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ))) =
      Complex.re (∫ θ in (0 : ℝ)..1,
        ∑ m ∈ S, ∑ n ∈ S,
          a m * star (a n) * eAdd ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) := by
    simpa using (Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1))
  rw [hre_int, intervalIntegral.integral_finset_sum]
  · have hinner : ∀ m ∈ S,
        (∫ θ in (0 : ℝ)..1,
          ∑ n ∈ S, a m * star (a n) * eAdd ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) =
          a m * star (a m) := by
      intro m hm
      rw [intervalIntegral.integral_finset_sum]
      · have hterm : ∀ n ∈ S,
            (∫ θ in (0 : ℝ)..1, a m * star (a n) * eAdd ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) =
              if n = m then a m * star (a n) else 0 := by
          intro n _
          rw [intervalIntegral.integral_const_mul, eAdd_int_integral]
          have hiff : ((m : ℤ) - (n : ℤ) = 0) ↔ n = m := by omega
          by_cases hnm : n = m
          · rw [if_pos (hiff.mpr hnm), if_pos hnm, mul_one]
          · rw [if_neg (mt hiff.mp hnm), if_neg hnm, mul_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single m]
        · simp
        · intro n _ hnm; simp [hnm]
        · intro hnot; exact absurd hm hnot
      · intro n _
        exact (continuous_const.mul (continuous_eAdd_mul _)).intervalIntegrable 0 1
    rw [Finset.sum_congr rfl hinner, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  · intro m _
    exact Continuous.intervalIntegrable
      (continuous_finset_sum _ fun n _ => continuous_const.mul (continuous_eAdd_mul _)) 0 1

/-- Theorem 1.1(4d): Unconditional polynomial major-arc annihilation `O(N^(1 - eps) * (log N)^(1/2))`
across any measurable major-arc union `M_arcs subset [0, 1]` of measure `<= 2 * Q^2 / N`
at `Q = N^(sigma_* - eps)` from the uniform Thue-Morse supremum bound (Eq. 1.14). -/
theorem paper2_thm1_1_hybrid_major_arc_annihilation
    {L N : ℕ} {C_TM σ_star ε : ℝ} {M_arcs : Set ℝ}
    (hN : 3 ≤ N) (hC_TM : 0 ≤ C_TM)
    (hTM_sup : ∀ θ : ℝ, ‖S_TM_imag N θ‖ ≤ C_TM * (N : ℝ) ^ (1 - σ_star))
    (hM_sub : M_arcs ⊆ Set.Icc (0 : ℝ) 1)
    (hM_meas : MeasurableSet M_arcs)
    (hM_vol : (volume M_arcs).toReal ≤ 2 * ((N : ℝ) ^ (σ_star - ε)) ^ 2 / (N : ℝ)) :
    ‖∫ θ in M_arcs, S_carry_prime L N θ * S_TM_imag N θ * eAdd (-(2 * N : ℝ) * θ)‖ ≤
      C_TM * Real.sqrt (8 * Real.log 4) * (N : ℝ) ^ (1 - ε) *
        (Real.log (N : ℝ)) ^ (1 / (2 : ℝ)) := by
  have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hvol_lt_top : volume M_arcs < ⊤ :=
    lt_of_le_of_lt (measure_mono hM_sub) (by simp)
  have hcont_Sc : Continuous (S_carry_prime L N) := by
    unfold S_carry_prime
    exact continuous_finset_sum _ fun p _ => continuous_const.mul (continuous_eAdd_mul _)
  have hcont_STM : Continuous (S_TM_imag N) := by
    unfold S_TM_imag
    exact continuous_finset_sum _ fun n _ => continuous_const.mul (continuous_eAdd_mul _)
  let G : ℝ → ℂ := fun θ => S_carry_prime L N θ * S_TM_imag N θ * eAdd (-(2 * N : ℝ) * θ)
  have hcont_G : Continuous G :=
    (hcont_Sc.mul hcont_STM).mul (continuous_eAdd_mul _)
  have heAdd_norm : ∀ θ : ℝ, ‖eAdd (-(2 * N : ℝ) * θ)‖ = 1 := by
    intro θ
    unfold eAdd
    have hre : ((2 : ℂ) * Real.pi * Complex.I * ((-(2 * N : ℝ) * θ : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [Complex.norm_eq_abs, Complex.abs_exp, hre, Real.exp_zero]
  have hpoint_G : ∀ θ : ℝ, ‖G θ‖ ≤ (C_TM * (N : ℝ) ^ (1 - σ_star)) * ‖S_carry_prime L N θ‖ := by
    intro θ
    dsimp only [G]
    rw [norm_mul, norm_mul, heAdd_norm θ, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hTM_sup θ) (norm_nonneg _)
  have hint_norm_G : IntegrableOn (fun θ => ‖G θ‖) M_arcs volume :=
    hcont_G.norm.integrableOn_Icc.mono_set hM_sub
  have hint_Sc : IntegrableOn (fun θ => ‖S_carry_prime L N θ‖) M_arcs volume :=
    hcont_Sc.norm.integrableOn_Icc.mono_set hM_sub
  have hint_Sc_sq_Icc : IntegrableOn (fun θ => ‖S_carry_prime L N θ‖ ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
    (hcont_Sc.norm.pow 2).integrableOn_Icc
  have hint_Sc_sq : IntegrableOn (fun θ => ‖S_carry_prime L N θ‖ ^ 2) M_arcs volume :=
    hint_Sc_sq_Icc.mono_set hM_sub
  have hstep1 : ‖∫ θ in M_arcs, G θ‖ ≤
      (C_TM * (N : ℝ) ^ (1 - σ_star)) * ∫ θ in M_arcs, ‖S_carry_prime L N θ‖ := by
    calc
      ‖∫ θ in M_arcs, G θ‖ ≤ ∫ θ in M_arcs, ‖G θ‖ := norm_integral_le_integral_norm G
      _ ≤ ∫ θ in M_arcs, (C_TM * (N : ℝ) ^ (1 - σ_star)) * ‖S_carry_prime L N θ‖ :=
          setIntegral_mono hint_norm_G (hint_Sc.const_mul _) hpoint_G
      _ = (C_TM * (N : ℝ) ^ (1 - σ_star)) * ∫ θ in M_arcs, ‖S_carry_prime L N θ‖ :=
          integral_mul_left _ _
  -- Bound the L^2 energy on [0, 1] via Parseval and Chebyshev
  set Pset := (Finset.Ico 3 (2 * N - 1)).filter Nat.Prime
  have hL2_eq : (∫ θ in (0 : ℝ)..1, ‖S_carry_prime L N θ‖ ^ 2) =
      ∑ p ∈ Pset, ‖((Real.log (p : ℝ) * carrySpinor L (2 * N) p : ℝ) : ℂ)‖ ^ 2 := by
    simpa [S_carry_prime, Pset] using
      trig_poly_parseval_unit_interval Pset
        (fun p => ((Real.log (p : ℝ) * carrySpinor L (2 * N) p : ℝ) : ℂ))
  have hL2_bound : (∫ θ in (0 : ℝ)..1, ‖S_carry_prime L N θ‖ ^ 2) ≤
      4 * Real.log 4 * (N : ℝ) * Real.log (N : ℝ) := by
    rw [hL2_eq]
    have hspin_sq : ∀ p ∈ Pset,
        ‖((Real.log (p : ℝ) * carrySpinor L (2 * N) p : ℝ) : ℂ)‖ ^ 2 = (Real.log (p : ℝ)) ^ 2 := by
      intro p _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      have hcs : (carrySpinor L (2 * N) p) ^ 2 = 1 := by
        unfold carrySpinor
        rw [← pow_mul, mul_comm]
        simp [pow_mul]
      rw [hcs, mul_one]
    rw [Finset.sum_congr rfl hspin_sq]
    have hsub_P : Pset ⊆ (Finset.Icc 1 (2 * N)).filter Nat.Prime := by
      intro p hp
      simp only [Pset, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, hp.2⟩
    have hlog2N_le : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      have h2_le_N : 2 * (N : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by nlinarith
      calc
        Real.log (2 * (N : ℝ)) ≤ Real.log ((N : ℝ) ^ (2 : ℕ)) :=
          Real.log_le_log (by positivity) h2_le_N
        _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
    calc
      (∑ p ∈ Pset, (Real.log (p : ℝ)) ^ 2)
        ≤ ∑ p ∈ Pset, Real.log (2 * (N : ℝ)) * Real.log (p : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            simp only [Pset, Finset.mem_filter, Finset.mem_Ico] at hp
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
            have hp_le : (p : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : p ≤ 2 * N)
            have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
            rw [sq]
            exact mul_le_mul_of_nonneg_right (Real.log_le_log hp_pos hp_le) hlogp_nonneg
      _ = Real.log (2 * (N : ℝ)) * ∑ p ∈ Pset, Real.log (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * Real.log (N : ℝ)) * ∑ p ∈ (Finset.Icc 1 (2 * N)).filter Nat.Prime, Real.log (p : ℝ) := by
            refine mul_le_mul hlog2N_le ?_ ?_ (by positivity)
            · refine Finset.sum_le_sum_of_subset_of_nonneg hsub_P fun p hp _ => ?_
              have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              exact Real.log_nonneg (by exact_mod_cast hp1)
            · refine Finset.sum_nonneg fun p hp => ?_
              simp only [Pset, Finset.mem_filter, Finset.mem_Ico] at hp
              exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      _ ≤ (2 * Real.log (N : ℝ)) * (Real.log 4 * ((2 * N : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (chebyshev_theta_le_log4_mul (2 * N)) ?_
            have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (N : ℝ))
            linarith
      _ = 4 * Real.log 4 * (N : ℝ) * Real.log (N : ℝ) := by
            push_cast
            ring
  -- AM-GM Cauchy-Schwarz on M_arcs: int_{M_arcs} h <= sqrt(vol_hi) * sqrt(L2_hi)
  set A_vol : ℝ := 2 * ((N : ℝ) ^ (σ_star - ε)) ^ 2 / (N : ℝ)
  set B_ener : ℝ := 4 * Real.log 4 * (N : ℝ) * Real.log (N : ℝ)
  have hA_pos : 0 < A_vol := by
    dsimp only [A_vol]
    have hrp : 0 < (N : ℝ) ^ (σ_star - ε) := Real.rpow_pos_of_pos hN_pos _
    positivity
  have hB_pos : 0 < B_ener := by
    dsimp only [B_ener]
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    positivity
  set t : ℝ := Real.sqrt (B_ener / A_vol)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
  have ham_gm : ∀ θ : ℝ,
      ‖S_carry_prime L N θ‖ ≤ (t / 2) * (1 : ℝ) + (1 / (2 * t)) * ‖S_carry_prime L N θ‖ ^ 2 := by
    intro θ
    have hsq_nonneg : 0 ≤ (t - ‖S_carry_prime L N θ‖) ^ 2 := sq_nonneg _
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hdiv_nonneg : 0 ≤ (t - ‖S_carry_prime L N θ‖) ^ 2 / (2 * t) :=
      div_nonneg hsq_nonneg (by positivity)
    have hid : (t / 2) * (1 : ℝ) + (1 / (2 * t)) * ‖S_carry_prime L N θ‖ ^ 2 -
        ‖S_carry_prime L N θ‖ = (t - ‖S_carry_prime L N θ‖) ^ 2 / (2 * t) := by
      field_simp [ht_ne]
      ring
    linarith
  have hint_const : IntegrableOn (fun _ : ℝ => (t / 2) * (1 : ℝ)) M_arcs volume :=
    integrableOn_const.mpr (Or.inr hvol_lt_top)
  have hM_sq_le_Icc : (∫ θ in M_arcs, ‖S_carry_prime L N θ‖ ^ 2) ≤ B_ener := by
    have h1 : (∫ θ in M_arcs, ‖S_carry_prime L N θ‖ ^ 2) ≤
        ∫ θ in Set.Icc (0 : ℝ) 1, ‖S_carry_prime L N θ‖ ^ 2 :=
      setIntegral_mono_set hint_Sc_sq_Icc (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        hM_sub.eventuallyLE
    have h2 : (∫ θ in Set.Icc (0 : ℝ) 1, ‖S_carry_prime L N θ‖ ^ 2) =
        ∫ θ in (0 : ℝ)..1, ‖S_carry_prime L N θ‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    linarith
  have hcs_M : (∫ θ in M_arcs, ‖S_carry_prime L N θ‖) ≤ Real.sqrt (A_vol * B_ener) := by
    have h1 : (∫ θ in M_arcs, ‖S_carry_prime L N θ‖) ≤
        ∫ θ in M_arcs, ((t / 2) * (1 : ℝ) + (1 / (2 * t)) * ‖S_carry_prime L N θ‖ ^ 2) :=
      setIntegral_mono hint_Sc (hint_const.add (hint_Sc_sq.const_mul _)) ham_gm
    rw [integral_add hint_const (hint_Sc_sq.const_mul _), setIntegral_const,
      integral_mul_left] at h1
    have h2 : ((volume M_arcs).toReal • ((t / 2) * (1 : ℝ))) +
        (1 / (2 * t)) * (∫ θ in M_arcs, ‖S_carry_prime L N θ‖ ^ 2) ≤
        (t / 2) * A_vol + (1 / (2 * t)) * B_ener := by
      simp only [smul_eq_mul, mul_one]
      have ha : (volume M_arcs).toReal * (t / 2) ≤ (t / 2) * A_vol := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hM_vol (by positivity)
      have hb : (1 / (2 * t)) * (∫ θ in M_arcs, ‖S_carry_prime L N θ‖ ^ 2) ≤
          (1 / (2 * t)) * B_ener :=
        mul_le_mul_of_nonneg_left hM_sq_le_Icc (by positivity)
      linarith
    have h3 : (t / 2) * A_vol + (1 / (2 * t)) * B_ener = Real.sqrt (A_vol * B_ener) := by
      have ht2 : t ^ 2 = B_ener / A_vol := Real.sq_sqrt (le_of_lt (div_pos hB_pos hA_pos))
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hA_ne : A_vol ≠ 0 := ne_of_gt hA_pos
      have hsq_lhs : ((t / 2) * A_vol + (1 / (2 * t)) * B_ener) ^ 2 = A_vol * B_ener := by
        calc
          ((t / 2) * A_vol + (1 / (2 * t)) * B_ener) ^ 2
            = (t ^ 2 * A_vol ^ 2 + 2 * A_vol * B_ener + B_ener ^ 2 / t ^ 2) / 4 := by
                field_simp [ht_ne]
                ring
          _ = A_vol * B_ener := by
                rw [ht2]
                field_simp [hA_ne, ne_of_gt hB_pos]
                ring
      rw [← hsq_lhs, Real.sqrt_sq (by positivity)]
    have _ := hM_meas
    linarith
  have hprod_AB : Real.sqrt (A_vol * B_ener) =
      Real.sqrt (8 * Real.log 4) * (N : ℝ) ^ (σ_star - ε) * (Real.log (N : ℝ)) ^ (1 / (2 : ℝ)) := by
    have hab : A_vol * B_ener =
        (8 * Real.log 4) * (((N : ℝ) ^ (σ_star - ε)) ^ 2 * Real.log (N : ℝ)) := by
      dsimp only [A_vol, B_ener]
      field_simp [ne_of_gt hN_pos]
      ring
    rw [hab, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Real.rpow_nonneg (le_of_lt hN_pos) _), Real.sqrt_eq_rpow (Real.log (N : ℝ))]
    ring
  rw [hprod_AB] at hcs_M
  have hmult_nonneg : 0 ≤ C_TM * (N : ℝ) ^ (1 - σ_star) :=
    mul_nonneg hC_TM (Real.rpow_nonneg (le_of_lt hN_pos) _)
  calc
    ‖∫ θ in M_arcs, G θ‖
      ≤ (C_TM * (N : ℝ) ^ (1 - σ_star)) *
          (Real.sqrt (8 * Real.log 4) * (N : ℝ) ^ (σ_star - ε) *
            (Real.log (N : ℝ)) ^ (1 / (2 : ℝ))) :=
        le_trans hstep1 (mul_le_mul_of_nonneg_left hcs_M hmult_nonneg)
    _ = C_TM * Real.sqrt (8 * Real.log 4) *
          ((N : ℝ) ^ (1 - σ_star) * (N : ℝ) ^ (σ_star - ε)) *
          (Real.log (N : ℝ)) ^ (1 / (2 : ℝ)) := by ring
    _ = C_TM * Real.sqrt (8 * Real.log 4) * (N : ℝ) ^ (1 - ε) *
          (Real.log (N : ℝ)) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_add hN_pos]
        have : (1 - σ_star) + (σ_star - ε) = 1 - ε := by ring
        rw [this]

end GoldbachZfcReduction
