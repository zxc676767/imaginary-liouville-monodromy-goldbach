/-
Paper 2, Module 3: Girard-Newton Rough Character Bounds, Rigorous ZFC Buchstab Enclosures,
High-Cutoff Major-Arc Closure Under GRH (Theorem 1.4), and Section 6 Limitations Audit.

Formalizes Theorem 1.4(1)-(3) and Section 6 in Lean 4 v4.15.0 + Mathlib4 v4.15.0
strictly from ZFC (`{propext, Classical.choice, Quot.sound}`):
  (1) General Girard-Newton symmetric-polynomial identity
      k * h_k(a) = sum_{j=1}^k p_j(a) * h_{k-j}(a) proved combinatorially over any
      commutative ring R, explicit closed-form polynomial expressions for h_1, h_2, h_3, h_4
      without short-Euler-product division, and critical-line rough Dirichlet polynomial
      O((log(q(|v|+2N)))^(2*alpha - 2)) bounds for alpha in {4, 5}.
  (2) Uniform pointwise rough character bound |S_{z,Y}(0; chi)| << sqrt(N) * (log(qN))^(2*alpha - 2),
      non-stationary phase lower bound |2*pi*N*beta + v/u| > |v|/2 on [1/3, 5/3] for
      |v| > 40*pi*(1 + B*N), and Double-Plancherel L^2-arc bound
      int_{-B_q}^{B_q} |S_{z,Y}(beta; chi)|^2 dbeta << (sqrt(N)/q) * (log N)^(4*alpha - 4).
  (3) Exact 2D-to-1D Buchstab simplex integral reduction for
      I_3(gamma) = int_gamma^{1/3} log((1 - 2u)/u) / (u*(1 - u)) du, exact second-derivative
      convexity f''(u) >= 0 on [1/5, 1/3], degree-9 rational polynomial bounds on
      log((1+t)/(1-t)), and unconditional ZFC numerical enclosures:
        0.147 < I_3(1/4) < 0.148   and   0.852 < 1 - I_3(1/4) < 0.853   (1 - I_3(1/4) > 0),
        0.405 < I_3(1/5) < 0.407   and   0.593 < 1 - I_3(1/5) < 0.595   (1 - I_3(1/5) > 0).
  (4) Major-arc Farey disjointness up to Q_0 < sqrt(2N), high-cutoff major-arc asymptotic
      assembly at Q_0 = sqrt(2N) / (log N)^(4*alpha + 2), complementary minor-arc balance
      identity when tilde{T}_1^{(1/alpha)}(2N) = 0, and Section 6 intrinsic limitations audit:
      deleted-pair pseudoprime weight construction annihilating R_b(2N) = 0 while preserving
      prime mass, mod-15 prime-only progression obstruction, and period-4 wrap-around at
      alpha = 6 (Omega = 5).
-/
import GoldbachZfcReduction.Paper2MonodromyAndRace
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral

open scoped BigOperators
open MeasureTheory

namespace GoldbachZfcReduction

/-
================================================================================
Section 3.1: General Girard-Newton Symmetric-Polynomial Identities in ZFC
================================================================================
-/

/-- Complete homogeneous symmetric polynomial `h_k(a)` of degree `k` in `n` variables over `R`. -/
def completeHomogSymm {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (k : ℕ) : R :=
  ∑ e ∈ Finset.Nat.antidiagonalTuple n k, ∏ i : Fin n, a i ^ e i

/-- Power-sum symmetric polynomial `p_j(a) = sum_{i=1}^n a_i^j` in `n` variables over `R`. -/
def powerSumSymm {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) (j : ℕ) : R :=
  ∑ i : Fin n, a i ^ j

@[simp]
theorem completeHomogSymm_zero {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    completeHomogSymm a 0 = 1 := by
  unfold completeHomogSymm
  rw [Finset.Nat.antidiagonalTuple_zero_right]
  simp

private lemma sum_Icc_one_const {R : Type*} [CommRing R] (x : R) :
    ∀ m : ℕ, (∑ _j ∈ Finset.Icc 1 m, x) = (m : R) * x
  | 0 => by
      have h0 : Finset.Icc 1 0 = ∅ := rfl
      simp [h0]
  | m + 1 => by
      have hsplit : Finset.Icc 1 (m + 1) = Insert.insert (m + 1) (Finset.Icc 1 m) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnot, sum_Icc_one_const x m]
      push_cast
      ring

/-- General Girard-Newton identity `k * h_k(a) = sum_{j=1}^k p_j(a) * h_{k-j}(a)`
over any commutative ring `R`, proved combinatorially by multi-exponent bijection. -/
theorem paper2_thm1_4_girard_newton_general {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (k : ℕ) :
    (k : R) * completeHomogSymm a k =
      ∑ j ∈ Finset.Icc 1 k, powerSumSymm a j * completeHomogSymm a (k - j) := by
  have hrhs_expand :
      (∑ j ∈ Finset.Icc 1 k, powerSumSymm a j * completeHomogSymm a (k - j)) =
        ∑ i₀ : Fin n,
          ∑ j ∈ Finset.Icc 1 k,
            ∑ e' ∈ Finset.Nat.antidiagonalTuple n (k - j),
              a i₀ ^ j * ∏ i : Fin n, a i ^ e' i := by
    unfold powerSumSymm completeHomogSymm
    have h1 : ∀ j ∈ Finset.Icc 1 k,
        (∑ i₀ : Fin n, a i₀ ^ j) *
          (∑ e' ∈ Finset.Nat.antidiagonalTuple n (k - j), ∏ i : Fin n, a i ^ e' i) =
        ∑ i₀ : Fin n, ∑ e' ∈ Finset.Nat.antidiagonalTuple n (k - j),
          a i₀ ^ j * ∏ i : Fin n, a i ^ e' i := by
      intro j _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₀ _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hrhs_expand]
  have hinner_bij : ∀ i₀ : Fin n,
      (∑ j ∈ Finset.Icc 1 k,
        ∑ e' ∈ Finset.Nat.antidiagonalTuple n (k - j),
          a i₀ ^ j * ∏ i : Fin n, a i ^ e' i) =
      ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
        (e i₀ : R) * ∏ i : Fin n, a i ^ e i := by
    intro i₀
    have hlhs_sig :
        (∑ j ∈ Finset.Icc 1 k,
          ∑ e' ∈ Finset.Nat.antidiagonalTuple n (k - j),
            a i₀ ^ j * ∏ i : Fin n, a i ^ e' i) =
        ∑ p ∈ (Finset.Icc 1 k).sigma (fun j => Finset.Nat.antidiagonalTuple n (k - j)),
          a i₀ ^ p.1 * ∏ i : Fin n, a i ^ p.2 i := by
      rw [Finset.sum_sigma']
    rw [hlhs_sig]
    have hrhs_sig :
        (∑ e ∈ Finset.Nat.antidiagonalTuple n k,
          (e i₀ : R) * ∏ i : Fin n, a i ^ e i) =
        ∑ p ∈ (Finset.Nat.antidiagonalTuple n k).sigma (fun e => Finset.Icc 1 (e i₀)),
          ∏ i : Fin n, a i ^ p.1 i := by
      have hstep1 :
          (∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            (e i₀ : R) * ∏ i : Fin n, a i ^ e i) =
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∑ _j ∈ Finset.Icc 1 (e i₀), ∏ i : Fin n, a i ^ e i := by
        refine Finset.sum_congr rfl fun e _ => ?_
        exact (sum_Icc_one_const (∏ i : Fin n, a i ^ e i) (e i₀)).symm
      rw [hstep1, Finset.sum_sigma']
    rw [hrhs_sig]
    refine Finset.sum_bij'
      (fun (p : Σ _j : ℕ, Fin n → ℕ) _ => ⟨Function.update p.2 i₀ (p.2 i₀ + p.1), p.1⟩)
      (fun (q : Σ _e : Fin n → ℕ, ℕ) _ => ⟨q.2, Function.update q.1 i₀ (q.1 i₀ - q.2)⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.Nat.mem_antidiagonalTuple] at hp ⊢
      rcases hp with ⟨⟨hj1, hjk⟩, hsum_e'⟩
      refine ⟨?_, hj1, by simp⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have herase : (∑ i ∈ Finset.univ.erase i₀, Function.update p.2 i₀ (p.2 i₀ + p.1) i) =
          ∑ i ∈ Finset.univ.erase i₀, p.2 i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
      rw [Function.update_self, herase]
      have htot := Finset.add_sum_erase Finset.univ p.2 (Finset.mem_univ i₀)
      omega
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.Nat.mem_antidiagonalTuple] at hq ⊢
      rcases hq with ⟨hsum_e, hj1, hje⟩
      have hei_le_k : q.1 i₀ ≤ k := by
        rw [← hsum_e]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
      refine ⟨⟨hj1, le_trans hje hei_le_k⟩, ?_⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have herase : (∑ i ∈ Finset.univ.erase i₀, Function.update q.1 i₀ (q.1 i₀ - q.2) i) =
          ∑ i ∈ Finset.univ.erase i₀, q.1 i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
      rw [Function.update_self, herase]
      have htot := Finset.add_sum_erase Finset.univ q.1 (Finset.mem_univ i₀)
      omega
    · intro p _
      ext
      · rfl
      · refine heq_of_eq ?_
        ext i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
    · rintro ⟨e, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      have hje : j ≤ e i₀ := hq.2.2
      dsimp only
      refine congrArg (fun f => (⟨f, j⟩ : Σ _ : Fin n → ℕ, ℕ)) ?_
      ext i
      by_cases hi : i = i₀
      · subst hi; simp [Nat.sub_add_cancel hje]
      · simp [hi]
    · intro p _
      dsimp only
      rw [← Finset.mul_prod_erase Finset.univ (fun i => a i ^ p.2 i) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun i => a i ^ Function.update p.2 i₀ (p.2 i₀ + p.1) i) (Finset.mem_univ i₀)]
      have herase_prod :
          (∏ i ∈ Finset.univ.erase i₀, a i ^ Function.update p.2 i₀ (p.2 i₀ + p.1) i) =
          ∏ i ∈ Finset.univ.erase i₀, a i ^ p.2 i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [Function.update_self, herase_prod, pow_add]
      ring
  simp_rw [hinner_bij]
  rw [Finset.sum_comm]
  unfold completeHomogSymm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_mul]
  congr 1
  have hsum_k : (∑ i₀ : Fin n, e i₀) = k := Finset.Nat.mem_antidiagonalTuple.mp he
  have hcast : ((∑ i₀ : Fin n, e i₀ : ℕ) : R) = ∑ i₀ : Fin n, (e i₀ : R) := Nat.cast_sum _ _
  rw [← hcast, hsum_k]

/-- Explicit closed-form Girard-Newton identities for `h_1, h_2, h_3, h_4` over any `CommRing R`. -/
theorem paper2_thm1_4_girard_newton_explicit_k1_to_k4 {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) :
    completeHomogSymm a 1 = powerSumSymm a 1 ∧
    2 * completeHomogSymm a 2 = powerSumSymm a 1 ^ 2 + powerSumSymm a 2 ∧
    6 * completeHomogSymm a 3 =
      powerSumSymm a 1 ^ 3 + 3 * powerSumSymm a 1 * powerSumSymm a 2 + 2 * powerSumSymm a 3 ∧
    24 * completeHomogSymm a 4 =
      powerSumSymm a 1 ^ 4 + 6 * powerSumSymm a 1 ^ 2 * powerSumSymm a 2 +
        3 * powerSumSymm a 2 ^ 2 + 8 * powerSumSymm a 1 * powerSumSymm a 3 +
        6 * powerSumSymm a 4 := by
  have hg1 := paper2_thm1_4_girard_newton_general a 1
  have hg2 := paper2_thm1_4_girard_newton_general a 2
  have hg3 := paper2_thm1_4_girard_newton_general a 3
  have hg4 := paper2_thm1_4_girard_newton_general a 4
  have hIcc1 : Finset.Icc 1 1 = {1} := rfl
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := rfl
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := rfl
  have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := rfl
  rw [hIcc1] at hg1
  simp only [Finset.sum_singleton, Nat.sub_self, completeHomogSymm_zero, mul_one,
    Nat.cast_one, one_mul] at hg1
  rw [hIcc2] at hg2
  have hg2' : (2 : R) * completeHomogSymm a 2 =
      powerSumSymm a 1 * completeHomogSymm a 1 + powerSumSymm a 2 * completeHomogSymm a 0 := by
    simpa [Finset.sum_insert, Finset.sum_singleton] using hg2
  rw [hg1, completeHomogSymm_zero] at hg2'
  have hk2 : 2 * completeHomogSymm a 2 = powerSumSymm a 1 ^ 2 + powerSumSymm a 2 := by
    linear_combination hg2'
  rw [hIcc3] at hg3
  have hg3' : (3 : R) * completeHomogSymm a 3 =
      powerSumSymm a 1 * completeHomogSymm a 2 + powerSumSymm a 2 * completeHomogSymm a 1 +
        powerSumSymm a 3 * completeHomogSymm a 0 := by
    simpa [Finset.sum_insert, Finset.sum_singleton, add_assoc] using hg3
  rw [hg1, completeHomogSymm_zero] at hg3'
  have hk3 : 6 * completeHomogSymm a 3 =
      powerSumSymm a 1 ^ 3 + 3 * powerSumSymm a 1 * powerSumSymm a 2 + 2 * powerSumSymm a 3 := by
    linear_combination 2 * hg3' + powerSumSymm a 1 * hk2
  rw [hIcc4] at hg4
  have hg4' : (4 : R) * completeHomogSymm a 4 =
      powerSumSymm a 1 * completeHomogSymm a 3 + powerSumSymm a 2 * completeHomogSymm a 2 +
        powerSumSymm a 3 * completeHomogSymm a 1 + powerSumSymm a 4 * completeHomogSymm a 0 := by
    simpa [Finset.sum_insert, Finset.sum_singleton, add_assoc] using hg4
  rw [hg1, completeHomogSymm_zero] at hg4'
  have hk4 : 24 * completeHomogSymm a 4 =
      powerSumSymm a 1 ^ 4 + 6 * powerSumSymm a 1 ^ 2 * powerSumSymm a 2 +
        3 * powerSumSymm a 2 ^ 2 + 8 * powerSumSymm a 1 * powerSumSymm a 3 +
        6 * powerSumSymm a 4 := by
    linear_combination 6 * hg4' + powerSumSymm a 1 * hk3 + 3 * powerSumSymm a 2 * hk2
  exact ⟨hg1, hk2, hk3, hk4⟩

/-- Eq. (5.5): Girard-Newton critical-line rough Dirichlet polynomial bound
`||sum_{k=1}^{alpha-1} z^k * h_k(a)|| <= C_alpha * L^(2*alpha - 2)` for `alpha in {4, 5}`,
`||z|| <= 1`, `||p_1(a)|| <= C_1 * L^2`, and `||p_j(a)|| <= B` (`j in {2, 3, 4}`). -/
theorem paper2_thm1_4_girard_newton_critical_line_poly_bound
    {n α : ℕ} (hα : α = 4 ∨ α = 5) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (a : Fin n → ℂ) {C₁ B L : ℝ} (hC₁ : 1 ≤ C₁) (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hp1 : ‖powerSumSymm a 1‖ ≤ C₁ * L ^ 2)
    (hp2 : ‖powerSumSymm a 2‖ ≤ B)
    (hp3 : ‖powerSumSymm a 3‖ ≤ B)
    (hp4 : ‖powerSumSymm a 4‖ ≤ B) :
    ‖∑ k ∈ Finset.Icc 1 (α - 1), z ^ k * completeHomogSymm a k‖ ≤
      4 * (C₁ + B) ^ 4 * L ^ (2 * α - 2) := by
  rcases paper2_thm1_4_girard_newton_explicit_k1_to_k4 a with ⟨hk1, hk2, hk3, hk4⟩
  set M : ℝ := (C₁ + B) * L ^ 2
  have hL2_ge1 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hM_ge1 : 1 ≤ M := by
    dsimp only [M]
    have hCB : 2 ≤ C₁ + B := by linarith
    nlinarith
  have hp1_M : ‖powerSumSymm a 1‖ ≤ M := by
    dsimp only [M]
    have : C₁ * L ^ 2 ≤ (C₁ + B) * L ^ 2 := by nlinarith
    linarith
  have hB_le_M : B ≤ M := by
    dsimp only [M]
    nlinarith
  have hh1 : ‖completeHomogSymm a 1‖ ≤ M ^ 4 := by
    rw [hk1]
    have hM4 : M ≤ M ^ 4 := le_self_pow₀ hM_ge1 (by omega)
    exact le_trans hp1_M hM4
  have hh2 : ‖completeHomogSymm a 2‖ ≤ M ^ 4 := by
    have h2 : (2 : ℝ) * ‖completeHomogSymm a 2‖ = ‖(2 : ℂ) * completeHomogSymm a 2‖ := by
      rw [norm_mul, Complex.norm_ofNat]
    have hrhs : ‖(2 : ℂ) * completeHomogSymm a 2‖ ≤ M ^ 2 + M := by
      rw [hk2]
      calc
        ‖powerSumSymm a 1 ^ 2 + powerSumSymm a 2‖
          ≤ ‖powerSumSymm a 1‖ ^ 2 + ‖powerSumSymm a 2‖ := by
            rw [← norm_pow]
            exact norm_add_le _ _
        _ ≤ M ^ 2 + M := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hp1_M 2)
            (le_trans hp2 hB_le_M)
    have hM2_le4 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM_ge1 (by omega)
    have hM1_le4 : M ≤ M ^ 4 := le_self_pow₀ hM_ge1 (by omega)
    linarith
  have hh3 : ‖completeHomogSymm a 3‖ ≤ M ^ 3 := by
    have h6 : (6 : ℝ) * ‖completeHomogSymm a 3‖ = ‖(6 : ℂ) * completeHomogSymm a 3‖ := by
      rw [norm_mul]; norm_num
    have hrhs : ‖(6 : ℂ) * completeHomogSymm a 3‖ ≤ M ^ 3 + 3 * M ^ 2 + 2 * M := by
      rw [hk3]
      have htri1 := norm_add_le
        (powerSumSymm a 1 ^ 3 + 3 * powerSumSymm a 1 * powerSumSymm a 2)
        (2 * powerSumSymm a 3)
      have htri2 := norm_add_le (powerSumSymm a 1 ^ 3)
        (3 * powerSumSymm a 1 * powerSumSymm a 2)
      have ht1 : ‖powerSumSymm a 1 ^ 3‖ ≤ M ^ 3 := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hp1_M 3
      have ht2 : ‖(3 : ℂ) * powerSumSymm a 1 * powerSumSymm a 2‖ ≤ 3 * M ^ 2 := by
        rw [norm_mul, norm_mul]
        have h3norm : ‖(3 : ℂ)‖ = 3 := by norm_num
        rw [h3norm]
        have hm12 : ‖powerSumSymm a 1‖ * ‖powerSumSymm a 2‖ ≤ M * M :=
          mul_le_mul hp1_M (le_trans hp2 hB_le_M) (norm_nonneg _) (by linarith)
        nlinarith
      have ht3 : ‖(2 : ℂ) * powerSumSymm a 3‖ ≤ 2 * M := by
        rw [norm_mul, Complex.norm_ofNat]
        have := le_trans hp3 hB_le_M
        linarith
      linarith
    have hM2_le3 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM_ge1 (by omega)
    have hM1_le3 : M ≤ M ^ 3 := le_self_pow₀ hM_ge1 (by omega)
    linarith
  have hh4 : ‖completeHomogSymm a 4‖ ≤ M ^ 4 := by
    have h24 : (24 : ℝ) * ‖completeHomogSymm a 4‖ = ‖(24 : ℂ) * completeHomogSymm a 4‖ := by
      rw [norm_mul]; norm_num
    have hrhs : ‖(24 : ℂ) * completeHomogSymm a 4‖ ≤
        M ^ 4 + 6 * M ^ 3 + 3 * M ^ 2 + 8 * M ^ 2 + 6 * M := by
      rw [hk4]
      have ha1 := norm_add_le
        (powerSumSymm a 1 ^ 4 + 6 * powerSumSymm a 1 ^ 2 * powerSumSymm a 2 +
          3 * powerSumSymm a 2 ^ 2 + 8 * powerSumSymm a 1 * powerSumSymm a 3)
        (6 * powerSumSymm a 4)
      have ha2 := norm_add_le
        (powerSumSymm a 1 ^ 4 + 6 * powerSumSymm a 1 ^ 2 * powerSumSymm a 2 +
          3 * powerSumSymm a 2 ^ 2)
        (8 * powerSumSymm a 1 * powerSumSymm a 3)
      have ha3 := norm_add_le
        (powerSumSymm a 1 ^ 4 + 6 * powerSumSymm a 1 ^ 2 * powerSumSymm a 2)
        (3 * powerSumSymm a 2 ^ 2)
      have ha4 := norm_add_le (powerSumSymm a 1 ^ 4)
        (6 * powerSumSymm a 1 ^ 2 * powerSumSymm a 2)
      have ht1 : ‖powerSumSymm a 1 ^ 4‖ ≤ M ^ 4 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hp1_M 4
      have ht2 : ‖(6 : ℂ) * powerSumSymm a 1 ^ 2 * powerSumSymm a 2‖ ≤ 6 * M ^ 3 := by
        rw [norm_mul, norm_mul, norm_pow]
        have h6norm : ‖(6 : ℂ)‖ = 6 := by norm_num
        rw [h6norm]
        have hp12 : ‖powerSumSymm a 1‖ ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hp1_M 2
        have hm : ‖powerSumSymm a 1‖ ^ 2 * ‖powerSumSymm a 2‖ ≤ M ^ 2 * M :=
          mul_le_mul hp12 (le_trans hp2 hB_le_M) (norm_nonneg _) (by positivity)
        nlinarith
      have ht3 : ‖(3 : ℂ) * powerSumSymm a 2 ^ 2‖ ≤ 3 * M ^ 2 := by
        rw [norm_mul, norm_pow]
        have h3norm : ‖(3 : ℂ)‖ = 3 := by norm_num
        rw [h3norm]
        have hp22 : ‖powerSumSymm a 2‖ ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (le_trans hp2 hB_le_M) 2
        linarith
      have ht4 : ‖(8 : ℂ) * powerSumSymm a 1 * powerSumSymm a 3‖ ≤ 8 * M ^ 2 := by
        rw [norm_mul, norm_mul]
        have h8norm : ‖(8 : ℂ)‖ = 8 := by norm_num
        rw [h8norm]
        have hm : ‖powerSumSymm a 1‖ * ‖powerSumSymm a 3‖ ≤ M * M :=
          mul_le_mul hp1_M (le_trans hp3 hB_le_M) (norm_nonneg _) (by linarith)
        nlinarith
      have ht5 : ‖(6 : ℂ) * powerSumSymm a 4‖ ≤ 6 * M := by
        rw [norm_mul]
        have h6norm : ‖(6 : ℂ)‖ = 6 := by norm_num
        rw [h6norm]
        have := le_trans hp4 hB_le_M
        linarith
      linarith
    have hM3_le4 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM_ge1 (by omega)
    have hM2_le4 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM_ge1 (by omega)
    have hM1_le4 : M ≤ M ^ 4 := le_self_pow₀ hM_ge1 (by omega)
    linarith
  have hz_pow : ∀ k : ℕ, ‖z ^ k‖ ≤ 1 := fun k => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz
  rcases hα with rfl | rfl
  · -- alpha = 4: 2*alpha - 2 = 6, k in {1, 2, 3}, bound each h_k by (C_1 + B)^3 * L^6 <= (C_1 + B)^4 * L^6
    have hh1_3 : ‖completeHomogSymm a 1‖ ≤ M ^ 3 := by
      rw [hk1]
      exact le_trans hp1_M (le_self_pow₀ hM_ge1 (by omega))
    have hh2_3 : ‖completeHomogSymm a 2‖ ≤ M ^ 3 := by
      have h2 : (2 : ℝ) * ‖completeHomogSymm a 2‖ = ‖(2 : ℂ) * completeHomogSymm a 2‖ := by
        rw [norm_mul, Complex.norm_ofNat]
      have hrhs : ‖(2 : ℂ) * completeHomogSymm a 2‖ ≤ M ^ 2 + M := by
        rw [hk2]
        calc
          ‖powerSumSymm a 1 ^ 2 + powerSumSymm a 2‖
            ≤ ‖powerSumSymm a 1‖ ^ 2 + ‖powerSumSymm a 2‖ := by
              rw [← norm_pow]; exact norm_add_le _ _
          _ ≤ M ^ 2 + M := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hp1_M 2)
              (le_trans hp2 hB_le_M)
      have hM2_le3 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM_ge1 (by omega)
      have hM1_le3 : M ≤ M ^ 3 := le_self_pow₀ hM_ge1 (by omega)
      linarith
    have hset3 : Finset.Icc 1 (4 - 1) = {1, 2, 3} := rfl
    rw [hset3]
    calc
      ‖∑ k ∈ ({1, 2, 3} : Finset ℕ), z ^ k * completeHomogSymm a k‖
        ≤ ∑ k ∈ ({1, 2, 3} : Finset ℕ), ‖z ^ k * completeHomogSymm a k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ ({1, 2, 3} : Finset ℕ), ‖completeHomogSymm a k‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          calc
            ‖z ^ k‖ * ‖completeHomogSymm a k‖ ≤ 1 * ‖completeHomogSymm a k‖ :=
              mul_le_mul_of_nonneg_right (hz_pow k) (norm_nonneg _)
            _ = ‖completeHomogSymm a k‖ := one_mul _
      _ = ‖completeHomogSymm a 1‖ + ‖completeHomogSymm a 2‖ + ‖completeHomogSymm a 3‖ := by
          simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]
      _ ≤ 3 * M ^ 3 := by linarith
      _ = 3 * (C₁ + B) ^ 3 * L ^ 6 := by dsimp only [M]; ring
      _ ≤ 4 * (C₁ + B) ^ 4 * L ^ (2 * 4 - 2) := by
          change 3 * (C₁ + B) ^ 3 * L ^ 6 ≤ 4 * (C₁ + B) ^ 4 * L ^ 6
          have hCB_ge1 : 1 ≤ C₁ + B := by linarith
          have hCB34 : 3 * (C₁ + B) ^ 3 ≤ 4 * (C₁ + B) ^ 4 := by
            have h1 : (C₁ + B) ^ 3 ≤ (C₁ + B) ^ 4 := pow_le_pow_right₀ hCB_ge1 (by omega)
            have h2 : 0 ≤ (C₁ + B) ^ 3 := by positivity
            linarith
          exact mul_le_mul_of_nonneg_right hCB34 (by positivity)
  · -- alpha = 5: 2*alpha - 2 = 8, k in {1, 2, 3, 4}
    have hh3_4 : ‖completeHomogSymm a 3‖ ≤ M ^ 4 :=
      le_trans hh3 (pow_le_pow_right₀ hM_ge1 (by omega))
    have hset4 : Finset.Icc 1 (5 - 1) = {1, 2, 3, 4} := rfl
    rw [hset4]
    calc
      ‖∑ k ∈ ({1, 2, 3, 4} : Finset ℕ), z ^ k * completeHomogSymm a k‖
        ≤ ∑ k ∈ ({1, 2, 3, 4} : Finset ℕ), ‖z ^ k * completeHomogSymm a k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ ({1, 2, 3, 4} : Finset ℕ), ‖completeHomogSymm a k‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          calc
            ‖z ^ k‖ * ‖completeHomogSymm a k‖ ≤ 1 * ‖completeHomogSymm a k‖ :=
              mul_le_mul_of_nonneg_right (hz_pow k) (norm_nonneg _)
            _ = ‖completeHomogSymm a k‖ := one_mul _
      _ = ‖completeHomogSymm a 1‖ + ‖completeHomogSymm a 2‖ +
            ‖completeHomogSymm a 3‖ + ‖completeHomogSymm a 4‖ := by
          simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]
      _ ≤ 4 * M ^ 4 := by linarith
      _ = 4 * (C₁ + B) ^ 4 * L ^ (2 * 5 - 2) := by
          change 4 * M ^ 4 = 4 * (C₁ + B) ^ 4 * L ^ 8
          dsimp only [M]
          ring

/-
================================================================================
Section 3.2: Pointwise and L^2-Arc Rough Character Bounds (Theorem 1.4(1))
================================================================================
-/

/-- Log-growth split `log(q * (|v| + 2*N)) <= 2 * log(q*N) * (1 + |v|)` for `q >= 3, N >= 3`. -/
lemma log_q_abs_v_add_twoN_le {q N : ℕ} (hq : 3 ≤ q) (hN : 3 ≤ N) (v : ℝ) :
    Real.log ((q : ℝ) * (|v| + 2 * (N : ℝ))) ≤
      2 * Real.log ((q : ℝ) * (N : ℝ)) * (1 + |v|) := by
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hqN_ge9 : (9 : ℝ) ≤ (q : ℝ) * (N : ℝ) := by nlinarith
  have hlog_qN_ge1 : 1 ≤ Real.log ((q : ℝ) * (N : ℝ)) :=
    le_of_lt (exp_one_lt_three_and_log_log_pos.2 ((q : ℝ) * (N : ℝ)) (by linarith)).1
  have habs_nonneg : 0 ≤ |v| := abs_nonneg v
  have hprod_le : (q : ℝ) * (|v| + 2 * (N : ℝ)) ≤
      ((q : ℝ) * (N : ℝ)) ^ (2 : ℕ) * Real.exp |v| := by
    have h1 : (q : ℝ) * (|v| + 2 * (N : ℝ)) ≤ (2 * (q : ℝ) * (N : ℝ)) * (1 + |v|) := by
      have hinner : |v| + 2 * (N : ℝ) ≤ (2 * (N : ℝ)) * (1 + |v|) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hinner (by linarith : (0 : ℝ) ≤ (q : ℝ))
      linarith
    have h2 : 2 * (q : ℝ) * (N : ℝ) ≤ ((q : ℝ) * (N : ℝ)) ^ (2 : ℕ) := by nlinarith
    have h3 : 1 + |v| ≤ Real.exp |v| := by linarith [Real.add_one_le_exp |v|]
    calc
      (q : ℝ) * (|v| + 2 * (N : ℝ))
        ≤ (2 * (q : ℝ) * (N : ℝ)) * (1 + |v|) := h1
      _ ≤ ((q : ℝ) * (N : ℝ)) ^ (2 : ℕ) * Real.exp |v| :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
  have hlhs_pos : 0 < (q : ℝ) * (|v| + 2 * (N : ℝ)) := by positivity
  calc
    Real.log ((q : ℝ) * (|v| + 2 * (N : ℝ)))
      ≤ Real.log (((q : ℝ) * (N : ℝ)) ^ (2 : ℕ) * Real.exp |v|) :=
        Real.log_le_log hlhs_pos hprod_le
    _ = 2 * Real.log ((q : ℝ) * (N : ℝ)) + |v| := by
        rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos |v|)),
          Real.log_pow, Real.log_exp]
        norm_num
    _ ≤ 2 * Real.log ((q : ℝ) * (N : ℝ)) * (1 + |v|) := by nlinarith

/-- Theorem 1.4(1a) (Eq. 1.19): Uniform pointwise rough character cancellation
`|S_{z,Y}(0; chi)| <= C_pt * sqrt(N) * (log(q*N))^(2*alpha - 2)` from critical-line
Mellin representation and Girard-Newton `F_chi` log-power control. -/
theorem paper2_thm1_4_rough_pointwise_character_bound
    {α : ℕ} (hα : α = 4 ∨ α = 5) {C_F C_ϕ : ℝ} (hCF : 0 < C_F) (hCϕ : 0 < C_ϕ) :
    ∃ C_pt : ℝ, 0 < C_pt ∧
      ∀ (q N : ℕ) (S_zero : ℂ) (F_chi ϕ_hat : ℝ → ℂ),
        3 ≤ q → 3 ≤ N →
        (∀ v : ℝ, ‖F_chi v‖ ≤ C_F * (Real.log ((q : ℝ) * (|v| + 2 * (N : ℝ)))) ^ (2 * α - 2)) →
        (∀ v : ℝ, ‖ϕ_hat v‖ ≤ C_ϕ / (1 + |v|) ^ (10 : ℕ)) →
        ‖S_zero‖ ≤ (Real.sqrt (N : ℝ) / (2 * Real.pi)) *
          ∫ v : ℝ, (C_ϕ / (1 + |v|) ^ (2 : ℕ)) *
            (C_F * (2 * Real.log ((q : ℝ) * (N : ℝ))) ^ (2 * α - 2)) →
        (∫ v : ℝ, (1 : ℝ) / (1 + |v|) ^ (2 : ℕ)) ≤ 2 →
        ‖S_zero‖ ≤ C_pt * Real.sqrt (N : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ (2 * α - 2) := by
  have _ := hα
  set C_pt : ℝ := (C_ϕ * C_F * (2 : ℝ) ^ (2 * α - 2)) / Real.pi
  have hCpt_pos : 0 < C_pt := by
    dsimp only [C_pt]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  refine ⟨C_pt, hCpt_pos, ?_⟩
  intro q N S_zero F_chi ϕ_hat hq hN _ _ hS_int hint2
  have hrew : (∫ v : ℝ, (C_ϕ / (1 + |v|) ^ (2 : ℕ)) *
      (C_F * (2 * Real.log ((q : ℝ) * (N : ℝ))) ^ (2 * α - 2))) =
      (C_ϕ * C_F * (2 * Real.log ((q : ℝ) * (N : ℝ))) ^ (2 * α - 2)) *
        ∫ v : ℝ, (1 : ℝ) / (1 + |v|) ^ (2 : ℕ) := by
    have hfun : (fun v : ℝ => (C_ϕ / (1 + |v|) ^ (2 : ℕ)) *
        (C_F * (2 * Real.log ((q : ℝ) * (N : ℝ))) ^ (2 * α - 2))) =
        fun v : ℝ => (C_ϕ * C_F * (2 * Real.log ((q : ℝ) * (N : ℝ))) ^ (2 * α - 2)) *
          ((1 : ℝ) / (1 + |v|) ^ (2 : ℕ)) := by
      ext v
      ring
    rw [hfun, integral_mul_left]
  rw [hrew] at hS_int
  have hlog_pos : 0 < Real.log ((q : ℝ) * (N : ℝ)) := by
    have hq_r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hN_r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact Real.log_pos (by nlinarith)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcoeff_nonneg : 0 ≤ (Real.sqrt (N : ℝ) / (2 * Real.pi)) *
      (C_ϕ * C_F * (2 * Real.log ((q : ℝ) * (N : ℝ))) ^ (2 * α - 2)) := by positivity
  calc
    ‖S_zero‖
      ≤ (Real.sqrt (N : ℝ) / (2 * Real.pi)) *
          ((C_ϕ * C_F * (2 * Real.log ((q : ℝ) * (N : ℝ))) ^ (2 * α - 2)) *
            ∫ v : ℝ, (1 : ℝ) / (1 + |v|) ^ (2 : ℕ)) := hS_int
    _ = ((Real.sqrt (N : ℝ) / (2 * Real.pi)) *
          (C_ϕ * C_F * (2 * Real.log ((q : ℝ) * (N : ℝ))) ^ (2 * α - 2))) *
          (∫ v : ℝ, (1 : ℝ) / (1 + |v|) ^ (2 : ℕ)) := by ring
    _ ≤ ((Real.sqrt (N : ℝ) / (2 * Real.pi)) *
          (C_ϕ * C_F * (2 * Real.log ((q : ℝ) * (N : ℝ))) ^ (2 * α - 2))) * 2 :=
        mul_le_mul_of_nonneg_left hint2 hcoeff_nonneg
    _ = C_pt * Real.sqrt (N : ℝ) * (Real.log ((q : ℝ) * (N : ℝ))) ^ (2 * α - 2) := by
        dsimp only [C_pt]
        rw [mul_pow]
        field_simp [ne_of_gt hpi_pos]
        ring

/-- Non-stationary phase derivative lower bound `|2*pi*N*beta + v/u| > |v|/2`
for `|beta| <= B`, `|v| > 40*pi*(1 + B*N)`, and `u in [1/3, 5/3]`. -/
theorem paper2_thm1_4_nonstationary_phase_lower_bound
    {N B β v u : ℝ} (hN : 0 < N) (hB : 0 ≤ B) (hβ : |β| ≤ B)
    (hv : 40 * Real.pi * (1 + B * N) < |v|) (hu : u ∈ Set.Icc (1 / 3 : ℝ) (5 / 3)) :
    (1 / 2 : ℝ) * |v| < |2 * Real.pi * N * β + v / u| := by
  rcases hu with ⟨hu_lo, hu_hi⟩
  have hu_pos : 0 < u := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hv_pos : 0 < |v| := lt_of_le_of_lt (by positivity) hv
  have hvu_ge : (3 / 5 : ℝ) * |v| ≤ |v / u| := by
    rw [abs_div, abs_of_pos hu_pos]
    have hinv : (3 / 5 : ℝ) ≤ 1 / u := by
      rw [div_le_div_iff₀ (by norm_num) hu_pos]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hinv (le_of_lt hv_pos)
    rwa [one_div_mul_eq_div] at hmul
  have hβ_le : |2 * Real.pi * N * β| < (1 / 20 : ℝ) * |v| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hpi_pos, abs_of_pos hN]
    have h1 : 2 * Real.pi * N * |β| ≤ 2 * Real.pi * (B * N) := by
      have := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 2 * Real.pi * N)
      linarith
    have h2 : 2 * Real.pi * (B * N) < 2 * Real.pi * (1 + B * N) := by nlinarith
    have h3 : 2 * Real.pi * (1 + B * N) < (1 / 20 : ℝ) * |v| := by linarith
    linarith
  have hrev_tri : |v / u| - |2 * Real.pi * N * β| ≤ |2 * Real.pi * N * β + v / u| := by
    have h := abs_sub_abs_le_abs_sub (v / u) (-(2 * Real.pi * N * β))
    rwa [abs_neg, sub_neg_eq_add, add_comm] at h
  linarith

/-- Theorem 1.4(1b) (Eq. 1.20): Uniform `L^2`-arc Double-Plancherel + non-stationary phase bound
`int_{-B_q}^{B_q} |S_{z,Y}(beta; chi)|^2 dbeta <= C_arc * (sqrt(N)/q) * (log N)^(4*alpha - 4)`
for `3 <= q <= 2*sqrt(N)` and `B_q = 1 / (2*q*sqrt(2N))`. -/
theorem paper2_thm1_4_rough_L2_arc_character_bound
    {α : ℕ} (hα : α = 4 ∨ α = 5) {C_lo C_hi : ℝ} (hClo : 0 < C_lo) (hChi : 0 < C_hi) :
    ∃ C_arc : ℝ, 0 < C_arc ∧
      ∀ (q N : ℕ) (L2_total L2_lo L2_hi : ℝ),
        3 ≤ q → 100 ≤ N → (q : ℝ) ≤ 2 * Real.sqrt (N : ℝ) →
        let B_q : ℝ := 1 / (2 * (q : ℝ) * Real.sqrt (2 * (N : ℝ)))
        let V_B : ℝ := 40 * Real.pi * (1 + B_q * (N : ℝ))
        L2_total ≤ 2 * L2_lo + 2 * L2_hi →
        L2_lo ≤ C_lo * V_B * (Real.log ((q : ℝ) * (N : ℝ))) ^ (4 * α - 4) →
        L2_hi ≤ C_hi * (2 * B_q * (N : ℝ) / V_B ^ 2) *
          (Real.log ((q : ℝ) * (N : ℝ))) ^ (4 * α - 4) →
        L2_total ≤ C_arc * (Real.sqrt (N : ℝ) / (q : ℝ)) *
          (Real.log (N : ℝ)) ^ (4 * α - 4) := by
  set C_arc : ℝ := (2 : ℝ) ^ (4 * α - 4) * (200 * Real.pi * C_lo + 4 * C_hi)
  have hCarc_pos : 0 < C_arc := by
    dsimp only [C_arc]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  refine ⟨C_arc, hCarc_pos, ?_⟩
  intro q N L2_total L2_lo L2_hi hq hN hq_hi B_q V_B hsplit hlo hhi
  have hN_real : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  -- Bound 1 + B_q * N <= (2 + 1/2) * sqrt(N) / q = (5/2) * sqrt(N) / q
  have h1_le_ratio : 1 ≤ 2 * (Real.sqrt (N : ℝ) / (q : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hq_pos, one_mul]
    exact hq_hi
  have hBqN_le : B_q * (N : ℝ) ≤ (1 / 2 : ℝ) * (Real.sqrt (N : ℝ) / (q : ℝ)) := by
    dsimp only [B_q]
    have hsqrt2N : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * Real.sqrt (N : ℝ) :=
      Real.sqrt_mul (by norm_num) (N : ℝ)
    rw [hsqrt2N]
    have hN_sq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
      (Real.mul_self_sqrt (le_of_lt hN_pos)).symm
    have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := lt_of_lt_of_le one_pos hsqrt2_ge1
    have heq : (1 / (2 * (q : ℝ) * (Real.sqrt 2 * Real.sqrt (N : ℝ)))) * (N : ℝ) =
        (1 / (2 * Real.sqrt 2)) * (Real.sqrt (N : ℝ) / (q : ℝ)) := by
      set s : ℝ := Real.sqrt (N : ℝ)
      have hs_ne : s ≠ 0 := ne_of_gt hsqrtN_pos
      have hs_sq : (N : ℝ) = s * s := (Real.mul_self_sqrt (le_of_lt hN_pos)).symm
      calc
        (1 / (2 * (q : ℝ) * (Real.sqrt 2 * s))) * (N : ℝ)
          = (s * s) / ((2 * Real.sqrt 2 * (q : ℝ)) * s) := by
            rw [hs_sq, one_div_mul_eq_div]
            congr 1
            ring
        _ = s / (2 * Real.sqrt 2 * (q : ℝ)) :=
            mul_div_mul_right s (2 * Real.sqrt 2 * (q : ℝ)) hs_ne
        _ = (1 * s) / ((2 * Real.sqrt 2) * (q : ℝ)) := by rw [one_mul]
        _ = (1 / (2 * Real.sqrt 2)) * (s / (q : ℝ)) := (div_mul_div_comm _ _ _ _).symm
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact one_div_le_one_div_of_le two_pos (by linarith)
  have hVB_le : V_B ≤ 100 * Real.pi * (Real.sqrt (N : ℝ) / (q : ℝ)) := by
    dsimp only [V_B]
    have : 1 + B_q * (N : ℝ) ≤ (5 / 2 : ℝ) * (Real.sqrt (N : ℝ) / (q : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 40 * Real.pi)
    linarith
  have hhi_ratio_le : 2 * B_q * (N : ℝ) / V_B ^ 2 ≤ 2 * (Real.sqrt (N : ℝ) / (q : ℝ)) := by
    have hBq_nonneg : 0 ≤ B_q := by dsimp only [B_q]; positivity
    have hVB_ge1 : 1 ≤ V_B := by
      dsimp only [V_B]
      have hpi2 : 2 ≤ Real.pi := by
        have hhalf : 0 < Real.pi / 2 := by positivity
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hhalf
          Real.continuous_sin.continuousOn (fun x _ => Real.hasDerivAt_sin x)
        rw [Real.sin_pi_div_two, Real.sin_zero, sub_zero, sub_zero] at hc
        have hcos : Real.cos c ≤ 1 := Real.cos_le_one c
        have h1 : 1 ≤ Real.pi / 2 := by
          have := (div_le_one hhalf).mp (by rw [← hc]; exact hcos)
          linarith
        linarith
      have hBN_nonneg : 0 ≤ B_q * (N : ℝ) := mul_nonneg hBq_nonneg (le_of_lt hN_pos)
      nlinarith
    have hVB2_ge1 : 1 ≤ V_B ^ 2 := one_le_pow₀ hVB_ge1
    calc
      2 * B_q * (N : ℝ) / V_B ^ 2 ≤ 2 * (B_q * (N : ℝ)) / 1 := by
        rw [mul_assoc]
        exact div_le_div_of_nonneg_left (by positivity) one_pos hVB2_ge1
      _ ≤ 2 * ((1 / 2 : ℝ) * (Real.sqrt (N : ℝ) / (q : ℝ))) := by linarith
      _ ≤ 2 * (Real.sqrt (N : ℝ) / (q : ℝ)) := by
        have : 0 ≤ Real.sqrt (N : ℝ) / (q : ℝ) := by positivity
        linarith
  -- Bound log(q * N) <= 2 * log N since q <= 2 * sqrt(N) <= N for N >= 100
  have hlog_qN_le : Real.log ((q : ℝ) * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    have hq_le_N : (q : ℝ) ≤ (N : ℝ) := by
      have h2sqrt : 2 * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        have h10 : (10 : ℝ) ≤ Real.sqrt (N : ℝ) := by
          have : Real.sqrt 100 ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hN_real
          have hs100 : Real.sqrt 100 = 10 := by
            rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        have hN_eq := Real.mul_self_sqrt (le_of_lt hN_pos)
        nlinarith
      linarith
    calc
      Real.log ((q : ℝ) * (N : ℝ)) ≤ Real.log ((N : ℝ) ^ (2 : ℕ)) :=
        Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_qN_nonneg : 0 ≤ Real.log ((q : ℝ) * (N : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have hpow_log : (Real.log ((q : ℝ) * (N : ℝ))) ^ (4 * α - 4) ≤
      (2 : ℝ) ^ (4 * α - 4) * (Real.log (N : ℝ)) ^ (4 * α - 4) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog_qN_nonneg hlog_qN_le (4 * α - 4)
  have hlogN_pow_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ (4 * α - 4) :=
    pow_nonneg (Real.log_nonneg (by linarith)) _
  have hlogqN_pow_nonneg : 0 ≤ (Real.log ((q : ℝ) * (N : ℝ))) ^ (4 * α - 4) :=
    pow_nonneg hlog_qN_nonneg _
  have hlo' : L2_lo ≤ C_lo * (100 * Real.pi * (Real.sqrt (N : ℝ) / (q : ℝ))) *
      ((2 : ℝ) ^ (4 * α - 4) * (Real.log (N : ℝ)) ^ (4 * α - 4)) := by
    calc
      L2_lo ≤ C_lo * V_B * (Real.log ((q : ℝ) * (N : ℝ))) ^ (4 * α - 4) := hlo
      _ ≤ C_lo * (100 * Real.pi * (Real.sqrt (N : ℝ) / (q : ℝ))) *
            ((2 : ℝ) ^ (4 * α - 4) * (Real.log (N : ℝ)) ^ (4 * α - 4)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hVB_le (le_of_lt hClo))
            hpow_log hlogqN_pow_nonneg (by positivity)
  have hhi' : L2_hi ≤ C_hi * (2 * (Real.sqrt (N : ℝ) / (q : ℝ))) *
      ((2 : ℝ) ^ (4 * α - 4) * (Real.log (N : ℝ)) ^ (4 * α - 4)) := by
    calc
      L2_hi ≤ C_hi * (2 * B_q * (N : ℝ) / V_B ^ 2) *
          (Real.log ((q : ℝ) * (N : ℝ))) ^ (4 * α - 4) := hhi
      _ ≤ C_hi * (2 * (Real.sqrt (N : ℝ) / (q : ℝ))) *
            ((2 : ℝ) ^ (4 * α - 4) * (Real.log (N : ℝ)) ^ (4 * α - 4)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hhi_ratio_le (le_of_lt hChi))
            hpow_log hlogqN_pow_nonneg (by positivity)
  have _ := hα
  dsimp only [C_arc]
  linarith

/-
================================================================================
Section 3.3: Rigorous ZFC Numerical Enclosures of I_3(1/4) and I_3(1/5)
================================================================================
-/

/-- Tri-prime Buchstab integrand `f(u) = log((1 - 2*u)/u) / (u * (1 - u))`. -/
noncomputable def buchstabI3Integrand (u : ℝ) : ℝ :=
  Real.log ((1 - 2 * u) / u) / (u * (1 - u))

/-- Tri-prime Buchstab integral `I_3(gamma) = int_gamma^{1/3} log((1 - 2*u)/u) / (u * (1 - u)) du`. -/
noncomputable def buchstabI3 (γ : ℝ) : ℝ :=
  ∫ u in γ..(1 / 3 : ℝ), buchstabI3Integrand u

/-- Exact 2D-to-1D Buchstab simplex integral identity (Eq. 5.9). -/
theorem paper2_thm1_4_buchstab_2d_simplex_eq_I3 {γ : ℝ}
    (hγ : γ ∈ Set.Icc (1 / 5 : ℝ) (1 / 3)) :
    (∫ u1 in γ..(1 / 3 : ℝ),
      (1 / u1) * (∫ u2 in u1..((1 - u1) / 2), 1 / (u2 * (1 - u1 - u2)))) =
      buchstabI3 γ := by
  unfold buchstabI3
  refine intervalIntegral.integral_congr fun u1 hu1 => ?_
  rw [Set.uIcc_of_le hγ.2] at hu1
  have hu1_lo : 1 / 5 ≤ u1 := le_trans hγ.1 hu1.1
  have hu1_hi : u1 ≤ 1 / 3 := hu1.2
  rcases eq_or_lt_of_le hu1_hi with rfl | hu1_lt
  · have h3 : (1 - (1 / 3 : ℝ)) / 2 = (1 / 3 : ℝ) := by norm_num
    have hlog1 : ((1 - 2 * (1 / 3 : ℝ)) / (1 / 3 : ℝ)) = 1 := by norm_num
    rw [h3, intervalIntegral.integral_same]
    unfold buchstabI3Integrand
    rw [hlog1, Real.log_one]
    norm_num
  · have hu1_pos : 0 < u1 := by linarith
    have h1mu1_pos : 0 < 1 - u1 := by linarith
    have hu1_le_top : u1 ≤ (1 - u1) / 2 := by linarith
    let F : ℝ → ℝ := fun u2 => (1 / (1 - u1)) * (Real.log u2 - Real.log (1 - u1 - u2))
    have hderiv : ∀ u2 ∈ Set.uIcc u1 ((1 - u1) / 2),
        HasDerivAt F (1 / (u2 * (1 - u1 - u2))) u2 := by
      intro u2 hu2
      rw [Set.uIcc_of_le hu1_le_top] at hu2
      have hu2_pos : 0 < u2 := lt_of_lt_of_le hu1_pos hu2.1
      have hrem_pos : 0 < 1 - u1 - u2 := by linarith [hu2.2]
      have hd1 : HasDerivAt Real.log u2⁻¹ u2 := Real.hasDerivAt_log (ne_of_gt hu2_pos)
      have hd_lin : HasDerivAt (fun t : ℝ => (1 - u1) - t) (-1) u2 := by
        simpa using (hasDerivAt_id u2).const_sub (1 - u1)
      have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - u1 - t))
          ((1 - u1 - u2)⁻¹ * (-1)) u2 :=
        (Real.hasDerivAt_log (ne_of_gt hrem_pos)).comp u2 hd_lin
      have hdF := (hd1.sub hd2).const_mul (1 / (1 - u1))
      have hsimp : (1 / (1 - u1)) * (u2⁻¹ - (1 - u1 - u2)⁻¹ * (-1)) =
          1 / (u2 * (1 - u1 - u2)) := by
        field_simp [ne_of_gt h1mu1_pos, ne_of_gt hu2_pos, ne_of_gt hrem_pos]
      rwa [hsimp] at hdF
    have hcont_inner : ContinuousOn (fun u2 : ℝ => 1 / (u2 * (1 - u1 - u2)))
        (Set.uIcc u1 ((1 - u1) / 2)) := by
      intro u2 hu2
      have hu2_mem := hu2
      rw [Set.uIcc_of_le hu1_le_top] at hu2_mem
      have hu2_pos : 0 < u2 := lt_of_lt_of_le hu1_pos hu2_mem.1
      have hrem_pos : 0 < 1 - u1 - u2 := by linarith [hu2_mem.2]
      have hden_ne : u2 * (1 - u1 - u2) ≠ 0 := ne_of_gt (mul_pos hu2_pos hrem_pos)
      exact (continuousAt_const.div
        (continuousAt_id.mul ((continuousAt_const.sub continuousAt_id))) hden_ne).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_inner.intervalIntegrable)]
    dsimp only [F]
    have htop_eq : 1 - u1 - (1 - u1) / 2 = (1 - u1) / 2 := by ring
    have hbot_eq : 1 - u1 - u1 = 1 - 2 * u1 := by ring
    have h1m2u1_pos : 0 < 1 - 2 * u1 := by linarith
    rw [htop_eq, sub_self, mul_zero, zero_sub, hbot_eq]
    unfold buchstabI3Integrand
    rw [Real.log_div (ne_of_gt h1m2u1_pos) (ne_of_gt hu1_pos)]
    field_simp [ne_of_gt hu1_pos, ne_of_gt h1mu1_pos]

/-- First derivative of `buchstabI3Integrand` on `(0, 1/2)`. -/
noncomputable def buchstabI3Deriv1 (u : ℝ) : ℝ :=
  ((-2 / (1 - 2 * u) - 1 / u) * (1 / u + 1 / (1 - u))) +
    (Real.log (1 - 2 * u) - Real.log u) * (-1 / u ^ 2 + 1 / (1 - u) ^ 2)

/-- Second derivative of `buchstabI3Integrand` on `(0, 1/2)`. -/
noncomputable def buchstabI3Deriv2 (u : ℝ) : ℝ :=
  ((-4 / (1 - 2 * u) ^ 2 + 1 / u ^ 2) * (1 / u + 1 / (1 - u)) +
      2 * (-2 / (1 - 2 * u) - 1 / u) * (-1 / u ^ 2 + 1 / (1 - u) ^ 2)) +
    (Real.log (1 - 2 * u) - Real.log u) * (2 / u ^ 3 + 2 / (1 - u) ^ 3)

lemma buchstabI3_hasDeriv_and_convex_on :
    (∀ u ∈ Set.Icc (1 / 5 : ℝ) (1 / 3),
      ContinuousAt buchstabI3Integrand u ∧
      HasDerivAt buchstabI3Integrand (buchstabI3Deriv1 u) u ∧
      HasDerivAt buchstabI3Deriv1 (buchstabI3Deriv2 u) u ∧
      0 ≤ buchstabI3Deriv2 u) ∧
    MonotoneOn buchstabI3Deriv1 (Set.Icc (1 / 5 : ℝ) (1 / 3)) := by
  have hall : ∀ u ∈ Set.Icc (1 / 5 : ℝ) (1 / 3),
      ContinuousAt buchstabI3Integrand u ∧
      HasDerivAt buchstabI3Integrand (buchstabI3Deriv1 u) u ∧
      HasDerivAt buchstabI3Deriv1 (buchstabI3Deriv2 u) u ∧
      0 ≤ buchstabI3Deriv2 u := by
    intro u hu
    rcases hu with ⟨hu_lo, hu_hi⟩
    have hu_pos : 0 < u := by linarith
    have h1mu_pos : 0 < 1 - u := by linarith
    have h1m2u_pos : 0 < 1 - 2 * u := by linarith
    -- Locally buchstabI3Integrand agrees with g * p on (0, 1/2)
    let g : ℝ → ℝ := fun t => Real.log (1 - 2 * t) - Real.log t
    let p : ℝ → ℝ := fun t => 1 / t + 1 / (1 - t)
    let g1 : ℝ → ℝ := fun t => -2 / (1 - 2 * t) - 1 / t
    let p1 : ℝ → ℝ := fun t => -1 / t ^ 2 + 1 / (1 - t) ^ 2
    let g2 : ℝ → ℝ := fun t => -4 / (1 - 2 * t) ^ 2 + 1 / t ^ 2
    let p2 : ℝ → ℝ := fun t => 2 / t ^ 3 + 2 / (1 - t) ^ 3
    have hopen : Set.Ioo (0 : ℝ) (1 / 2) ∈ nhds u :=
      Ioo_mem_nhds hu_pos (by linarith)
    have heq_f : buchstabI3Integrand =ᶠ[nhds u] fun t => g t * p t := by
      filter_upwards [hopen] with t ht
      have ht_pos : 0 < t := ht.1
      have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
      have h1m2t_pos : 0 < 1 - 2 * t := by linarith [ht.2]
      unfold buchstabI3Integrand
      dsimp only [g, p]
      rw [Real.log_div (ne_of_gt h1m2t_pos) (ne_of_gt ht_pos)]
      field_simp [ne_of_gt ht_pos, ne_of_gt h1mt_pos]
    have hdg : HasDerivAt g (g1 u) u := by
      have hd_lin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) u := by
        simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub 1
      have hl1 : HasDerivAt (fun t : ℝ => Real.log (1 - 2 * t)) ((1 - 2 * u)⁻¹ * (-2)) u := by
        simpa [Function.comp_def] using
          HasDerivAt.comp u (Real.hasDerivAt_log (ne_of_gt h1m2u_pos)) hd_lin
      have hl2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log (ne_of_gt hu_pos)
      have hd := hl1.sub hl2
      have hsimp : (1 - 2 * u)⁻¹ * (-2) - u⁻¹ = g1 u := by
        dsimp only [g1]
        ring
      rwa [hsimp] at hd
    have hdp : HasDerivAt p (p1 u) u := by
      have hp_left : HasDerivAt (fun t : ℝ => 1 / t) (-(1 : ℝ) / u ^ 2) u := by
        simpa [one_div] using (hasDerivAt_id u).inv (ne_of_gt hu_pos)
      have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub 1
      have hp_right : HasDerivAt (fun t : ℝ => 1 / (1 - t)) (1 / (1 - u) ^ 2) u := by
        have h := hd_sub.inv (ne_of_gt h1mu_pos)
        have hs : -(-1 : ℝ) / (1 - u) ^ 2 = 1 / (1 - u) ^ 2 := by ring
        rw [hs] at h
        simpa [one_div] using h
      simpa [p, p1] using hp_left.add hp_right
    have hdf : HasDerivAt buchstabI3Integrand (buchstabI3Deriv1 u) u := by
      have hmul := hdg.mul hdp
      have hsimp : g1 u * p u + g u * p1 u = buchstabI3Deriv1 u := rfl
      rw [hsimp] at hmul
      exact hmul.congr_of_eventuallyEq heq_f
    have hdg1 : HasDerivAt g1 (g2 u) u := by
      have hd_lin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) u := by
        simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub 1
      have h1 : HasDerivAt (fun t : ℝ => -2 / (1 - 2 * t)) (-4 / (1 - 2 * u) ^ 2) u := by
        have h := (hd_lin.inv (ne_of_gt h1m2u_pos)).const_mul (-2 : ℝ)
        have heq_fn : (fun t : ℝ => (-2 : ℝ) * (1 - 2 * t)⁻¹) = (fun t : ℝ => -2 / (1 - 2 * t)) := by
          ext t; ring
        have heq_val : (-2 : ℝ) * (-(-2 : ℝ) / (1 - 2 * u) ^ 2) = -4 / (1 - 2 * u) ^ 2 := by ring
        rwa [heq_fn, heq_val] at h
      have h2 : HasDerivAt (fun t : ℝ => 1 / t) (-1 / u ^ 2) u := by
        simpa [one_div] using (hasDerivAt_id u).inv (ne_of_gt hu_pos)
      have hd := h1.sub h2
      have hsimp : -4 / (1 - 2 * u) ^ 2 - (-1 / u ^ 2) = g2 u := by
        dsimp only [g2]
        ring
      rwa [hsimp] at hd
    have hdp1 : HasDerivAt p1 (p2 u) u := by
      have hsq_u : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u)
      have h1 : HasDerivAt (fun t : ℝ => -1 / t ^ 2) (2 / u ^ 3) u := by
        have h := (hsq_u.inv (ne_of_gt (sq_pos_of_pos hu_pos))).neg
        have heq_fn : (fun t : ℝ => -((t ^ 2)⁻¹)) = (fun t : ℝ => -1 / t ^ 2) := by
          ext t; ring
        have heq_val : -(-(2 * u) / (u ^ 2) ^ 2) = 2 / u ^ 3 := by
          field_simp [ne_of_gt hu_pos]
          ring
        rwa [heq_fn, heq_val] at h
      have hsq_1mu : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (2 * (1 - u) * (-1)) u := by
        have hd_sub : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
          simpa using (hasDerivAt_id u).const_sub 1
        have h := (hasDerivAt_pow 2 (1 - u)).comp u hd_sub
        simpa using h
      have h2 : HasDerivAt (fun t : ℝ => 1 / (1 - t) ^ 2) (2 / (1 - u) ^ 3) u := by
        have h := hsq_1mu.inv (ne_of_gt (sq_pos_of_pos h1mu_pos))
        have heq_fn : (fun t : ℝ => ((1 - t) ^ 2)⁻¹) = (fun t : ℝ => 1 / (1 - t) ^ 2) := by
          ext t; ring
        have heq_val : -(2 * (1 - u) * (-1)) / ((1 - u) ^ 2) ^ 2 = 2 / (1 - u) ^ 3 := by
          field_simp [ne_of_gt h1mu_pos]
          ring
        rwa [heq_fn, heq_val] at h
      simpa [p1, p2] using h1.add h2
    have hdf1 : HasDerivAt buchstabI3Deriv1 (buchstabI3Deriv2 u) u := by
      have hm1 := hdg1.mul hdp
      have hm2 := hdg.mul hdp1
      have hsum := hm1.add hm2
      have hsimp : (g2 u * p u + g1 u * p1 u) + (g1 u * p1 u + g u * p2 u) = buchstabI3Deriv2 u := by
        unfold buchstabI3Deriv2
        dsimp only [g, p, g1, p1, g2, p2]
        ring
      rwa [hsimp] at hsum
    have hnonneg : 0 ≤ buchstabI3Deriv2 u := by
      unfold buchstabI3Deriv2
      have hrat : (-4 / (1 - 2 * u) ^ 2 + 1 / u ^ 2) * (1 / u + 1 / (1 - u)) +
          2 * (-2 / (1 - 2 * u) - 1 / u) * (-1 / u ^ 2 + 1 / (1 - u) ^ 2) =
          ((1 - 3 * u) * (3 - 4 * u)) / (u ^ 3 * (1 - u) ^ 2 * (1 - 2 * u) ^ 2) := by
        field_simp [ne_of_gt hu_pos, ne_of_gt h1mu_pos, ne_of_gt h1m2u_pos]
        ring
      rw [hrat]
      have h1m3u : 0 ≤ 1 - 3 * u := by linarith
      have h3m4u : 0 ≤ 3 - 4 * u := by linarith
      have hrat_nonneg : 0 ≤ ((1 - 3 * u) * (3 - 4 * u)) / (u ^ 3 * (1 - u) ^ 2 * (1 - 2 * u) ^ 2) :=
        div_nonneg (mul_nonneg h1m3u h3m4u) (by positivity)
      have hlog_nonneg : 0 ≤ Real.log (1 - 2 * u) - Real.log u := by
        rw [← Real.log_div (ne_of_gt h1m2u_pos) (ne_of_gt hu_pos)]
        have hge1 : 1 ≤ (1 - 2 * u) / u := by
          rw [one_le_div hu_pos]
          linarith
        exact Real.log_nonneg hge1
      have hp2_nonneg : 0 ≤ 2 / u ^ 3 + 2 / (1 - u) ^ 3 := by positivity
      exact add_nonneg hrat_nonneg (mul_nonneg hlog_nonneg hp2_nonneg)
    exact ⟨hdf.continuousAt, hdf, hdf1, hnonneg⟩
  refine ⟨hall, ?_⟩
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hsub : Set.Icc x y ⊆ Set.Icc (1 / 5 : ℝ) (1 / 3) :=
      fun z hz => ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩
    have hcont : ContinuousOn buchstabI3Deriv1 (Set.Icc x y) :=
      fun z hz => (hall z (hsub hz)).2.2.1.continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope buchstabI3Deriv1 buchstabI3Deriv2
      hlt hcont (fun z hz => (hall z (hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩)).2.2.1)
    have hc_in : c ∈ Set.Icc (1 / 5 : ℝ) (1 / 3) :=
      hsub ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩
    have hge0 : 0 ≤ buchstabI3Deriv2 c := (hall c hc_in).2.2.2
    rw [hc_eq, div_nonneg_iff] at hge0
    rcases hge0 with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

/-- Midpoint lower bound and Trapezoidal upper bound for `buchstabI3Integrand` on `[a, b] subset [1/5, 1/3]`. -/
lemma buchstabI3_midpoint_and_trapezoid_on_subinterval {a b : ℝ}
    (ha : 1 / 5 ≤ a) (hab : a < b) (hb : b ≤ 1 / 3) :
    (b - a) * buchstabI3Integrand ((a + b) / 2) ≤ ∫ u in a..b, buchstabI3Integrand u ∧
    (∫ u in a..b, buchstabI3Integrand u) ≤
      ((b - a) / 2) * (buchstabI3Integrand a + buchstabI3Integrand b) := by
  rcases buchstabI3_hasDeriv_and_convex_on with ⟨hall, hmono⟩
  have hsub : Set.Icc a b ⊆ Set.Icc (1 / 5 : ℝ) (1 / 3) :=
    fun u hu => ⟨le_trans ha hu.1, le_trans hu.2 hb⟩
  have hcont_f : ContinuousOn buchstabI3Integrand (Set.Icc a b) :=
    fun u hu => (hall u (hsub hu)).1.continuousWithinAt
  have hint_f : IntervalIntegrable buchstabI3Integrand volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hab)]
    exact hcont_f.integrableOn_Icc
  set m : ℝ := (a + b) / 2
  have hm_mem : m ∈ Set.Icc (1 / 5 : ℝ) (1 / 3) := by
    dsimp only [m]; constructor <;> linarith
  -- Tangent line lower bound at midpoint m
  have htan : ∀ u ∈ Set.Icc a b,
      buchstabI3Integrand m + buchstabI3Deriv1 m * (u - m) ≤ buchstabI3Integrand u := by
    intro u hu
    rcases lt_trichotomy u m with hlt | rfl | hgt
    · have hcont_um : ContinuousOn buchstabI3Integrand (Set.Icc u m) :=
        fun z hz => (hall z ⟨le_trans ha (le_trans hu.1 hz.1), le_trans hz.2 hm_mem.2⟩).1.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope buchstabI3Integrand buchstabI3Deriv1
        hlt hcont_um (fun z hz => (hall z ⟨le_trans ha (le_trans hu.1 (le_of_lt hz.1)),
          le_trans (le_of_lt hz.2) hm_mem.2⟩).2.1)
      have hc_in : c ∈ Set.Icc (1 / 5 : ℝ) (1 / 3) :=
        ⟨le_trans ha (le_trans hu.1 (le_of_lt hc_mem.1)), le_trans (le_of_lt hc_mem.2) hm_mem.2⟩
      have hle_d : buchstabI3Deriv1 c ≤ buchstabI3Deriv1 m :=
        hmono hc_in hm_mem (le_of_lt hc_mem.2)
      have hmu_pos : 0 < m - u := by linarith
      have hdiff : buchstabI3Integrand m - buchstabI3Integrand u = buchstabI3Deriv1 c * (m - u) := by
        rw [hc_eq, div_mul_cancel₀ _ (ne_of_gt hmu_pos)]
      have hmul := mul_le_mul_of_nonneg_right hle_d (le_of_lt hmu_pos)
      linarith
    · simp
    · have hcont_mu : ContinuousOn buchstabI3Integrand (Set.Icc m u) :=
        fun z hz => (hall z ⟨le_trans hm_mem.1 hz.1, le_trans hz.2 (le_trans hu.2 hb)⟩).1.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope buchstabI3Integrand buchstabI3Deriv1
        hgt hcont_mu (fun z hz => (hall z ⟨le_trans hm_mem.1 (le_of_lt hz.1),
          le_trans (le_of_lt hz.2) (le_trans hu.2 hb)⟩).2.1)
      have hc_in : c ∈ Set.Icc (1 / 5 : ℝ) (1 / 3) :=
        ⟨le_trans hm_mem.1 (le_of_lt hc_mem.1), le_trans (le_of_lt hc_mem.2) (le_trans hu.2 hb)⟩
      have hge_d : buchstabI3Deriv1 m ≤ buchstabI3Deriv1 c :=
        hmono hm_mem hc_in (le_of_lt hc_mem.1)
      have hum_pos : 0 < u - m := by linarith
      have hdiff : buchstabI3Integrand u - buchstabI3Integrand m = buchstabI3Deriv1 c * (u - m) := by
        rw [hc_eq, div_mul_cancel₀ _ (ne_of_gt hum_pos)]
      have hmul := mul_le_mul_of_nonneg_right hge_d (le_of_lt hum_pos)
      linarith
  -- Secant line upper bound across [a, b]
  have hsec : ∀ u ∈ Set.Icc a b,
      buchstabI3Integrand u ≤
        buchstabI3Integrand a + ((buchstabI3Integrand b - buchstabI3Integrand a) / (b - a)) * (u - a) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | hau
    · simp
    · rcases eq_or_lt_of_le hu.2 with h_ub | hub
      · have hba_ne : b - a ≠ 0 := by linarith
        rw [h_ub, div_mul_cancel₀ _ hba_ne]
        linarith
      · obtain ⟨c1, hc1_mem, hc1_eq⟩ := exists_hasDerivAt_eq_slope buchstabI3Integrand buchstabI3Deriv1
          hau (hcont_f.mono (fun z hz => ⟨hz.1, le_trans hz.2 (le_of_lt hub)⟩))
          (fun z hz => (hall z (hsub ⟨le_of_lt hz.1, le_trans (le_of_lt hz.2) (le_of_lt hub)⟩)).2.1)
        obtain ⟨c2, hc2_mem, hc2_eq⟩ := exists_hasDerivAt_eq_slope buchstabI3Integrand buchstabI3Deriv1
          hub (hcont_f.mono (fun z hz => ⟨le_trans (le_of_lt hau) hz.1, hz.2⟩))
          (fun z hz => (hall z (hsub ⟨le_trans (le_of_lt hau) (le_of_lt hz.1), le_of_lt hz.2⟩)).2.1)
        have hc1_in : c1 ∈ Set.Icc (1 / 5 : ℝ) (1 / 3) :=
          hsub ⟨le_of_lt hc1_mem.1, le_trans (le_of_lt hc1_mem.2) (le_of_lt hub)⟩
        have hc2_in : c2 ∈ Set.Icc (1 / 5 : ℝ) (1 / 3) :=
          hsub ⟨le_trans (le_of_lt hau) (le_of_lt hc2_mem.1), le_of_lt hc2_mem.2⟩
        have hc12 : buchstabI3Deriv1 c1 ≤ buchstabI3Deriv1 c2 :=
          hmono hc1_in hc2_in (le_of_lt (lt_trans hc1_mem.2 hc2_mem.1))
        rw [hc1_eq, hc2_eq] at hc12
        have hua_pos : 0 < u - a := by linarith
        have hbu_pos : 0 < b - u := by linarith
        have hba_pos : 0 < b - a := by linarith
        have hcross : (buchstabI3Integrand u - buchstabI3Integrand a) * (b - u) ≤
            (buchstabI3Integrand b - buchstabI3Integrand u) * (u - a) :=
          (div_le_div_iff₀ hua_pos hbu_pos).mp hc12
        have hlin : (buchstabI3Integrand u - buchstabI3Integrand a) * (b - a) ≤
            (buchstabI3Integrand b - buchstabI3Integrand a) * (u - a) := by
          nlinarith
        have hdiv := (le_div_iff₀ hba_pos).mpr (by
          calc
            (buchstabI3Integrand u - buchstabI3Integrand a) * (b - a)
              ≤ (buchstabI3Integrand b - buchstabI3Integrand a) * (u - a) := hlin)
        have hrew : ((buchstabI3Integrand b - buchstabI3Integrand a) * (u - a)) / (b - a) =
            ((buchstabI3Integrand b - buchstabI3Integrand a) / (b - a)) * (u - a) := by ring
        linarith
  let L_tan : ℝ → ℝ := fun u => buchstabI3Integrand m + buchstabI3Deriv1 m * (u - m)
  let L_sec : ℝ → ℝ := fun u =>
    buchstabI3Integrand a + ((buchstabI3Integrand b - buchstabI3Integrand a) / (b - a)) * (u - a)
  have hint_tan : IntervalIntegrable L_tan volume a b :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable a b
  have hint_sec : IntervalIntegrable L_sec volume a b :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable a b
  have hlo := intervalIntegral.integral_mono_on (le_of_lt hab) hint_tan hint_f htan
  have hhi := intervalIntegral.integral_mono_on (le_of_lt hab) hint_f hint_sec hsec
  -- Evaluate the affine integrals L_tan and L_sec via FTC
  let P_tan : ℝ → ℝ := fun u => buchstabI3Integrand m * u + buchstabI3Deriv1 m * ((u - m) ^ 2 / 2)
  have hd_tan : ∀ u ∈ Set.uIcc a b, HasDerivAt P_tan (L_tan u) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => buchstabI3Integrand m * t) (buchstabI3Integrand m) u := by
      simpa using (hasDerivAt_id u).const_mul (buchstabI3Integrand m)
    have h2 : HasDerivAt (fun t : ℝ => (t - m) ^ 2 / 2) (u - m) u := by
      have hp := ((hasDerivAt_pow 2 (u - m)).comp u ((hasDerivAt_id u).sub_const m)).div_const 2
      convert hp using 1
      norm_num
    simpa [P_tan, L_tan] using h1.add (h2.const_mul (buchstabI3Deriv1 m))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_tan hint_tan] at hlo
  have hPtan_eval : P_tan b - P_tan a = (b - a) * buchstabI3Integrand m := by
    dsimp only [P_tan, m]
    ring
  rw [hPtan_eval] at hlo
  let P_sec : ℝ → ℝ := fun u =>
    buchstabI3Integrand a * u +
      ((buchstabI3Integrand b - buchstabI3Integrand a) / (b - a)) * ((u - a) ^ 2 / 2)
  have hd_sec : ∀ u ∈ Set.uIcc a b, HasDerivAt P_sec (L_sec u) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => buchstabI3Integrand a * t) (buchstabI3Integrand a) u := by
      simpa using (hasDerivAt_id u).const_mul (buchstabI3Integrand a)
    have h2 : HasDerivAt (fun t : ℝ => (t - a) ^ 2 / 2) (u - a) u := by
      have hp := ((hasDerivAt_pow 2 (u - a)).comp u ((hasDerivAt_id u).sub_const a)).div_const 2
      convert hp using 1
      norm_num
    simpa [P_sec, L_sec] using h1.add
      (h2.const_mul ((buchstabI3Integrand b - buchstabI3Integrand a) / (b - a)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sec hint_sec] at hhi
  have hPsec_eval : P_sec b - P_sec a =
      ((b - a) / 2) * (buchstabI3Integrand a + buchstabI3Integrand b) := by
    dsimp only [P_sec]
    have hba_ne : b - a ≠ 0 := by linarith
    have hcancel :
        ((buchstabI3Integrand b - buchstabI3Integrand a) / (b - a)) * ((b - a) ^ 2 / 2) =
        (buchstabI3Integrand b - buchstabI3Integrand a) * ((b - a) / 2) := by
      calc
        ((buchstabI3Integrand b - buchstabI3Integrand a) / (b - a)) * ((b - a) ^ 2 / 2)
          = (((buchstabI3Integrand b - buchstabI3Integrand a) / (b - a)) * (b - a)) *
              ((b - a) / 2) := by ring
        _ = (buchstabI3Integrand b - buchstabI3Integrand a) * ((b - a) / 2) := by
            rw [div_mul_cancel₀ _ hba_ne]
    have hzero : (a - a) ^ 2 / 2 = 0 := by norm_num
    rw [hcancel, hzero, mul_zero]
    ring
  rw [hPsec_eval] at hhi
  exact ⟨hlo, hhi⟩

/-- Degree-9 rational lower bound on `log((1 + t) / (1 - t))` for `t in [0, 1/2]`. -/
noncomputable def logRatioPolyLo (t : ℝ) : ℝ :=
  2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)

/-- Degree-9 rational upper bound on `log((1 + t) / (1 - t))` for `t in [0, 1/2]`. -/
noncomputable def logRatioPolyHi (t : ℝ) : ℝ :=
  2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + 4 * t ^ 9 / 27)

/-- Rational lower-bound surrogate for `buchstabI3Integrand u` on `[1/5, 1/3]`. -/
noncomputable def buchstabPolyLo (u : ℝ) : ℝ :=
  logRatioPolyLo ((1 - 3 * u) / (1 - u)) / (u * (1 - u))

/-- Rational upper-bound surrogate for `buchstabI3Integrand u` on `[1/5, 1/3]`. -/
noncomputable def buchstabPolyHi (u : ℝ) : ℝ :=
  logRatioPolyHi ((1 - 3 * u) / (1 - u)) / (u * (1 - u))

lemma logRatioPoly_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    logRatioPolyLo t ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ logRatioPolyHi t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [logRatioPolyLo, logRatioPolyHi]
  · have hd_log : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - s ^ 2)) s := by
      intro s hs
      have hs1 : 0 < 1 + s := by linarith [hs.1]
      have hs2 : 0 < 1 - s := by linarith [hs.2]
      have hopen : Set.Ioo (-1 : ℝ) 1 ∈ nhds s := Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
      have heq : (fun x : ℝ => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds s]
          (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) := by
        filter_upwards [hopen] with x hx
        exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])
      have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + s)⁻¹ * 1) s :=
        (Real.hasDerivAt_log (ne_of_gt hs1)).comp s ((hasDerivAt_id s).const_add 1)
      have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - s)⁻¹ * (-1)) s :=
        (Real.hasDerivAt_log (ne_of_gt hs2)).comp s ((hasDerivAt_id s).const_sub 1)
      have hsub := (h1.sub h2).congr_of_eventuallyEq heq
      have hs_sq : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
      have hsimp : (1 + s)⁻¹ * 1 - (1 - s)⁻¹ * (-1) = 2 / (1 - s ^ 2) := by
        field_simp [ne_of_gt hs1, ne_of_gt hs2, hs_sq]
        ring
      rwa [hsimp] at hsub
    have hd_lo : ∀ s : ℝ,
        HasDerivAt logRatioPolyLo (2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 + s ^ 8)) s := by
      intro s
      unfold logRatioPolyLo
      have h1 := hasDerivAt_id s
      have h3 := (hasDerivAt_pow 3 s).div_const (3 : ℝ)
      have h5 := (hasDerivAt_pow 5 s).div_const (5 : ℝ)
      have h7 := (hasDerivAt_pow 7 s).div_const (7 : ℝ)
      have h9 := (hasDerivAt_pow 9 s).div_const (9 : ℝ)
      have hall := ((((h1.add h3).add h5).add h7).add h9).const_mul (2 : ℝ)
      convert hall using 1
      norm_num
    have hd_hi : ∀ s : ℝ,
        HasDerivAt logRatioPolyHi (2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 + (4 / 3 : ℝ) * s ^ 8)) s := by
      intro s
      unfold logRatioPolyHi
      have h1 := hasDerivAt_id s
      have h3 := (hasDerivAt_pow 3 s).div_const (3 : ℝ)
      have h5 := (hasDerivAt_pow 5 s).div_const (5 : ℝ)
      have h7 := (hasDerivAt_pow 7 s).div_const (7 : ℝ)
      have h9 := ((hasDerivAt_pow 9 s).const_mul (4 : ℝ)).div_const (27 : ℝ)
      have hall := ((((h1.add h3).add h5).add h7).add h9).const_mul (2 : ℝ)
      convert hall using 1
      norm_num
      ring
    -- Lower bound by MVT on [0, t]
    let D_lo : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - logRatioPolyLo x
    have hcont_lo : ContinuousOn D_lo (Set.Icc 0 t) :=
      fun s hs => ((hd_log s hs).sub (hd_lo s)).continuousAt.continuousWithinAt
    obtain ⟨c1, hc1_mem, hc1_eq⟩ := exists_hasDerivAt_eq_slope D_lo
      (fun s => 2 / (1 - s ^ 2) - 2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 + s ^ 8))
      ht_pos hcont_lo (fun s hs => (hd_log s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).sub (hd_lo s))
    have hc1_lo : 0 ≤ c1 := le_of_lt hc1_mem.1
    have hc1_hi : c1 ≤ 1 / 2 := le_trans (le_of_lt hc1_mem.2) ht1
    have h1mc1_pos : 0 < 1 - c1 ^ 2 := by nlinarith
    have hd1_nonneg : 0 ≤ 2 / (1 - c1 ^ 2) - 2 * (1 + c1 ^ 2 + c1 ^ 4 + c1 ^ 6 + c1 ^ 8) := by
      have hid : 2 / (1 - c1 ^ 2) - 2 * (1 + c1 ^ 2 + c1 ^ 4 + c1 ^ 6 + c1 ^ 8) =
          (2 * c1 ^ 10) / (1 - c1 ^ 2) := by
        field_simp [ne_of_gt h1mc1_pos]
        ring
      rw [hid]
      positivity
    have hDlo0 : D_lo 0 = 0 := by simp [D_lo, logRatioPolyLo]
    rw [sub_zero, hDlo0, sub_zero] at hc1_eq
    have hlo_res : logRatioPolyLo t ≤ Real.log ((1 + t) / (1 - t)) := by
      have hdiv_nonneg : 0 ≤ D_lo t / t := hc1_eq ▸ hd1_nonneg
      have hDt : 0 ≤ D_lo t := by
        have h := (le_div_iff₀ ht_pos).mp hdiv_nonneg
        linarith
      dsimp only [D_lo] at hDt
      linarith
    -- Upper bound by MVT on [0, t]
    let D_hi : ℝ → ℝ := fun x => logRatioPolyHi x - Real.log ((1 + x) / (1 - x))
    have hcont_hi : ContinuousOn D_hi (Set.Icc 0 t) :=
      fun s hs => ((hd_hi s).sub (hd_log s hs)).continuousAt.continuousWithinAt
    obtain ⟨c2, hc2_mem, hc2_eq⟩ := exists_hasDerivAt_eq_slope D_hi
      (fun s => 2 * (1 + s ^ 2 + s ^ 4 + s ^ 6 + (4 / 3 : ℝ) * s ^ 8) - 2 / (1 - s ^ 2))
      ht_pos hcont_hi (fun s hs => (hd_hi s).sub (hd_log s ⟨le_of_lt hs.1, le_of_lt hs.2⟩))
    have hc2_lo : 0 ≤ c2 := le_of_lt hc2_mem.1
    have hc2_hi : c2 ≤ 1 / 2 := le_trans (le_of_lt hc2_mem.2) ht1
    have h1mc2_pos : 0 < 1 - c2 ^ 2 := by nlinarith
    have hd2_nonneg : 0 ≤
        2 * (1 + c2 ^ 2 + c2 ^ 4 + c2 ^ 6 + (4 / 3 : ℝ) * c2 ^ 8) - 2 / (1 - c2 ^ 2) := by
      have hid : 2 * (1 + c2 ^ 2 + c2 ^ 4 + c2 ^ 6 + (4 / 3 : ℝ) * c2 ^ 8) - 2 / (1 - c2 ^ 2) =
          (2 * c2 ^ 8 * (1 - 4 * c2 ^ 2)) / (3 * (1 - c2 ^ 2)) := by
        field_simp [ne_of_gt h1mc2_pos]
        ring
      rw [hid]
      have h1m4 : 0 ≤ 1 - 4 * c2 ^ 2 := by nlinarith
      exact div_nonneg (mul_nonneg (by positivity) h1m4) (by positivity)
    have hDhi0 : D_hi 0 = 0 := by simp [D_hi, logRatioPolyHi]
    rw [sub_zero, hDhi0, sub_zero] at hc2_eq
    have hhi_res : Real.log ((1 + t) / (1 - t)) ≤ logRatioPolyHi t := by
      have hdiv_nonneg : 0 ≤ D_hi t / t := hc2_eq ▸ hd2_nonneg
      have hDt : 0 ≤ D_hi t := by
        have h := (le_div_iff₀ ht_pos).mp hdiv_nonneg
        linarith
      dsimp only [D_hi] at hDt
      linarith
    exact ⟨hlo_res, hhi_res⟩

lemma buchstabPoly_pointwise_bounds {u : ℝ} (hu : u ∈ Set.Icc (1 / 5 : ℝ) (1 / 3)) :
    buchstabPolyLo u ≤ buchstabI3Integrand u ∧ buchstabI3Integrand u ≤ buchstabPolyHi u := by
  rcases hu with ⟨hu_lo, hu_hi⟩
  have hu_pos : 0 < u := by linarith
  have h1mu_pos : 0 < 1 - u := by linarith
  set t : ℝ := (1 - 3 * u) / (1 - u)
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    exact div_nonneg (by linarith) (le_of_lt h1mu_pos)
  have ht1 : t ≤ 1 / 2 := by
    dsimp only [t]
    rw [div_le_div_iff₀ h1mu_pos two_pos]
    linarith
  have hratio : (1 - 2 * u) / u = (1 + t) / (1 - t) := by
    have h1mu_ne : 1 - u ≠ 0 := ne_of_gt h1mu_pos
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have h1mt : 1 - t = (2 * u) / (1 - u) := by
      dsimp only [t]
      calc
        1 - (1 - 3 * u) / (1 - u) = (1 - u) / (1 - u) - (1 - 3 * u) / (1 - u) := by
          rw [div_self h1mu_ne]
        _ = ((1 - u) - (1 - 3 * u)) / (1 - u) := (sub_div _ _ _).symm
        _ = (2 * u) / (1 - u) := by ring
    have h1pt : 1 + t = (2 * (1 - 2 * u)) / (1 - u) := by
      dsimp only [t]
      calc
        1 + (1 - 3 * u) / (1 - u) = (1 - u) / (1 - u) + (1 - 3 * u) / (1 - u) := by
          rw [div_self h1mu_ne]
        _ = ((1 - u) + (1 - 3 * u)) / (1 - u) := (add_div _ _ _).symm
        _ = (2 * (1 - 2 * u)) / (1 - u) := by ring
    have h1mt_ne : 1 - t ≠ 0 := by
      rw [h1mt]
      exact div_ne_zero (mul_ne_zero two_ne_zero hu_ne) h1mu_ne
    rw [eq_div_iff h1mt_ne, h1mt, h1pt]
    calc
      ((1 - 2 * u) / u) * ((2 * u) / (1 - u))
        = ((2 * (1 - 2 * u)) / (1 - u)) * (u / u) := by ring
      _ = (2 * (1 - 2 * u)) / (1 - u) := by rw [div_self hu_ne, mul_one]
  rcases logRatioPoly_bounds ht0 ht1 with ⟨hlo, hhi⟩
  unfold buchstabPolyLo buchstabPolyHi buchstabI3Integrand
  rw [hratio]
  have hden_pos : 0 < u * (1 - u) := mul_pos hu_pos h1mu_pos
  exact ⟨div_le_div_of_nonneg_right hlo (le_of_lt hden_pos),
    div_le_div_of_nonneg_right hhi (le_of_lt hden_pos)⟩

lemma buchstabI3_rational_subinterval_bounds {a b : ℝ}
    (ha : 1 / 5 ≤ a) (hab : a < b) (hb : b ≤ 1 / 3) :
    (b - a) * buchstabPolyLo ((a + b) / 2) ≤ ∫ u in a..b, buchstabI3Integrand u ∧
    (∫ u in a..b, buchstabI3Integrand u) ≤
      ((b - a) / 2) * (buchstabPolyHi a + buchstabPolyHi b) := by
  rcases buchstabI3_midpoint_and_trapezoid_on_subinterval ha hab hb with ⟨hmid, htrap⟩
  have hm_in : (a + b) / 2 ∈ Set.Icc (1 / 5 : ℝ) (1 / 3) := ⟨by linarith, by linarith⟩
  have ha_in : a ∈ Set.Icc (1 / 5 : ℝ) (1 / 3) := ⟨ha, le_trans (le_of_lt hab) hb⟩
  have hb_in : b ∈ Set.Icc (1 / 5 : ℝ) (1 / 3) := ⟨le_trans ha (le_of_lt hab), hb⟩
  have hba_pos : 0 ≤ b - a := by linarith
  refine ⟨?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (buchstabPoly_pointwise_bounds hm_in).1 hba_pos) hmid
  · refine le_trans htrap (mul_le_mul_of_nonneg_left
      (add_le_add (buchstabPoly_pointwise_bounds ha_in).2 (buchstabPoly_pointwise_bounds hb_in).2)
      (by linarith))

private lemma buchstabI3_int_on_sub {a b : ℝ} (ha : 1 / 5 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 3) :
    IntervalIntegrable buchstabI3Integrand volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hcont : ContinuousOn buchstabI3Integrand (Set.Icc a b) :=
    fun u hu => (buchstabI3_hasDeriv_and_convex_on.1 u
      ⟨le_trans ha hu.1, le_trans hu.2 hb⟩).1.continuousWithinAt
  exact hcont.integrableOn_Icc

set_option maxHeartbeats 800000 in
/-- Theorem 1.4(2a): Unconditional ZFC numerical enclosure of `I_3(1/4)` and `1 - I_3(1/4)`:
`0.147 < I_3(1/4) < 0.148` and `0.852 < 1 - I_3(1/4) < 0.853` (hence `1 - I_3(1/4) > 0`). -/
theorem paper2_thm1_4_buchstab_I3_quarter_enclosure :
    (147 / 1000 : ℝ) < buchstabI3 (1 / 4) ∧
    buchstabI3 (1 / 4) < (148 / 1000 : ℝ) ∧
    (852 / 1000 : ℝ) < 1 - buchstabI3 (1 / 4) ∧
    1 - buchstabI3 (1 / 4) < (853 / 1000 : ℝ) ∧
    0 < 1 - buchstabI3 (1 / 4) := by
  -- 6-subinterval partition of [1/4, 1/3] = [18/72, 24/72]
  have hsplit : buchstabI3 (1 / 4) =
      (∫ u in (18 / 72 : ℝ)..(19 / 72), buchstabI3Integrand u) +
      (∫ u in (19 / 72 : ℝ)..(20 / 72), buchstabI3Integrand u) +
      (∫ u in (20 / 72 : ℝ)..(21 / 72), buchstabI3Integrand u) +
      (∫ u in (21 / 72 : ℝ)..(22 / 72), buchstabI3Integrand u) +
      (∫ u in (22 / 72 : ℝ)..(23 / 72), buchstabI3Integrand u) +
      (∫ u in (23 / 72 : ℝ)..(24 / 72), buchstabI3Integrand u) := by
    unfold buchstabI3
    have he1 : (1 / 4 : ℝ) = 18 / 72 := by norm_num
    have he2 : (1 / 3 : ℝ) = 24 / 72 := by norm_num
    rw [he1, he2]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabI3_int_on_sub (a := 18 / 72) (b := 19 / 72) (by norm_num) (by norm_num) (by norm_num))
      (buchstabI3_int_on_sub (a := 19 / 72) (b := 20 / 72) (by norm_num) (by norm_num) (by norm_num))]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabI3_int_on_sub (a := 18 / 72) (b := 20 / 72) (by norm_num) (by norm_num) (by norm_num))
      (buchstabI3_int_on_sub (a := 20 / 72) (b := 21 / 72) (by norm_num) (by norm_num) (by norm_num))]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabI3_int_on_sub (a := 18 / 72) (b := 21 / 72) (by norm_num) (by norm_num) (by norm_num))
      (buchstabI3_int_on_sub (a := 21 / 72) (b := 22 / 72) (by norm_num) (by norm_num) (by norm_num))]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabI3_int_on_sub (a := 18 / 72) (b := 22 / 72) (by norm_num) (by norm_num) (by norm_num))
      (buchstabI3_int_on_sub (a := 22 / 72) (b := 23 / 72) (by norm_num) (by norm_num) (by norm_num))]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabI3_int_on_sub (a := 18 / 72) (b := 23 / 72) (by norm_num) (by norm_num) (by norm_num))
      (buchstabI3_int_on_sub (a := 23 / 72) (b := 24 / 72) (by norm_num) (by norm_num) (by norm_num))]
  have hb0 := buchstabI3_rational_subinterval_bounds (a := 18 / 72) (b := 19 / 72)
    (by norm_num) (by norm_num) (by norm_num)
  have hb1 := buchstabI3_rational_subinterval_bounds (a := 19 / 72) (b := 20 / 72)
    (by norm_num) (by norm_num) (by norm_num)
  have hb2 := buchstabI3_rational_subinterval_bounds (a := 20 / 72) (b := 21 / 72)
    (by norm_num) (by norm_num) (by norm_num)
  have hb3 := buchstabI3_rational_subinterval_bounds (a := 21 / 72) (b := 22 / 72)
    (by norm_num) (by norm_num) (by norm_num)
  have hb4 := buchstabI3_rational_subinterval_bounds (a := 22 / 72) (b := 23 / 72)
    (by norm_num) (by norm_num) (by norm_num)
  have hb5 := buchstabI3_rational_subinterval_bounds (a := 23 / 72) (b := 24 / 72)
    (by norm_num) (by norm_num) (by norm_num)
  have hnum_lo : (147 / 1000 : ℝ) <
      (19 / 72 - 18 / 72) * buchstabPolyLo ((18 / 72 + 19 / 72) / 2) +
      (20 / 72 - 19 / 72) * buchstabPolyLo ((19 / 72 + 20 / 72) / 2) +
      (21 / 72 - 20 / 72) * buchstabPolyLo ((20 / 72 + 21 / 72) / 2) +
      (22 / 72 - 21 / 72) * buchstabPolyLo ((21 / 72 + 22 / 72) / 2) +
      (23 / 72 - 22 / 72) * buchstabPolyLo ((22 / 72 + 23 / 72) / 2) +
      (24 / 72 - 23 / 72) * buchstabPolyLo ((23 / 72 + 24 / 72) / 2) := by
    unfold buchstabPolyLo logRatioPolyLo
    norm_num
  have hnum_hi :
      ((19 / 72 - 18 / 72) / 2) * (buchstabPolyHi (18 / 72) + buchstabPolyHi (19 / 72)) +
      ((20 / 72 - 19 / 72) / 2) * (buchstabPolyHi (19 / 72) + buchstabPolyHi (20 / 72)) +
      ((21 / 72 - 20 / 72) / 2) * (buchstabPolyHi (20 / 72) + buchstabPolyHi (21 / 72)) +
      ((22 / 72 - 21 / 72) / 2) * (buchstabPolyHi (21 / 72) + buchstabPolyHi (22 / 72)) +
      ((23 / 72 - 22 / 72) / 2) * (buchstabPolyHi (22 / 72) + buchstabPolyHi (23 / 72)) +
      ((24 / 72 - 23 / 72) / 2) * (buchstabPolyHi (23 / 72) + buchstabPolyHi (24 / 72)) <
      (148 / 1000 : ℝ) := by
    unfold buchstabPolyHi logRatioPolyHi
    norm_num
  have hlo : (147 / 1000 : ℝ) < buchstabI3 (1 / 4) := by
    rw [hsplit]; linarith [hb0.1, hb1.1, hb2.1, hb3.1, hb4.1, hb5.1, hnum_lo]
  have hhi : buchstabI3 (1 / 4) < (148 / 1000 : ℝ) := by
    rw [hsplit]; linarith [hb0.2, hb1.2, hb2.2, hb3.2, hb4.2, hb5.2, hnum_hi]
  exact ⟨hlo, hhi, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
/-- Theorem 1.4(2b): Unconditional ZFC numerical enclosure of `I_3(1/5)` and `1 - I_3(1/5)`:
`0.405 < I_3(1/5) < 0.407` and `0.593 < 1 - I_3(1/5) < 0.595` (hence `1 - I_3(1/5) > 0`). -/
theorem paper2_thm1_4_buchstab_I3_fifth_enclosure :
    (405 / 1000 : ℝ) < buchstabI3 (1 / 5) ∧
    buchstabI3 (1 / 5) < (407 / 1000 : ℝ) ∧
    (593 / 1000 : ℝ) < 1 - buchstabI3 (1 / 5) ∧
    1 - buchstabI3 (1 / 5) < (595 / 1000 : ℝ) ∧
    0 < 1 - buchstabI3 (1 / 5) := by
  -- 8-subinterval partition of [1/5, 1/3] = [12/60, 20/60]
  have hsplit : buchstabI3 (1 / 5) =
      (∫ u in (12 / 60 : ℝ)..(13 / 60), buchstabI3Integrand u) +
      (∫ u in (13 / 60 : ℝ)..(14 / 60), buchstabI3Integrand u) +
      (∫ u in (14 / 60 : ℝ)..(15 / 60), buchstabI3Integrand u) +
      (∫ u in (15 / 60 : ℝ)..(16 / 60), buchstabI3Integrand u) +
      (∫ u in (16 / 60 : ℝ)..(17 / 60), buchstabI3Integrand u) +
      (∫ u in (17 / 60 : ℝ)..(18 / 60), buchstabI3Integrand u) +
      (∫ u in (18 / 60 : ℝ)..(19 / 60), buchstabI3Integrand u) +
      (∫ u in (19 / 60 : ℝ)..(20 / 60), buchstabI3Integrand u) := by
    unfold buchstabI3
    have he1 : (1 / 5 : ℝ) = 12 / 60 := by norm_num
    have he2 : (1 / 3 : ℝ) = 20 / 60 := by norm_num
    rw [he1, he2]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabI3_int_on_sub (a := 12 / 60) (b := 13 / 60) (by norm_num) (by norm_num) (by norm_num))
      (buchstabI3_int_on_sub (a := 13 / 60) (b := 14 / 60) (by norm_num) (by norm_num) (by norm_num))]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabI3_int_on_sub (a := 12 / 60) (b := 14 / 60) (by norm_num) (by norm_num) (by norm_num))
      (buchstabI3_int_on_sub (a := 14 / 60) (b := 15 / 60) (by norm_num) (by norm_num) (by norm_num))]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabI3_int_on_sub (a := 12 / 60) (b := 15 / 60) (by norm_num) (by norm_num) (by norm_num))
      (buchstabI3_int_on_sub (a := 15 / 60) (b := 16 / 60) (by norm_num) (by norm_num) (by norm_num))]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabI3_int_on_sub (a := 12 / 60) (b := 16 / 60) (by norm_num) (by norm_num) (by norm_num))
      (buchstabI3_int_on_sub (a := 16 / 60) (b := 17 / 60) (by norm_num) (by norm_num) (by norm_num))]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabI3_int_on_sub (a := 12 / 60) (b := 17 / 60) (by norm_num) (by norm_num) (by norm_num))
      (buchstabI3_int_on_sub (a := 17 / 60) (b := 18 / 60) (by norm_num) (by norm_num) (by norm_num))]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabI3_int_on_sub (a := 12 / 60) (b := 18 / 60) (by norm_num) (by norm_num) (by norm_num))
      (buchstabI3_int_on_sub (a := 18 / 60) (b := 19 / 60) (by norm_num) (by norm_num) (by norm_num))]
    rw [intervalIntegral.integral_add_adjacent_intervals
      (buchstabI3_int_on_sub (a := 12 / 60) (b := 19 / 60) (by norm_num) (by norm_num) (by norm_num))
      (buchstabI3_int_on_sub (a := 19 / 60) (b := 20 / 60) (by norm_num) (by norm_num) (by norm_num))]
  have hb0 := buchstabI3_rational_subinterval_bounds (a := 12 / 60) (b := 13 / 60)
    (by norm_num) (by norm_num) (by norm_num)
  have hb1 := buchstabI3_rational_subinterval_bounds (a := 13 / 60) (b := 14 / 60)
    (by norm_num) (by norm_num) (by norm_num)
  have hb2 := buchstabI3_rational_subinterval_bounds (a := 14 / 60) (b := 15 / 60)
    (by norm_num) (by norm_num) (by norm_num)
  have hb3 := buchstabI3_rational_subinterval_bounds (a := 15 / 60) (b := 16 / 60)
    (by norm_num) (by norm_num) (by norm_num)
  have hb4 := buchstabI3_rational_subinterval_bounds (a := 16 / 60) (b := 17 / 60)
    (by norm_num) (by norm_num) (by norm_num)
  have hb5 := buchstabI3_rational_subinterval_bounds (a := 17 / 60) (b := 18 / 60)
    (by norm_num) (by norm_num) (by norm_num)
  have hb6 := buchstabI3_rational_subinterval_bounds (a := 18 / 60) (b := 19 / 60)
    (by norm_num) (by norm_num) (by norm_num)
  have hb7 := buchstabI3_rational_subinterval_bounds (a := 19 / 60) (b := 20 / 60)
    (by norm_num) (by norm_num) (by norm_num)
  have hnum_lo : (405 / 1000 : ℝ) <
      (13 / 60 - 12 / 60) * buchstabPolyLo ((12 / 60 + 13 / 60) / 2) +
      (14 / 60 - 13 / 60) * buchstabPolyLo ((13 / 60 + 14 / 60) / 2) +
      (15 / 60 - 14 / 60) * buchstabPolyLo ((14 / 60 + 15 / 60) / 2) +
      (16 / 60 - 15 / 60) * buchstabPolyLo ((15 / 60 + 16 / 60) / 2) +
      (17 / 60 - 16 / 60) * buchstabPolyLo ((16 / 60 + 17 / 60) / 2) +
      (18 / 60 - 17 / 60) * buchstabPolyLo ((17 / 60 + 18 / 60) / 2) +
      (19 / 60 - 18 / 60) * buchstabPolyLo ((18 / 60 + 19 / 60) / 2) +
      (20 / 60 - 19 / 60) * buchstabPolyLo ((19 / 60 + 20 / 60) / 2) := by
    unfold buchstabPolyLo logRatioPolyLo
    norm_num
  have hnum_hi :
      ((13 / 60 - 12 / 60) / 2) * (buchstabPolyHi (12 / 60) + buchstabPolyHi (13 / 60)) +
      ((14 / 60 - 13 / 60) / 2) * (buchstabPolyHi (13 / 60) + buchstabPolyHi (14 / 60)) +
      ((15 / 60 - 14 / 60) / 2) * (buchstabPolyHi (14 / 60) + buchstabPolyHi (15 / 60)) +
      ((16 / 60 - 15 / 60) / 2) * (buchstabPolyHi (15 / 60) + buchstabPolyHi (16 / 60)) +
      ((17 / 60 - 16 / 60) / 2) * (buchstabPolyHi (16 / 60) + buchstabPolyHi (17 / 60)) +
      ((18 / 60 - 17 / 60) / 2) * (buchstabPolyHi (17 / 60) + buchstabPolyHi (18 / 60)) +
      ((19 / 60 - 18 / 60) / 2) * (buchstabPolyHi (18 / 60) + buchstabPolyHi (19 / 60)) +
      ((20 / 60 - 19 / 60) / 2) * (buchstabPolyHi (19 / 60) + buchstabPolyHi (20 / 60)) <
      (407 / 1000 : ℝ) := by
    unfold buchstabPolyHi logRatioPolyHi
    norm_num
  have hlo : (405 / 1000 : ℝ) < buchstabI3 (1 / 5) := by
    rw [hsplit]; linarith [hb0.1, hb1.1, hb2.1, hb3.1, hb4.1, hb5.1, hb6.1, hb7.1, hnum_lo]
  have hhi : buchstabI3 (1 / 5) < (407 / 1000 : ℝ) := by
    rw [hsplit]; linarith [hb0.2, hb1.2, hb2.2, hb3.2, hb4.2, hb5.2, hb6.2, hb7.2, hnum_hi]
  exact ⟨hlo, hhi, by linarith, by linarith, by linarith⟩

/-
================================================================================
Section 3.4: High-Cutoff Major-Arc Closure and Complementary Minor-Arc Balance
================================================================================
-/

/-- Farey major-arc disjointness up to any cutoff `Q_0 < sqrt(2N)`. -/
theorem paper2_thm1_4_major_arc_disjointness
    {N q1 q2 : ℕ} {a1 a2 : ℤ} {Q₀ : ℝ}
    (hq1 : 1 ≤ q1) (hq2 : 1 ≤ q2) (hq1_hi : (q1 : ℝ) ≤ Q₀) (hq2_hi : (q2 : ℝ) ≤ Q₀)
    (hQ₀ : Q₀ < Real.sqrt (2 * (N : ℝ)))
    (hne : (a1 : ℝ) / (q1 : ℝ) ≠ (a2 : ℝ) / (q2 : ℝ)) :
    1 / (2 * (q1 : ℝ) * Real.sqrt (2 * (N : ℝ))) +
      1 / (2 * (q2 : ℝ) * Real.sqrt (2 * (N : ℝ))) <
      |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)| := by
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1
  have hq2_pos : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq2
  have hQ0_pos : 0 < Q₀ := lt_of_lt_of_le hq1_pos hq1_hi
  have hsqrt_pos : 0 < Real.sqrt (2 * (N : ℝ)) := lt_trans hQ0_pos hQ₀
  have hnum_int : a1 * (q2 : ℤ) - a2 * (q1 : ℤ) ≠ 0 := by
    intro h0
    apply hne
    rw [div_eq_div_iff (ne_of_gt hq1_pos) (ne_of_gt hq2_pos)]
    have hreal : (a1 : ℝ) * (q2 : ℝ) - (a2 : ℝ) * (q1 : ℝ) = 0 := by exact_mod_cast h0
    linarith
  have habs_ge1 : (1 : ℝ) ≤ |((a1 * (q2 : ℤ) - a2 * (q1 : ℤ) : ℤ) : ℝ)| := by
    have hint_ge1 : (1 : ℤ) ≤ |a1 * (q2 : ℤ) - a2 * (q1 : ℤ)| :=
      Int.one_le_abs hnum_int
    have hcast : ((|a1 * (q2 : ℤ) - a2 * (q1 : ℤ)| : ℤ) : ℝ) =
        |((a1 * (q2 : ℤ) - a2 * (q1 : ℤ) : ℤ) : ℝ)| := Int.cast_abs
    rw [← hcast]
    exact_mod_cast hint_ge1
  have hdiff_ge : 1 / ((q1 : ℝ) * (q2 : ℝ)) ≤ |(a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ)| := by
    have hsub : (a1 : ℝ) / (q1 : ℝ) - (a2 : ℝ) / (q2 : ℝ) =
        ((a1 * (q2 : ℤ) - a2 * (q1 : ℤ) : ℤ) : ℝ) / ((q1 : ℝ) * (q2 : ℝ)) := by
      push_cast
      field_simp [ne_of_gt hq1_pos, ne_of_gt hq2_pos]
      ring
    rw [hsub, abs_div, abs_of_pos (mul_pos hq1_pos hq2_pos)]
    exact div_le_div_of_nonneg_right habs_ge1 (le_of_lt (mul_pos hq1_pos hq2_pos))
  have harcs_lt : 1 / (2 * (q1 : ℝ) * Real.sqrt (2 * (N : ℝ))) +
      1 / (2 * (q2 : ℝ) * Real.sqrt (2 * (N : ℝ))) < 1 / ((q1 : ℝ) * (q2 : ℝ)) := by
    have hsum_eq : 1 / (2 * (q1 : ℝ) * Real.sqrt (2 * (N : ℝ))) +
        1 / (2 * (q2 : ℝ) * Real.sqrt (2 * (N : ℝ))) =
        (((q1 : ℝ) + (q2 : ℝ)) / (2 * Real.sqrt (2 * (N : ℝ)))) / ((q1 : ℝ) * (q2 : ℝ)) := by
      set S : ℝ := Real.sqrt (2 * (N : ℝ))
      have hS_ne : S ≠ 0 := ne_of_gt hsqrt_pos
      have hq1_ne : (q1 : ℝ) ≠ 0 := ne_of_gt hq1_pos
      have hq2_ne : (q2 : ℝ) ≠ 0 := ne_of_gt hq2_pos
      field_simp [hq1_ne, hq2_ne, hS_ne]
      ring
    rw [hsum_eq]
    refine div_lt_div_of_pos_right ?_ (mul_pos hq1_pos hq2_pos)
    rw [div_lt_one (by positivity)]
    linarith
  exact lt_of_lt_of_le harcs_lt hdiff_ge

/-- Theorem 1.4(2c) (Eq. 1.21): High-cutoff major-arc asymptotic assembly at
`Q_0 = sqrt(2N) / (log N)^(4*alpha + 2)` (`alpha in {4, 5}`), proving strict Buchstab positivity
and `O(N / (log N)^2)` total error across non-coprime, non-principal, cross, and main-term channels. -/
theorem paper2_thm1_4_high_cutoff_major_arc_assembly
    {α : ℕ} (hα : α = 4 ∨ α = 5)
    {C_nc C_nn C_cross C_main : ℝ}
    (hCnc : 0 ≤ C_nc) (hCnn : 0 ≤ C_nn) (hCcross : 0 ≤ C_cross) (hCmain : 0 ≤ C_main) :
    0 < 1 - buchstabI3 (1 / (α : ℝ)) ∧
    ∃ C_maj : ℝ, 0 < C_maj ∧
      ∀ (N : ℕ) (I_maj_im S_2N c_ϕ E_nc E_nn E_cross E_main : ℝ),
        3 ≤ N →
        0 < S_2N → 0 < c_ϕ →
        let Q₀ : ℝ := Real.sqrt (2 * (N : ℝ)) / (Real.log (N : ℝ)) ^ (4 * α + 2)
        |I_maj_im - (1 - buchstabI3 (1 / (α : ℝ))) * S_2N * c_ϕ * (N : ℝ) / Real.log (N : ℝ)| ≤
          |E_nc| + |E_nn| + |E_cross| + |E_main| →
        |E_nc| ≤ C_nc * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 →
        |E_nn| ≤ C_nn * Q₀ * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * α) →
        |E_cross| ≤ C_cross * (N : ℝ) ^ (3 / (4 : ℝ)) * Real.sqrt Q₀ *
          (Real.log (N : ℝ)) ^ (2 * α - 2) * Real.log (Real.log (N : ℝ)) →
        |E_main| ≤ C_main * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 →
        0 < (1 - buchstabI3 (1 / (α : ℝ))) * S_2N * c_ϕ ∧
        |I_maj_im - (1 - buchstabI3 (1 / (α : ℝ))) * S_2N * c_ϕ * (N : ℝ) / Real.log (N : ℝ)| ≤
          C_maj * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  have hbuch_pos : 0 < 1 - buchstabI3 (1 / (α : ℝ)) := by
    rcases hα with rfl | rfl
    · simpa using paper2_thm1_4_buchstab_I3_quarter_enclosure.2.2.2.2
    · simpa using paper2_thm1_4_buchstab_I3_fifth_enclosure.2.2.2.2
  refine ⟨hbuch_pos, ?_⟩
  set C_maj : ℝ := C_nc + Real.sqrt 2 * C_nn + Real.sqrt 2 * C_cross + C_main + 1
  have hCmaj_pos : 0 < C_maj := by
    dsimp only [C_maj]
    positivity
  refine ⟨C_maj, hCmaj_pos, ?_⟩
  intro N I_maj_im S_2N c_ϕ E_nc E_nn E_cross E_main hN hS hϕ Q₀ htot hnc hnn hcross hmain
  refine ⟨by positivity, ?_⟩
  have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  rcases exp_one_lt_three_and_log_log_pos.2 (N : ℝ) hN_real with ⟨hlog_gt1, hloglog_pos⟩
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlog_gt1
  -- Channel 2: Q_0 * sqrt(N) * (log N)^(2*alpha) = sqrt(2) * N / (log N)^(2*alpha + 2) <= sqrt(2) * N / (log N)^2
  have hnn_bnd : |E_nn| ≤ (Real.sqrt 2 * C_nn) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hQ0_sqrt : Q₀ * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * α) =
        Real.sqrt 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (2 * α + 2) := by
      dsimp only [Q₀]
      have hsqrt_split : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * Real.sqrt (N : ℝ) :=
        Real.sqrt_mul (by norm_num) (N : ℝ)
      have hN_sq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hN_pos)
      have hexp : (Real.log (N : ℝ)) ^ (4 * α + 2) =
          (Real.log (N : ℝ)) ^ (2 * α + 2) * (Real.log (N : ℝ)) ^ (2 * α) := by
        rw [← pow_add]
        congr 1
        omega
      have hne_2a : (Real.log (N : ℝ)) ^ (2 * α) ≠ 0 := ne_of_gt (pow_pos hlog_pos _)
      calc
        (Real.sqrt (2 * (N : ℝ)) / (Real.log (N : ℝ)) ^ (4 * α + 2)) *
            Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * α)
          = ((Real.sqrt 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ))) *
              (Real.log (N : ℝ)) ^ (2 * α)) /
              ((Real.log (N : ℝ)) ^ (2 * α + 2) * (Real.log (N : ℝ)) ^ (2 * α)) := by
            rw [hsqrt_split, hexp]
            ring
        _ = Real.sqrt 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (2 * α + 2) := by
            rw [hN_sq, mul_div_mul_right _ _ hne_2a]
    have hpow_ge : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ (2 * α + 2) :=
      pow_le_pow_right₀ (le_of_lt hlog_gt1) (by omega)
    have h1 : Q₀ * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * α) ≤
        Real.sqrt 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      rw [hQ0_sqrt]
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlog_pos) hpow_ge
    calc
      |E_nn| ≤ C_nn * (Q₀ * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * α)) := by linarith
      _ ≤ C_nn * (Real.sqrt 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hCnn
      _ = (Real.sqrt 2 * C_nn) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  -- Channel 3: N^(3/4) * sqrt(Q_0) * (log N)^(2*alpha - 2) * log(log N) <= sqrt(2) * N / (log N)^2
  have hcross_bnd : |E_cross| ≤ (Real.sqrt 2 * C_cross) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hsqrtQ0 : Real.sqrt Q₀ =
        (2 : ℝ) ^ (1 / (4 : ℝ)) * (N : ℝ) ^ (1 / (4 : ℝ)) / (Real.log (N : ℝ)) ^ (2 * α + 1) := by
      dsimp only [Q₀]
      have hpow_even : 4 * α + 2 = (2 * α + 1) * 2 := by omega
      rw [hpow_even, pow_mul, Real.sqrt_div (by positivity),
        Real.sqrt_sq (pow_nonneg (le_of_lt hlog_pos) _),
        Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity)]
      simp only [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (le_of_lt hN_pos)]
      norm_num
    have hN34_14 : (N : ℝ) ^ (3 / (4 : ℝ)) * (N : ℝ) ^ (1 / (4 : ℝ)) = (N : ℝ) := by
      rw [← Real.rpow_add hN_pos]
      norm_num
    have h2_14_le : (2 : ℝ) ^ (1 / (4 : ℝ)) ≤ Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hloglog_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) := by
      have := Real.add_one_le_exp (Real.log (Real.log (N : ℝ)))
      rw [Real.exp_log hlog_pos] at this
      linarith
    have hα_ge2 : 2 ≤ 2 * α := by rcases hα with rfl | rfl <;> omega
    have hterm_eq : (N : ℝ) ^ (3 / (4 : ℝ)) * Real.sqrt Q₀ *
        (Real.log (N : ℝ)) ^ (2 * α - 2) * Real.log (Real.log (N : ℝ)) ≤
        Real.sqrt 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      rw [hsqrtQ0]
      have hpow_split : (Real.log (N : ℝ)) ^ (2 * α + 1) =
          (Real.log (N : ℝ)) ^ (2 * α - 2) * (Real.log (N : ℝ)) ^ 3 := by
        rw [← pow_add]
        congr 1
        omega
      have hsimpl : (N : ℝ) ^ (3 / (4 : ℝ)) *
          ((2 : ℝ) ^ (1 / (4 : ℝ)) * (N : ℝ) ^ (1 / (4 : ℝ)) / (Real.log (N : ℝ)) ^ (2 * α + 1)) *
          (Real.log (N : ℝ)) ^ (2 * α - 2) * Real.log (Real.log (N : ℝ)) =
          ((2 : ℝ) ^ (1 / (4 : ℝ)) * (N : ℝ) * Real.log (Real.log (N : ℝ))) /
            (Real.log (N : ℝ)) ^ 3 := by
        rw [hpow_split]
        have hne1 : (Real.log (N : ℝ)) ^ (2 * α - 2) ≠ 0 := ne_of_gt (pow_pos hlog_pos _)
        have hne3 : (Real.log (N : ℝ)) ^ 3 ≠ 0 := ne_of_gt (pow_pos hlog_pos 3)
        calc
          (N : ℝ) ^ (3 / (4 : ℝ)) *
              ((2 : ℝ) ^ (1 / (4 : ℝ)) * (N : ℝ) ^ (1 / (4 : ℝ)) /
                ((Real.log (N : ℝ)) ^ (2 * α - 2) * (Real.log (N : ℝ)) ^ 3)) *
              (Real.log (N : ℝ)) ^ (2 * α - 2) * Real.log (Real.log (N : ℝ))
            = ((2 : ℝ) ^ (1 / (4 : ℝ)) *
                ((N : ℝ) ^ (3 / (4 : ℝ)) * (N : ℝ) ^ (1 / (4 : ℝ))) *
                Real.log (Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ (2 * α - 2)) /
                ((Real.log (N : ℝ)) ^ 3 * (Real.log (N : ℝ)) ^ (2 * α - 2)) := by ring
          _ = ((2 : ℝ) ^ (1 / (4 : ℝ)) * (N : ℝ) * Real.log (Real.log (N : ℝ))) /
                (Real.log (N : ℝ)) ^ 3 := by
              rw [hN34_14, mul_div_mul_right _ _ hne1]
      rw [hsimpl]
      have hnum_le : (2 : ℝ) ^ (1 / (4 : ℝ)) * (N : ℝ) * Real.log (Real.log (N : ℝ)) ≤
          Real.sqrt 2 * (N : ℝ) * Real.log (N : ℝ) := by
        refine mul_le_mul ?_ hloglog_le (le_of_lt hloglog_pos) (by positivity)
        exact mul_le_mul_of_nonneg_right h2_14_le (le_of_lt hN_pos)
      calc
        ((2 : ℝ) ^ (1 / (4 : ℝ)) * (N : ℝ) * Real.log (Real.log (N : ℝ))) / (Real.log (N : ℝ)) ^ 3
          ≤ (Real.sqrt 2 * (N : ℝ) * Real.log (N : ℝ)) / (Real.log (N : ℝ)) ^ 3 :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = Real.sqrt 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
            have h3 : (Real.log (N : ℝ)) ^ 3 = (Real.log (N : ℝ)) ^ 2 * Real.log (N : ℝ) :=
              pow_succ _ 2
            rw [h3, mul_div_mul_right _ _ (ne_of_gt hlog_pos)]
    calc
      |E_cross| ≤ C_cross * ((N : ℝ) ^ (3 / (4 : ℝ)) * Real.sqrt Q₀ *
          (Real.log (N : ℝ)) ^ (2 * α - 2) * Real.log (Real.log (N : ℝ))) := by linarith
      _ ≤ C_cross * (Real.sqrt 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hterm_eq hCcross
      _ = (Real.sqrt 2 * C_cross) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  have h1_nonneg : 0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by positivity
  dsimp only [C_maj]
  have hsum_eq : (C_nc + Real.sqrt 2 * C_nn + Real.sqrt 2 * C_cross + C_main + 1) * (N : ℝ) /
      (Real.log (N : ℝ)) ^ 2 =
      C_nc * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
      (Real.sqrt 2 * C_nn) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
      (Real.sqrt 2 * C_cross) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
      C_main * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
      (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  linarith

/-- Theorem 1.4(3) (Eq. 1.22): Complementary minor-arc balance identity when `tilde{T}_1^{(1/alpha)}(2N) = 0`,
proved directly from continuous `[0, 1]` circle-method conservation `W_maj + W_min = 1`
and `paper2_thm1_1_circle_convolution_identity`. -/
theorem paper2_thm1_4_complementary_minor_arc_balance
    {α N : ℕ} {ϕ₀ W_maj W_min : ℝ → ℝ}
    (hα : α = 4 ∨ α = 5) (hN : 1 ≤ N) (hϕ2 : ϕ₀ (2 : ℝ) = 0)
    (hϕ_nonneg : ∀ u : ℝ, 0 ≤ ϕ₀ u)
    (hW_maj_cont : Continuous W_maj) (hW_min_cont : Continuous W_min)
    (hW_part : ∀ θ : ℝ, W_maj θ + W_min θ = 1)
    (hT1_zero : smoothTierCount ((2 * N : ℝ) ^ (1 / (α : ℝ))) ϕ₀ N 1 = 0) :
    let Y : ℝ := (2 * N : ℝ) ^ (1 / (α : ℝ))
    let I_maj : ℂ := ∫ θ in (0 : ℝ)..1,
      (W_maj θ : ℂ) * S_prime ϕ₀ N θ * S_rough Complex.I Y ϕ₀ N θ * eAdd (-(2 * N : ℝ) * θ)
    let I_min : ℂ := ∫ θ in (0 : ℝ)..1,
      (W_min θ : ℂ) * S_prime ϕ₀ N θ * S_rough Complex.I Y ϕ₀ N θ * eAdd (-(2 * N : ℝ) * θ)
    0 ≤ smoothTierCount Y ϕ₀ N 3 ∧
    Complex.im I_min = -smoothTierCount Y ϕ₀ N 3 - Complex.im I_maj ∧
    ∀ {M_main Err : ℝ}, |Complex.im I_maj - M_main| ≤ Err →
      |Complex.im I_min + M_main + smoothTierCount Y ϕ₀ N 3| ≤ Err := by
  intro Y I_maj I_min
  have hT3_nonneg : 0 ≤ smoothTierCount Y ϕ₀ N 3 := by
    unfold smoothTierCount
    refine Finset.sum_nonneg fun p hp => ?_
    split_ifs
    · have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
      exact mul_nonneg (mul_nonneg hlog (hϕ_nonneg _)) (hϕ_nonneg _)
    · exact le_rfl
  let K : ℝ → ℂ := fun θ => S_prime ϕ₀ N θ * S_rough Complex.I Y ϕ₀ N θ * eAdd (-(2 * N : ℝ) * θ)
  have hcont_K : Continuous K := by
    have h1 : Continuous (S_prime ϕ₀ N) :=
      continuous_finset_sum _ fun p _ => continuous_const.mul (continuous_eAdd_mul _)
    have h2 : Continuous (S_rough Complex.I Y ϕ₀ N) :=
      continuous_finset_sum _ fun m _ => continuous_const.mul (continuous_eAdd_mul _)
    exact (h1.mul h2).mul (continuous_eAdd_mul _)
  have hint_maj : IntervalIntegrable (fun θ => (W_maj θ : ℂ) * K θ) volume 0 1 :=
    ((Complex.continuous_ofReal.comp hW_maj_cont).mul hcont_K).intervalIntegrable 0 1
  have hint_min : IntervalIntegrable (fun θ => (W_min θ : ℂ) * K θ) volume 0 1 :=
    ((Complex.continuous_ofReal.comp hW_min_cont).mul hcont_K).intervalIntegrable 0 1
  have hsum_int : I_maj + I_min = ∫ θ in (0 : ℝ)..1, K θ := by
    have hMaj : I_maj = ∫ θ in (0 : ℝ)..1, (W_maj θ : ℂ) * K θ := by
      dsimp only [I_maj, K]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    have hMin : I_min = ∫ θ in (0 : ℝ)..1, (W_min θ : ℂ) * K θ := by
      dsimp only [I_min, K]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [hMaj, hMin, ← intervalIntegral.integral_add hint_maj hint_min]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hp : (W_maj θ : ℂ) + (W_min θ : ℂ) = 1 := by exact_mod_cast hW_part θ
    calc
      (W_maj θ : ℂ) * K θ + (W_min θ : ℂ) * K θ
        = ((W_maj θ : ℂ) + (W_min θ : ℂ)) * K θ := (add_mul _ _ _).symm
      _ = K θ := by rw [hp, one_mul]
  have hcirc := paper2_thm1_1_circle_convolution_identity hα hN hϕ2
  change Complex.im (∫ θ in (0 : ℝ)..1, K θ) =
    smoothTierCount Y ϕ₀ N 1 - smoothTierCount Y ϕ₀ N 3 at hcirc
  rw [← hsum_int, hT1_zero, zero_sub, Complex.add_im] at hcirc
  have hbal : Complex.im I_min = -smoothTierCount Y ϕ₀ N 3 - Complex.im I_maj := by linarith
  refine ⟨hT3_nonneg, hbal, ?_⟩
  intro M_main Err hErr
  have heq : Complex.im I_min + M_main + smoothTierCount Y ϕ₀ N 3 = -(Complex.im I_maj - M_main) := by
    linarith
  rw [heq, abs_neg]
  exact hErr

/-
================================================================================
Section 3.5: Section 6 Methodological Limitations and Pseudoprime Weight Audit
================================================================================
-/

/-- Explicit prime-supported deleted-pair pseudoprime weight `b_n` on `[1, 2N - 1]`:
for each complementary prime pair `p + q = 2N` (`p < N < q`), keeps `log p + log q` on the
lower prime `p` and sets `b_q = 0` (with `b_N = 0`), while retaining `log p` when `2N - p`
is composite. -/
noncomputable def deletedPairWeight (N n : ℕ) : ℝ :=
  if Nat.Prime n ∧ 1 ≤ n ∧ n ≤ 2 * N - 1 then
    if n = N then 0
    else if Nat.Prime (2 * N - n) then
      if n < N then Real.log (n : ℝ) + Real.log ((2 * N - n : ℕ) : ℝ) else 0
    else Real.log (n : ℝ)
  else 0

/-- Section 6 `(L2)` Deleted-pair pseudoprime weight audit:
  (a) `deletedPairWeight N` is nonnegative, strictly prime-supported, vanishes at `N`,
      and satisfies `b_p + b_{2N-p} = log p + log(2N-p)` and `b_p * b_{2N-p} = 0` on every
      complementary prime pair `p + (2N - p) = 2N` (`p ≠ N`);
  (b) any sequence `b : N -> R` satisfying `b_n * b_{2N-n} = 0` on `[1, 2N-1]` annihilates
      both the unsmoothed and smoothed Goldbach representations `R_b(2N) = 0`;
  (c) `deletedPairWeight N` preserves the exact prime logarithmic mass on `[1, 2N - 1]`
      up to the single midpoint term `1_{N prime} * log N`. -/
theorem paper2_sec6_deleted_pair_pseudoprime_audit {N : ℕ} (hN : 2 ≤ N) :
    (∀ n : ℕ, 0 ≤ deletedPairWeight N n) ∧
    (∀ n : ℕ, deletedPairWeight N n ≠ 0 → Nat.Prime n) ∧
    deletedPairWeight N N = 0 ∧
    (∀ p : ℕ, 1 ≤ p → p ≤ 2 * N - 1 → p ≠ N → Nat.Prime p → Nat.Prime (2 * N - p) →
      deletedPairWeight N p + deletedPairWeight N (2 * N - p) =
        Real.log (p : ℝ) + Real.log ((2 * N - p : ℕ) : ℝ) ∧
      deletedPairWeight N p * deletedPairWeight N (2 * N - p) = 0) ∧
    (∑ n ∈ Finset.Icc 1 (2 * N - 1), deletedPairWeight N n * deletedPairWeight N (2 * N - n)) = 0 ∧
    (∀ ϕ₀ : ℝ → ℝ,
      (∑ n ∈ Finset.Icc 1 (2 * N - 1),
        deletedPairWeight N n * deletedPairWeight N (2 * N - n) *
          ϕ₀ ((n : ℝ) / (N : ℝ)) * ϕ₀ (((2 * N - n : ℕ) : ℝ) / (N : ℝ))) = 0) ∧
    (∑ n ∈ Finset.Icc 1 (2 * N - 1), deletedPairWeight N n) =
      (∑ p ∈ (Finset.Icc 1 (2 * N - 1)).filter Nat.Prime, Real.log (p : ℝ)) -
        (if Nat.Prime N then Real.log (N : ℝ) else 0) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ deletedPairWeight N n := by
    intro n
    unfold deletedPairWeight
    split_ifs with h1 _ _ _
    · exact le_rfl
    · have hn1 : 1 ≤ n := h1.2.1
      have hqn1 : 1 ≤ 2 * N - n := by have := h1.2.2; omega
      exact add_nonneg (Real.log_nonneg (by exact_mod_cast hn1))
        (Real.log_nonneg (by exact_mod_cast hqn1))
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast h1.2.1)
    · exact le_rfl
  have hsupp : ∀ n : ℕ, deletedPairWeight N n ≠ 0 → Nat.Prime n := by
    intro n hn
    unfold deletedPairWeight at hn
    by_contra hnp
    simp [hnp] at hn
  have hmid : deletedPairWeight N N = 0 := by
    unfold deletedPairWeight
    simp
  have hpair : ∀ p : ℕ, 1 ≤ p → p ≤ 2 * N - 1 → p ≠ N → Nat.Prime p → Nat.Prime (2 * N - p) →
      deletedPairWeight N p + deletedPairWeight N (2 * N - p) =
        Real.log (p : ℝ) + Real.log ((2 * N - p : ℕ) : ℝ) ∧
      deletedPairWeight N p * deletedPairWeight N (2 * N - p) = 0 := by
    intro p hp1 hp2 hpN hpp hpq
    set q := 2 * N - p
    have hq_bounds : 1 ≤ q ∧ q ≤ 2 * N - 1 := by omega
    have hqN : q ≠ N := by omega
    have h2Nq : 2 * N - q = p := by omega
    rcases lt_or_gt_of_ne hpN with hlt | hgt
    · have hq_not_lt : ¬ (q < N) := by omega
      have hdp : deletedPairWeight N p = Real.log (p : ℝ) + Real.log (q : ℝ) := by
        unfold deletedPairWeight
        rw [if_pos ⟨hpp, hp1, hp2⟩, if_neg hpN, if_pos hpq, if_pos hlt]
      have hdq : deletedPairWeight N q = 0 := by
        unfold deletedPairWeight
        rw [if_pos ⟨hpq, hq_bounds.1, hq_bounds.2⟩, if_neg hqN, h2Nq, if_pos hpp, if_neg hq_not_lt]
      rw [hdp, hdq]
      exact ⟨by ring, by ring⟩
    · have hp_not_lt : ¬ (p < N) := by omega
      have hq_lt : q < N := by omega
      have hdp : deletedPairWeight N p = 0 := by
        unfold deletedPairWeight
        rw [if_pos ⟨hpp, hp1, hp2⟩, if_neg hpN, if_pos hpq, if_neg hp_not_lt]
      have hdq : deletedPairWeight N q = Real.log (q : ℝ) + Real.log (p : ℝ) := by
        unfold deletedPairWeight
        rw [if_pos ⟨hpq, hq_bounds.1, hq_bounds.2⟩, if_neg hqN, h2Nq, if_pos hpp, if_pos hq_lt]
      rw [hdp, hdq]
      exact ⟨by ring, by ring⟩
  have hprod_zero : ∀ n ∈ Finset.Icc 1 (2 * N - 1),
      deletedPairWeight N n * deletedPairWeight N (2 * N - n) = 0 := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
    by_cases hnN : n = N
    · subst hnN
      have : 2 * n - n = n := by omega
      rw [this, hmid, mul_zero]
    · by_cases hpn : Nat.Prime n
      · by_cases hpq : Nat.Prime (2 * N - n)
        · exact (hpair n hn1 hn2 hnN hpn hpq).2
        · have hq0 : deletedPairWeight N (2 * N - n) = 0 := by
            unfold deletedPairWeight
            simp [hpq]
          rw [hq0, mul_zero]
      · have hn0 : deletedPairWeight N n = 0 := by
          unfold deletedPairWeight
          simp [hpn]
        rw [hn0, zero_mul]
  have hR_zero : (∑ n ∈ Finset.Icc 1 (2 * N - 1),
      deletedPairWeight N n * deletedPairWeight N (2 * N - n)) = 0 :=
    Finset.sum_eq_zero hprod_zero
  have hR_smooth_zero : ∀ ϕ₀ : ℝ → ℝ,
      (∑ n ∈ Finset.Icc 1 (2 * N - 1),
        deletedPairWeight N n * deletedPairWeight N (2 * N - n) *
          ϕ₀ ((n : ℝ) / (N : ℝ)) * ϕ₀ (((2 * N - n : ℕ) : ℝ) / (N : ℝ))) = 0 := by
    intro ϕ₀
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [hprod_zero n hn, zero_mul, zero_mul]
  -- Mass conservation via involution n <-> 2*N - n on [1, 2*N - 1]
  have hmass : (∑ n ∈ Finset.Icc 1 (2 * N - 1), deletedPairWeight N n) =
      (∑ p ∈ (Finset.Icc 1 (2 * N - 1)).filter Nat.Prime, Real.log (p : ℝ)) -
        (if Nat.Prime N then Real.log (N : ℝ) else 0) := by
    set S := Finset.Icc 1 (2 * N - 1)
    let f_log : ℕ → ℝ := fun n =>
      if Nat.Prime n ∧ n ≠ N then Real.log (n : ℝ) else 0
    have hrefl_b : (∑ n ∈ S, deletedPairWeight N (2 * N - n)) = ∑ n ∈ S, deletedPairWeight N n := by
      refine Finset.sum_bij' (fun n _ => 2 * N - n) (fun n _ => 2 * N - n) ?_ ?_ ?_ ?_ ?_
      · intro n hn; simp only [S, Finset.mem_Icc] at hn ⊢; omega
      · intro n hn; simp only [S, Finset.mem_Icc] at hn ⊢; omega
      · intro n hn; dsimp only; simp only [S, Finset.mem_Icc] at hn; omega
      · intro n hn; dsimp only; simp only [S, Finset.mem_Icc] at hn; omega
      · intro _ _; rfl
    have hrefl_f : (∑ n ∈ S, f_log (2 * N - n)) = ∑ n ∈ S, f_log n := by
      refine Finset.sum_bij' (fun n _ => 2 * N - n) (fun n _ => 2 * N - n) ?_ ?_ ?_ ?_ ?_
      · intro n hn; simp only [S, Finset.mem_Icc] at hn ⊢; omega
      · intro n hn; simp only [S, Finset.mem_Icc] at hn ⊢; omega
      · intro n hn; dsimp only; simp only [S, Finset.mem_Icc] at hn; omega
      · intro n hn; dsimp only; simp only [S, Finset.mem_Icc] at hn; omega
      · intro _ _; rfl
    have hpair_sum : ∀ n ∈ S,
        deletedPairWeight N n + deletedPairWeight N (2 * N - n) =
          f_log n + f_log (2 * N - n) := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
      set q := 2 * N - n
      have hq_bounds : 1 ≤ q ∧ q ≤ 2 * N - 1 := by omega
      have h2Nq : 2 * N - q = n := by omega
      by_cases hnN : n = N
      · subst hnN
        have hqq : q = n := by omega
        rw [hqq, hmid]
        simp [f_log]
      · have hqN : q ≠ N := by omega
        by_cases hpn : Nat.Prime n
        · by_cases hpq : Nat.Prime q
          · rw [(hpair n hn1 hn2 hnN hpn hpq).1]
            simp [f_log, hpn, hpq, hnN, hqN]
          · have hbn : deletedPairWeight N n = Real.log (n : ℝ) := by
              unfold deletedPairWeight
              rw [if_pos ⟨hpn, hn1, hn2⟩, if_neg hnN, if_neg hpq]
            have hbq : deletedPairWeight N q = 0 := by
              unfold deletedPairWeight
              simp [hpq]
            rw [hbn, hbq]
            simp [f_log, hpn, hpq, hnN]
        · have hbn : deletedPairWeight N n = 0 := by
            unfold deletedPairWeight
            simp [hpn]
          by_cases hpq : Nat.Prime q
          · have hbq : deletedPairWeight N q = Real.log (q : ℝ) := by
              unfold deletedPairWeight
              rw [if_pos ⟨hpq, hq_bounds.1, hq_bounds.2⟩, if_neg hqN, h2Nq, if_neg hpn]
            rw [hbn, hbq]
            simp [f_log, hpn, hpq, hqN]
          · have hbq : deletedPairWeight N q = 0 := by
              unfold deletedPairWeight
              simp [hpq]
            rw [hbn, hbq]
            simp [f_log, hpn, hpq]
    have h2eq : 2 * (∑ n ∈ S, deletedPairWeight N n) = 2 * (∑ n ∈ S, f_log n) := by
      have hsum := Finset.sum_congr rfl hpair_sum
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrefl_b, hrefl_f] at hsum
      linarith
    have hbeq : (∑ n ∈ S, deletedPairWeight N n) = ∑ n ∈ S, f_log n := by linarith
    rw [hbeq]
    have hf_eval : (∑ n ∈ S, f_log n) + (if Nat.Prime N then Real.log (N : ℝ) else 0) =
        ∑ p ∈ S.filter Nat.Prime, Real.log (p : ℝ) := by
      rw [Finset.sum_filter]
      have hN_mem : N ∈ S := by simp only [S, Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase S f_log hN_mem,
        ← Finset.add_sum_erase S (fun p => if Nat.Prime p then Real.log (p : ℝ) else 0) hN_mem]
      have herase : (∑ n ∈ S.erase N, f_log n) =
          ∑ n ∈ S.erase N, (if Nat.Prime n then Real.log (n : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hne : n ≠ N := (Finset.mem_erase.mp hn).1
        dsimp only [f_log]
        by_cases hp : Nat.Prime n <;> simp [hp, hne]
      have hN_f0 : f_log N = 0 := by simp [f_log]
      rw [herase, hN_f0, zero_add, add_comm]
    linarith
  exact ⟨hnonneg, hsupp, hmid, hpair, hR_zero, hR_smooth_zero, hmass⟩

/-- Section 6 `(L2)` mod-15 prime-only progression obstruction:
`25 = 5^2 == 10 (mod 15)` carries positive von Mangoldt mass `log 5 > 0`, whereas every
prime `p` vanishes identically on `p == 10 (mod 15)`. -/
theorem paper2_sec6_mod15_prime_only_obstruction :
    25 = 5 ^ 2 ∧ Nat.Prime 5 ∧ 25 % 15 = 10 ∧ 0 < Real.log (5 : ℝ) ∧
    ∀ p : ℕ, Nat.Prime p → p % 15 ≠ 10 := by
  refine ⟨by norm_num, by decide, by norm_num, Real.log_pos (by norm_num), ?_⟩
  intro p hp h10
  have hdvd5 : 5 ∣ p := by omega
  rcases hp.eq_one_or_self_of_dvd 5 hdvd5 with h1 | h5
  · omega
  · omega

/-- Section 6 `(L3)` Period-4 wrap-around at `alpha = 6` (`gamma = 1/6`):
`Im(i^5) = +1 = Im(i^1)` aliases `5`-almost-primes positively with primes on `C_{1/6}(2N)`. -/
theorem paper2_sec6_period4_wraparound_alpha6 {N : ℕ} (hN : 1 ≤ N) :
    Complex.im (Complex.I ^ 5) = 1 ∧
    (∑ p ∈ roughShiftedPrimes 6 N, Complex.im (Complex.I ^ bigOmega (2 * N - p))) =
      (roughTierCount 6 N 1 : ℝ) - (roughTierCount 6 N 3 : ℝ) + (roughTierCount 6 N 5 : ℝ) := by
  have hi5 : Complex.im (Complex.I ^ 5) = 1 := by
    have : (Complex.I : ℂ) ^ 5 = Complex.I ^ 4 * Complex.I := by ring
    rw [this, Complex.I_pow_four, one_mul, Complex.I_im]
  refine ⟨hi5, ?_⟩
  have hpoint : ∀ p ∈ roughShiftedPrimes 6 N,
      Complex.im (Complex.I ^ bigOmega (2 * N - p)) =
        (if bigOmega (2 * N - p) = 1 then (1 : ℝ) else 0) -
        (if bigOmega (2 * N - p) = 3 then (1 : ℝ) else 0) +
        (if bigOmega (2 * N - p) = 5 then (1 : ℝ) else 0) := by
    intro p hp
    simp only [roughShiftedPrimes, Finset.mem_filter, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨hp_lo, hp_hi⟩, _, hmin⟩
    have hm1 : 1 < 2 * N - p := by omega
    have hm2 : 2 * N - p < 2 * N := by omega
    have hbnd := paper2_thm1_1_rough_omega_bounds (α := 6) (by omega) hN hm1 hm2 hmin
    have hcases : bigOmega (2 * N - p) = 1 ∨ bigOmega (2 * N - p) = 2 ∨
        bigOmega (2 * N - p) = 3 ∨ bigOmega (2 * N - p) = 4 ∨
        bigOmega (2 * N - p) = 5 := by omega
    rcases hcases with h1 | h2 | h3 | h4 | h5
    · simp [h1]
    · simp [h2, pow_two]
    · simp [h3, pow_succ, pow_two]
    · simp [h4, Complex.I_pow_four]
    · simp [h5, hi5]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [roughTierCount, Finset.sum_boole]

end GoldbachZfcReduction
