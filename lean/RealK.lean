import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.Matrix
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Real K-Polystability and Constant Scalar Curvature
Selected checks for the manuscript (equation numbers refer to main.tex).

The results here are partial. In particular there is no Lean proof here
of Theorem 1.1. See the README for the hypotheses not formalized.
-/

set_option autoImplicit false
noncomputable section
namespace RealK

/-!
# Limiting moments in Lemma 3.1 and the Hessian in Proposition 3.2

The matrix entries are derived from real interval integrals, not supplied
as hypotheses. The arguments say nothing about passage to the limit in N.
-/

/-- A monomial contribution to the integral in (3.6), also valid for
an oriented interval when the lower endpoint is larger than 1. -/
theorem monomial_hinge (a : ℝ) (k : ℕ) :
    (∫ x in a..(1:ℝ), (x-a)*x^k) =
      1/((k:ℝ)+2) - a/((k:ℝ)+1) + a^(k+2)/(((k:ℝ)+1)*(k+2)) := by
  calc
    _ = ∫ x in a..(1:ℝ), x^(k+1) - a*x^k := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [pow_succ]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_pow,
        integral_pow]
      · push_cast
        simp only [one_pow, pow_succ]
        field_simp
        ring
      all_goals apply Continuous.intervalIntegrable; fun_prop

/-- The monomial moments are evaluated once, for every degree. -/
def beta (j k : ℕ) : ℝ := ∫ z in (0:ℝ)..1, z^k * (1-z)^j

theorem beta_one (k : ℕ) :
    beta 1 k = 1/((k:ℝ)+1) - 1/((k:ℝ)+2) := by
  calc
    _ = ∫ z in (0:ℝ)..1, z^k - z^(k+1) := by
      apply intervalIntegral.integral_congr
      intro z _
      simp only [pow_succ]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub, integral_pow, integral_pow]
      · simp
        ring
      all_goals apply Continuous.intervalIntegrable; fun_prop

theorem beta_two (k : ℕ) :
    beta 2 k = 1/((k:ℝ)+1) - 2/((k:ℝ)+2) + 1/((k:ℝ)+3) := by
  calc
    _ = ∫ z in (0:ℝ)..1, z^k - 2*z^(k+1) + z^(k+2) := by
      apply intervalIntegral.integral_congr
      intro z _
      simp only [pow_succ]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
      · simp
        ring
      all_goals apply Continuous.intervalIntegrable; fun_prop

theorem scaled_moments (k : ℕ) :
    beta 2 k = 2 / (((k:ℝ)+1)*(k+2)*(k+3)) ∧
    2*beta 1 k - beta 2 k = 2 / (((k:ℝ)+1)*(k+3)) := by
  rw [beta_one, beta_two]
  constructor <;> field_simp <;> ring

/-- A, B and C are the three squared a-values after omission of one index. -/
def moment (j : ℕ) (A B C : ℝ) : ℝ :=
  ∫ z in (0:ℝ)..1, z^2 * (1-z)^j * (1-A*z^2) * (1-B*z^2) * (1-C*z^2)

set_option maxHeartbeats 1000000 in
theorem moment_formula (j : ℕ) (A B C : ℝ) :
    moment j A B C = beta j 2 - (A+B+C)*beta j 4 +
      (A*B+B*C+C*A)*beta j 6 - A*B*C*beta j 8 := by
  calc
    _ = ∫ z in (0:ℝ)..1, z^2*(1-z)^j - (A+B+C)*(z^4*(1-z)^j) +
        (A*B+B*C+C*A)*(z^6*(1-z)^j) - (A*B*C)*(z^8*(1-z)^j) := by
      apply intervalIntegral.integral_congr
      intro z _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_add,
        intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · rfl
      all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Rows in (3.8), before and after evaluation. -/
def fromIntegrals : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1;
     moment 1 4 9 1, moment 1 1 9 1, moment 1 1 4 1, moment 1 1 4 9;
     moment 2 4 9 1, moment 2 1 9 1, moment 2 1 4 1, moment 2 1 4 9;
     -1/4, 0, 0, 1/2]

def coeff : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 1, 1;
     11/120, -37/840, -1/2520, 11/120;
     43/1980, -197/13860, 53/13860, 43/1980;
     -1/4, 0, 0, 1/2]

set_option maxHeartbeats 2000000 in
theorem moment_matrix : fromIntegrals = coeff := by
  unfold fromIntegrals coeff
  norm_num [moment_formula, beta_one, beta_two]

set_option maxHeartbeats 2000000 in
theorem determinant : fromIntegrals.det = -16/24255 := by
  rw [moment_matrix, Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, coeff]

def weights : Fin 4 → ℝ := ![19/24, 49/20, 189/80, 19/48]

theorem weights_positive (i : Fin 4) : 0 < weights i := by
  fin_cases i <;> norm_num [weights]

/- Existence and uniqueness of the limiting weights over ℝ. -/
set_option maxHeartbeats 2000000 in
theorem solve_limit (w : Fin 4 → ℝ) :
    fromIntegrals.mulVec w = ![6, 0, 0, 0] ↔ w = weights := by
  rw [moment_matrix]
  constructor
  · intro h
    have ha := congrFun h 0
    have hb := congrFun h 1
    have hc := congrFun h 2
    have hd := congrFun h 3
    norm_num [coeff, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at ha hb hc hd
    funext i
    fin_cases i <;> norm_num [weights] <;> linarith
  · rintro rfl
    funext i
    fin_cases i <;> norm_num [coeff, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, weights]

def density (x y : ℝ) : ℝ := 1 + 6*x^2 + 19/128*(y^2-1/3)

theorem limiting_density (x y : ℝ) :
    3 + weights 0 * ((x-y/4)^2 - (1+(-1/4:ℝ)^2)/3) +
      weights 1 * (x^2-1/3) + weights 2 * (x^2-1/3) +
      weights 3 * ((x+y/2)^2 - (1+(1/2:ℝ)^2)/3) = density x y := by
  norm_num [weights, density]
  ring

theorem density_bound (x y : ℝ) : 365/384 ≤ density x y := by
  unfold density
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- Limiting expression at the origin in (3.10). -/
def secondVariation (u v : ℝ) : ℝ :=
  2*((u+v)^2+(-u+v)^2) - ∫ y in (-1:ℝ)..1, density 0 y * (u*y+v)^2

set_option maxHeartbeats 1200000 in
theorem hessian_value (u v : ℝ) :
    secondVariation u v = 2381/720*u^2 + 2*v^2 := by
  have he : (∫ y in (-1:ℝ)..1, density 0 y * (u*y+v)^2) =
      ∫ y in (-1:ℝ)..1, (19/128*u^2)*y^4 + (19/64*u*v)*y^3 +
      (365/384*u^2 + 19/128*v^2)*y^2 + (365/192*u*v)*y^1 + (365/384*v^2) := by
    apply intervalIntegral.integral_congr
    intro y _
    unfold density
    ring
  unfold secondVariation
  rw [he, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const, smul_eq_mul]
    push_cast
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem hessian_pos (u v : ℝ) (h : u ≠ 0 ∨ v ≠ 0) : 0 < secondVariation u v := by
  rw [hessian_value]
  rcases h with hu | hv
  · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v]
  · nlinarith [sq_pos_of_ne_zero hv, sq_nonneg u]

/-!
# Stability of the limiting system in Lemma 3.1

If the scaled systems have the stated limits, and arise by row operations
on rational systems, their eventual solutions are positive and rational.
The identification and convergence of the finite-N coefficients are inputs.
-/
open Filter Topology

abbrev M4 (K : Type) := Matrix (Fin 4) (Fin 4) K
abbrev V4 (K : Type) := Fin 4 → K

/-- Row operations can be real even if the original system has rational
coefficients.  One can use the coefficients of the two linear remainders
modulo s² - Ns + 1 as the original four rows. -/
def FromRationalRows (A : M4 ℝ) (b : V4 ℝ) : Prop :=
  ∃ (T : M4 ℝ) (R : M4 ℚ) (u : V4 ℚ),
    A = T * (Rat.castHom ℝ).mapMatrix R ∧ b = T.mulVec ((Rat.castHom ℝ) ∘ u)

theorem solve_rational {A : M4 ℝ} {b : V4 ℝ} (h : FromRationalRows A b)
    (ha : A.det ≠ 0) : ∃ w : V4 ℚ, (fun i => (w i : ℝ)) = A⁻¹.mulVec b := by
  obtain ⟨T,R,u,rfl,rfl⟩ := h
  have hr : R.det ≠ 0 := by
    intro hzero
    apply ha
    rw [Matrix.det_mul, ← RingHom.map_det, hzero, map_zero, mul_zero]
  let w := R⁻¹.mulVec u
  have hw : R.mulVec w = u := by
    unfold w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr),
      Matrix.one_mulVec]
  let f := Rat.castHom ℝ
  have hmap : (f.mapMatrix R).mulVec (f ∘ w) = f ∘ u := by
    funext i
    exact (f.map_mulVec R w i).symm.trans (by rw [hw]; rfl)
  refine ⟨w, ?_⟩
  change f ∘ w = (T * f.mapMatrix R)⁻¹.mulVec (T.mulVec (f ∘ u))
  rw [← hmap, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha), Matrix.one_mulVec]

private theorem inv_tendsto {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ}
    (h : Tendsto A atTop (𝓝 M)) (hd : M.det ≠ 0) :
    Tendsto (fun n => (A n)⁻¹) atTop (𝓝 M⁻¹) := by
  have hi : ContinuousAt Inv.inv M := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd
  exact hi.tendsto.comp h

private theorem mv_tendsto {ι : Type} [Fintype ι]
    {A : ℕ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} {b : ℕ → ι → ℝ} {u : ι → ℝ}
    (hA : Tendsto A atTop (𝓝 M)) (hb : Tendsto b atTop (𝓝 u)) :
    Tendsto (fun n => (A n).mulVec (b n)) atTop (𝓝 (M.mulVec u)) := by
  have hm : Continuous (fun z : Matrix ι ι ℝ × (ι → ℝ) => z.1.mulVec z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact (hm.continuousAt (x := (M,u))).tendsto.comp (hA.prodMk_nhds hb)

private theorem solve_cont {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℝ} {M : Matrix ι ι ℝ} {b : ℕ → ι → ℝ} {u w : ι → ℝ}
    (hA : Tendsto A atTop (𝓝 M)) (hb : Tendsto b atTop (𝓝 u)) (hd : M.det ≠ 0)
    (hw : M.mulVec w = u) :
    Tendsto (fun n => (A n)⁻¹.mulVec (b n)) atTop (𝓝 w) := by
  have ht := mv_tendsto (inv_tendsto hA hd) hb
  rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec] at ht
  exact ht

theorem limit_solution {A : ℕ → M4 ℝ} {b : ℕ → V4 ℝ}
    (hA : Tendsto A atTop (𝓝 fromIntegrals)) (hb : Tendsto b atTop (𝓝 ![6,0,0,0])) :
    Tendsto (fun n => (A n)⁻¹.mulVec (b n)) atTop (𝓝 weights) := by
  exact solve_cont hA hb (by rw [determinant]; norm_num) ((solve_limit weights).mpr rfl)

theorem eventual_positive_rational {A : ℕ → M4 ℝ} {b : ℕ → V4 ℝ}
    (hA : Tendsto A atTop (𝓝 fromIntegrals)) (hb : Tendsto b atTop (𝓝 ![6,0,0,0]))
    (hr : ∀ᶠ n in atTop, FromRationalRows (A n) (b n)) :
    ∀ᶠ n in atTop, ∃ w : V4 ℚ, (∀ i, 0 < w i) ∧
      (A n).mulVec (fun i => (w i : ℝ)) = b n ∧
      ∀ v : V4 ℝ, (A n).mulVec v = b n → v = fun i => (w i : ℝ) := by
  have hd : fromIntegrals.det ≠ 0 := by rw [determinant]; norm_num
  have hdet : Tendsto (fun n => (A n).det) atTop (𝓝 fromIntegrals.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hA
  have hp : ∀ᶠ n in atTop, ∀ i, 0 < (A n)⁻¹.mulVec (b n) i := by
    apply eventually_all.mpr
    intro i
    exact (tendsto_pi_nhds.mp (limit_solution hA hb) i).eventually
      (lt_mem_nhds (weights_positive i))
  filter_upwards [hr, hdet.eventually (isOpen_ne.mem_nhds hd), hp] with n h hn hpos
  have hu : IsUnit (A n).det := isUnit_iff_ne_zero.mpr hn
  obtain ⟨w,hw⟩ := solve_rational h hn
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    rw [← hw] at hpos
    have hh : (0:ℝ) < (w i : ℝ) := hpos i
    exact_mod_cast hh
  · rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  · intro v hv
    rw [hw, ← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

/-!
# Finite N in §3.1

Use t = 1/N².  The four non-invariance statements below exhibit actual
points of the square, without differentiating at the origin.
-/

def squareWeight (t x y : ℝ) : ℝ :=
    (1-t*(x-y/4)^2)*(1-4*t*x^2)*(1-9*t*x^2)*(1-t*(x+y/2)^2)

theorem scale_bound {N : ℕ} (h : 4 ≤ N) :
    0 < 1/(N:ℝ)^2 ∧ 1/(N:ℝ)^2 ≤ 1/16 := by
  have hN : (4:ℝ) ≤ N := by exact_mod_cast h
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

theorem weight_pos {t x y : ℝ} (ht : 0 < t) (hs : t ≤ 1/16)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : 0 < squareWeight t x y := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_le.mp hy
  have haux : ∀ z : ℝ, -3 ≤ z → z ≤ 3 → 0 < 1-t*z^2 := by
    intro z h₁ h₂
    have e : z^2 ≤ 9 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left e ht.le]
  have hp := haux (x-y/4) (by linarith) (by linarith)
  have hq := haux (2*x) (by linarith) (by linarith)
  have hr := haux (3*x) (by linarith) (by linarith)
  have hu := haux (x+y/2) (by linarith) (by linarith)
  exact mul_pos (mul_pos (mul_pos hp (by linarith)) (by linarith)) hu

theorem corner_test {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/16) :
    squareWeight t 1 1 < squareWeight t 1 (-1) := by
  have hid : squareWeight t 1 (-1) - squareWeight t 1 1 =
      t*(1-7*t/8)*(1-4*t)*(1-9*t) := by unfold squareWeight; ring
  apply sub_pos.mp
  rw [hid]
  exact mul_pos (mul_pos (mul_pos ht (by linarith)) (by linarith)) (by linarith)

theorem midpoint_test {t : ℝ} (ht : 0 < t) (hs : t ≤ 1/16) :
    squareWeight t 1 0 < squareWeight t 0 1 := by
  have h₁ : squareWeight t 1 0 ≤ 1-t := by
    have le : ∀ u v : ℝ, 0 ≤ u → v ≤ 1 → u*v ≤ u :=
      fun u v hu hv => mul_le_of_le_one_right hu hv
    have h : 0 ≤ 1-t := by linarith
    have j : 0 ≤ 1-4*t := by linarith
    have k : 0 ≤ 1-9*t := by linarith
    simp only [squareWeight, zero_div, sub_zero, add_zero, one_pow, mul_one]
    exact (le _ (1-t) (mul_nonneg (mul_nonneg h j) k) (by linarith)).trans
      ((le _ _ (mul_nonneg h j) (by linarith)).trans (le _ _ h (by linarith)))
  apply lt_of_le_of_lt h₁
  unfold squareWeight
  nlinarith [sq_nonneg t]

/-- The four possible reflection tests from the end of Proposition 3.2. -/
theorem four_reflections {N : ℕ} (h : 4 ≤ N) :
    let p := squareWeight (1/(N:ℝ)^2)
    p 1 1 ≠ p (-1) 1 ∧ p 1 1 ≠ p 1 (-1) ∧
    p 1 0 ≠ p 0 1 ∧ p 1 0 ≠ p 0 (-1) := by
  obtain ⟨ht,hs⟩ := scale_bound h
  have a := corner_test ht hs
  have b := midpoint_test ht hs
  dsimp only
  refine ⟨?_, a.ne, b.ne, ?_⟩
  · convert a.ne using 1
    unfold squareWeight
    ring
  · convert b.ne using 1
    unfold squareWeight
    ring

/-- Per-factor cancellation in (3.4). R is the product of the other
three factors, u = x + τᵢ y, and c = aᵢ²/N². -/
theorem cancel_term (c w u R : ℝ) (hc : c ≠ 0) :
    -2 * (-(w/(2*c)) * R) = (w/c)*((1-c*u^2)*R) + w*u^2*R := by
  field_simp
  ring

theorem quadratic_part (x y : ℝ) :
    (x-y/4)^2 + 4*x^2 + 9*x^2 + (x+y/2)^2 =
      15*x^2 + x*y/2 + 5*y^2/16 := by ring

/-- The two coefficients of the Hessian pairing in (3.9). -/
theorem kernel_sign {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    0 ≤ x^2*(1-x^2)/2 ∧ (x^2*(1-x^2)/2 = 0 ↔ x = 0) ∧
    0 < 1-y^2-19/1536*(1-y^2)^2 := by
  obtain ⟨hx₁,hx₂⟩ := abs_lt.mp hx
  obtain ⟨hy₁,hy₂⟩ := abs_lt.mp hy
  have h : 0 < 1-x^2 := by nlinarith
  have k : 0 < 1-y^2 := by nlinarith
  refine ⟨by positivity, ?_, ?_⟩
  · constructor
    · intro he
      by_contra hne
      exact (ne_of_gt (by positivity : 0 < x^2*(1-x^2)/2)) he
    · rintro rfl
      norm_num
  · nlinarith [mul_pos k (show 0 < 1-19/1536*(1-y^2) by nlinarith [sq_nonneg y])]

/-!
# The irrational crease (Sections 3.1 and 3.4)

The geometric input is isolated in 'SmallPairErrors'.  In particular, the
lattice slopes are NOT assumed integral.  All estimates are over the reals.
-/

def slope (N : ℕ) : ℝ := (N - Real.sqrt ((N : ℝ)^2 - 4)) / 2
def conjugateSlope (N : ℕ) : ℝ := (N + Real.sqrt ((N : ℝ)^2 - 4)) / 2

theorem nonsquare {N : ℕ} (h : 3 ≤ N) : ¬ IsSquare (N ^ 2 - 4) := by
  rintro ⟨k, hk⟩
  have h4 : 4 ≤ N ^ 2 := by nlinarith
  have he : N ^ 2 = k*k + 4 := by omega
  by_cases hkn : k < N
  · have h1 : k + 1 ≤ N := by omega
    have h2 : k*k ≤ (N-1)*(N-1) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : N-1+1 = N := by omega
    nlinarith [congrArg (fun a : ℕ => a*a) h3]
  · nlinarith [Nat.mul_le_mul (le_of_not_gt hkn) (le_of_not_gt hkn)]

theorem slope_irrational {N : ℕ} (h : 3 ≤ N) : Irrational (slope N) := by
  have hs := irrational_sqrt_natCast_iff.mpr (nonsquare h)
  rw [Nat.cast_sub (show 4 ≤ N ^ 2 by nlinarith), Nat.cast_pow] at hs
  simpa [slope] using (hs.natCast_sub N).div_natCast (m := 2) (by decide)

theorem slope_bounds {N : ℕ} (h : 3 ≤ N) :
    0 < slope N ∧ slope N < 1 ∧ 1 < conjugateSlope N ∧
    slope N * conjugateSlope N = 1 ∧ (slope N)^2 - N * slope N + 1 = 0 := by
  have hN : (3:ℝ) ≤ N := by exact_mod_cast h
  have e := Real.sq_sqrt (show 0 ≤ (N:ℝ)^2 - 4 by nlinarith)
  have hn := Real.sqrt_nonneg ((N:ℝ)^2 - 4)
  have hl : (N:ℝ) - 2 < Real.sqrt ((N:ℝ)^2 - 4) := by
    by_contra! he
    nlinarith [mul_self_le_mul_self hn he]
  have hu : Real.sqrt ((N:ℝ)^2 - 4) < N := by
    by_contra! he
    nlinarith [mul_self_le_mul_self (show (0:ℝ) ≤ N by positivity) he]
  unfold slope conjugateSlope
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩ <;> nlinarith

/-- Rounding defect at an unrounded filtration value. -/
def gap (x : ℝ) : ℝ := (⌈x⌉ : ℝ) - x

theorem gap_nonneg (x : ℝ) : 0 ≤ gap x := sub_nonneg.mpr (Int.le_ceil x)

/-- (3.26) for a nonempty finite block of integer entries. -/
theorem block_rounding {ι : Type*} (B : Finset ι) (hB : B.Nonempty)
    (e : ι → ℤ) (x : ℝ) (h : ∀ i ∈ B, x ≤ (e i : ℝ)) :
    gap x ≤ (∑ i ∈ B, (e i : ℝ)) / B.card - x := by
  have hpos : (0:ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  unfold gap
  refine sub_le_sub ?_ le_rfl
  apply (le_div_iff₀ hpos).mpr
  have hh := Finset.sum_le_sum (s := B) (f := fun _ => (⌈x⌉ : ℝ))
    (g := fun i => (e i : ℝ)) (fun i hi => Int.cast_le.mpr (Int.ceil_le.mpr (h i hi)))
  simpa [mul_comm] using hh

/-- For arbitrarily small average error there is a nonempty finite family
of neighbouring pairs.  The endpoints have ideal values x and x + b.
The supplied costs can be the two mean-entry errors from (3.26). -/
def SmallPairErrors (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (I : Finset ℕ) (x cost : ℕ → ℝ),
    I.Nonempty ∧ (∀ i ∈ I, gap (x i) + gap (x i + b) ≤ cost i) ∧
    (∑ i ∈ I, cost i) < (I.card : ℝ) * ε

/-- Positive separation from the two consecutive integers bracketing b. -/
theorem integral_of_small_pairs {b : ℝ} (h : SmallPairErrors b) :
    ∃ k : ℤ, b = k := by
  by_contra hn
  have hf : (⌊b⌋ : ℝ) < b :=
    lt_of_le_of_ne (Int.floor_le b) (fun he => hn ⟨⌊b⌋, he.symm⟩)
  let ε := min (b - (⌊b⌋ : ℝ)) ((⌊b⌋ : ℝ) + 1 - b)
  have he : 0 < ε := lt_min (sub_pos.mpr hf) (sub_pos.mpr (Int.lt_floor_add_one b))
  obtain ⟨I, x, cost, _, hc, hsum⟩ := h ε he
  have hl : ∀ i ∈ I, ε ≤ cost i := by
    intro i hi
    apply le_trans _ (hc i hi)
    have h₁ := Int.le_ceil (x i)
    have h₂ := Int.le_ceil (x i + b)
    unfold gap
    rcases le_or_gt (⌈x i + b⌉ - ⌈x i⌉) ⌊b⌋ with hle | hgt
    · have hcast : (⌈x i + b⌉ : ℝ) - (⌈x i⌉ : ℝ) ≤ (⌊b⌋ : ℝ) := by exact_mod_cast hle
      exact le_trans (min_le_left _ _) (by linarith)
    · have hcast : (⌊b⌋ : ℝ) + 1 ≤ (⌈x i + b⌉ : ℝ) - (⌈x i⌉ : ℝ) := by
        exact_mod_cast (show ⌊b⌋ + 1 ≤ ⌈x i + b⌉ - ⌈x i⌉ by omega)
      exact le_trans (min_le_right _ _) (by linarith)
  exact (not_lt_of_ge (by simpa using Finset.sum_le_sum hl)) hsum

/-- The two changes in lattice gradients of κ(x-λy)₊ are κ and -2λκ. -/
theorem no_jump {l k : ℝ} (hi : Irrational l) {b c : ℤ}
    (hb : k = (b : ℝ)) (hc : -2*l*k = (c : ℝ)) : k = 0 := by
  by_contra hk
  apply hi.ne_rational (-c) (2*b)
  push_cast
  rw [eq_div_iff (by rw [← hb]; exact mul_ne_zero (by norm_num) hk)]
  rw [← hb]
  linarith

/-- Lemma 3.6, after the two affine regions and the mean error estimates
have been obtained.  No arithmetic assumption on the four slopes is needed. -/
theorem crease_rigidity {N : ℕ} (hN : 3 ≤ N) {b c k : ℝ}
    (h₁ : SmallPairErrors b) (h₂ : SmallPairErrors c)
    (h₃ : SmallPairErrors (b+k)) (h₄ : SmallPairErrors (c-2*slope N*k)) :
    k = 0 ∧ (∃ i : ℤ, b = i) ∧ (∃ j : ℤ, c = j) := by
  obtain ⟨u, hu⟩ := integral_of_small_pairs h₁
  obtain ⟨v, hv⟩ := integral_of_small_pairs h₂
  obtain ⟨w, hw⟩ := integral_of_small_pairs h₃
  obtain ⟨z, hz⟩ := integral_of_small_pairs h₄
  refine ⟨no_jump (slope_irrational hN) (b := w-u) (c := z-v) ?_ ?_, ⟨u, hu⟩, ⟨v, hv⟩⟩
  · push_cast; linarith
  · push_cast; linarith

/-!
# From the total error (3.21) to lattice slopes, and the comparison in (3.27).

Grid vertices are pairs of indices.  Blocks and edges have finite labels.
The sets need not be rectangular.  Each vertex is used at most once in
each role (left or right endpoint).
-/

abbrev Vertex := ℕ × ℕ

structure GridData where
  degree : ℕ
  vertices : Finset Vertex
  block : Vertex → Finset ℕ
  entry : Vertex → ℕ → ℤ
  ideal : Vertex → ℝ
  nonempty : ∀ p ∈ vertices, (block p).Nonempty
  lower : ∀ p ∈ vertices, ∀ i ∈ block p, ideal p ≤ (entry p i : ℝ)

def GridData.error (D : GridData) (p : Vertex) : ℝ :=
  |(∑ i ∈ D.block p, (D.entry p i : ℝ)) / (D.block p).card - D.ideal p|

theorem gap_le_error (D : GridData) (p : Vertex) (h : p ∈ D.vertices) :
    gap (D.ideal p) ≤ D.error p :=
  (block_rounding (D.block p) (D.nonempty p h) (D.entry p) (D.ideal p) (D.lower p h)).trans
    (le_abs_self _)

theorem sum_endpoint (D : GridData) (I : Finset ℕ) (f : ℕ → Vertex)
    (hi : Set.InjOn f I) (hf : ∀ i ∈ I, f i ∈ D.vertices) :
    ∑ i ∈ I, D.error (f i) ≤ ∑ p ∈ D.vertices, D.error p := by
  rw [← Finset.sum_image hi]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hp
    exact hf i hi'
  · intro p _ _
    exact abs_nonneg _

/-- The ε-form of the total error estimate together with a lower bound
on the number of pairs in one direction in a fixed affine region. -/
def GridEstimate (b : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η →
    ∃ (D : GridData) (I : Finset ℕ) (L R : ℕ → Vertex),
      0 < D.degree ∧
      (∑ p ∈ D.vertices, D.error p) < η * (D.degree:ℝ)^2 ∧
      c * (D.degree:ℝ)^2 ≤ I.card ∧
      Set.InjOn L I ∧ Set.InjOn R I ∧
      ∀ i ∈ I, L i ∈ D.vertices ∧ R i ∈ D.vertices ∧ D.ideal (R i) = D.ideal (L i) + b

theorem pairs_of_grid {b : ℝ} (h : GridEstimate b) : SmallPairErrors b := by
  obtain ⟨c, hc, H⟩ := h
  intro ε hε
  obtain ⟨D,I,L,R,hm,hs,hcI,hL,hR,hpairs⟩ := H (c*ε/2) (by positivity)
  have h₁ := sum_endpoint D I L hL (fun i hi => (hpairs i hi).1)
  have h₂ := sum_endpoint D I R hR (fun i hi => (hpairs i hi).2.1)
  refine ⟨I, fun i => D.ideal (L i), fun i => D.error (L i) + D.error (R i), ?_, ?_, ?_⟩
  · apply Finset.card_pos.mp
    have hh : (0:ℝ) < I.card := lt_of_lt_of_le (by positivity) hcI
    exact_mod_cast hh
  · intro i hi
    obtain ⟨hl,hr,he⟩ := hpairs i hi
    rw [← he]
    exact add_le_add (gap_le_error D _ hl) (gap_le_error D _ hr)
  · rw [Finset.sum_add_distrib]
    linarith only [h₁,h₂,hs,mul_le_mul_of_nonneg_right hcI hε.le]

def affineEntry (m a b c j k : ℝ) : ℝ := m*a + b*j + c*k

theorem lattice_steps (m a b c j k : ℝ) :
    affineEntry m a b c (j+1) k = affineEntry m a b c j k + b ∧
    affineEntry m a b c j (k+1) = affineEntry m a b c j k + c := by
  unfold affineEntry
  constructor <;> ring

/-- The unrounded increment of the hinge on its positive side. -/
theorem hinge_steps (m j k l r : ℝ) (hm : 0 < m) :
    m*r*((j/m-1) - l*(2*k/m-1)) = affineEntry m (r*(l-1)) r (-2*l*r) j k := by
  unfold affineEntry
  field_simp
  ring

/-- Conditional arithmetic conclusion of Lemma 3.6 from the block data. -/
theorem rigidity_from_grids {N : ℕ} (hN : 3 ≤ N) {b c k : ℝ}
    (hb : GridEstimate b) (hc : GridEstimate c)
    (hb' : GridEstimate (b+k)) (hc' : GridEstimate (c-2*slope N*k)) :
    k = 0 ∧ (∃ i : ℤ, b = i) ∧ (∃ j : ℤ, c = j) :=
  crease_rigidity hN (pairs_of_grid hb) (pairs_of_grid hc)
    (pairs_of_grid hb') (pairs_of_grid hc')

/-- Removing the ceiling by testing powers in Step 3 of Proposition 3.7. -/
theorem remove_ceiling {x y : ℝ}
    (h : ∀ r : ℕ, 0 < r → (r:ℝ)*y ≤ (⌈(r:ℝ)*x⌉:ℝ)) : y ≤ x := by
  by_contra! hlt
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (y-x))
  have hp := sub_pos.mpr hlt
  have hr' : (0:ℝ) < r := lt_trans (by positivity) hr
  have hh := h r (by exact_mod_cast hr')
  linarith [(div_lt_iff₀ hp).mp hr, Int.ceil_lt_add_one ((r:ℝ)*x)]

/-- Step 4. Normalize divisor coefficients by fibre multiplicity,
and orders by degree and multiplicity.  'compare' expresses domination
by a maximum.  'peak' says that after an arbitrarily small perturbation
a section attains that maximum at the prescribed prime. -/
theorem effective_difference {Prime Section : Type*}
    (d d₀ : Prime → ℝ) (v : Section → Prime → ℝ)
    (compare : ∀ s E, ∃ F, v s E - d₀ E ≤ v s F - d F)
    (peak : ∀ E, ∀ ε : ℝ, 0 < ε → ∃ (a : Prime → ℝ) (s : Section),
      (∀ F, |a F - d F| < ε) ∧ (∀ F, v s F - a F ≤ v s E - a E)) :
    ∀ E, d E ≤ d₀ E := by
  intro E
  by_contra! h
  obtain ⟨a,s,ha,hmax⟩ := peak E ((d E - d₀ E)/2) (by linarith)
  obtain ⟨F,hF⟩ := compare s E
  linarith [(abs_lt.mp (ha E)).1, (abs_lt.mp (ha F)).2, hmax F]

/-!
# Rational twists and failure of uniformity (§3.6)

The square carries an arbitrary centred probability measure of full support.
The input F is the normalized Futaki profile, assumed continuous at its zero.
This module proves the analytic obstruction, not the cscK necessity theorem.
-/
open MeasureTheory

abbrev Side := Set.Icc (-1 : ℝ) 1
abbrev Square := Side × Side

def origin : Square := (⟨0, by constructor <;> norm_num⟩, ⟨0, by constructor <;> norm_num⟩)
def witness : Square := (⟨1, by constructor <;> norm_num⟩, ⟨0, by constructor <;> norm_num⟩)

def hinge (s : ℝ) (p : Square) : ℝ := max (p.1.val - s*p.2.val) 0
def twist (s : ℝ) (q : ℚ × ℚ) (p : Square) : ℝ :=
  hinge s p + (q.1:ℝ)*p.1.val + (q.2:ℝ)*p.2.val

theorem continuous_hinge (s : ℝ) : Continuous (hinge s) := by
  unfold hinge
  fun_prop

theorem continuous_twist (s : ℝ) (q : ℚ × ℚ) : Continuous (twist s q) := by
  unfold twist hinge
  fun_prop

variable (μ : Measure Square) [IsProbabilityMeasure μ]

def Centred : Prop :=
    (∫ p : Square, p.1.val ∂μ) = 0 ∧ (∫ p : Square, p.2.val ∂μ) = 0

def cost (s : ℝ) (q : ℚ × ℚ) : ℝ :=
  (∫ p, twist s q p ∂μ) - ⨅ p, twist s q p

def reducedJ (s : ℝ) : ℝ := ⨅ q, cost μ s q

private theorem integrable_square {g : Square → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

theorem mean_twist (hμ : Centred μ) (s : ℝ) (q : ℚ × ℚ) :
    (∫ p, twist s q p ∂μ) = ∫ p, hinge s p ∂μ := by
  have h := integrable_square μ (continuous_hinge s)
  have h₁ : Integrable (fun p : Square => (q.1:ℝ)*p.1.val) μ :=
    integrable_square μ (by fun_prop)
  have h₂ : Integrable (fun p : Square => (q.2:ℝ)*p.2.val) μ :=
    integrable_square μ (by fun_prop)
  have h₃ : Integrable (fun p => hinge s p + (q.1:ℝ)*p.1.val) μ := h.add h₁
  unfold twist
  rw [integral_add h₃ h₂, integral_add h h₁, integral_const_mul, integral_const_mul,
    hμ.1, hμ.2]
  ring

/-- The infimum in (3.30) is attained at the zero twist. -/
theorem reducedJ_eq (hμ : Centred μ) (s : ℝ) :
    reducedJ μ s = ∫ p, hinge s p ∂μ := by
  have lo : ∀ q, (∫ p, hinge s p ∂μ) ≤ cost μ s q := by
    intro q
    have hm := ciInf_le (isCompact_range (continuous_twist s q)).bddBelow origin
    have hz : twist s q origin = 0 := by simp [twist, origin, hinge]
    unfold cost
    rw [mean_twist μ hμ]
    rw [hz] at hm
    linarith
  unfold reducedJ
  apply le_antisymm
  · refine (ciInf_le (show BddBelow (Set.range (cost μ s)) from
      ⟨_, Set.forall_mem_range.mpr lo⟩) (0,0)).trans ?_
    unfold cost
    rw [mean_twist μ hμ]
    have : Nonempty Square := ⟨origin⟩
    apply sub_le_self
    apply le_ciInf
    intro p
    simp [twist, hinge]
  · exact le_ciInf lo

/-- On |s| ≤ 1, max(x-|y|,0) is a common lower bound with positive integral. -/
theorem uniform_lower [Measure.IsOpenPosMeasure μ] (hμ : Centred μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, |s| ≤ 1 → c ≤ reducedJ μ s := by
  let g : Square → ℝ := fun p => max (p.1.val - |p.2.val|) 0
  have hg : Continuous g := by unfold g; fun_prop
  have hi := integrable_square μ hg
  refine ⟨∫ p, g p ∂μ, ?_, ?_⟩
  · exact integral_pos_of_integrable_nonneg_ne_zero (x := witness) hg hi
      (fun _ => le_max_right _ _) (by norm_num [g, witness])
  · intro s hs
    rw [reducedJ_eq μ hμ]
    apply integral_mono hi (integrable_square μ (continuous_hinge s))
    intro p
    have hl : s*p.2.val ≤ |p.2.val| := calc
      _ ≤ |s*p.2.val| := le_abs_self _
      _ = |s| * |p.2.val| := abs_mul _ _
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) hs
    exact max_le_max (sub_le_sub_left hl _) le_rfl

/-- No positive stability constant works on all rational slopes in (0,1).
For the paper take F = the polynomial in (3.6) divided by the mass of p,
and use (3.29) and (3.30) to interpret the two sides. -/
theorem failure_of_uniformity [Measure.IsOpenPosMeasure μ] (hμ : Centred μ)
    {N : ℕ} (hN : 3 ≤ N) (F : ℝ → ℝ) (hF : ContinuousAt F (slope N))
    (hz : F (slope N) = 0) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℚ, 0 < (q:ℝ) → (q:ℝ) < 1 →
      δ * reducedJ μ q ≤ F q := by
  rintro ⟨δ, hδ, hh⟩
  obtain ⟨c,hc,hl⟩ := uniform_lower μ hμ
  obtain ⟨h₁,h₂,_⟩ := slope_bounds hN
  obtain ⟨r,hr,hd⟩ := Metric.continuousAt_iff.mp hF (δ*c) (mul_pos hδ hc)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min h₂ (lt_add_of_pos_right (slope N) hr))
  obtain ⟨hq1,hqr⟩ := lt_min_iff.mp hq'
  have he : dist (q:ℝ) (slope N) < r := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
    linarith
  have hu := hd he
  rw [hz, Real.dist_eq, sub_zero] at hu
  have hq0 := h₁.trans hq
  have hm := hl q (by rw [abs_of_pos hq0]; exact hq1.le)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hm hδ.le).trans (hh q hq0 hq1)))
    ((le_abs_self _).trans_lt hu)

end RealK
