module
public import PoissonPolygons.Preliminaries.Kernel
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! # Kernel estimates for the proof of Proposition 3.3 -/

open MeasureTheory Finset Real
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

variable (K : Body) {m : ℕ} {ε D : ℝ} (α : Fin m → Angle)

theorem weight_cont (ε : ℝ) (θ : Angle) : Continuous (K.weight ε θ) :=
  (continuous_const.mul (depth_continuous θ K)).rexp

theorem weight_nn (ε : ℝ) (θ : Angle) (x : Plane) : 0 ≤ K.weight ε θ x :=
  (exp_pos _).le

theorem weight_le (he : 0 < ε) (θ : Angle) (x : Plane) : K.weight ε θ x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr he.le) (depth_bounds _ K x).1)

theorem q_cont (ε : ℝ) : Continuous (K.q ε α) :=
  continuous_finset_sum _ (fun i _ => K.weight_cont ε (α i))

theorem q_nn (ε : ℝ) (x : Plane) : 0 ≤ K.q ε α x :=
  sum_nonneg fun i _ => K.weight_nn ε (α i) x

theorem q_le_card (he : 0 < ε) (x : Plane) : K.q ε α x ≤ (m : ℝ) := by
  simpa using sum_le_card_nsmul univ (fun i => K.weight ε (α i) x) 1
    (fun i _ => K.weight_le he (α i) x)

theorem B_cont (ε : ℝ) : Continuous (Function.uncurry (K.B ε α)) :=
  continuous_finset_sum univ (f := fun i (p : Plane × Plane) => K.weight ε (α i) p.1 * K.weight ε (α i) p.2) (fun i _ => ((K.weight_cont ε (α i)).comp continuous_fst).mul
    ((K.weight_cont ε (α i)).comp continuous_snd))

theorem B_le_q (he : 0 < ε) (x y : Plane) :
    K.B ε α x y ≤ min (K.q ε α x) (K.q ε α y) := by
  have aux (u v : Plane) : K.B ε α u v ≤ K.q ε α u :=
    sum_le_sum fun i _ => mul_le_of_le_one_right (K.weight_nn ε (α i) u)
      (K.weight_le he (α i) v)
  exact le_min (aux x y) ((K.B_symm _ _ _ _).le.trans (aux y x))

/-- Equation (3.9) (`eq:B-row`), with the exact factor ε⁻¹. -/
theorem B_row (h : K.weightEstimates ε α D) (x : Plane) :
    (∫ y in K.carrier, K.B ε α x y) ≤ ε⁻¹ * K.q ε α x := by
  unfold B q
  rw [integral_finset_sum, mul_sum]
  · refine sum_le_sum fun i _ => ?_
    rw [integral_const_mul, mul_comm ε⁻¹]
    exact mul_le_mul_of_nonneg_left (h.1 i) (K.weight_nn _ _ _)
  · intro i _
    exact ContinuousOn.integrableOn_compact K.compact
      (continuous_const.mul (K.weight_cont ε (α i))).continuousOn

theorem gram_row_eq (ε : ℝ) (i : Fin m) :
    (∫ y in K.carrier, K.weight ε (α i) y * K.q ε α y) = ∑ j, K.gram ε α i j := by
  unfold q gram
  simp only [mul_sum]
  exact integral_finset_sum _ fun j _ => ContinuousOn.integrableOn_compact K.compact
    ((K.weight_cont ε (α i)).mul (K.weight_cont ε (α j))).continuousOn

theorem qB_row (h : K.weightEstimates ε α D) (x : Plane) :
    (∫ y in K.carrier, K.q ε α y * K.B ε α x y) ≤ D * K.q ε α x := by
  have he (y : Plane) : K.q ε α y * K.B ε α x y =
      ∑ i, K.weight ε (α i) x * (K.weight ε (α i) y * K.q ε α y) := by
    unfold B
    rw [mul_comm, sum_mul]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp_rw [he]
  rw [integral_finset_sum]
  · conv_rhs => unfold q; rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [integral_const_mul, gram_row_eq, mul_comm D]
    exact mul_le_mul_of_nonneg_left (h.2.2 i) (K.weight_nn _ _ _)
  · intro i _
    exact ContinuousOn.integrableOn_compact K.compact
      (continuous_const.mul ((K.weight_cont ε (α i)).mul (K.q_cont α ε))).continuousOn

theorem q_square (h : K.weightEstimates ε α D) :
    (∫ x in K.carrier, K.q ε α x ^ 2) ≤ D * (m : ℝ) := by
  have he (x : Plane) : K.q ε α x ^ 2 =
      ∑ i, K.weight ε (α i) x * K.q ε α x := by
    rw [sq, ← sum_mul]
    rfl
  simp_rw [he]
  rw [integral_finset_sum]
  · simp_rw [gram_row_eq]
    simpa [mul_comm] using sum_le_card_nsmul univ (fun i => ∑ j, K.gram ε α i j)
      D (fun i _ => h.2.2 i)
  · intro i _
    exact ContinuousOn.integrableOn_compact K.compact
      ((K.weight_cont ε (α i)).mul (K.q_cont α ε)).continuousOn

end
end PoissonPolygons.Body
