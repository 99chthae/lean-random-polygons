module
public import PardonAudit.ExampleBody
open MeasureTheory Real Set
open scoped ENNReal symmDiff RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Pardon.Sweep.Example
@[expose] public section
open Body

theorem center_bound {c : Plane}
    (hs : ∀ x ∈ body.carrier, c + c - x ∈ body.carrier)
    (u : Plane) (hu : ‖u‖ = 1) (ha : ⟪u,apex⟫ ≤ radius) :
    ⟪u,c⟫ ≤ 0 := by
  have hx : -(radius • u) ∈ disk.carrier := by
    simp [disk,Metric.mem_closedBall,norm_smul,hu,Real.norm_eq_abs,abs_of_pos radius_pos]
  have h := bound u (by rwa [hu,one_mul]) _ (hs _ (incl hx))
  rw [inner_sub_right,inner_add_right,inner_neg_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hu] at h
  linarith

theorem nonsymmetric : ¬ ∃ c : Plane, ∀ x ∈ body.carrier, c + c - x ∈ body.carrier := by
  rintro ⟨c,hc⟩
  have diag (x y : ℝ) (hx : x = 3/5 ∨ x = -3/5) (hy : y = 4/5 ∨ y = -4/5) :
      c 0 * x + c 1 * y ≤ 0 := by
    have hu : ‖(!₂[x,y] : Plane)‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [norm_sq]
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num
    have ha : ⟪(!₂[x,y] : Plane),apex⟫ ≤ radius := by
      simp [apex,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
      rcases hx with rfl|rfl <;> linarith [radius_pos]
    have h := center_bound hc _ hu ha
    simpa [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,mul_comm] using h
  have u := diag _ _ (Or.inl rfl) (Or.inl rfl)
  have v := diag _ _ (Or.inl rfl) (Or.inr rfl)
  have w := diag _ _ (Or.inr rfl) (Or.inl rfl)
  have z := diag _ _ (Or.inr rfl) (Or.inr rfl)
  have he : c = 0 := by ext i; fin_cases i <;> simp <;> linarith
  subst c
  have hp := hc _ apex_mem
  simp only [zero_add,zero_sub] at hp
  have h := bound (-apex) (by
    rw [inner_neg_left,real_inner_self_eq_norm_sq]
    exact (neg_nonpos.mpr (sq_nonneg _)).trans (mul_nonneg (norm_nonneg _) radius_pos.le)) _ hp
  rw [real_inner_self_eq_norm_sq,norm_neg] at h
  apply apex_out
  change apex ∈ Metric.closedBall (0 : Plane) radius
  rw [Metric.mem_closedBall,dist_zero_right]
  nlinarith [radius_pos]

end
end PoissonPolygons.Pardon.Sweep.Example
