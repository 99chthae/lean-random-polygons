module
public import PoissonPolygons.Preliminaries.WassJoint
public import PoissonPolygons.Preliminaries.Main
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section

theorem poisson_joint_unit (h9 : Pardon.Section9Full.{0})
    (hTY : TY.Theorem21Remark22.{0,0,0,0}) :
    ∃ B : ℝ, ∃ l : ℕ, ∀ n : ℕ, l ≤ n → ∀ K : Body, K.V = 1 →
      ∀ (P : Measure K.States) [IsProbabilityMeasure P],
      IsPoisson P K.counting (ENNReal.ofReal n • volume.restrict K.carrier) →
      ∀ F, F = K.vertices ∨ F = (fun s => (n:ℝ) * K.areaMissed s) →
        let ν := ∫ s, K.vertices s ∂P
        normalDistance P (standardized P F) ≤ B/√ν ∧
        TY.wasserstein P (standardized P F) ≤ ENNReal.ofReal (B/√ν) := by
  have H : Pardon.Section9.{0} := by
    obtain ⟨c,C,v,hc,hC,hv,G⟩ := h9
    refine ⟨c,C,v,hc,hC,hv,?_⟩
    intro S hs hs' Ω _ P _ η hp X hx
    obtain ⟨he,ha⟩ := G S hs hs' Ω P η hp X hx
    exact ⟨he,ha.1⟩
  obtain ⟨A,u,_,hu,G⟩ := uniform_berry_esseen H hTY
  obtain ⟨B,v,_,_,J⟩ := uniform_wasserstein H (TY.Wasserstein21Remark22.of_joint hTY)
  obtain ⟨l,hl⟩ := exists_nat_gt (max u v)
  refine ⟨max A B,l,?_⟩
  intro n hn K hV P _ hp F hF
  obtain ⟨ha,hb⟩ := max_le_iff.mp (hl.le.trans (Nat.cast_le.mpr hn))
  have hr := hu.trans_le ha
  have h : ∃ X, (X = K.vertices ∨ X = K.areaMissed) ∧ standardized P F = standardized P X := by
    rcases hF with rfl|rfl
    · exact ⟨_,Or.inl rfl,rfl⟩
    refine ⟨_,Or.inr rfl,?_⟩
    funext s
    unfold standardized centered
    rw [integral_const_mul,variance_const_mul,← mul_sub,sqrt_mul (sq_nonneg _),sqrt_sq hr.le,
      mul_div_mul_left _ _ hr.ne']
  obtain ⟨X,hX,e⟩ := h
  have hk := (G K n hr (by rw [hV,mul_one];exact ha) P hp X hX).2
  have hw := (J K n hr (by rw [hV,mul_one];exact hb) P hp X hX).2
  rw [e]
  exact ⟨hk.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)),
    hw.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (le_max_right _ _) (sqrt_nonneg _)))⟩

end
end PoissonPolygons.Body
