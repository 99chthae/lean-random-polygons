module
public import PoissonPolygons.Preliminaries.WassEstimate
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section

set_option maxHeartbeats 600000 in
theorem unit_wasserstein (h9 : Pardon.Section9.{0})
    (hTY : TY.Wasserstein21Remark22.{0,0,0,0}) :
  ∃ C V₀ : ℝ, 0 < C ∧ 2 ≤ V₀ ∧ ∀ (K : Body), V₀ ≤ K.V →
    ∀ (P : Measure K.States) [IsProbabilityMeasure P], K.IsUnitPoisson P →
    ∀ F : K.States → ℝ, F = K.vertices ∨ F = K.areaMissed →
      0 < variance F P ∧ TY.wasserstein P (standardized P F) ≤
        ENNReal.ofReal (C / √(∫ s, K.vertices s ∂P)) := by
  obtain ⟨ε,M,he,hM,hl⟩ := lemma3_1
  obtain ⟨B,R,hB,hR,hp⟩ := wass_estimate hTY he.1 he.2.le hM
  obtain ⟨c,C,v,hc,hC,_,H9⟩ := h9
  obtain ⟨b,_,hb,_,bounds⟩ := Pardon.adjacent_mass Pardon.equation52
  let D := 3 / (2*b)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(B+R*√(D/c))*√(D*C)/c,max 2 v,by positivity,le_max_left _ _,?_⟩
  intro K hV P _ hP F hF
  obtain ⟨hv,hv'⟩ := max_le_iff.mp hV
  obtain ⟨d⟩ := K.division_exists hv Pardon.equation52
  obtain ⟨hL,hcount⟩ := d.size_without_cutoff hb bounds
  have hstats := H9 K.carrier ⟨K.compact.isBounded,K.convex⟩ hv'
    K.States P Subtype.val hP.polygonProcess
  simp only [Pardon.tangent_total K hv] at hstats
  have hE := (hstats K.vertices (Or.inl rfl)).1
  have hvar := (hstats F hF).2
  have hpos := (mul_pos hc hL).trans_le hvar
  refine ⟨hpos,le_trans ?_ (ENNReal.ofReal_le_ofReal (wass_arithmetic (Nat.cast_nonneg d.m) hL hD hc hC hB hR
    hcount hE hvar))⟩
  have hbound := hl K hv d P hP
  have hsum : ∃ H : Fin d.m → K.States → ℝ, (∀ i, H i = d.N i ∨ H i = d.A i) ∧
      (∀ i, Measurable (H i)) ∧ (∀ i, MemLp (H i) 2 P) ∧ ∑ i, H i = F := by
    rcases hF with rfl|rfl
    · refine ⟨d.N,fun _ => Or.inl rfl,d.N_meas,d.N_sq hP.card_sq,?_⟩
      funext s
      rw [Finset.sum_apply]
      exact (d.decompose s).1
    · refine ⟨d.A,fun _ => Or.inr rfl,d.A_meas,d.A_sq P,?_⟩
      funext s
      rw [Finset.sum_apply]
      exact (d.decompose s).2
  obtain ⟨H,hH,hm,hi,rfl⟩ := hsum
  obtain ⟨h₁,h₂⟩ := hbound H hH
  exact hp K hv d P H hP hm hi h₁ h₂ hpos

end
end PoissonPolygons.Body
