module
public import PoissonPolygons.Preliminaries.MainScaling
public import PardonAudit.Sweep

open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section
open Pardon

/-- Uniform two-sided estimates in (4.1), in the body of area n. -/
theorem poisson_moments_unit (h9 : Section9Full.{0}) (h14 : Equation14.{0}) :
    ∃ H n₀ : ℝ, 1 ≤ H ∧ 2 ≤ n₀ ∧ ∀ (T : Body), n₀ ≤ T.V →
    ∀ (P : Measure T.States) [IsProbabilityMeasure P], T.IsUnitPoisson P →
    let ν := ∫ s, T.vertices s ∂P
    1 ≤ ν ∧ log T.V / H ≤ ν ∧ ν ≤ H * T.V^(1/3:ℝ) ∧
    ∀ F, F = T.vertices ∨ F = T.areaMissed →
    (∫ s, F s ∂P) ∈ Icc (ν/H) (H*ν) ∧ variance F P ∈ Icc (ν/H) (H*ν) := by
  obtain ⟨c,C,v,hc,hC,hv,G⟩ := pardon_comparison h9 h14
  obtain ⟨a,A,w,ha,hA,_,J⟩ := h14
  let H := max 1 (max (C/c) (max (C/c*A) (C/c/a)))
  have hb : 1 ≤ H := le_max_left _ _
  have hh : 0 < H := by linarith
  have hm : max (C/c) (max (C/c*A) (C/c/a)) ≤ H := le_max_right _ _
  obtain ⟨hr,ht⟩ := max_le_iff.mp hm
  obtain ⟨hs,hd⟩ := max_le_iff.mp ht
  refine ⟨H,max v (max w (exp H)),hb,hv.trans (le_max_left _ _),?_⟩
  intro T hn P _ hp
  obtain ⟨hn₁,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn'
  let hV := hv.trans hn₁
  let L := T.L hV
  let ν := ∫ s, T.vertices s ∂P
  let E := ∫ s, T.areaMissed s ∂P
  obtain ⟨hL,hg⟩ := G T hV hn₁ P hp
  have hnν : ν ∈ Icc (c*L) (C*L) := (hg _ (Or.inl rfl)).1
  have hE : E ∈ Icc (c*L) (C*L) := (hg _ (Or.inr rfl)).1
  have hEA : E ∈ Icc (a * log T.V) (A * T.V^(1/3:ℝ)) :=
    J _ ⟨T.compact.isBounded,T.convex⟩ hn₂ T.States P Subtype.val hp.polygonProcess
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hν := (mul_pos hc hLp).trans_le hnν.1
  have hY {x y : ℝ} (hx : x ∈ Icc (c*L) (C*L)) (hy : y ∈ Icc (c*L) (C*L)) :
      x ≤ (C/c)*y := by
    refine hx.2.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hy.1 (by positivity)))
    field_simp
  have hratio {x : ℝ} (hx : x ∈ Icc (c*L) (C*L)) : x ∈ Icc (ν/H) (H*ν) := by
    refine ⟨(div_le_iff₀ hh).mpr ?_, (hY hx hnν).trans (mul_le_mul_of_nonneg_right hr hν.le)⟩
    rw [mul_comm]
    exact (hY hnν hx).trans (mul_le_mul_of_nonneg_right hr ((mul_pos hc hLp).le.trans hx.1))
  have hl : log T.V / H ≤ ν := by
    rw [div_le_iff₀ hh,mul_comm]
    have he := hEA.1.trans (hY hE hnν)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hd hν.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ ha,mul_comm (log T.V)]
    exact he
  refine ⟨((le_div_iff₀ hh).mpr ?_).trans hl, hl, (hY hnν hE).trans ?_,fun F hF =>
    ⟨hratio (hg F hF).1,hratio (hg F hF).2⟩⟩
  · rw [one_mul]; exact (le_log_iff_exp_le T.V_pos).mpr hn₃
  · exact (mul_le_mul_of_nonneg_left hEA.2 (by positivity)).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs (rpow_nonneg T.V_pos.le _))

end
end PoissonPolygons.Body
