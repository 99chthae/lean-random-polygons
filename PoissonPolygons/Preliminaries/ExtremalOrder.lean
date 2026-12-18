module
public import PoissonPolygons.Preliminaries.ExtremalTransfer
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Pardon

def shapeScale (K : Body) (r q : ℝ) : Prop :=
  (Curved K.carrier ∧ q = r^(1/3:ℝ)) ∨ (Polygonal K.carrier ∧ q = log r)

/-- Convert from total intensity to intensity for an arbitrary fixed shape.
Constants in this step may depend on the shape and its area. -/
theorem shape_order (h9 : Section9Full.{0}) (h14 : Equation14.{0})
    (hs : Equation14Sharp.{0}) (K : Body) :
    ∃ a A v : ℝ, 0 < a ∧ 0 < A ∧ 2 ≤ v ∧ ∀ (r : ℝ), v ≤ r →
    ∀ (P : Measure K.States) [IsProbabilityMeasure P],
    IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier) →
    ∀ q : ℝ, K.shapeScale r q →
    0 < q ∧ (∫ s, K.vertices s ∂P) ∈ Icc (a*q) (A*q) := by
  obtain ⟨c,C,u,hc,hC,_,S⟩ := shape_moments h9 h14 hs K
  obtain ⟨H,v,hH,_,G⟩ := intro_moments h9 h14
  have hh : 0 < H := by linarith
  have hv := K.V_pos
  let d := K.V^(1/3:ℝ)
  have hd : 0 < d := by unfold d;positivity
  let a := min (c*d) (1/2/H)
  let A := max (H*d) (2*C)
  refine ⟨a,A,max 2 (max (max u v/K.V) (exp (2*|log K.V|))),by unfold a;positivity,
    by unfold A;positivity,le_max_left _ _,?_⟩
  intro r hr P _ hp q hq
  obtain ⟨hr₂,h⟩ := max_le_iff.mp hr
  have hr' : 1 < r := by linarith
  have hr₀ := zero_lt_one.trans hr'
  obtain ⟨ht,he⟩ := max_le_iff.mp h
  obtain ⟨hu,hv'⟩ := max_le_iff.mp ((div_le_iff₀ hv).mp ht)
  obtain ⟨_,hl,hg,_⟩ := G K r hr₀ hv' P hp
  obtain ⟨hs₁,hs₂⟩ := S r hr₀ hu P hp
  rcases hq with ⟨hy,rfl⟩|⟨hy,rfl⟩
  · have hs' := hs₁ hy
    rw [mul_rpow hr₀.le hv.le,mul_comm (r ^ _),← mul_assoc] at hg hs'
    exact ⟨by positivity,(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hs',
      hg.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  have hs' := hs₂ hy
  rw [log_mul hr₀.ne' hv.ne'] at hl hs'
  have he' := (le_log_iff_exp_le hr₀).mpr he
  have hl' := log_pos hr'
  refine ⟨hl',(mul_le_mul_of_nonneg_right (min_le_right _ _) hl'.le).trans (le_trans ?_ hl),
    hs'.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hl'.le))⟩
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [neg_le_abs (log K.V)]) hh.le
  rw [mul_comm 2 C,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (log K.V)]) hC.le

/-- Expected vertex and area orders and the Kolmogorov rates in both models. -/
def shapeEstimates (K : Body) (P : Measure K.States) (r q a A b B : ℝ) : Prop :=
  (∫ s, K.vertices s ∂P) ∈ Icc (a*q) (A*q) ∧
  (∫ s, K.areaMissed s ∂P) ∈ Icc (a*q/r) (A*q/r) ∧
  K.vertexError P ∈ Icc (b/√q) (B/√q) ∧
  normalDistance P (standardized P K.areaMissed) ≤ B/√q

theorem shape_combine {K : Body} {P : Measure K.States} {r q ν a A c C H : ℝ}
    (hr : 0 < r) (hq : 0 < q) (ha : 0 < a) (hA : 0 < A)
    (hc : 0 < c) (hC : 0 < C) (hH : 0 < H)
    (hν : ν ∈ Icc (a*q) (A*q))
    (hN : (∫ s, K.vertices s ∂P) ∈ Icc (ν/H) (H*ν))
    (hM : r * (∫ s, K.areaMissed s ∂P) ∈ Icc (ν/H) (H*ν))
    (hL : c/√(∫ s, K.vertices s ∂P) ≤ K.vertexError P)
    (hU : ∀ F, F = K.vertices ∨ F = K.areaMissed →
      normalDistance P (standardized P F) ≤ C/√(∫ s, K.vertices s ∂P)) :
    K.shapeEstimates P r q (a/H) (H*A) (c/√(H*A)) (C/√(a/H)) := by
  have bound {x : ℝ} (h : x ∈ Icc (ν/H) (H*ν)) : x ∈ Icc (a/H*q) (H*A*q) := by
    rw [div_mul_eq_mul_div,mul_assoc]
    exact ⟨(div_le_div_of_nonneg_right hν.1 hH.le).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_left hν.2 hH.le)⟩
  have hz := bound hN
  have hm := bound hM
  have hpos := (mul_pos (div_pos ha hH) hq).trans_le hz.1
  have hu := upper_sqrt_ratio (div_pos ha hH) hq hC hz.1
  rw [mul_comm r] at hm
  exact ⟨hz,⟨(div_le_iff₀ hr).mpr hm.1,(le_div_iff₀ hr).mpr hm.2⟩,
    ⟨(lower_sqrt_ratio (mul_pos hH hA) hpos hc hz.2).trans hL,
      (hU _ (Or.inl rfl)).trans hu⟩,(hU _ (Or.inr rfl)).trans hu⟩

end
end PoissonPolygons.Body
