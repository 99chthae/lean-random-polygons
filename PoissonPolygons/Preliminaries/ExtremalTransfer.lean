module
public import PoissonPolygons.Preliminaries.ExtremalFixed
public import PoissonPolygons.Preliminaries.ExtremalBounds
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section
open Pardon

theorem extremal_transfer (h9 : Section9Full.{0}) (h14 : Equation14.{0})
    (hs : Equation14Sharp.{0}) {c C H : ℝ} (hc : 0 < c) (hC : 0 < C) (hH : 0 < H) :
    ∃ a A b B v : ℝ, 0 < a ∧ 0 < A ∧ 0 < b ∧ 0 < B ∧ 2 ≤ v ∧
    ∀ r : ℝ, v ≤ r → ∀ P Q : ∀ K : Body, Measure K.States,
    (∀ K : Body, K.V = 1 → IsProbabilityMeasure (P K) ∧
      IsPoisson (P K) K.counting (ENNReal.ofReal r • volume.restrict K.carrier)) →
    (∀ K : Body, K.V = 1 →
      let ν := ∫ s, K.vertices s ∂P K
      let z := ∫ s, K.vertices s ∂Q K
      z ∈ Icc (ν/H) (H*ν) ∧ K.vertexError (Q K) ∈ Icc (c/√z) (C/√z)) →
    sInf (vertexRange Q) ∈ Icc (a/r^(1/6:ℝ)) (A/r^(1/6:ℝ)) ∧
    sSup (vertexRange Q) ∈ Icc (b/√(log r)) (B/√(log r)) := by
  obtain ⟨S,hS,hS'⟩ := curved_exists
  obtain ⟨T,hT,hT'⟩ := polygonal_exists
  obtain ⟨d,_,u,hd,_,_,U⟩ := shape_moments h9 h14 hs S
  obtain ⟨_,D,w,_,hD,_,W⟩ := shape_moments h9 h14 hs T
  obtain ⟨L,v,hL,hv,G⟩ := poisson_moments h9 h14
  have hl : 0 < L := by linarith
  refine ⟨c/√(H*L),C/√(d/H),c/√(H*D),C/√(1/L/H),max v (max u w),by positivity,
    by positivity,by positivity,by positivity,hv.trans (le_max_left _ _),?_⟩
  intro r hr P Q hp hq
  obtain ⟨hv',hh⟩ := max_le_iff.mp hr
  obtain ⟨hu,hw⟩ := max_le_iff.mp hh
  have hr' : 1 < r := by linarith
  have hr'' := zero_lt_one.trans hr'
  apply vertex_extrema hr' hc hC (a:=1/L/H) (A:=H*L) (b:=d/H) (B:=H*D)
    (by positivity) (by positivity) (by positivity) (by positivity) Q (fun K => ∫ s, K.vertices s ∂Q K)
  · intro K hK
    obtain ⟨hI,hp'⟩ := hp K hK
    haveI := hI
    obtain ⟨_,h₁,h₂,_⟩ := G K hK r hv' _ hp'
    obtain ⟨hz,he⟩ := hq K hK
    refine ⟨⟨?_,?_⟩,he⟩
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
      exact (div_le_div_of_nonneg_right h₁ hH.le).trans hz.1
    rw [mul_assoc]
    exact hz.2.trans (mul_le_mul_of_nonneg_left h₂ hH.le)
  · obtain ⟨hI,hp'⟩ := hp S hS
    haveI := hI
    have h := (U r hr'' (by rw [hS,mul_one];exact hu) (P S) hp').1 hS'
    rw [hS,mul_one] at h
    refine ⟨S,hS,?_⟩
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right h hH.le).trans (hq S hS).1.1
  obtain ⟨hI,hp'⟩ := hp T hT
  haveI := hI
  have h := (W r hr'' (by rw [hT,mul_one];exact hw) (P T) hp').2 hT'
  rw [hT,mul_one] at h
  refine ⟨T,hT,?_⟩
  rw [mul_assoc]
  exact (hq T hT).1.2.trans (mul_le_mul_of_nonneg_left h hH.le)

end
end PoissonPolygons.Body
