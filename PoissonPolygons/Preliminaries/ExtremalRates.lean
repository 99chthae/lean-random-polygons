module
public import PoissonPolygons.Preliminaries.ExtremalTransfer
public import PoissonPolygons.Preliminaries.IntroOptimal
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal
noncomputable section
namespace PoissonPolygons.Body
public section
open Pardon

/-- Two extremal orders for the Poisson law on area-one bodies. -/
theorem poisson_extrema (h9 : Section9Full.{0}) (h14 : Equation14.{0})
    (hs : Equation14Sharp.{0}) (hTY : TY.Theorem21Remark22.{0,0,0,0}) :
    ∃ a A b B v : ℝ, 0 < a ∧ 0 < A ∧ 0 < b ∧ 0 < B ∧ 2 ≤ v ∧ ∀ r : ℝ, v ≤ r →
    let D := vertexRange fun K => K.poiMix (volume.restrict K.carrier) r.toNNReal
    sInf D ∈ Icc (a/r^(1/6:ℝ)) (A/r^(1/6:ℝ)) ∧
    sSup D ∈ Icc (b/√(log r)) (B/√(log r)) := by
  obtain ⟨c,C,u,hc,hC,_,H⟩ := poisson_optimal h9 h14 hTY
  obtain ⟨a,A,b,B,v,ha,hA,hb,hB,hv,G⟩ := extremal_transfer h9 h14 hs hc hC one_pos
  refine ⟨a,A,b,B,max v u,ha,hA,hb,hB,hv.trans (le_max_left _ _),?_⟩
  intro r hr
  obtain ⟨hr',hu⟩ := max_le_iff.mp hr
  have hr₀ : 0 < r := by linarith
  let P := fun K : Body => K.poiMix (volume.restrict K.carrier) r.toNNReal
  have hp (K : Body) (hK : K.V = 1) : IsPoisson (P K) K.counting
      (ENNReal.ofReal r • volume.restrict K.carrier) := by
    simpa only [Real.coe_toNNReal _ hr₀.le] using K.real_poisson hK r.toNNReal
  have hI (K : Body) (hK : K.V = 1) : IsProbabilityMeasure (P K) := by
    haveI := K.uniform_prob hK
    unfold P
    infer_instance
  apply G r hr' P P (fun K hK => ⟨hI K hK,hp K hK⟩)
  intro K hK
  haveI := hI K hK
  exact ⟨by simp,H K r hr₀ (by rw [hK,mul_one];exact hu) (P K) (hp K hK)⟩

/-- Two extremal orders for the binomial law on area-one bodies. -/
theorem binomial_extrema (h9 : Section9Full.{0}) (h14 : Equation14.{0})
    (hs : Equation14Sharp.{0}) (h12 : Moment2012.{0}) (h39 : Equation39)
    (hTY : TY.Theorem21Remark22.{0,0,0,0}) :
    ∃ (a A b B : ℝ) (m : ℕ), 0 < a ∧ 0 < A ∧ 0 < b ∧ 0 < B ∧ 2 ≤ m ∧
    ∀ n : ℕ, m ≤ n →
    let D := vertexRange fun K => K.binLaw n
    sInf D ∈ Icc (a/(n:ℝ)^(1/6:ℝ)) (A/(n:ℝ)^(1/6:ℝ)) ∧
    sSup D ∈ Icc (b/√(log n)) (B/√(log n)) := by
  obtain ⟨c,C,u,hc,hC,hu,H⟩ := binomial_optimal h9 h14 h12 h39 hTY
  obtain ⟨L,l,hL,_,_,J⟩ := binomial_moments h9 h14 h12 1
  obtain ⟨a,A,b,B,v,ha,hA,hb,hB,_,G⟩ :=
    extremal_transfer h9 h14 hs hc hC (show 0 < 2*L by linarith)
  obtain ⟨k,hk⟩ := exists_nat_gt v
  refine ⟨a,A,b,B,max u (max k l),ha,hA,hb,hB,hu.trans (le_max_left _ _),?_⟩
  intro n hn
  obtain ⟨hn',hn''⟩ := max_le_iff.mp hn
  obtain ⟨hk',hl⟩ := max_le_iff.mp hn''
  apply G n (hk.le.trans (Nat.cast_le.mpr hk')) (fun K => K.poissonLaw n) (fun K => K.binLaw n)
    (fun K hK => ⟨K.poisson_prob hK n,K.poissonLaw_isPoisson hK n⟩)
  intro K hK
  haveI := K.poisson_prob hK n
  obtain ⟨_,_,_,_,hz,_⟩ := J n hl K hK _ (K.poissonLaw_isPoisson hK n)
  have he := H n hn' K
  have heq : K.iidLaw K.uniformDraw n = K.binLaw n := by
    rw [uniformDraw,K.unit_volume hK,inv_one,one_smul];rfl
  dsimp only at he
  rw [heq] at he
  exact ⟨hz,he⟩

end
end PoissonPolygons.Body
