module
public import PardonAudit.Intersection
public import PoissonPolygons.Preliminaries.Comparison
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Pardon Config

variable (K : Body) (hv : 2 ≤ K.V)


def halfArea : Icc 0 K.V := ⟨1/2, by norm_num, by linarith⟩

/-- A fixed fraction of total angular mass can be charged to disjoint
measurable pieces of caps of area one half. -/
theorem half_packing :
    ∃ D : ℝ, 0 < D ∧ ∀ (T : Body) (hV : 2 ≤ T.V),
    ∃ (n : ℕ) (t : Fin n → Angle) (B : Fin n → Set Plane),
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧ (∀ i, MeasurableSet (B i)) ∧
    (∀ i, B i ⊆ cap (t i) T (T.halfArea hV)) ∧
    T.L hV ≤ D * ∑ i, volume.real (B i) := by
  obtain ⟨c,B,hc,hB,H⟩ := lemma73
  have hD := mul_pos hB (rowBound_pos hc)
  refine ⟨8 * (B * rowBound c),by positivity,?_⟩
  intro K hv
  let μ := tangentMeasure K.carrier
  haveI : IsFiniteMeasure μ := tangent_finite K.compact.isBounded
  haveI : NoAtoms μ := by unfold μ tangentMeasure; infer_instance
  have ht : K.L hv ≤ massTo μ 0 π + massTo μ π (2*π) := by
    have hh := massTo_diff μ pi_pos.le (show π ≤ 2*π by linarith [pi_pos])
    haveI : Fact (0 < 2 * π) := ⟨by positivity⟩
    have he : arcSet 0 (2*π) = univ := by
      simpa [arcSet] using AddCircle.coe_image_Icc_eq (2*π) 0
    rw [massTo,he,show μ.real univ = K.L hv from tangent_total K hv] at hh
    exact hh
  obtain ⟨a,b,hab,hπ,hL⟩ : ∃ a b : ℝ, a ≤ b ∧ b ≤ a+π ∧ K.L hv ≤ 2*massTo μ a b := by
    rcases le_total (massTo μ 0 π) (massTo μ π (2*π)) with h|h
    · exact ⟨π,2*π,by linarith [pi_pos],by linarith,by linarith⟩
    exact ⟨0,π,pi_pos.le,by linarith,by linarith⟩
  obtain ⟨n,t,hn,h₁,h₂⟩ := samples μ hab
  let s (i : Fin n) := cap (auditNormal (t i)) K (K.halfArea hv)
  have he (i j : Fin n) (hij : i ≤ j) :
      volume.real (s i ∩ s j) ≤ B * exp (-c * (rho i j : ℝ) / 3) := by
    obtain ⟨hi,hj⟩ := h₂ i j hij
    have hh := H _ K.compact.isBounded K.convex (show 1 ≤ K.V by linarith)
      _ _ hi (by linarith [(h₁ i).1,(h₁ j).2])
    have hs (k : Fin n) : s k ⊆ unitSet K.carrier (t k) := by
      unfold s
      rw [← sublevel_eq_cap]
      exact fun _ hx => ⟨le_trans (show depth _ K _ ≤ 1/2 from hx.1) (by norm_num),hx.2⟩
    refine (measureReal_mono (inter_subset_inter (hs i) (hs j))
      (measure_ne_top_of_subset (inter_subset_left.trans inter_subset_right)
        K.compact.measure_lt_top.ne)).trans (hh.trans ?_)
    apply mul_le_mul_of_nonneg_left _ hB.le
    rw [exp_le_exp]
    change -c * massTo μ (t i) (t j) ≤ _
    nlinarith [show 0 ≤ (rho i j : ℝ) by positivity]
  have hr (i : Fin n) : ∑ j, volume.real (s i ∩ s j) ≤ B * rowBound c := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (cyclic_sum hc i) hB.le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rcases le_total i j with h|h
    · exact he i j h
    · rw [inter_comm,show rho i j = rho j i by unfold rho; rw [Nat.dist_comm]]
      exact he j i h
  have hm (i : Fin n) : MeasurableSet (s i) := cut_meas _ _ _
  have hf (i : Fin n) : volume (s i) ≠ ∞ := cut_finite _ _ _
  have hpack := packing (⋃ i, s i)
    (measure_ne_top_of_subset (iUnion_subset (fun i => show s i ⊆ K.carrier from fun _ h => h.2))
      K.compact.measure_ne_top) s hm (subset_iUnion s) (fun i => cap_area _ K (K.halfArea hv)) hD hr
  have hm' (i : Fin n) : MeasurableSet (disjointed s i) := by
    rw [disjointed_eq_inter_compl]
    exact (hm i).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hm j).compl)
  refine ⟨n,fun i => auditNormal (t i),disjointed s,disjoint_disjointed s,hm',
    disjointed_subset s,?_⟩
  rw [← measureReal_iUnion_fintype (disjoint_disjointed s) hm'
    (fun i => measure_ne_top_of_subset (disjointed_subset s i) (hf i)),iUnion_disjointed]
  linarith

end
end PoissonPolygons.Body
