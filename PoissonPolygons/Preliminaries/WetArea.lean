module
public import PoissonPolygons.Preliminaries.WetProb
public import PoissonPolygons.Preliminaries.FullHull
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open Config
variable (K : Body)

theorem hull_mem_meas : MeasurableSet
    {p : K.States × Plane | p.2 ∈ convexHull ℝ (p.1.val.pts : Set Plane)} := by
  let S := {p : K.States × Plane | p.1.val ∈ inhabitedSet}
  have hS : MeasurableSet S := (measurable_subtype_coe.comp measurable_fst) inhabited_meas
  have hf : Measurable (fun p : S => (⟨p.val.1.val,p.property⟩ : inhabitedSet)) :=
    (measurable_subtype_coe.comp measurable_subtype_coe.fst).subtype_mk
  have hm := ((hull_meas.comp hf).prodMk measurable_subtype_coe.snd) shape_mem
  convert hS.subtype_image hm using 1
  ext p
  constructor
  · intro hp
    have hh := convexHull_nonempty_iff.mp
      (show (convexHull ℝ (p.1.val.pts : Set Plane)).Nonempty from ⟨p.2,hp⟩)
    exact ⟨⟨p,Finset.coe_nonempty.mp hh⟩,hp,rfl⟩
  · rintro ⟨⟨q,_⟩,hq,rfl⟩
    exact hq

/-- At every wet point an empty witnessing cut forces the point to be missed.
Integrating the void probability gives the required volume comparison. -/
theorem wet_area (hv : K.V = 1) (n : ℕ) {t : ℝ} (ht : n*t ≤ 1) :
    volume.real (K.wet t) ≤ exp 1 * ∫ s, K.missed s.val.pts ∂K.poissonLaw n := by
  let P := K.poissonLaw n
  haveI : IsProbabilityMeasure P := K.poisson_prob hv n
  let S := {p : K.States × Plane | p.2 ∈ K.carrier \ convexHull ℝ (p.1.val.pts : Set Plane)}
  have hm : MeasurableSet S := (measurable_snd K.compact.measurableSet).diff K.hull_mem_meas
  have hb (s : K.States) : Prod.mk s ⁻¹' S ⊆ K.carrier := fun _ h => h.1
  have he : (∫ s, K.missed s.val.pts ∂P) = ((P.prod volume) S).toReal := by
    rw [Measure.prod_apply hm]
    exact integral_toReal (measurable_measure_prodMk_left hm).aemeasurable
      (ae_of_all _ fun s => (measure_mono (hb s)).trans_lt K.compact.measure_lt_top)
  have hlo : ENNReal.ofReal (exp (-1))*volume (K.wet t) ≤ (P.prod volume) S := by
    rw [Measure.prod_apply_symm hm,← setLIntegral_const]
    refine le_trans (setLIntegral_mono' (K.wet_meas t) ?_)
      (setLIntegral_le_lintegral _ _)
    intro x hx
    obtain ⟨hx,a,ha⟩ := hx
    let W := cut a K (proj a x)
    have hW : W ⊆ K.carrier := fun _ h => h.2
    have hV : n*volume.real W ≤ 1 := (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)).trans ht
    refine le_trans (b := P {s | K.dry W s}) ?_ (measure_mono ?_)
    · unfold P
      rw [K.wet_void hv (cut_meas _ _ _) hW]
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))
    intro s hs
    refine ⟨hx,fun h => ?_⟩
    have hh : (s.val.pts : Set Plane) ⊆ {y | proj a y < proj a x} := by
      intro y hy
      change proj a y < proj a x
      exact lt_of_not_ge (fun h => hs y ⟨h,s.property hy⟩ hy)
    exact (lt_irrefl (proj a x)) (convexHull_min hh (convex_halfSpace_lt (proj a).isLinear _) h)
  have hf : (P.prod volume) S ≠ ⊤ := by
    apply measure_ne_top_of_subset (show S ⊆ univ ×ˢ K.carrier from fun _ h => ⟨mem_univ _,h.1⟩)
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) K.compact.measure_ne_top
  have h := ENNReal.toReal_mono hf hlo
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,exp_neg] at h
  rw [he,mul_comm]
  rw [inv_mul_le_iff₀ (exp_pos _),mul_comm] at h
  exact h

end
end PoissonPolygons.Body
