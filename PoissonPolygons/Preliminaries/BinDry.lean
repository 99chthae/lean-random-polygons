module
public import PoissonPolygons.Preliminaries.BinJoint
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

theorem dry_meas {W : Set Plane} (hm : MeasurableSet W) :
    MeasurableSet {s | K.dry W s} := by
  have he : {s | K.dry W s} = {s | K.counting s W = 0} := by
    ext s
    simp only [mem_setOf_eq,K.counting_apply _ _ hm,Nat.cast_eq_zero,dry,Config.count,
      ncard_eq_zero (s.val.pts.finite_toSet.inter_of_left _)]
    exact ⟨fun h => eq_empty_of_forall_notMem fun x hx => h x hx.2 hx.1,
      fun h x hx hx' => (show x ∉ (s.val.pts : Set Plane) ∩ W by simp [h]) ⟨hx',hx⟩⟩
  rw [he]
  exact ((Measure.measurable_coe hm).comp K.counting_meas) (measurableSet_singleton _)

theorem iid_dry (ν : Measure Plane) [IsProbabilityMeasure ν] {W : Set Plane}
    (hm : MeasurableSet W) (hn : ν W = 0) (k : ℕ) :
    ∀ᵐ s ∂K.iidLaw ν k, K.dry W s := by
  induction k with
  | zero =>
    change ∀ᵐ s ∂Measure.dirac K.blank, K.dry W s
    rw [ae_iff,Measure.dirac_apply' _ (show MeasurableSet {a | ¬ K.dry W a} from (K.dry_meas hm).compl)]
    simp [blank,dry,Config.pts]
  | succ k ih =>
    change ∀ᵐ s ∂(ν.prod (K.iidLaw ν k)).map (Function.uncurry K.insertAt), K.dry W s
    rw [ae_map_iff K.insertAt_meas.aemeasurable (K.dry_meas hm)]
    have hx : ∀ᵐ x ∂ν, x ∉ W := ae_iff.mpr (by simpa using hn)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
      Measure.quasiMeasurePreserving_snd.ae ih] with z hz hs
    intro x h
    change x ∉ (K.insertAt z.1 z.2).val.pts
    by_cases h' : z.1 ∈ K.carrier
    · rw [K.insertAt_pts _ h',Finset.mem_insert]
      exact fun he => he.elim (fun eq => hz (eq ▸ h)) (hs x h)
    simpa [insertAt,h'] using hs x h

theorem two_draws (h : K.V = 1) {W : Set Plane} (hm : MeasurableSet W)
    (hs : W ⊆ K.carrier) (hp : volume W < 1) :
    ∃ (μ ν : Measure Plane), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ν W = 0 ∧ volume.restrict K.carrier = volume W • μ + (1-volume W) • ν := by
  let R := volume.restrict K.carrier
  haveI : IsProbabilityMeasure R := K.uniform_prob h
  have he : R W = volume W := by rw [show R = _ from rfl,Measure.restrict_apply hm,
    inter_eq_self_of_subset_left hs]
  have hw : R Wᶜ = 1-volume W := by rw [prob_compl_eq_one_sub hm,he]
  have hh (A : Set Plane) : ∃ μ : Measure Plane, IsProbabilityMeasure μ ∧ R A • μ = R.restrict A := by
    by_cases hz : R A = 0
    · exact ⟨R,inferInstance,by rw [hz,zero_smul,Measure.restrict_eq_zero.mpr hz]⟩
    exact ⟨(R A)⁻¹ • R.restrict A,⟨by
      rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel hz
        (measure_ne_top _ _)]⟩,by
      rw [smul_smul,ENNReal.mul_inv_cancel hz (measure_ne_top _ _),one_smul]⟩
  obtain ⟨μ,hμ,eμ⟩ := hh W
  obtain ⟨ν,hν,eν⟩ := hh Wᶜ
  refine ⟨μ,ν,hμ,hν,?_,?_⟩
  · have eq := congrArg (fun m : Measure Plane => m W) eν
    simp only [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hm,inter_compl_self,
      measure_empty,hw] at eq
    exact (mul_eq_zero.mp eq).resolve_left (tsub_pos_of_lt hp).ne'
  · rw [← hw,← he,eμ,eν,Measure.restrict_add_restrict_compl hm]
end
end PoissonPolygons.Body
