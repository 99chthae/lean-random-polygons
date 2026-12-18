module
public import PoissonPolygons.Preliminaries.MixJoint
public import PoissonPolygons.Preliminaries.MixMass
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical ComplexConjugate RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

theorem real_poisson (hv : K.V = 1) (n : ℝ≥0) :
    IsPoisson (K.poiMix (volume.restrict K.carrier) n) K.counting (ENNReal.ofReal (n:ℝ) • volume.restrict K.carrier) := by
  haveI := K.uniform_prob hv
  refine ⟨K.counting_meas,
    fun s => ⟨inferInstance, fun A hA => Or.inr ⟨_,K.counting_apply s A hA⟩⟩,
    ?_, fun _ ha _ => K.mix_finite hv n ha, fun A _ h => False.elim ((ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (volume.restrict K.carrier) A)) h)⟩
  intro m A ha hd
  have hm (i) := K.number_meas (ha i)
  have he : iIndepFun (fun i => K.number (A i)) (K.poiMix (volume.restrict K.carrier) n) := by
    apply (iIndepFun_iff_charFun_pi (fun i => (hm i).aemeasurable)).mpr
    intro t
    rw [charFun_apply,integral_map (by fun_prop) (by fun_prop)]
    simpa only [PiLp.inner_apply,WithLp.ofLp_toLp,RCLike.inner_apply,conj_trivial,waves]
      using K.mix_joint hv n m A ha hd t.ofLp
  convert he.comp (fun _ => ENNReal.ofReal) (fun _ => ENNReal.measurable_ofReal) using 1
  funext i s
  exact (ENNReal.ofReal_toReal (measure_ne_top (K.counting s) (A i))).symm
theorem poissonLaw_isPoisson (hv : K.V = 1) (n : ℕ) :
    IsPoisson (K.poissonLaw n) K.counting (ENNReal.ofReal (n:ℝ) • volume.restrict K.carrier) := by
  simpa only [NNReal.coe_natCast] using K.real_poisson hv n
end
end PoissonPolygons.Body
