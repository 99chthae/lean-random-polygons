module
public import PoissonPolygons.Preliminaries.MixGenerate
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical ComplexConjugate RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

def waves (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
@[simp] theorem waves_norm (t : ℝ) : ‖waves t‖ = 1 := by simp [waves]
@[simp] theorem waves_zero : waves 0 = 1 := by simp [waves]
theorem waves_add (x y : ℝ) : waves (x+y) = waves x * waves y := by
  simp [waves,add_mul,Complex.exp_add]
@[fun_prop] theorem waves_meas : Measurable waves := by unfold waves; fun_prop

def number (A : Set Plane) (s : K.States) := (K.counting s A).toReal

theorem number_meas {A : Set Plane} (h : MeasurableSet A) : Measurable (K.number A) :=
  ENNReal.measurable_toReal.comp ((Measure.measurable_coe h).comp K.counting_meas)

@[simp] theorem blank_number (A : Set Plane) : K.number A K.blank = 0 := by
  simp [number,counting,blank,Config.pts]

theorem number_add {A : Set Plane} (ha : MeasurableSet A) {x : Plane} {s : K.States}
    (hx : x ∈ K.carrier) (hs : x ∉ s.val.pts) :
    K.number A (K.insertAt x s) = (if x ∈ A then 1 else 0) + K.number A s := by
  rw [number, K.counting_insert x hx s hs,Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), Measure.dirac_apply' _ ha]
  by_cases h : x ∈ A <;> simp [h,number,add_comm]

theorem char_number (hv : K.V = 1) (n : ℝ≥0) {A : Set Plane} (ha : MeasurableSet A) (t : ℝ) :
    charFun ((K.poiMix (volume.restrict K.carrier) n).map (K.number A)) t =
    Complex.exp ((n:ℂ) * ((volume.restrict K.carrier).real A * (waves t-1))) := by
  haveI := K.uniform_prob hv
  let g := A.indicator (fun _ => waves t - 1)
  have hg : Integrable g (volume.restrict K.carrier) := (integrable_const _).indicator ha
  have H := K.mix_generate hv n (fun s => waves (t * K.number A s))
    (fun x => g x + 1) (waves_meas.comp (measurable_const.mul (K.number_meas ha)))
    (fun s => waves_norm _) (by simp) (by
      intro s x hx hs
      dsimp only
      rw [K.number_add ha hx hs,mul_add,waves_add]
      by_cases h : x ∈ A <;> simp [g,h])
  rw [integral_add hg (integrable_const _)] at H
  unfold g at H
  rw [integral_indicator ha,setIntegral_const,Complex.real_smul] at H
  rw [charFun_apply,integral_map (K.number_meas ha).aemeasurable (by fun_prop)]
  simpa [waves, RCLike.inner_apply] using H
end
end PoissonPolygons.Body
