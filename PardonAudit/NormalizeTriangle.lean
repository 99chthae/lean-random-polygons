module
public import PoissonPolygons.Preliminaries.Invariance
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
namespace Frame

def cross (x y : Plane) := x 0 * y 1 - x 1 * y 0

def axes (x y : Plane) : Plane →ₗ[ℝ] Plane :=
  (EuclideanSpace.projₗ 0).smulRight x + (EuclideanSpace.projₗ 1).smulRight y

theorem axes_apply (x y u : Plane) : axes x y u = u 0 • x + u 1 • y := rfl

theorem axes_det (x y : Plane) : (axes x y).det = cross x y := by
  rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 2)), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, PiLp.basisFun_repr,axes_apply]
  simp [PiLp.basisFun_apply,cross,mul_comm]

theorem axes_volume (x y z : Plane) (U : Set Plane) :
    volume ((fun p => axes (y-x) (z-x) p + x) '' U) =
      ENNReal.ofReal |cross (y-x) (z-x)| * volume U := by
  rw [show (fun p => axes (y-x) (z-x) p + x) = (fun q => q+x) ∘ axes (y-x) (z-x)
    from rfl,Set.image_comp,image_add_right,measure_preimage_add_right,
    Measure.addHaar_image_linearMap,axes_det]

theorem coordinates_preserve :
    MeasurePreserving (fun p : Plane => (p 0,p 1)) volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

def simplex : Set Plane := (fun p : Plane => (p 0,p 1)) ⁻¹'
  regionBetween (fun _ : ℝ => (0:ℝ)) (fun t => 1-t) (Icc 0 1)

theorem simplex_volume : volume simplex = ENNReal.ofReal (1/2) := by
  rw [simplex,coordinates_preserve.measure_preimage
    (measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Icc).nullMeasurableSet]
  change volume.prod volume _ = _
  rw [volume_regionBetween_eq_integral
    (ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop))
    (ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop))
    measurableSet_Icc (fun t ht => sub_nonneg.mpr ht.2),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp only [Pi.sub_apply,sub_zero]
  rw [intervalIntegral.integral_sub (by exact intervalIntegrable_const)
    (show IntervalIntegrable (fun t : ℝ => t) volume 0 1 from continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id]
  norm_num

theorem axes_mem {S : Set Plane} (hc : Convex ℝ S) {x y z u : Plane}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hu : 0 ≤ u 0) (hv : 0 ≤ u 1) (hs : u 0 + u 1 ≤ 1) :
    axes (y-x) (z-x) u + x ∈ S := by
  let w : Fin 3 → ℝ := ![1-u 0-u 1,u 0,u 1]
  let p : Fin 3 → Plane := ![x,y,z]
  have hw (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ w i := by
    fin_cases i <;> simp [w] <;> linarith
  have hp (i : Fin 3) (_ : i ∈ Finset.univ) : p i ∈ S := by
    fin_cases i <;> assumption
  have he := hc.sum_mem hw (by simp [w,Fin.sum_univ_succ]) hp
  simp [w,p,Fin.sum_univ_succ] at he
  rw [axes_apply]
  convert he using 1
  module

end Frame
open Frame

theorem triangle_le {S : Set Plane} (hc : Convex ℝ S) (hf : volume S ≠ ∞)
    {x y z : Plane} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    |(y 0 - x 0)*(z 1 - x 1) - (y 1 - x 1)*(z 0 - x 0)| ≤ 2 * volume.real S := by
  have hsub : (fun p => axes (y-x) (z-x) p + x) '' simplex ⊆ S := by
    rintro _ ⟨u,hu,rfl⟩
    change (u 0 ∈ Icc (0:ℝ) 1 ∧ 0 < u 1 ∧ u 1 < 1-u 0) at hu
    exact axes_mem hc hx hy hz hu.1.1 hu.2.1.le (by linarith [hu.2.2])
  have he := measureReal_mono hsub hf
  rw [measureReal_def,axes_volume,simplex_volume,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal (by norm_num)] at he
  change |cross (y-x) (z-x)| ≤ _
  linarith

theorem det_bound {S : Set Plane} (hc : Convex ℝ S) (hf : volume S ≠ ∞)
    (h0 : (0 : Plane) ∈ S) {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    |x 0 * y 1 - x 1 * y 0| ≤ 2 * volume.real S := by
  simpa using triangle_le hc hf h0 hx hy

end
end PoissonPolygons.Pardon
