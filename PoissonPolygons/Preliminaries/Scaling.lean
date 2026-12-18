module
public import PoissonPolygons.Preliminaries.Comparison

/-! # Scaling the body, configuration, vertex count and missed area -/

open MeasureTheory Set Real
open scoped ENNReal Pointwise
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

variable {r : ℝ} (hr : 0 < r)

def dilate : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.smulOfUnit (Units.mk0 (√r) (sqrt_pos.mpr hr).ne')).toContinuousLinearEquiv

theorem dilate_apply (x : Plane) : dilate hr x = √r • x := rfl

theorem dilate_volume (S : Set Plane) :
    volume (dilate hr '' S) = ENNReal.ofReal r * volume S := by
  change volume (√r • S) = _
  rw [Measure.addHaar_smul,show Module.finrank ℝ Plane = 2 by simp [Plane],
    sq_sqrt hr.le,abs_of_pos hr]

theorem dilate_area (S : Set Plane) :
    volume.real (dilate hr '' S) = r * volume.real S := by
  rw [measureReal_def,dilate_volume,ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le]
  rfl

variable (K : Body)

def scaled : Body := Pardon.imageBody (dilate hr).toContinuousAffineEquiv K

theorem scaled_volume : (K.scaled hr).V = r * K.V := dilate_area hr K.carrier

def scaleState (s : K.States) : (K.scaled hr).States :=
  ⟨(s.val.pts.map ⟨dilate hr,(dilate hr).injective⟩ : Finset Plane),by
    change (↑(s.val.pts.map ⟨dilate hr,(dilate hr).injective⟩) : Set Plane) ⊆ dilate hr '' K.carrier
    rw [Finset.coe_map]
    exact image_mono s.property⟩

theorem scaleState_pts (s : K.States) :
    ((K.scaleState hr s).val.pts : Set Plane) = dilate hr '' (s.val.pts : Set Plane) :=
  Finset.coe_map _ _

theorem scaleState_counting (s : K.States) (A : Set Plane) :
    (K.scaled hr).counting (K.scaleState hr s) A = K.counting s (dilate hr ⁻¹' A) := by
  unfold counting
  rw [Measure.finset_sum_apply,Measure.finset_sum_apply]
  change ∑ x ∈ s.val.pts.map ⟨dilate hr,(dilate hr).injective⟩, Measure.dirac x A = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro x _
  simp [Measure.dirac_apply,Set.indicator, mem_preimage]
  split_ifs <;> first | rfl | contradiction

theorem scaleState_meas : Measurable (K.scaleState hr) := by
  have hm : Measurable ((K.scaled hr).counting ∘ K.scaleState hr) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [Function.comp_apply,scaleState_counting]
    exact (Measure.measurable_coe ((dilate hr).continuous.measurable hA)).comp K.counting_meas
  exact fun S h => by
    have hh : MeasurableSet[MeasurableSpace.comap (K.scaled hr).counting inferInstance] S := by
      rw [← (K.scaled hr).counting_sigma]; exact h
    obtain ⟨B,hB,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hh
    exact hm hB

theorem scaleState_hull (s : K.States) :
    convexHull ℝ ((K.scaleState hr s).val.pts : Set Plane) =
      dilate hr '' convexHull ℝ (s.val.pts : Set Plane) := by
  rw [K.scaleState_pts hr]
  exact ((dilate hr).toLinearEquiv.toLinearMap.image_convexHull _).symm

theorem scaleState_vertices (s : K.States) :
    (K.scaled hr).vertices (K.scaleState hr s) = K.vertices s := by
  unfold vertices vertexCount
  rw [K.scaleState_hull hr, ← image_extremePoints, ncard_image_of_injective _ (dilate hr).injective]

theorem scaleState_area (s : K.States) :
    (K.scaled hr).areaMissed (K.scaleState hr s) = r * K.areaMissed s := by
  unfold areaMissed missed
  rw [K.scaleState_hull hr]
  change volume.real (dilate hr '' K.carrier \ dilate hr '' _) = _
  rw [← image_diff (dilate hr).injective, dilate_area]

theorem scaled_intensity (A : Set Plane) (hA : MeasurableSet A) :
    volume.restrict (K.scaled hr).carrier A =
      (ENNReal.ofReal r • volume.restrict K.carrier) (dilate hr ⁻¹' A) := by
  rw [Measure.restrict_apply hA, Measure.smul_apply,
    Measure.restrict_apply ((dilate hr).continuous.measurable hA)]
  change volume (A ∩ dilate hr '' K.carrier) = ENNReal.ofReal r * _
  rw [← dilate_volume hr, image_inter (dilate hr).injective,
    image_preimage_eq _ (dilate hr).surjective]

end
end PoissonPolygons.Body
