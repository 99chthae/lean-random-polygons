module
public import PoissonPolygons.Preliminaries.BinLaw
public import PoissonPolygons.Preliminaries.Scaling
open Real MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

variable (K : Body) {r : ℝ} (hr : 0 < r)

def uniformDraw : Measure Plane := (volume K.carrier)⁻¹ • volume.restrict K.carrier

theorem uniform_scale :
    K.uniformDraw.map (dilate hr) = (K.scaled hr).uniformDraw := by
  have hh : volume (K.scaled hr).carrier = ENNReal.ofReal r * volume K.carrier :=
    dilate_volume hr K.carrier
  have he : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  ext A hA
  rw [Measure.map_apply (dilate hr).continuous.measurable hA,uniformDraw,uniformDraw,
    Measure.smul_apply,Measure.smul_apply,K.scaled_intensity hr _ hA,Measure.smul_apply,hh]
  simp only [smul_eq_mul,ENNReal.mul_inv (Or.inl he) (Or.inl ENNReal.ofReal_ne_top)]
  rw [mul_comm _ (volume K.carrier)⁻¹,mul_assoc,← mul_assoc (ENNReal.ofReal r)⁻¹,
    ENNReal.inv_mul_cancel he ENNReal.ofReal_ne_top,one_mul]

theorem scale_insert (x : Plane) (s : K.States) :
    K.scaleState hr (K.insertAt x s) =
      (K.scaled hr).insertAt (dilate hr x) (K.scaleState hr s) := by
  classical
  by_cases hx : x ∈ K.carrier
  · have hy : dilate hr x ∈ (K.scaled hr).carrier := mem_image_of_mem (dilate hr) hx
    apply Subtype.ext
    change (K.scaleState hr (K.insertAt x s)).val.pts =
      ((K.scaled hr).insertAt (dilate hr x) (K.scaleState hr s)).val.pts
    rw [insertAt_pts _ _ hy]
    change (K.insertAt x s).val.pts.map ⟨dilate hr,(dilate hr).injective⟩ = _
    rw [K.insertAt_pts x hx,Finset.map_insert]
    rfl
  · have hy : dilate hr x ∉ (K.scaled hr).carrier :=
      fun h => hx ((dilate hr).injective.mem_set_image.mp h)
    rw [insertAt,dif_neg hx,insertAt,dif_neg hy]

theorem iid_scale (μ : Measure Plane) [IsProbabilityMeasure μ] (n : ℕ) :
    (K.iidLaw μ n).map (K.scaleState hr) = (K.scaled hr).iidLaw (μ.map (dilate hr)) n := by
  have hd := (dilate hr).continuous.measurable
  have hs := K.scaleState_meas hr
  induction n with
  | zero =>
    rw [iidLaw,iidLaw,repeatDraw,repeatDraw,Measure.map_dirac hs]
    congr 1
  | succ n ih =>
    change (K.draw μ (K.iidLaw μ n)).map _ = (K.scaled hr).draw _ ((K.scaled hr).iidLaw _ n)
    rw [draw,draw,← ih,Measure.map_prod_map μ _ hd hs,
      Measure.map_map hs K.insertAt_meas,Measure.map_map (K.scaled hr).insertAt_meas (hd.prodMap hs)]
    apply congrArg (fun f => (μ.prod (K.iidLaw μ n)).map f)
    funext p
    exact K.scale_insert hr p.1 p.2

theorem bin_scale (hV : K.V = 1) (n : ℕ) :
    (K.binLaw n).map (K.scaleState hr) = (K.scaled hr).iidLaw (K.scaled hr).uniformDraw n := by
  haveI := K.uniform_prob hV
  have h : K.uniformDraw = volume.restrict K.carrier := by
    rw [uniformDraw,K.unit_volume hV,inv_one,one_smul]
  rw [binLaw,K.iid_scale hr,← K.uniform_scale hr,h]

end
end PoissonPolygons.Body
