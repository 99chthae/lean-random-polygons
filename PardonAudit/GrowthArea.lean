module
public import PardonAudit.GrowthSlice

/-! # Scaling one parallel cap into another -/

open MeasureTheory Set Real
open scoped ENNReal Pointwise
noncomputable section
namespace PoissonPolygons.Pardon.Growth
public section
open Body

private theorem scale_bounds {x y z p t k : ℝ} (hk : 0 ≤ k) (hyz : y < z)
    (hl : x ≤ (1-t)*p + t*y) (hr : k*((1-t)*p + t*z - x) ≤ z-y) :
    k*t ≤ 1 ∧
    k*t*p + (1-k*t)*y ≤ y - k*x + k*p ∧
    y - k*x + k*p ≤ k*t*p + (1-k*t)*z := by
  have hh := mul_le_mul_of_nonneg_left hl hk
  refine ⟨(mul_le_mul_iff_left₀ (sub_pos.mpr hyz)).mp ?_,?_,?_⟩
  · linarith only [hh,hr]
  · linarith only [hh]
  · linarith only [hr]

/-- The homothety sends the shallow chord's left endpoint x to y and
its right endpoint to z. For each p above that chord, the segments py
and pz intersect the shallow chord. Their intersections bound the new
point between two points on the same segments. -/
private theorem homothety_mem {K : Body} {a : Angle} {u v : ℝ} (huv : v < u)
    {k : ℝ} (hk : 0 ≤ k) {x y z : Plane}
    (hx : x ∈ slice K a u) (hy : y ∈ slice K a v) (hz : z ∈ slice K a v)
    (hyz : side a y < side a z)
    (hseg : ∀ q ∈ slice K a u,
      side a x ≤ side a q ∧ k * (side a q - side a x) ≤ side a z - side a y)
    {p : Plane} (hp : p ∈ cut a K u) :
    y - k • x + k • p ∈ cut a K v := by
  have hu : u ≤ proj a p := hp.1
  let t := (proj a p - u)/(proj a p - v)
  have hv : 0 < proj a p - v := sub_pos.mpr (huv.trans_le hu)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) hv.le
  have ht' : t ≤ 1 := (div_le_one hv).mpr (by linarith)
  have he : t * (proj a p - v) = proj a p - u := div_mul_cancel₀ _ hv.ne'
  have aux {w : Plane} (hw : w ∈ slice K a v) :
      side a x ≤ (1-t)*side a p + t*side a w ∧
      k*((1-t)*side a p + t*side a w - side a x) ≤ side a z - side a y := by
    have hm : (1-t) • p + t • w ∈ slice K a u := by
      refine ⟨K.convex hp.2 hw.1 (sub_nonneg.mpr ht') ht (by ring),?_⟩
      simp only [map_add,map_smul,smul_eq_mul,hw.2]
      linarith only [he]
    simpa only [map_add,map_smul,smul_eq_mul] using hseg _ hm
  obtain ⟨hs,hl,hr⟩ := scale_bounds hk hyz (aux hy).1 (aux hz).2
  have hn := mul_nonneg hk ht
  have seg {w : Plane} (hw : w ∈ slice K a v) :
      (k*t) • p + (1-k*t) • w ∈ K.carrier :=
    K.convex hp.2 hw.1 hn (sub_nonneg.mpr hs) (by ring)
  have hc {w : Plane} (hw : w ∈ slice K a v) :
      proj a ((k*t) • p + (1-k*t) • w) = proj a (y - k • x + k • p) := by
    simp only [map_add,map_sub,map_smul,smul_eq_mul,hw.2,hx.2,hy.2]
    linarith only [congrArg (fun r : ℝ => k*r) he]
  constructor
  · change v ≤ proj a (y - k • x + k • p)
    simp only [map_add,map_sub,map_smul,smul_eq_mul,hx.2,hy.2]
    linarith only [mul_le_mul_of_nonneg_left hu hk]
  · apply between (seg hy) (seg hz) (hc hy) (hc hz)
    · simpa only [map_add,map_sub,map_smul,smul_eq_mul] using hl
    · simpa only [map_add,map_sub,map_smul,smul_eq_mul] using hr

theorem affine_area (b : Plane) (k : ℝ) (U : Set Plane) :
    volume.real ((fun p => b + k • p) '' U) = k^2 * volume.real U := by
  have he : (fun p => b + k • p) '' U = b +ᵥ (k • U) :=
    (Set.image_image (fun x : Plane => b + x) (fun x : Plane => k • x) U).symm
  rw [he,measureReal_def,measure_vadd,Measure.addHaar_smul,
    show Module.finrank ℝ Plane = 2 by simp [Plane],abs_of_nonneg (sq_nonneg _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

/-- Comparison for parallel sections, including a deepest support face. -/
theorem cap_area {K : Body} {a : Angle} {u v : ℝ}
    (hu : u ∈ proj a '' K.carrier) (hv : v ∈ proj a '' K.carrier)
    (huv : v < u) (h₀ : 0 < tailArea a K u) (hV : tailArea a K u < K.V) :
    Metric.diam (slice K a v)^2 * tailArea a K u ≤
      Metric.diam (slice K a u)^2 * tailArea a K v := by
  have hs := slice_pos hu h₀ hV
  let k := Metric.diam (slice K a v) / Metric.diam (slice K a u)
  have hk : 0 ≤ k := div_nonneg Metric.diam_nonneg hs.le
  have he : k * Metric.diam (slice K a u) = Metric.diam (slice K a v) := div_mul_cancel₀ _ hs.ne'
  rcases Metric.diam_nonneg (s := slice K a v) |>.eq_or_lt with h|h
  · rw [← h,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact mul_nonneg (sq_nonneg _) measureReal_nonneg
  obtain ⟨x,hx,x',_,hx',hxx⟩ := ends (K := K) (a := a) hu
  obtain ⟨y,hy,z,hz,hyz,_⟩ := ends (K := K) (a := a) hv
  have hseg (q : Plane) (hq : q ∈ slice K a u) :
      side a x ≤ side a q ∧ k * (side a q - side a x) ≤ side a z - side a y := by
    refine ⟨(hxx q hq).1,?_⟩
    rw [hyz,← he,← hx']
    exact mul_le_mul_of_nonneg_left (sub_le_sub (hxx q hq).2 le_rfl) hk
  have sub : (fun p => (y - k • x) + k • p) '' cut a K u ⊆ cut a K v :=
    image_subset_iff.mpr fun _ hp =>
      homothety_mem huv hk hx hy hz (sub_pos.mp (h.trans_eq hyz.symm)) hseg hp
  have hm := measureReal_mono sub (cut_finite a K v)
  rw [affine_area] at hm
  calc
    _ = Metric.diam (slice K a u)^2 * (k^2 * tailArea a K u) := by
      rw [← he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (sq_nonneg _)

end
end PoissonPolygons.Pardon.Growth
