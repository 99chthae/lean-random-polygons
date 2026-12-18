module
public import PardonAudit.NormalizeTriangle
public import Mathlib.Analysis.Convex.Measure
open MeasureTheory Set Real Metric
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.Frame
@[expose] public section

variable {E : Set Plane}

def Maximal (E : Set Plane) (x y z : Plane) : Prop :=
  ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, cross (b-a) (c-a) ≤ cross (y-x) (z-x)

theorem maximal_exists (hc : IsCompact E) (hv : Convex ℝ E) (hp : 0 < volume.real E) :
    ∃ x ∈ E, ∃ y ∈ E, ∃ z ∈ E, Maximal E x y z ∧ 0 < cross (y-x) (z-x) := by
  have hn : (interior E).Nonempty := by
    by_contra he
    have hh := hv.addHaar_frontier volume
    rw [frontier, hc.isClosed.closure_eq,not_nonempty_iff_eq_empty.mp he,diff_empty] at hh
    simp [measureReal_def,hh] at hp
  obtain ⟨p,hp⟩ := hn
  have hm := interior_subset hp
  let f := fun t : Plane × Plane × Plane => cross (t.2.1-t.1) (t.2.2-t.1)
  have hf : Continuous f := by
    unfold f cross
    fun_prop
  obtain ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,ha⟩ := (hc.prod (hc.prod hc)).exists_isMaxOn
    ⟨(p,p,p),hm,hm,hm⟩ hf.continuousOn
  have hb : Maximal E x y z :=
    fun a h₁ b h₂ c h₃ => isMaxOn_iff.mp ha (a,b,c) ⟨h₁,h₂,h₃⟩
  refine ⟨x,hx,y,hy,z,hz,hb,?_⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let u : Plane := !₂[r/2,0]
  let v : Plane := !₂[0,r/2]
  have hu : p+u ∈ E := by
    apply hball
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    simp [u,EuclideanSpace.norm_eq,Fin.sum_univ_two]
    rw [Real.sqrt_sq (by positivity)]
    linarith
  have hw : p+v ∈ E := by
    apply hball
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
    simp [v,EuclideanSpace.norm_eq,Fin.sum_univ_two]
    rw [Real.sqrt_sq (by positivity)]
    linarith
  apply lt_of_lt_of_le _ (hb p hm _ hu _ hw)
  rw [add_sub_cancel_left,add_sub_cancel_left]
  change 0 < r/2 * (r/2) - 0 * 0
  rw [zero_mul,sub_zero]
  positivity

theorem Maximal.cross_le {x y z : Plane} (hm : Maximal E x y z) {a b c : Plane}
    (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) :
    |cross (b-a) (c-a)| ≤ cross (y-x) (z-x) := by
  rw [abs_le]
  refine ⟨?_,hm _ ha _ hb _ hc⟩
  have h := hm _ ha _ hc _ hb
  unfold cross at *
  linarith

def square : Set Plane :=
  (fun p : Plane => (p 0,p 1)) ⁻¹' (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)

theorem square_volume : volume square = ENNReal.ofReal 4 := by
  rw [square,coordinates_preserve.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change volume.prod volume _ = _
  rw [Measure.prod_prod,Real.volume_Icc,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem frame_inverse {x y z : Plane} (hd : 0 < cross (y-x) (z-x)) (p : Plane) :
    let D := cross (y-x) (z-x)
    axes (y-x) (z-x) !₂[cross (p-x) (z-x) / D,cross (y-x) (p-x) / D] + x = p := by
  intro D
  ext i
  rw [axes_apply]
  change cross (p-x) (z-x) / D * (y i-x i) + cross (y-x) (p-x) / D * (z i-x i) + x i = p i
  have h : D ≠ 0 := hd.ne'
  field_simp
  fin_cases i <;> simp [D,cross] <;> ring

/-- Two barycentric coordinates are bounded by one, giving |E| ≤ 8T
for the maximal triangle area T. -/
theorem Maximal.volume_le {x y z : Plane} (hm : Maximal E x y z)
    (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E) (hd : 0 < cross (y-x) (z-x)) :
    volume.real E ≤ 4 * cross (y-x) (z-x) := by
  have hs : E ⊆ (fun u => axes (y-x) (z-x) u + x) '' square := by
    intro p hp
    let D := cross (y-x) (z-x)
    have h₁ : |cross (p-x) (z-x) / D| ≤ 1 := by
      rw [abs_div,abs_of_pos (show 0 < D from hd),div_le_iff₀ hd,one_mul]
      exact hm.cross_le hx hp hz
    have h₂ : |cross (y-x) (p-x) / D| ≤ 1 := by
      rw [abs_div,abs_of_pos (show 0 < D from hd),div_le_iff₀ hd,one_mul]
      exact hm.cross_le hx hy hp
    exact ⟨!₂[cross (p-x) (z-x)/D,cross (y-x) (p-x)/D],
      ⟨abs_le.mp h₁,abs_le.mp h₂⟩,frame_inverse hd p⟩
  have hh := measureReal_mono hs (by rw [axes_volume,square_volume]; finiteness)
  rw [measureReal_def _ ((fun u => _) '' _),axes_volume,square_volume,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos hd,
    ENNReal.toReal_ofReal (by norm_num),mul_comm] at hh
  exact hh

end
end PoissonPolygons.Pardon.Frame
