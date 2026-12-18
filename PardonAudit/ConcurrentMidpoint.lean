module
public import PardonAudit.ConcurrentLocal
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body Growth

variable (K : Body) (hv : 1 < K.V)


variable {a b : ℝ} (hab : a < b) (p : Plane) (hp : p ∈ interior K.carrier)
  (hc : ∀ t ∈ Icc a b, g K hv t p = 0)
include hab hp hc

theorem concurrent_half_length (t : ℝ) (ht : t ∈ Icc a b)
    (x : Plane) (hx : x ∈ K.chord t (unit K hv)) :
    2 * dist x p ≤ length K hv t := by
  by_contra! h
  have he : proj (t:Angle) x = proj t p := hx.2.trans (sub_eq_zero.mp (hc t ht)).symm
  have hh : length K hv t ^ 2 < 4 * dist x p ^ 2 := by
    nlinarith [length_pos K hv t]
  obtain ⟨c,hl,hr⟩ := exists_between hh
  obtain ⟨d,hd,h₁⟩ := mass_local_upper K hv hl
  obtain ⟨e,he',h₂⟩ := concurrent_lower K hv hp hx.1 he hr
  let δ := min d e / 2
  have hd' : δ < d := by unfold δ; linarith [min_le_left d e]
  have he'' : δ < e := by unfold δ; linarith [min_le_right d e]
  have hδ : 0 < δ := by unfold δ; positivity
  let u := max a (t-δ)
  let v := min b (t+δ)
  have hu : a ≤ u := le_max_left _ _
  have hv' : v ≤ b := min_le_left _ _
  have hu' : t-δ ≤ u := le_max_right _ _
  have hv'' : v ≤ t+δ := min_le_right _ _
  have huv : u < v := max_lt (lt_min hab (by linarith [ht.1]))
    (lt_min (by linarith [ht.2]) (by linarith))
  have hl' := h₂ u v (by linarith) huv (by linarith) (hc u ⟨hu, by linarith⟩)
    (hc v ⟨by linarith,hv'⟩)
  exact hl'.not_ge ((loss_global K hv huv.le).trans (h₁ u v (by linarith) huv (by linarith)))

theorem concurrent_midpoint (t : ℝ) (ht : t ∈ Icc a b)
    (x : Plane) (hx : x ∈ K.chord t (unit K hv)) :
    p+p-x ∈ K.chord t (unit K hv) := by
  have hh (z : Plane) (hz : z ∈ K.chord t (unit K hv)) :
      2 * |side (t:Angle) z - side (t:Angle) p| ≤ length K hv t := by
    have he : proj (t:Angle) z = proj t p := hz.2.trans (sub_eq_zero.mp (hc t ht)).symm
    rw [← side_distance he]
    exact concurrent_half_length K hv hab p hp hc t ht z hz
  obtain ⟨y,hy,z,hz,hd,_⟩ := ends (K.level_spec t (unit K hv)).1
  change side (t:Angle) z - side (t:Angle) y = length K hv t at hd
  have he : proj (t:Angle) (p+p-x) = K.level t (unit K hv) := by
    rw [map_sub,map_add,sub_eq_zero.mp (hc t ht),hx.2,add_sub_cancel_right]
  refine ⟨between hy.1 hz.1 (hy.2.trans he.symm) (hz.2.trans he.symm) ?_ ?_,he⟩
  · rw [map_sub,map_add]
    linarith [hh x hx,le_abs_self (side (t:Angle) x - side (t:Angle) p),
      hh z hz,le_abs_self (side (t:Angle) z - side (t:Angle) p)]
  · rw [map_sub,map_add]
    linarith [hh x hx,neg_le_abs (side (t:Angle) x - side (t:Angle) p),
      hh y hy,neg_le_abs (side (t:Angle) y - side (t:Angle) p)]
end
end PoissonPolygons.Pardon.Sweep
