module
public import PardonAudit.RigidSector

open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
public section
open Body
variable (K : Body) (hv : 1 < K.V)

theorem unique_cross {a b : ℝ} (hab : a < b) (hb : b < a+π)
    {x y : Plane} (h₁ : g K hv a x = 0) (h₂ : g K hv b x = 0)
    (h₃ : g K hv a y = 0) (h₄ : g K hv b y = 0) : x = y := by
  have hh := sine_proj b a (x-y)
  rw [map_sub,map_sub,sub_eq_zero.mpr ((sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₃).symm),
    sub_eq_zero.mpr ((sub_eq_zero.mp h₂).trans (sub_eq_zero.mp h₄).symm), abs_zero,add_zero] at hh
  by_contra h
  exact (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
    (abs_pos.mpr (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hab) (by linarith)).ne')).not_ge hh

theorem interpolate {a : ℝ} {S : Set Plane} (hc : Convex ℝ S) {x y : Plane}
    (hx : x ∈ S) (hy : y ∈ S) (h₁ : g K hv a x < 0) (h₂ : 0 < g K hv a y) :
    ∃ z ∈ S, g K hv a z = 0 := by
  let d := g K hv a y - g K hv a x
  have hd : 0 < d := sub_pos.mpr (h₁.trans h₂)
  let r := g K hv a y / d
  let s := -g K hv a x / d
  have hrs : r+s = 1 := by unfold r s; rw [← add_div,← sub_eq_add_neg,div_self hd.ne']
  refine ⟨_,hc hx hy (show 0 ≤ r by unfold r; positivity)
    (show 0 ≤ s from div_nonneg (neg_nonneg.mpr h₁.le) hd.le) hrs,?_⟩
  have he : r * g K hv a x + s * g K hv a y = 0 := by
    unfold r s
    ring
  simp only [g,map_add,map_smul,smul_eq_mul] at he ⊢
  linear_combination he + K.level a (unit K hv) * hrs

theorem cross_exists {a b : ℝ} (hl : 0 < loss K hv a b)
    (h : loss K hv a b < min 1 (K.V - 1)) :
    ∃ z ∈ interior K.carrier, g K hv a z = 0 ∧ g K hv b z = 0 := by
  obtain ⟨⟨x,hx,hxa,hxb⟩,⟨y,hy,hya,hyb⟩⟩ := sector_cross K hv h
  obtain ⟨p,hp,hpa,hpb⟩ := sector_pair K hv hl
  obtain ⟨q,hq,hqb,hqa⟩ := sector_pair K hv ((loss_swap K hv a b) ▸ hl : 0 < loss K hv b a)
  let f := proj (b : Angle)
  let c := K.level b (unit K hv)
  have hc := K.convex.interior
  obtain ⟨v,⟨hv',hv''⟩,ha⟩ := interpolate K hv
    (hc.inter (convex_halfSpace_gt f.toLinearMap.isLinear c)) ⟨hq,sub_pos.mp hqb⟩
      ⟨hx,sub_pos.mp hxb⟩ hqa hxa
  obtain ⟨u,⟨hu',hu''⟩,hb⟩ := interpolate K hv
    (hc.inter (convex_halfSpace_lt f.toLinearMap.isLinear c)) ⟨hy,sub_neg.mp hyb⟩
      ⟨hp,sub_neg.mp hpb⟩ hya hpa
  obtain ⟨z,⟨hz,hz'⟩,hz''⟩ := interpolate K hv
    (hc.inter (convex_hyperplane (proj (a : Angle)).toLinearMap.isLinear (K.level a (unit K hv))))
    ⟨hu',sub_eq_zero.mp hb⟩ ⟨hv',sub_eq_zero.mp ha⟩
    (show g K hv b u < 0 from sub_neg.mpr hu'') (sub_pos.mpr hv'')
  exact ⟨z,hz,sub_eq_zero.mpr hz',hz''⟩
theorem same_cut {a b : ℝ} (h : loss K hv a b ≤ 0) {x : Plane}
    (hx : x ∈ interior K.carrier) (ha : g K hv a x = 0) : g K hv b x = 0 := by
  let v := normal (a : Angle)
  let f (t : ℝ) := x + t • v
  have hf : Continuous f := by unfold f; fun_prop
  have hf₀ : f 0 = x := by simp [f]
  have hi : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ interior K.carrier :=
    hf.continuousAt (isOpen_interior.mem_nhds (hf₀.symm ▸ hx))
  have hg (c : ℝ) : Continuous (g K hv c) := (proj _).continuous.sub continuous_const
  have he (t : ℝ) : g K hv a (f t) = t := by
    simp [g,f,v,proj_normal,sub_eq_zero.mp ha]
  have aux {u w : ℝ} (hl : loss K hv u w ≤ 0) {y : Plane} (hy : y ∈ interior K.carrier)
      (hu : 0 < g K hv u y) (hw : g K hv w y < 0) : False := by
    have hs : U K hv u \ U K hv w ∈ 𝓝 y := by
      filter_upwards [isOpen_interior.mem_nhds hy,
        (hg u).continuousAt (Ioi_mem_nhds hu),(hg w).continuousAt (Iio_mem_nhds hw)] with z hz h₁ h₂
      change 0 < proj (u : Angle) z - K.level u (unit K hv) at h₁
      change proj (w : Angle) z - K.level w (unit K hv) < 0 at h₂
      exact ⟨⟨(sub_pos.mp h₁).le,interior_subset hz⟩,fun h => (sub_neg.mp h₂).not_ge h.1⟩
    have hpos := isOpen_interior.measure_pos volume ⟨y,mem_interior_iff_mem_nhds.mpr hs⟩
    exact hl.not_gt (ENNReal.toReal_pos (hpos.trans_le (measure_mono interior_subset)).ne'
      (measure_ne_top_of_subset (diff_subset.trans (unit_sub K hv u)) K.compact.measure_ne_top))
  rcases lt_trichotomy (g K hv b x) 0 with hb|hb|hb
  · have hh : ∀ᶠ t in 𝓝 (0:ℝ), g K hv b (f t) < 0 :=
      ((hg b).comp hf).continuousAt (Iio_mem_nhds (by simpa [hf₀]))
    obtain ⟨t,⟨ht,ht'⟩,ht''⟩ := ((eventually_nhdsWithin_of_eventually_nhds (hi.and hh)).and
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
    exact (aux h ht (by rw [he]; exact ht'') ht').elim
  · exact hb
  · have hh : ∀ᶠ t in 𝓝 (0:ℝ), 0 < g K hv b (f t) :=
      ((hg b).comp hf).continuousAt (Ioi_mem_nhds (by simpa [hf₀]))
    obtain ⟨t,⟨ht,ht'⟩,ht''⟩ := ((eventually_nhdsWithin_of_eventually_nhds (hi.and hh)).and
      (show ∀ᶠ t in 𝓝[<] (0:ℝ), t < 0 from self_mem_nhdsWithin)).exists
    rw [loss_swap] at h
    exact (aux h ht ht' (by rw [he]; exact ht'')).elim

theorem positive_loss {a b : ℝ} (hab : a < b) (hb : b < a+π) : 0 < loss K hv a b := by
  by_contra! h
  obtain ⟨x,hx,y,hy,ha,ha',hd⟩ := interior_pair K hv a (length_pos K hv a)
  have ex : g K hv a x = 0 := sub_eq_zero.mpr ha
  have ey : g K hv a y = 0 := sub_eq_zero.mpr ha'
  exact (dist_pos.mp hd) (unique_cross K hv hab hb ex (same_cut K hv h hx ex) ey (same_cut K hv h hy ey))

theorem cross_inside {a b : ℝ} (hab : a < b) (hb : b < a+π)
    (h : loss K hv a b < min 1 (K.V - 1)) {p : Plane}
    (ha : g K hv a p = 0) (hp : g K hv b p = 0) : p ∈ interior K.carrier := by
  obtain ⟨z,hz,h₁,h₂⟩ := cross_exists K hv (positive_loss K hv hab hb) h
  rwa [unique_cross K hv hab hb ha hp h₁ h₂]
end
end PoissonPolygons.Pardon.Sweep
