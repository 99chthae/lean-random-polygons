module
public import PoissonPolygons.Preliminaries.SingleCapFrame
public import PoissonPolygons.Preliminaries.SingleCapChord
open MeasureTheory Set Real TopologicalSpace
noncomputable section
namespace PoissonPolygons.Pardon
public section
open Body

/-- The entire closed cutting chord has the specified image. The half-plane
is transported with its orientation, and a supporting point of any top face
can be used as the apex of the inscribed triangle. -/
theorem single_map (K : Body) (hv : 2 ≤ K.V) (a : Angle) :
    ∃ (T : Transform) (h : ℝ), (lin T).det = 1 ∧ 0 < h ∧
      (∃ m : ℝ, 0 < m ∧ ∀ x, proj a x = K.level a (K.oneArea hv) + T x 1 * m) ∧
      T '' K.chord a (K.oneArea hv) = {u | u 1 = 0 ∧ u 0 ∈ Icc 0 1} ∧
      T '' cap a K (K.oneArea hv) = cut firstDir (imageBody T K) 0 ∧
      !₂[(1:ℝ)/2,h] ∈ T '' cap a K (K.oneArea hv) ∧
      ∀ p ∈ T '' K.carrier, p 1 ≤ h := by
  let r := K.oneArea hv
  let S := K.chord a r
  let l := K.level a r
  have hc : IsCompact S := K.chord_compact _ _
  have hl : 0 < Metric.diam S := K.ell_pos hv a
  obtain ⟨z,hz,hmax⟩ := K.compact.exists_isMaxOn (K.full.mono interior_subset)
    (proj a).continuous.continuousOn
  have hhigh : l < proj a z := by
    by_contra! h
    have hu : cap a K r ⊆ {x | proj a x = l} := by
      intro x hx
      exact le_antisymm ((hmax hx.2).trans h) hx.1
    have hzero := measure_mono_null hu (level_null a l)
    have ha : volume.real (cap a K r) = 1 := cap_area a K r
    simp [measureReal_def,hzero] at ha
  have pair : ∃ p ∈ S, ∃ q ∈ S, Metric.diam S = dist p q ∧
      0 < Frame.cross (q-p) (z-p) := by
    obtain ⟨p,hp,q,hq,_,hd⟩ := diam_attained hc (K.chord_nonempty _ _)
    have hne : q-p ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (hl.trans_eq hd)).symm
    have hz' : 0 < proj a (z-p) := by rw [map_sub,hp.2];exact sub_pos.mpr hhigh
    have hzero : proj a (q-p) = 0 := by rw [map_sub,hp.2,hq.2,sub_self]
    rcases (Frame.transverse hne hzero hz').lt_or_gt with h|h
    · refine ⟨q,hq,p,hp,hd.trans (dist_comm _ _),?_⟩
      simp only [Frame.cross,PiLp.sub_apply] at h ⊢
      linear_combination h
    exact ⟨p,hp,q,hq,hd,h⟩
  obtain ⟨p,hp,q,hq,hd,hpos⟩ := pair
  have he : proj a q = proj a p := hq.2.trans hp.2.symm
  obtain ⟨T,b,m,hT,hb,hm,ht,hbase,hcoord⟩ := Frame.apex_frame he (hp.2.trans_lt hhigh) hpos
  have hy (x : Plane) : proj a x = l + T x 1 * m := (hcoord x).trans (by rw [hp.2])
  have hor (x : Plane) : l ≤ proj a x ↔ 0 ≤ proj firstDir (T x) := by
    rw [hy,vertical,le_add_iff_nonneg_right,mul_nonneg_iff_of_pos_right hm]
  refine ⟨T,b,hT,hb,⟨m,hm,hy⟩,?_,?_,⟨z,⟨hhigh.le,hz⟩,ht⟩,?_⟩
  · have hb' (x : ℝ) : !₂[x,0] ∈ T '' S ↔ x ∈ Icc 0 1 := by
      rw [← hbase,T.injective.mem_set_image]
      exact diameter_line hc (chord_convex K a r) hp hq hd hl x
    ext u
    by_cases h : u 1 = 0
    · have h' : !₂[u 0,0] = u := by ext i;fin_cases i <;> simp [h]
      change u ∈ T '' S ↔ u 1 = 0 ∧ u 0 ∈ Icc 0 1
      rw [and_iff_right h,← hb',h']
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hh : proj a x = l := hx.2
      rw [hy,add_eq_left,mul_eq_zero] at hh
      exact False.elim (h (hh.resolve_right hm.ne'))
    exact fun hx => False.elim (h hx.1)
  · ext u
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(hor x).mp hx.1,x,hx.2,rfl⟩
    rintro ⟨hx,x,hx',rfl⟩
    exact ⟨x,⟨(hor x).mpr hx,hx'⟩,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  have hh : proj a x ≤ proj a z := hmax hx
  rw [hy,hy,ht,add_le_add_iff_left,mul_le_mul_iff_left₀ hm] at hh
  exact hh

end
end PoissonPolygons.Pardon
