module
public import PardonAudit.GrowthClosure

/-! # Chord growth, Pardon (2011), Lemmas 3.6 and 3.7 -/

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
public section
open Body Growth

namespace Growth

theorem flip_proj (a : Angle) (x : Plane) :
    proj (a + (π : Angle)) x = -proj a x := by
  have he : normal (a + (π : Angle)) = -normal a := by
    ext i
    fin_cases i <;> simp [normal, Angle.cos_add_pi, Angle.sin_add_pi]
  rw [proj_eq, he, inner_neg_right, proj_eq]

theorem flip_slice (K : Body) (a : Angle) (u : ℝ) :
    slice K (a + (π : Angle)) (-u) = slice K a u := by
  ext x
  simp [slice,flip_proj]

theorem flip_area (K : Body) (a : Angle) (u : ℝ) :
    tailArea (a + (π : Angle)) K (-u) = K.V - tailArea a K u := by
  have he : cut (a + (π : Angle)) K (-u) =ᵐ[volume] K.carrier \ cut a K u := by
    have hh : ∀ᵐ x ∂(volume : Measure Plane), proj a x ≠ u :=
      ae_iff.mpr (by simpa using level_null a u)
    filter_upwards [hh] with x hx
    apply propext
    change x ∈ cut (a + (π : Angle)) K (-u) ↔ x ∈ K.carrier \ cut a K u
    rcases lt_or_gt_of_ne hx with h|h
    · simp [cut,flip_proj,h.le,h.not_ge]
    · simp [cut,flip_proj,h.le,h.not_ge]
  rw [V,tailArea,tailArea,← measureReal_diff (show cut a K u ⊆ K.carrier from inter_subset_right) (cut_meas a K u)
    K.compact.measure_lt_top.ne]
  exact congrArg ENNReal.toReal (measure_congr he)

theorem flip_image {K : Body} {a : Angle} {u : ℝ} (hu : u ∈ proj a '' K.carrier) :
    -u ∈ proj (a + (π : Angle)) '' K.carrier := by
  obtain ⟨x,hx,rfl⟩ := hu
  exact ⟨x,hx,flip_proj a x⟩

/-- Apply the parallel-cap comparison on the opposite side. No chord
length is replaced by the zero value at the far cutoff. -/
theorem reverse_growth {K : Body} {a : Angle} {u v : ℝ}
    (hu : u ∈ proj a '' K.carrier) (hv : v ∈ proj a '' K.carrier)
    (huv : u < v) (h₀ : 0 < tailArea a K u) (hV : 2 * tailArea a K u ≤ K.V) :
    Metric.diam (slice K a v) ≤ 2 * Metric.diam (slice K a u) := by
  have hp : 0 < K.V - tailArea a K u := by linarith
  have hb := cap_area (flip_image hu) (flip_image hv) (neg_lt_neg huv)
    (by rw [flip_area]; exact hp) (by rw [flip_area]; linarith)
  rw [flip_area,flip_area,flip_slice,flip_slice] at hb
  refine le_of_sq_le_sq ((mul_le_mul_iff_left₀ hp).mp (hb.trans ?_))
    (mul_nonneg (by norm_num) Metric.diam_nonneg)
  have hn : 0 ≤ tailArea a K v := measureReal_nonneg
  rw [mul_pow,mul_assoc,mul_left_comm]
  nlinarith [mul_nonneg (sq_nonneg (Metric.diam (slice K a u)))
    (show 0 ≤ 4 * (K.V - tailArea a K u) - (K.V - tailArea a K v) by linarith)]

end Growth

/-- Pardon, Lemma 3.6, on the full domain of defined quotients. -/
theorem lemma36 : Lemma36 := by
  intro S hs a x y hy hyx hx
  have hx' := hy.trans_le hyx
  have px := neg_pos.mpr (log_neg hx' hx)
  have py := neg_pos.mpr (log_neg hy (hyx.trans_lt hx))
  rcases hyx.eq_or_lt with rfl|hyx
  · exact le_rfl
  by_cases hcut : exp (-volume.real S) < y
  · have hl := (lt_log_iff_exp_lt hy).mpr hcut
    have hV : 0 < volume.real S := by linarith
    obtain ⟨K,he,hk,hi,ha⟩ := close_body hs hV
    obtain ⟨u,hu,hu',_,hwu⟩ := coordinate hs.2 he hi ha hk a (hcut.trans hyx) hx.le
    obtain ⟨v,hv,hv',_,hwv⟩ := coordinate hs.2 he hi ha hk a hcut (hyx.trans hx).le
    have hlog := log_lt_log hy hyx
    have huv : v < u := (tail_strict a K).lt_iff_gt hu hv |>.mp (by linarith)
    have hbound := cap_area hu hv huv (hu'.trans_gt px) (by linarith)
    rw [hu',hv'] at hbound
    rw [hwu hx,hwv (hyx.trans hx),div_le_div_iff₀ (sqrt_pos.mpr py) (sqrt_pos.mpr px)]
    refine le_of_sq_le_sq ?_ (mul_nonneg Metric.diam_nonneg (sqrt_nonneg _))
    rwa [mul_pow,mul_pow,sq_sqrt px.le,sq_sqrt py.le]
  · have hn : 0 ≤ f S a x := by unfold f chordLength; split <;> simp [Metric.diam_nonneg]
    rw [show f S a y = 0 by rw [f,chordLength,if_neg hcut], zero_div]
    exact div_nonneg hn (sqrt_nonneg _)

/-- Pardon, Lemma 3.7, including a flat supporting face at y = 1. -/
theorem lemma37 : Lemma37 := by
  intro S hs a x y hx hxy hy hV
  rcases hxy.eq_or_lt with rfl|hxy
  · have hn : 0 ≤ f S a x := by unfold f chordLength; split <;> simp [Metric.diam_nonneg]
    linarith
  rw [one_div,log_inv] at hV
  have px := neg_pos.mpr (log_neg hx (hxy.trans_le hy))
  have hv : 0 < volume.real S := by linarith
  have hcut : exp (-volume.real S) < x := (lt_log_iff_exp_lt hx).mp (by linarith)
  obtain ⟨K,he,hk,hi,ha⟩ := close_body hs hv
  obtain ⟨u,hu,hu',_,hwu⟩ := coordinate hs.2 he hi ha hk a hcut (hxy.trans_le hy).le
  obtain ⟨v,hw,hw',hwv,_⟩ := coordinate hs.2 he hi ha hk a (hcut.trans hxy) hy
  have hlog := log_lt_log hx hxy
  have huv : u < v := (tail_strict a K).lt_iff_gt hw hu |>.mp (by linarith)
  rw [hwu (hxy.trans_le hy)]
  exact hwv.trans (reverse_growth hu hw huv (hu'.trans_gt px) (by linarith))

end
end PoissonPolygons.Pardon
