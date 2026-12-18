module
public import PardonAudit.EndpointAngles
public import PardonAudit.NormalizeTriangle

open MeasureTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
open Body

variable (K : Body) {u v t r : ℝ}

theorem cut_det {a : Angle} {h : ℝ} (hh : h ≤ 0) (h0 : (0 : Plane) ∈ K.carrier)
    {x y : Plane} (hx : x ∈ cut a K h) (hy : y ∈ cut a K h) :
    |cross2 x y| ≤ 2 * volume.real (cut a K h) := by
  apply det_bound _ (cut_finite a K h) ⟨by simpa using hh,h0⟩ hx hy
  exact (convex_halfSpace_ge (proj a).isLinear h).inter K.convex

theorem origin_depth_le {t : ℝ} (hv : 1 < K.V)
    (h : (0 : Plane) ∈ cap t K ⟨1,zero_le_one,hv.le⟩) :
    depth t K 0 ≤ 1 := by
  have he := sublevel_eq_cap t K ⟨1,zero_le_one,hv.le⟩
  rw [← he] at h
  exact h.1

theorem origin_depth_two (hv : 1 < K.V) (hv' : v ≤ u + π) (ht : t ∈ Icc u v)
    (h : (0 : Plane) ∈ cap u K ⟨1,zero_le_one,hv.le⟩ ∩ cap v K ⟨1,zero_le_one,hv.le⟩) :
    depth t K 0 ≤ 2 := by
  have he := depth_le_sum K (a := u-π/2) (b := v-π/2) (t := t-π/2)
    (by linarith) ⟨by linarith [ht.1],by linarith [ht.2]⟩ 0
  simp only [auditNormal,sub_add_cancel] at he
  exact he.trans ((add_le_add (origin_depth_le K hv h.1) (origin_depth_le K hv h.2)).trans_eq
    (by norm_num))

/-- The lower of zero and the unit level selects a cap which contains
the chord, the origin and the nonnegative half of each centered diameter. -/
theorem cap_min_area (hv : 1 < K.V) (h : depth t K 0 ≤ 2) :
    volume.real (cut t K (min 0 (K.level t ⟨1,zero_le_one,hv.le⟩))) ≤ 2 := by
  rcases min_choice (0 : ℝ) (K.level t ⟨1,zero_le_one,hv.le⟩) with he|he
  · rw [he]
    simpa only [depth,map_zero] using h
  rw [he]
  exact (cap_area t K ⟨1,zero_le_one,hv.le⟩).le.trans (by norm_num)

theorem disk_norm_bound {a : Angle} {h : ℝ} (hh : h ≤ 0) (hr : 0 < r)
    (hd : Metric.closedBall (0 : Plane) r ⊆ K.carrier)
    (ha : volume.real (cut a K h) ≤ 2) {z : Plane} (hz : z ∈ cut a K h) :
    ‖z‖ ≤ 4 / r := by
  let p := r • normal (transverse z)
  have hn : ‖p‖ = r := by unfold p; rw [norm_smul,norm_normal,mul_one,
    Real.norm_eq_abs,abs_of_pos hr]
  have h0 := hd (Metric.mem_closedBall_self hr.le)
  have he : |cross2 z p| = ‖z‖ * r := by
    rw [cross2_transverse]
    simp only [p,map_smul,proj_normal,smul_eq_mul,mul_one]
    exact abs_of_nonneg (by positivity)
  have ht {x : Plane} (hx : ‖x‖ = r) (hp : 0 ≤ proj a x) : |cross2 z x| ≤ 4 := by
    have hm : x ∈ K.carrier := hd (by rw [Metric.mem_closedBall,dist_zero_right,hx])
    exact (cut_det K hh h0 hz ⟨hh.trans hp,hm⟩).trans (by linarith)
  rw [le_div_iff₀ hr,← he]
  rcases le_total 0 (proj a p) with hp|hp
  · exact ht hn hp
  have hm := ht (x := -p) (by rwa [norm_neg]) (by rw [map_neg]; linarith)
  rwa [cross2_transverse,map_neg,mul_neg,abs_neg,← cross2_transverse] at hm

/-- Each endpoint supplies a single fixed reference vector, independent of t. -/
theorem reference (hv : 1 < K.V) (u : ℝ)
    (h : (0 : Plane) ∈ cap u K ⟨1,zero_le_one,hv.le⟩) :
    ∃ w : Plane, ∀ z ∈ K.carrier, 0 ≤ proj u z →
      ‖z‖ ≤ ‖w‖ ∧ |cross2 w z| ≤ 2 := by
  have h0 : (0 : Plane) ∈ cut u K 0 := ⟨by simp,h.2⟩
  have hc : IsCompact (cut u K 0) :=
    K.compact.inter_left (isClosed_le continuous_const (proj u).continuous)
  obtain ⟨w,hw,hmax⟩ := hc.exists_isMaxOn ⟨0,h0⟩ continuous_norm.continuousOn
  have ha := origin_depth_le K hv h
  rw [depth,map_zero] at ha
  refine ⟨w,fun z hz hp => ⟨hmax ⟨hp,hz⟩,?_⟩⟩
  exact (cut_det K le_rfl h0.2 hw ⟨hp,hz⟩).trans (mul_le_mul_of_nonneg_left ha
    (by norm_num) |>.trans_eq (mul_one _))

end
end PoissonPolygons.Pardon
