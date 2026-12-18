module
public import PardonAudit.EndpointCaps

open MeasureTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
open Body

variable (K : Body) {u v t r : ℝ}

theorem diam_attained {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hc : IsCompact S) (hn : S.Nonempty) :
    ∃ z ∈ S, ∃ w ∈ S, ‖w‖ ≤ ‖z‖ ∧ Metric.diam S = dist z w := by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ := (hc.prod hc).exists_isMaxOn (hn.prod hn)
    (continuous_fst.dist continuous_snd).continuousOn
  have he : Metric.diam S = dist x y := by
    refine le_antisymm ?_ (Metric.dist_le_diam_of_mem hc.isBounded hx hy)
    exact Metric.diam_le_of_forall_dist_le dist_nonneg
      (fun z hz w hw => hm (show (z,w) ∈ S ×ˢ S from ⟨hz,hw⟩))
  rcases le_total ‖y‖ ‖x‖ with h|h
  · exact ⟨x,hx,y,hy,h,he⟩
  exact ⟨y,hy,x,hx,h,he.trans (dist_comm _ _)⟩

/-- Diameter realized by two points of the closed unit chord. No boundary
regularity is needed, and either point may be chosen in the case of ties. -/
theorem unit_diameter (hv : 1 < K.V) (t : ℝ) :
    let S := K.chord t ⟨1,zero_le_one,hv.le⟩
    ∃ z ∈ S, ∃ w ∈ S, ‖w‖ ≤ ‖z‖ ∧
      chordLength K.carrier (exp (-1)) t = dist z w := by
  let a : Icc 0 K.V := ⟨1,zero_le_one,hv.le⟩
  let S := K.chord t a
  have hc : IsCompact S := K.chord_compact _ _
  have hn : S.Nonempty := K.chord_nonempty _ _
  have hl : chordLength K.carrier (exp (-1)) t = Metric.diam S := by
    have hh : exp (-volume.real K.carrier) < exp (-1) := exp_lt_exp.mpr (neg_lt_neg hv)
    rw [chordLength,if_pos hh,one_div,log_inv,log_exp,neg_neg]
    congr 1
    ext z
    change z ∈ K.carrier ∧ depth t K z = 1 ↔ z ∈ K.carrier ∧ proj t z = K.level t a
    obtain ⟨h₁,h₂⟩ := K.level_spec t a
    constructor
    · rintro ⟨hz,he⟩
      exact ⟨hz,(tail_strict t K).injOn (mem_image_of_mem _ hz) h₁ (he.trans h₂.symm)⟩
    · rintro ⟨hz,he⟩
      exact ⟨hz,by rw [depth,he]; exact h₂⟩
  rw [hl]
  exact diam_attained hc hn

theorem long_endpoint (hv : 1 < K.V) (hr : 0 < r)
    (hd : Metric.closedBall (0 : Plane) r ⊆ K.carrier) (ht : depth t K 0 ≤ 2) :
    let L := chordLength K.carrier (exp (-1)) t
    0 ≤ L ∧ L ≤ 8 / r ∧ ∃ z ∈ K.carrier, L ≤ 2 * ‖z‖ ∧ L * |proj t z| ≤ 4 := by
  obtain ⟨z,hz,w,hw,hzw,he⟩ := unit_diameter K hv t
  let a : Icc 0 K.V := ⟨1,zero_le_one,hv.le⟩
  let m := min 0 (K.level t a)
  have hh : m ≤ 0 := min_le_left _ _
  have hz' : z ∈ cut t K m := ⟨(min_le_right _ _).trans_eq hz.2.symm,hz.1⟩
  have hw' : w ∈ cut t K m := ⟨(min_le_right _ _).trans_eq hw.2.symm,hw.1⟩
  have h0 := hd (Metric.mem_closedBall_self hr.le)
  have ha := cap_min_area K hv ht
  have hdet := cut_det K hh h0 hz' hw'
  have hn := disk_norm_bound K hh hr hd ha hz'
  have hl : dist z w ≤ 2 * ‖z‖ :=
    (dist_le_norm_add_norm z w).trans (by linarith)
  dsimp only
  rw [he]
  refine ⟨dist_nonneg,?_,z,hz.1,hl,?_⟩
  · rw [le_div_iff₀ hr]
    exact (mul_le_mul_of_nonneg_right hl hr.le).trans (by linarith [(le_div_iff₀ hr).mp hn])
  exact (chord_height (t := t) (hz.2.trans hw.2.symm)).trans
    (hdet.trans ((mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by norm_num)))

/-- Four directions fixed for the entire closed arc. Two are perpendicular to
maximum-norm reference vectors, and the other two are the arc endpoints. -/
theorem endpoint_bound (hv : 1 < K.V) {u v r : ℝ} (_huv : u ≤ v) (hv' : v ≤ u + π)
    (hr : 0 < r)
    (hd : Metric.closedBall (0 : Plane) r ⊆ cap u K ⟨1,zero_le_one,hv.le⟩ ∩
      cap v K ⟨1,zero_le_one,hv.le⟩) :
    ∃ β : Fin 4 → ℝ, ∀ t ∈ Icc u v,
      let L := chordLength K.carrier (exp (-1)) (t : Angle)
      L ≤ 16 / r ∧ ∃ i, L^2 * |sin (t-β i)| ≤ 16 := by
  have h0 := hd (Metric.mem_closedBall_self hr.le)
  have hd' : Metric.closedBall (0 : Plane) r ⊆ K.carrier := fun _ h => (hd h).1.2
  obtain ⟨x,hx⟩ := reference K hv u h0.1
  obtain ⟨y,hy⟩ := reference K hv v h0.2
  refine ⟨![transverse x,transverse y,u,v],?_⟩
  intro t ht L
  obtain ⟨hl,hl',z,hz,hz',hh⟩ := long_endpoint K hv hr hd'
    (origin_depth_two K hv hv' ht h0)
  refine ⟨hl'.trans (div_le_div_of_nonneg_right (by norm_num) hr.le),?_⟩
  rcases le_or_gt 0 (proj u z) with hu|hu
  · obtain ⟨hn,ha⟩ := hx z hz hu
    exact ⟨0,near_fixed hl hz' hh hn ha⟩
  rcases le_or_gt 0 (proj v z) with h|h
  · obtain ⟨hn,ha⟩ := hy z hz h
    exact ⟨1,near_fixed hl hz' hh hn ha⟩
  rcases near_outside hl hz' hh hv' ht hu h with he|he
  · exact ⟨2,he⟩
  exact ⟨3,he⟩

theorem endpoint_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : Body) (hv : 1 < T.V) (u v r : ℝ),
      u ≤ v → v ≤ u + π → 0 < r →
      Metric.closedBall (0 : Plane) r ⊆ cap u T ⟨1,zero_le_one,hv.le⟩ ∩
        cap v T ⟨1,zero_le_one,hv.le⟩ →
      ∃ β : Fin 4 → ℝ, ∀ t ∈ Icc u v,
        let L := chordLength T.carrier (exp (-1)) (t : Angle)
        L ≤ C / r ∧ ∃ i, L^2 * |sin (t-β i)| ≤ C :=
  ⟨16,by norm_num,fun T hv _ _ _ => endpoint_bound T hv⟩

end
end PoissonPolygons.Pardon
