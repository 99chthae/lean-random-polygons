module
public import PardonAudit.LiftAngle
open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons.Pardon.Lift
@[expose] public section

theorem lift_interval (T : Transform) (hd : (lin T).det = 1) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ a+π) :
    ∃ u v : ℝ, u ≤ v ∧ v ≤ u+π ∧ w T a = ‖w T a‖ • e u ∧ w T b = ‖w T b‖ • e v ∧
      StrictMonoOn (F T u) (Ioo a b) ∧ MapsTo (F T u) (Ioo a b) (Icc u v) ∧
      ∀ t ∈ Ioo a b, 0 < Y T u t := by
  obtain ⟨u,hu⟩ := ray T a
  have yp (t : ℝ) (ht : t ∈ Ioo a (a+π)) : 0 < Y T u t := by
    have hh : ‖w T a‖ * Y T u t = sin (t-a) := by
      have hh : cross (w T a) (w T t) = sin (t-a) :=
        (det_cross T hd _ _).trans (cross_unit a t)
      rw [hu] at hh
      simp [cross,e] at hh
      unfold Y
      linear_combination hh
    exact pos_of_mul_pos_right (hh.symm ▸ sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.1)
      (by linarith [ht.2]) : 0 < ‖w T a‖ * Y T u t) (w_pos T a).le
  have hm : StrictMonoOn (F T u) (Ioo a (a+π)) := by
    intro x hx y hy hxy
    have hh := wr T u hd x y
    have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) (by linarith [hx.1,hy.2])
    unfold F
    exact add_lt_add_right (sub_lt_sub_left (arctan_strictMono
      ((div_lt_div_iff₀ (yp y hy) (yp x hx)).mpr (by linarith))) _) _
  have hr (t : ℝ) : F T u t ∈ Icc u (u+π) := by
    unfold F
    constructor <;> linarith [arctan_lt_pi_div_two (X T u t / Y T u t),
      neg_pi_div_two_lt_arctan (X T u t / Y T u t)]
  have hs : Ioo a b ⊆ Ioo a (a+π) := Ioo_subset_Ioo le_rfl hb
  suffices ∃ v, u ≤ v ∧ v ≤ u+π ∧ w T b = ‖w T b‖ • e v ∧
      MapsTo (F T u) (Ioo a b) (Icc u v) by
    obtain ⟨v,hv,hv',hw,hf⟩ := this
    exact ⟨u,v,hv,hv',hu,hw,hm.mono hs,hf,fun t ht => yp t (hs ht)⟩
  rcases hab.eq_or_lt with rfl|ha
  · exact ⟨u,le_rfl,by linarith [pi_pos],hu,by simp [MapsTo]⟩
  rcases hb.eq_or_lt with h|h
  · refine ⟨u+π,by linarith [pi_pos],le_rfl,?_,fun t _ => hr t⟩
    have hn (t : ℝ) : e (t+π) = -e t := by
      ext i
      fin_cases i <;> simp [e]
    have hw : w T b = -w T a := by rw [h,w,hn,map_neg]; rfl
    rw [hw,norm_neg,hn,smul_neg,← hu]
  · have hh : b ∈ Ioo a (a+π) := ⟨ha,h⟩
    exact ⟨F T u b,(hr b).1,(hr b).2,direction T u (yp b hh),
      fun t ht => ⟨(hr t).1,(hm (hs ht) hh ht.2).le⟩⟩
end
end PoissonPolygons.Pardon.Lift
