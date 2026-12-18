module
public import PardonAudit.LiftBase
open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons.Pardon.Lift
@[expose] public section

open Body

variable {T : Transform} {t s : ℝ}
theorem carries (hd : (lin T).det = 1) (he : w T t = ‖w T t‖ • e s) :
    Carries T (n t) (n s) := by
  intro x y
  have hh : proj (n t) y - proj (n t) x =
      ‖w T t‖ * (proj (n s) (T y) - proj (n s) (T x)) := by
    have hc := det_cross T hd (e t) (y-x)
    rw [lin_sub,← show w T t = lin T (e t) from rfl,he] at hc
    simp only [proj_cross,cross,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] at hc ⊢
    linear_combination -hc
  rw [← sub_nonneg,hh,mul_nonneg_iff_of_pos_left (w_pos T t),sub_nonneg]

theorem chord_dist (T : Transform) {x y : Plane} (h : proj (n t) x = proj (n t) y) :
    dist (T x) (T y) = ‖w T t‖ * dist x y := by
  have hc : cos t * (x-y) 1 - sin t * (x-y) 0 = 0 := by
    simp [proj_cross,cross,e] at h
    simp only [PiLp.sub_apply]
    linarith
  let k := cos t * (x-y) 0 + sin t * (x-y) 1
  have hh : x-y = k • e t := by
    ext i
    fin_cases i <;> simp only [PiLp.smul_apply,smul_eq_mul,k]
    · change (x-y) 0 = _ * cos t
      linear_combination -(x-y) 0 * cos_sq_add_sin_sq t - sin t * hc
    · change (x-y) 1 = _ * sin t
      linear_combination -(x-y) 1 * cos_sq_add_sin_sq t + cos t * hc
  rw [dist_eq_norm,dist_eq_norm,← lin_sub,hh,map_smul,norm_smul,norm_smul,norm_e,mul_one,mul_comm]
  rfl

theorem chord_le {S : Set Plane} (K : Body) (hv : 1 < K.V) (hs : S ⊆ K.carrier)
    (ha : ∀ p t, A S p t = depth (n t) K p)
    (hd : (lin T).det = 1) (he : w T t = ‖w T t‖ • e s) :
    (chordLength S (exp (-1)) (n t))^2 ≤
      |1 / ‖w T t‖^2| * (chordLength (imageBody T K).carrier (exp (-1)) (n s))^2 := by
  have hm := affine_preserving T hd
  have hv' : 1 < volume.real (imageBody T K).carrier :=
    (area_image hm K.carrier).symm ▸ (show 1 < volume.real K.carrier from hv)
  rw [abs_of_pos (by have := w_pos T t; positivity : 0 < 1 / ‖w T t‖^2),one_div,inv_mul_eq_div,
    ← div_pow]
  unfold chordLength
  rw [if_pos (exp_lt_exp.mpr (neg_lt_neg hv')),one_div,log_inv,log_exp,neg_neg]
  split
  · apply pow_le_pow_left₀ Metric.diam_nonneg
    apply Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg (w_pos T t).le)
    let R := {z ∈ (imageBody T K).carrier | areaAt (imageBody T K).carrier z (n s) = 1}
    have hR : Bornology.IsBounded R :=
      (imageBody T K).compact.isBounded.subset (fun _ hz => hz.1)
    have mem (x : Plane) (hx : x ∈ S) (hx' : A S x t = 1) : T x ∈ R := by
      refine ⟨⟨x,hs hx,rfl⟩,?_⟩
      change depth (n s) (imageBody T K) (T x) = 1
      rw [depth_image hm (carries hd he),← ha,hx']
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
    have hp : proj (n t) x = proj (n t) y :=
      (tail_strict (n t) K).injOn (mem_image_of_mem _ (hs hx)) (mem_image_of_mem _ (hs hy))
        (((ha x t).symm.trans hx').trans ((ha y t).symm.trans hy').symm)
    rw [le_div_iff₀ (w_pos T t),mul_comm,← chord_dist T hp]
    exact Metric.dist_le_diam_of_mem hR (mem x hx hx') (mem y hy hy')
  · simp [sq_nonneg]
end
end PoissonPolygons.Pardon.Lift
