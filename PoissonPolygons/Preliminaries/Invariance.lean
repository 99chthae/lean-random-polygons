module
public import PoissonPolygons.Preliminaries.Reflection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open PoissonPolygons Body MeasureTheory Set Real
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section

/-- Pardon Proposition 4.1 (4.1). Radian coordinates are rotated globally
from tangent lines to normals. Carries expresses the action on oriented lines. -/
def Proposition41 : Prop :=
  ∀ (T : Transform), (lin T).det = 1 → ∀ (φ : Angle ≃ₜ Angle),
    (∀ a, Carries T a (φ a)) → ∀ (S : Set Plane), BoundedConvex S →
    ∀ x ∈ Icc (0 : ℝ) 1,
      (volume : Measure Angle).withDensity
        (fun a => ENNReal.ofReal ((chordLength (T '' S) x a)^2)) =
      ((volume : Measure Angle).withDensity
        (fun a => ENNReal.ofReal ((chordLength S x a)^2))).map φ

theorem mu_positive_det (h41 : Proposition41) (T : Transform) (h : (lin T).det = 1)
    (φ : Angle ≃ₜ Angle) (hφ : ∀ a, Carries T a (φ a)) (K : Body)
    (hv : 2 ≤ K.V) (hv' : 2 ≤ (imageBody T K).V) :
    (imageBody T K).mu hv' = (K.mu hv).map φ := by
  have hh := h41 T h φ hφ K.carrier ⟨K.compact.isBounded,K.convex⟩ (exp (-1))
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (by norm_num)⟩
  change (volume : Measure Angle).withDensity
      (fun a => ENNReal.ofReal ((chordLength (imageBody T K).carrier (exp (-1)) a)^2)) = _ at hh
  simp only [chordLength_eq K hv, chordLength_eq (imageBody T K) hv'] at hh
  exact hh

theorem mu_affine (h41 : Proposition41) (T : Transform) (h : |(lin T).det| = 1)
    (φ : Angle ≃ₜ Angle) (hφ : ∀ a, Carries T a (φ a)) (K : Body)
    (hv : 2 ≤ K.V) (hv' : 2 ≤ (imageBody T K).V) :
    (imageBody T K).mu hv' = (K.mu hv).map φ := by
  rcases le_total 0 (lin T).det with hp|hn
  · rw [abs_of_nonneg hp] at h
    exact mu_positive_det h41 T h φ hφ K hv hv'
  rw [abs_of_nonpos hn] at h
  have hd : (lin (T.trans mirror)).det = 1 := by
    change ((lin mirror).comp (lin T)).det = 1
    rw [LinearMap.det_comp, show (lin mirror).det = -1 from mirror_det, neg_one_mul, h]
  let ψ := φ.trans (Homeomorph.neg Angle)
  have hc : ∀ a, Carries (T.trans mirror) a (ψ a) := fun a x y =>
    (hφ a x y).trans (mirror_normal (φ a) (T x) (T y))
  have he : imageBody (T.trans mirror) K = imageBody mirror (imageBody T K) := by
    have hh : (T.trans mirror) '' K.carrier = mirror '' (T '' K.carrier) :=
      (Set.image_image mirror T K.carrier).symm
    unfold imageBody
    congr 1
  have hv'' : 2 ≤ (imageBody (T.trans mirror) K).V := by
    rw [he]
    exact hv'.trans (area_image mirror_preserves (imageBody T K).carrier).symm.le
  have hi := mu_positive_det h41 (T.trans mirror) hd ψ hc K hv hv''
  simp only [he] at hi
  apply measurableEmbedding_neg.map_injective
  rw [← mu_mirror _ hv' (he ▸ hv''), hi, Measure.map_map measurable_neg φ.continuous.measurable]
  rfl

def pullNormal (T : Transform) (a : Angle) : Plane :=
  ContinuousLinearMap.adjoint (lin T.symm).toContinuousLinearMap (normal a)

theorem pull_apply (T : Transform) (a : Angle) (x y : Plane) :
    ⟪T x - T y, pullNormal T a⟫ = proj a x - proj a y := by
  rw [pullNormal, ContinuousLinearMap.adjoint_inner_right]
  change ⟪lin T.symm (T x - T y), normal a⟫ = _
  rw [lin_sub, T.symm_apply_apply, T.symm_apply_apply, inner_sub_left, proj_eq, proj_eq]

def z (T : Transform) (a : Angle) : ℂ :=
  ⟨pullNormal T a 0, pullNormal T a 1⟩

theorem z_scaled (T : Transform) (a : Angle) :
    ‖z T a‖ • normal ((z T a).arg : Angle) = pullNormal T a := by
  ext i
  fin_cases i
  · simp [normal, z]
  · simp [normal, z]

theorem z_ne (T : Transform) (a : Angle) : z T a ≠ 0 := by
  intro h
  have he := pull_apply T a (normal a) 0
  rw [← z_scaled, h, norm_zero, zero_smul, inner_zero_right, proj_normal, map_zero, sub_zero] at he
  exact zero_ne_one he

def direction (T : Transform) (a : Angle) : Angle := ((z T a).arg : Angle)

theorem direction_cont (T : Transform) : Continuous (direction T) := by
  have hp : Continuous (pullNormal T) :=
    (ContinuousLinearMap.adjoint (lin T.symm).toContinuousLinearMap).continuous.comp
      continuous_normal
  have hz : Continuous (z T) := by
    have eq : z T = fun a => (pullNormal T a 0 : ℂ) + (pullNormal T a 1 : ℂ) * Complex.I := by
      funext a
      apply Complex.ext <;> simp [z]
    rw [eq]
    fun_prop
  exact continuous_iff_continuousAt.mpr fun a =>
    (Complex.continuousAt_arg_coe_angle (z_ne T a)).comp hz.continuousAt

theorem carries_direction (T : Transform) (a : Angle) : Carries T a (direction T a) := by
  intro x y
  have he := pull_apply T a y x
  rw [← z_scaled, real_inner_smul_right, inner_sub_left, ← proj_eq, ← proj_eq] at he
  rw [← sub_nonneg, ← he, mul_nonneg_iff_of_pos_left (norm_pos_iff.mpr (z_ne T a)), sub_nonneg]
  rfl

theorem direction_left (T : Transform) (a : Angle) :
    direction T.symm (direction T a) = a := by
  let b := direction T.symm (direction T a)
  have he (x y : Plane) : proj a x ≤ proj a y ↔ proj b x ≤ proj b y := by
    simpa [b] using (carries_direction T a x y).trans
      (carries_direction T.symm (direction T a) (T x) (T y))
  have sub : ⟪normal b, normal a⟫ ≤ 1 := by
    have h := norm_sub_sq_real (normal b) (normal a)
    rw [norm_normal, norm_normal] at h
    nlinarith [sq_nonneg ‖normal b - normal a‖]
  have rev := (he (normal b) (normal a)).mp (by rw [proj_normal,proj_eq]; exact sub)
  rw [proj_normal, proj_eq] at rev
  have eq : normal b = normal a := by
    have h := norm_sub_sq_real (normal a) (normal b)
    rw [norm_normal, norm_normal] at h
    exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (normal a - normal b)]))).symm
  suffices ∀ c d : Angle, normal c = normal d → c = d from this b a eq
  intro c d
  induction c using Angle.induction_on with
  | _ x =>
    induction d using Angle.induction_on with
    | _ y =>
      intro e
      exact Angle.cos_sin_inj (by simpa [normal] using congrArg (fun p : Plane => p 0) e)
        (by simpa [normal] using congrArg (fun p : Plane => p 1) e)

def normalAction (T : Transform) : Angle ≃ₜ Angle where
  toFun := direction T
  invFun := direction T.symm
  left_inv := direction_left T
  right_inv := direction_left T.symm
  continuous_toFun := direction_cont T
  continuous_invFun := direction_cont T.symm

theorem volume_large (T : Transform) (h : |(lin T).det| = 1) (K : Body) (hv : 2 ≤ K.V) :
    2 ≤ (imageBody T K).V := by
  change 2 ≤ (volume (T '' K.carrier)).toReal
  rw [volume_affine T h]
  exact hv

/-- Borel-set form of the manuscript's affine invariance, L698–704. -/
theorem affine_invariance (h41 : Proposition41) (T : Transform) (h : |(lin T).det| = 1)
    (K : Body) (hv : 2 ≤ K.V) (s : Set Angle) (hs : MeasurableSet s) :
    (imageBody T K).mu (volume_large T h K hv) (normalAction T '' s) = K.mu hv s := by
  rw [mu_affine h41 T h (normalAction T) (carries_direction T),
    Measure.map_apply (normalAction T).continuous.measurable
      ((normalAction T).measurableEmbedding.measurableSet_image' hs),
    preimage_image_eq _ (normalAction T).injective]

theorem total_invariance (h41 : Proposition41) (T : Transform) (h : |(lin T).det| = 1)
    (K : Body) (hv : 2 ≤ K.V) :
    (imageBody T K).L (volume_large T h K hv) = K.L hv := by
  have he := affine_invariance h41 T h K hv univ MeasurableSet.univ
  rw [image_univ, (normalAction T).surjective.range_eq] at he
  exact congrArg ENNReal.toReal he

end
end PoissonPolygons.Pardon
