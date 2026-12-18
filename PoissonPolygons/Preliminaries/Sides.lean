module
public import PoissonPolygons.Preliminaries.Support
public import PoissonPolygons.Preliminaries.VisibleBase
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.LinearCombination

open Real Set Filter Topology
noncomputable section
namespace PoissonPolygons
@[expose] public section

/-- A supporting line contains two distinct generators. Collinear generators
on the same line still give just one normal direction. -/
def SideNormal (s : Finset Plane) (θ : Angle) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ proj θ x = support (s : Set Plane) θ ∧
    proj θ y = support (s : Set Plane) θ

/-- The derivative of the angular projection, i.e. projection on the positive tangent. -/
def slopeAt (θ : Angle) (x : Plane) := x 0 * (-θ.sin) + x 1 * θ.cos

theorem proj_components (θ : Angle) (x : Plane) :
    proj θ x = x 0 * θ.cos + x 1 * θ.sin := by
  rw [proj,innerSL_apply_apply,EuclideanSpace.inner_eq_star_dotProduct]
  simp [normal,dotProduct,Fin.sum_univ_two]

theorem proj_slope_inj {θ : Angle} {x y : Plane}
    (h : proj θ x = proj θ y) (k : slopeAt θ x = slopeAt θ y) : x = y := by
  simp only [proj_components] at h
  unfold slopeAt at k
  have hc := θ.cos_sq_add_sin_sq
  apply PiLp.ext
  intro i
  fin_cases i
  · change x 0 = y 0
    linear_combination θ.cos * h - θ.sin * k - (x 0 - y 0) * hc
  · change x 1 = y 1
    linear_combination θ.sin * h + θ.cos * k - (x 1 - y 1) * hc

theorem proj_add (θ φ : Angle) (x : Plane) :
    proj (θ + φ) x = proj θ x * φ.cos + slopeAt θ x * φ.sin := by
  rw [proj_components,proj_components,Angle.cos_add,Angle.sin_add,slopeAt]
  ring

theorem proj_deriv (x : Plane) (a : ℝ) :
    HasDerivAt (fun t : ℝ => proj t x) (slopeAt a x) a := by
  simp only [proj_components,slopeAt,Angle.cos_coe,Angle.sin_coe]
  exact ((hasDerivAt_cos a).const_mul _).add ((hasDerivAt_sin a).const_mul _)

theorem support_eq_of_max {s : Finset Plane} {x : Plane} {θ : Angle}
    (hx : x ∈ s) (hm : ∀ y ∈ s, proj θ y ≤ proj θ x) :
    support (s : Set Plane) θ = proj θ x := by
  rw [support_max s ⟨x,hx⟩]
  exact le_antisymm (Finset.sup'_le _ _ hm) (Finset.le_sup' _ hx)

theorem slope_eq_of_diff {s : Finset Plane} {x : Plane} {a : ℝ}
    (hx : x ∈ s) (he : proj a x = support (s : Set Plane) a)
    (hd : DifferentiableAt ℝ (fun t : ℝ => support (s : Set Plane) t) a) :
    slopeAt a x = deriv (fun t : ℝ => support (s : Set Plane) t) a := by
  let f := fun t : ℝ => support (s : Set Plane) t
  have hm : IsLocalMin (fun t : ℝ => f t - proj t x) a := by
    refine Eventually.of_forall fun t => ?_
    change f a - proj a x ≤ f t - proj t x
    rw [he,show f a = support (s : Set Plane) a from rfl,sub_self]
    exact sub_nonneg.mpr (le_support s.finite_toSet.isCompact hx _)
  exact (sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hd.hasDerivAt.sub (proj_deriv x a)))).symm

/-- The support function changes derivative exactly at the outer normals of sides. -/
theorem sideNormal_iff_not_diff (s : Finset Plane) (hs : s.Nonempty) (a : ℝ) :
    SideNormal s a ↔ ¬ DifferentiableAt ℝ (fun t : ℝ => support (s : Set Plane) t) a := by
  constructor
  · rintro ⟨x,hx,y,hy,hne,he,hf⟩ hd
    exact hne (proj_slope_inj (he.trans hf.symm)
      ((slope_eq_of_diff hx he hd).trans (slope_eq_of_diff hy hf hd).symm))
  · contrapose!
    intro hn
    obtain ⟨x,hx,he⟩ := support_attained s.finite_toSet.isCompact (Finset.coe_nonempty.mpr hs) a
    apply (proj_deriv x a).differentiableAt.congr_of_eventuallyEq
    have hh : ∀ᶠ t : ℝ in 𝓝 a, ∀ y ∈ s, proj t y ≤ proj t x := by
      apply (eventually_all_finset s).mpr
      intro y hy
      by_cases h : x = y
      · exact Eventually.of_forall fun _ => h ▸ le_rfl
      have hlt : proj a y < proj a x := by
        rw [he]
        exact (le_support s.finite_toSet.isCompact hy _).lt_of_ne
          (fun hf => hn ⟨x,hx,y,hy,h,he,hf⟩)
      exact ((proj_deriv y a).continuousAt.eventually_lt
        (proj_deriv x a).continuousAt hlt).mono fun _ ht => ht.le
    exact hh.mono fun _ ht => support_eq_of_max hx ht
