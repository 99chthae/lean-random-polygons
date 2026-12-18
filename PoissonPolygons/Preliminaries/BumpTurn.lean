module
public import PardonAudit.NormalizeTriangle
public import PoissonPolygons.Preliminaries.FullHull
open MeasureTheory Set Real
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body.Bump
@[expose] public section
open Pardon.Frame

def side (x y w : Plane) := cross (y-x) (w-x)

theorem side_aff (x y p q : Plane) {a b : ℝ} (h : a+b=1) :
    side x y (a • p + b • q) = a * side x y p + b * side x y q := by
  simp [side,cross]
  linear_combination ((y 1-x 1)*x 0-(y 0-x 0)*x 1) * (Eq.symm h)

theorem side_self (x y : Plane) : side x y x = 0 := by simp [side,cross]
theorem side_end (x y : Plane) : side x y y = 0 := by simp [side,cross,mul_comm]
theorem side_cyclic (x y z : Plane) : side x y z = side y z x := by simp [side,cross];ring
theorem side_swap (x y z : Plane) : side x y z = -side y x z := by simp [side,cross];ring

theorem side_convex (x y : Plane) : Convex ℝ {w | 0 < side x y w} := by
  intro p hp q hq a b ha hb h
  change 0 < side x y p at hp
  change 0 < side x y q at hq
  change 0 < side x y _
  rw [side_aff _ _ _ _ h]
  rcases ha.eq_or_lt with rfl|ha'
  · simp only [zero_add] at h
    simpa [h] using hq
  exact add_pos_of_pos_of_nonneg (mul_pos ha' hp) (mul_nonneg hb hq.le)

theorem side_insert (x y c : Plane) (hc : side x y c = 0) : Convex ℝ (insert c {w | 0 < side x y w}) := by
  apply convex_iff_openSegment_subset.mpr
  rintro p hp q hq z ⟨a,b,ha,hb,hab,rfl⟩
  rcases hp with rfl|hp <;> rcases hq with rfl|hq
  · rw [← add_smul, hab, one_smul]
    exact mem_insert _ _
  · right
    change 0 < side _ _ _
    rw [side_aff _ _ _ _ hab,hc,mul_zero,zero_add]
    exact mul_pos hb hq
  · right
    change 0 < side _ _ _
    rw [side_aff _ _ _ _ hab,hc,mul_zero,add_zero]
    exact mul_pos ha hp
  exact Or.inr (side_convex _ _ hp hq ha.le hb.le hab)

theorem bary_proj (θ : Angle) {x y z w : Plane}
    (hu : 0 < side z x w) (hv : 0 < side y z w) (hw : side x y w < 0)
    (hx : proj θ x < proj θ w) (hy : proj θ y < proj θ w) : proj θ z < proj θ w := by
  have he : side x y z • w =
      side y z w • x + side z x w • y + side x y w • z := by
    ext i
    fin_cases i <;> simp [side,cross] <;> ring
  have hsum : side x y z = side y z w + side z x w + side x y w := by
    simp [side,cross];ring
  have H := congrArg (proj θ) he
  simp only [map_add,map_smul,smul_eq_mul] at H
  rw [hsum] at H
  by_contra! h
  linarith [mul_lt_mul_of_pos_left hx hv, mul_lt_mul_of_pos_left hy hu,
    mul_le_mul_of_nonpos_left h hw.le]
end
end PoissonPolygons.Body.Bump
