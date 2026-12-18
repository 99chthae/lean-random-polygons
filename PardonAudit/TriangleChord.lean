module
public import PardonAudit.TriangleArea
public import PoissonPolygons.Preliminaries.Depth
public import Mathlib.Analysis.Convex.Measure
open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons.Pardon.TriangleAudit
@[expose] public section

variable {R t : ℝ}

theorem tri_compact (R : ℝ) : IsCompact (triangle R) := by
  have hc : IsClosed (triangle R) :=
    (isClosed_le (by fun_prop : Continuous (fun p : Plane => |p 0|))
      (by fun_prop : Continuous (fun p : Plane => p 1))).inter
      (isClosed_le (by fun_prop : Continuous (fun p : Plane => p 1)) (continuous_const (y := R)))
  apply (isCompact_closedBall (0 : Plane) (2*|R|)).of_isClosed_subset hc
  intro p hp
  have h := hp.1.trans hp.2
  rw [Metric.mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]
  have hy : 0 ≤ p 1 := (abs_nonneg _).trans hp.1
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow,sq_abs]
  exact ⟨by positivity,by nlinarith [sq_abs (p 0),abs_nonneg (p 0),hp.2]⟩

theorem tri_convex (R : ℝ) : Convex ℝ (triangle R) := by
  intro p hp q hq a b ha hb he
  change |(a • p + b • q) 0| ≤ (a • p + b • q) 1 ∧ (a • p + b • q) 1 ≤ R
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
  · exact (add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
      (mul_le_mul_of_nonneg_left hq.2 hb)).trans_eq (by rw [← add_mul,he,one_mul])

def triBody (hR : 2 ≤ R) : Body where
  carrier := triangle R
  compact := tri_compact R
  convex := tri_convex R
  full := by
    by_contra! h
    have hz := measure_interior_of_null_frontier ((tri_convex R).addHaar_frontier volume)
    rw [h,measure_empty,triangle_volume (by linarith)] at hz
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (by nlinarith : 0 < R^2))) hz.symm

theorem triV (hR : 2 ≤ R) : (triBody hR).V = R^2 := by
  change (volume (triangle R)).toReal = _
  rw [triangle_volume (by linarith),ENNReal.toReal_ofReal (sq_nonneg _)]

theorem diam_line {l r c : ℝ} (hl : l ≤ r) {S : Set Plane} (hs : Bornology.IsBounded S)
    (hu : ∀ p ∈ S, p 0 ∈ Icc l r ∧ p 1 + t*p 0 = c)
    {p q : Plane} (hp : p ∈ S) (hq : q ∈ S) (hlp : p 0 = l) (hrq : q 0 = r) :
    Metric.diam S = dist p q := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le dist_nonneg ?_)
    (Metric.dist_le_diam_of_mem hs hp hq)
  have he (x : Plane) (hx : x ∈ S) (y : Plane) (hy : y ∈ S) :
      dist x y = √((x 0-y 0)^2 * (1+t^2)) := by
    rw [dist_eq_norm,EuclideanSpace.norm_eq,Fin.sum_univ_two]
    simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
    rw [show x 1-y 1 = -t*(x 0-y 0) by linarith [(hu x hx).2,(hu y hy).2]]
    ring_nf
  intro x hx y hy
  rw [he x hx y hy,he p hp q hq,hlp,hrq]
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sq_le_sq,abs_of_nonpos (sub_nonpos.mpr hl),abs_le]
  obtain ⟨h₁,h₂⟩ := (hu x hx).1
  obtain ⟨h₃,h₄⟩ := (hu y hy).1
  constructor <;> linarith

theorem length_eq (hR : 2 ≤ R) (ht : |t| ≤ slope R) :
    chordLength (triangle R) (exp (-1)) ((-arctan t + π/2 : ℝ) : Angle) = chord R t := by
  let c := cut R t
  let l := leftX c t
  let r := rightX c t
  let a : Angle := ((-arctan t + π/2 : ℝ) : Angle)
  let p : Plane := !₂[0,c]
  have hr : 0 < R := by linarith
  have hc : 0 < c := cut_pos hR ht
  have hu : c ≤ R*(1-|t|) := (cut_below hR ht).le.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left ht 1) hr.le)
  have hcr := hu.trans (mul_le_of_le_one_right hr.le (sub_le_self _ (abs_nonneg _)))
  have hp : p ∈ (triBody hR).carrier := by
    change p ∈ triangle R
    simpa [p,triangle] using And.intro hc.le hcr
  have hd : Body.depth a (triBody hR) p = 1 :=
    (depth_formula hr (in_range hR ht) hc hu).trans (unit_area hR ht)
  have hf := f_at_point (a := a) hp (by rw [hd,triV]; nlinarith)
  rw [hd] at hf
  refine hf.trans ?_
  let S : Set Plane := {z ∈ triangle R | proj a z = proj a p}
  have eq (z : Plane) : z ∈ S ↔ z ∈ triangle R ∧ z 1 + t*z 0 = c := by
    have hs : √(1+t^2) ≠ 0 := by positivity
    simp only [S,mem_setOf_eq,a,projection,div_left_inj' hs]
    simp [p]
  obtain ⟨hl,hl',hr',hr''⟩ := side_range hR ht hc hu
  obtain ⟨h₁,h₂,_,h₃⟩ := side_formulas (in_range hR ht) c
  have hx : !₂[l,-l] ∈ S := (eq _).mpr (by
    simp [triangle,abs_of_neg (show l < 0 from hl'),show -l ≤ R by linarith [show -R ≤ l from hl],
      show -l + t*l = c from h₁])
  have hy : !₂[r,r] ∈ S := (eq _).mpr (by
    simp [triangle,abs_of_pos (show 0 < r from hr'),show r ≤ R from hr'',show r + t*r = c from h₂])
  have hs (z : Plane) (hz : z ∈ S) : z 0 ∈ Icc l r ∧ z 1+t*z 0 = c := by
    obtain ⟨hz,he⟩ := (eq z).mp hz
    have h := in_range hR ht
    refine ⟨⟨(div_le_iff₀ (by linarith [h.2] : 0 < 1-t)).mpr ?_,
      (le_div_iff₀ (by linarith [h.1] : 0 < 1+t)).mpr ?_⟩,he⟩ <;>
      linarith [hz.1,le_abs_self (z 0),neg_le_abs (z 0)]
  refine (diam_line (show l ≤ r from hl'.le.trans hr'.le)
    ((tri_compact R).isBounded.subset (fun _ hz => hz.1)) hs hx hy rfl rfl).trans ?_
  have hd' : 0 ≤ chord R t := by
    unfold chord
    have := cut_pos hR ht
    have := denom (in_range hR ht)
    positivity
  rw [dist_eq_norm,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp
  have he : (r-l)^2 + (r+l)^2 = chord R t ^ 2 := h₃
  rw [show (l-r)^2+(-l-r)^2 = chord R t ^ 2 by rw [← he]; ring,
    Real.sqrt_sq hd']

end
end PoissonPolygons.Pardon.TriangleAudit
