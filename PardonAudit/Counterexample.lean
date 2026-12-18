module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Scalar checks for the triangles in Section 2 of Note.tex. The formulas
for triangular area and chord length are checked algebraically. The identification
with planar Lebesgue area and angular pushforward is separate. -/

open Real Set MeasureTheory Filter Topology
noncomputable section
namespace PoissonPolygons.Pardon.TriangleAudit
@[expose] public section

def slope (R : ℝ) := 1 / (4 * R^2)
def third (R : ℝ) := tanh (artanh (slope R) / 3)
def cut (R t : ℝ) := √((R^2 - 1) * (1 - t^2))
def ordinate (R : ℝ) := (cut R (slope R) + cut R (third R)) / 2
def area (R t c : ℝ) := R^2 - c^2 / (1 - t^2)
def chord (R t : ℝ) := 2 * cut R t * √(1 + t^2) / (1 - t^2)
def density (R t : ℝ) := 4 * (R^2 - 1) / (1 - t^2)
def mass (R a b : ℝ) := ∫ t in a..b, density R t
def leftX (c t : ℝ) := -c / (1-t)
def rightX (c t : ℝ) := c / (1+t)

variable {R t : ℝ}

theorem slope_bounds (hR : 2 ≤ R) : 0 < slope R ∧ slope R ≤ 1/16 := by
  have hr : 0 < R := by linarith
  unfold slope
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

theorem slope_mem (hR : 2 ≤ R) : slope R ∈ Ioo 0 1 :=
  ⟨(slope_bounds hR).1,(slope_bounds hR).2.trans_lt (by norm_num)⟩

theorem third_bounds (hR : 2 ≤ R) : 0 < third R ∧ third R < slope R := by
  have hs := slope_mem hR
  have ht : third R ∈ Ioo (-1) 1 := ⟨neg_one_lt_tanh _,tanh_lt_one _⟩
  have ha := artanh_pos hs
  rw [← artanh_lt_artanh_iff (by constructor <;> norm_num) ht,
    ← artanh_lt_artanh_iff ht ⟨by linarith [hs.1],hs.2⟩,third,artanh_tanh,artanh_zero]
  constructor <;> linarith

theorem denom (ht : t ∈ Ioo (-1) 1) : 0 < 1 - t^2 := by
  nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]

theorem in_range (hR : 2 ≤ R) (ht : |t| ≤ slope R) : t ∈ Ioo (-1) 1 :=
  abs_lt.mp (ht.trans_lt (slope_mem hR).2)

theorem cut_sq (hR : 2 ≤ R) (ht : |t| ≤ slope R) :
    cut R t ^ 2 = (R^2 - 1) * (1 - t^2) :=
  sq_sqrt (mul_nonneg (by nlinarith) (denom (in_range hR ht)).le)

theorem cut_pos (hR : 2 ≤ R) (ht : |t| ≤ slope R) : 0 < cut R t :=
  sqrt_pos_of_pos (mul_pos (by nlinarith) (denom (in_range hR ht)))

/-- The uniform upper bound works even for a cut computed at a different slope.
This also checks the admissible range of the proposed witness ordinate. -/
theorem cut_below (hR : 2 ≤ R) (ht : |t| ≤ slope R) :
    cut R t < R * (1 - slope R) := by
  have hr : 0 < R := by linarith
  have ha : R^2 * slope R = 1/4 := by unfold slope; field_simp
  have hb : 0 < R * (1 - slope R) := mul_pos hr (sub_pos.mpr (slope_mem hR).2)
  have hc : cut R t ^ 2 ≤ R^2 - 1 := by
    rw [cut_sq hR ht]
    exact mul_le_of_le_one_right (by nlinarith) (sub_le_self _ (sq_nonneg _))
  nlinarith [sq_nonneg (R * slope R)]

theorem cutoff_iff (hR : 2 ≤ R) (ht : t ∈ Ioo (-1) 1) :
    cut R t < R * (1 - |t|) ↔ (2*R^2 - 1) * |t| < 1 := by
  have ha := sub_pos.mpr (abs_lt.mpr ht)
  have hc : 0 ≤ cut R t := sqrt_nonneg _
  have hb : 0 ≤ R * (1 - |t|) := mul_nonneg (by linarith) ha.le
  have he : (R * (1 - |t|))^2 - (cut R t)^2 =
      (1 - (2*R^2 - 1) * |t|) * (1 - |t|) := by
    rw [cut,sq_sqrt (mul_nonneg (by nlinarith : 0 ≤ R^2-1) (denom ht).le)]
    linear_combination -(R^2 - 1) * (sq_abs t)
  rw [← sq_lt_sq₀ hc hb,← sub_pos,he,mul_pos_iff_of_pos_right ha,sub_pos]

theorem side_range (hR : 2 ≤ R) (ht : |t| ≤ slope R)
    {c : ℝ} (hc : 0 < c) (hu : c ≤ R * (1 - |t|)) :
    -R ≤ leftX c t ∧ leftX c t < 0 ∧ 0 < rightX c t ∧ rightX c t ≤ R := by
  have h := in_range hR ht
  have ha := sub_pos.mpr h.2
  have hb : 0 < 1+t := by linarith [h.1]
  have hr : 0 ≤ R := by linarith
  rw [leftX,rightX]
  refine ⟨?_,div_neg_of_neg_of_pos (neg_lt_zero.mpr hc) ha,div_pos hc hb,?_⟩
  · rw [neg_div,neg_le_neg_iff,div_le_iff₀ ha]
    exact hu.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_abs_self t) 1) hr)
  rw [div_le_iff₀ hb]
  exact hu.trans (mul_le_mul_of_nonneg_left (by linarith [neg_le_abs t]) hr)

/-- Left and right side intersections, the half-determinant for the triangle
below the cut, and the squared distance between the intersections. -/
theorem side_formulas (ht : t ∈ Ioo (-1) 1) (c : ℝ) :
    let l := leftX c t
    let r := rightX c t
    (-l) + t*l = c ∧ r + t*r = c ∧
    (r*(-l) - l*r)/2 = c^2 / (1-t^2) ∧
    (r-l)^2 + (r+l)^2 = (2*c*√(1+t^2)/(1-t^2))^2 := by
  have hp : 0 < 1+t := by linarith [ht.1]
  have hm := sub_pos.mpr ht.2
  simp only [leftX,rightX,show 1-t^2 = (1-t)*(1+t) by ring,div_pow,mul_pow,
    sq_sqrt (by positivity : 0 ≤ 1+t^2)]
  constructor
  · field_simp; ring
  constructor
  · field_simp
  constructor <;> field_simp <;> ring

theorem unit_area (hR : 2 ≤ R) (ht : |t| ≤ slope R) : area R t (cut R t) = 1 := by
  rw [area,cut_sq hR ht,mul_div_cancel_right₀ _ (denom (in_range hR ht)).ne']
  ring

theorem density_eq (hR : 2 ≤ R) (ht : |t| ≤ slope R) :
    chord R t ^ 2 * |deriv (fun u => π/2 - arctan u) t| = density R t := by
  have h := (hasDerivAt_arctan t).const_sub (π/2)
  rw [h.deriv,abs_neg,abs_of_pos (by positivity : 0 < 1/(1+t^2)),chord,density,div_pow,
    mul_pow,mul_pow,cut_sq hR ht,sq_sqrt (by positivity : 0 ≤ 1+t^2)]
  have hd := denom (in_range hR ht)
  field_simp
  ring

def primitive (R t : ℝ) := 2 * (R^2 - 1) * (log (1+t) - log (1-t))

theorem primitive_eq (R : ℝ) (ht : t ∈ Ioo (-1) 1) :
    primitive R t = 4 * (R^2 - 1) * artanh t := by
  rw [primitive,artanh_eq_half_log (Ioo_subset_Icc_self ht),
    log_div (by linarith [ht.1]) (by linarith [ht.2])]
  ring

theorem primitive_neg (R t : ℝ) : primitive R (-t) = -primitive R t := by
  simp only [primitive,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem primitive_deriv (R : ℝ) (ht : t ∈ Ioo (-1) 1) :
    HasDerivAt (primitive R) (density R t) t := by
  have hp : 0 < 1+t := by linarith [ht.1]
  have hm := sub_pos.mpr ht.2
  have ha := ((hasDerivAt_id' t).const_add 1).log hp.ne'
  have hb := ((hasDerivAt_id' t).const_sub 1).log hm.ne'
  convert (ha.sub hb).const_mul (2 * (R^2 - 1)) using 1
  rw [density,show 1-t^2 = (1-t)*(1+t) by ring]
  field_simp
  ring

theorem density_integrable (R : ℝ) {a b : ℝ} (ha : -1 < a) (hb : b < 1) (hab : a ≤ b) :
    IntervalIntegrable (density R) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  exact continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
    (fun _ hx => (denom ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩).ne')

theorem mass_eq (R : ℝ) {a b : ℝ} (ha : -1 < a) (hb : b < 1) (hab : a ≤ b) :
    mass R a b = primitive R b - primitive R a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (density_integrable R ha hb hab)
  intro x hx
  rw [uIcc_of_le hab] at hx
  exact primitive_deriv R ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩

theorem total_mass (hR : 2 ≤ R) :
    mass R (-(slope R)) (slope R) = 8 * (R^2 - 1) * artanh (slope R) := by
  obtain ⟨hp,hs⟩ := slope_mem hR
  rw [mass_eq R (by linarith) hs (by linarith),primitive_neg,
    primitive_eq R ⟨by linarith,hs⟩]
  ring

theorem trisection (hR : 2 ≤ R) :
    let s := slope R
    let q := third R
    mass R (-s) (-q) = mass R (-s) s / 3 ∧
    mass R (-q) q = mass R (-s) s / 3 ∧
    mass R q s = mass R (-s) s / 3 := by
  obtain ⟨hp,hs⟩ := slope_mem hR
  obtain ⟨hq,hqs⟩ := third_bounds hR
  dsimp only
  rw [total_mass hR,mass_eq R (by linarith) (by linarith) (by linarith),
    mass_eq R (by linarith) (by linarith) (by linarith),
    mass_eq R (by linarith) (by linarith) (by linarith),
    primitive_neg,primitive_neg,
    primitive_eq R (t := slope R) ⟨by linarith,hs⟩,
    primitive_eq R (t := third R) ⟨by linarith,by linarith⟩,third,artanh_tanh]
  constructor
  · ring
  constructor <;> ring

theorem mass_bounded (hR : 2 ≤ R) : mass R (-slope R) (slope R) ≤ 4 := by
  obtain ⟨hp,hs⟩ := slope_mem hR
  have hr : 0 < R := by linarith
  have hl : -slope R ≤ slope R := by linarith
  have hd := density_integrable R (by linarith : -1 < -slope R) hs hl
  have hm : mass R (-slope R) (slope R) ≤ ∫ _ in -slope R..slope R, 8 * R^2 := by
    apply intervalIntegral.integral_mono_on hl hd intervalIntegrable_const
    intro t ht
    have hh := abs_le.mpr ht
    have ht' := hh.trans (slope_bounds hR).2
    have hv : 1/2 ≤ 1 - t^2 := by
      obtain ⟨ha,hb⟩ := abs_le.mp ht'
      nlinarith
    rw [density,div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg R)]
  refine hm.trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,slope]
  field_simp
  ring

theorem ordinate_bounds (hR : 2 ≤ R) :
    0 < cut R (slope R) ∧ cut R (slope R) < ordinate R ∧
    ordinate R < cut R (third R) ∧ cut R (third R) < R * (1 - slope R) := by
  obtain ⟨hq,hqs⟩ := third_bounds hR
  have hs : |slope R| ≤ slope R := (abs_of_pos (slope_mem hR).1).le
  have ht : |third R| ≤ slope R := (abs_of_pos hq).trans_le hqs.le
  have hc := cut_pos hR hs
  have hd := cut_pos hR ht
  have he : cut R (slope R) < cut R (third R) := by
    have hsq : cut R (slope R)^2 < cut R (third R)^2 := by
      rw [cut_sq hR hs,cut_sq hR ht]
      exact mul_lt_mul_of_pos_left (by nlinarith) (by nlinarith)
    nlinarith
  unfold ordinate
  exact ⟨hc,by linarith,by linarith,cut_below hR ht⟩

theorem witness_valid (hR : 2 ≤ R) (ht : |t| ≤ slope R) :
    0 < ordinate R ∧ ordinate R < R * (1 - |t|) ∧ ordinate R < R := by
  obtain ⟨hp,hl,hu,hb⟩ := ordinate_bounds hR
  have hr : 0 < R := by linarith
  have hv := (hu.trans hb).trans_le (mul_le_mul_of_nonneg_left
    (sub_le_sub_left ht 1) hr.le)
  exact ⟨hp.trans hl,hv,hv.trans_le (mul_le_of_le_one_right hr.le (sub_le_self _ (abs_nonneg _)))⟩

theorem area_lt (hR : 2 ≤ R) (ht : |t| ≤ slope R) (h : cut R t < ordinate R) :
    area R t (ordinate R) < 1 := by
  rw [← unit_area hR ht,area,area]
  exact sub_lt_sub_left (div_lt_div_of_pos_right (by nlinarith [cut_pos hR ht])
    (denom (in_range hR ht))) _

theorem area_gt (hR : 2 ≤ R) (ht : |t| ≤ slope R) (h : ordinate R < cut R t) :
    1 < area R t (ordinate R) := by
  rw [← unit_area hR ht,area,area]
  exact sub_lt_sub_left (div_lt_div_of_pos_right (by nlinarith [(witness_valid hR ht).1])
    (denom (in_range hR ht))) _

/-- Scalar counterexample to the intermediate unit-cap inference after (7.7),
for every R at least two. This does not contradict (7.6). -/
theorem witness (hR : 2 ≤ R) :
    let s := slope R
    let q := third R
    let y := ordinate R
    area R s y < 1 ∧ area R (-s) y < 1 ∧ 1 < area R q y ∧ 1 < area R (-q) y := by
  obtain ⟨_,hl,hu,_⟩ := ordinate_bounds hR
  obtain ⟨hq,hqs⟩ := third_bounds hR
  have ha := area_lt hR (abs_of_pos (slope_mem hR).1).le hl
  have hb := area_gt hR ((abs_of_pos hq).trans_le hqs.le) hu
  dsimp only
  exact ⟨ha,by simpa only [area,neg_sq] using ha,hb,by simpa only [area,neg_sq] using hb⟩

theorem witness_interior (hR : 2 ≤ R) :
    ∃ t ∈ Ioo (third R) (slope R),
      area R t (ordinate R) < 1 ∧ area R (-t) (ordinate R) < 1 := by
  obtain ⟨hq,hqs⟩ := third_bounds hR
  have hc : Continuous (cut R) := by unfold cut; fun_prop
  have h : ∀ᶠ t in 𝓝[<] (slope R), cut R t < ordinate R :=
    (hc.continuousAt.eventually (gt_mem_nhds (ordinate_bounds hR).2.1)).filter_mono
      nhdsWithin_le_nhds
  have hu : ∀ᶠ t in 𝓝[<] (slope R), t < slope R := self_mem_nhdsWithin
  have hl : ∀ᶠ t in 𝓝[<] (slope R), third R < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hqs)
  obtain ⟨t,ht,hu,hl⟩ := (h.and (hu.and hl)).exists
  have he := area_lt hR ((abs_of_pos (hq.trans hl)).trans_le (le_of_lt hu)) ht
  exact ⟨t,⟨hl,hu⟩,he,by simpa only [area,neg_sq] using he⟩

end
end PoissonPolygons.Pardon.TriangleAudit
