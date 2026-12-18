module
public import PardonAudit.TriangleChord
public import PardonAudit.Repair
public import Mathlib.MeasureTheory.Function.JacobianOneDim
open MeasureTheory Set Real Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon.TriangleAudit
@[expose] public section

theorem lift_arc (f : Angle → ℝ≥0∞) {a b : ℝ} (ha : -π < a) (hb : b ≤ π) :
    (∫⁻ x in arcSet a b, f x) = ∫⁻ y in Icc a b, f (y : Angle) := by
  letI : Fact (0 < 2*π) := ⟨by positivity⟩
  let J := Ioc (-π) (-π + 2*π)
  let g (t : ℝ) := f (t : Angle)
  have he : Icc a b ⊆ J := fun _ h => ⟨ha.trans_le h.1,by linarith [h.2]⟩
  have ht := AddCircle.lintegral_preimage (2*π) (-π) ((arcSet a b).indicator f)
  rw [← lintegral_indicator (arcSet_meas a b)]
  refine ht.symm.trans ?_
  change (∫⁻ y in J, (arcSet a b).indicator f (y : Angle)) = ∫⁻ y in Icc a b, g y
  have eq (y : ℝ) (hy : y ∈ J) : (y : Angle) ∈ arcSet a b ↔ y ∈ Icc a b := by
    constructor
    · rintro ⟨z,hz,hzy⟩
      have hh := congrArg (AddCircle.equivIoc (2*π) (-π)) hzy
      have hk := (AddCircle.equivIoc_coe_eq (he hz)).symm.trans
        (hh.trans (AddCircle.equivIoc_coe_eq hy))
      exact (show z = y from congrArg Subtype.val hk) ▸ hz
    · exact fun hz => ⟨y,hz,rfl⟩
  calc
    _ = ∫⁻ y in J, (Icc a b).indicator g y := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioc)] with y hy
      by_cases h : y ∈ Icc a b
      · simp [g,h,(eq y hy).mpr h]
      · simp [h,mt (eq y hy).mp h]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left he]

def ang (t : ℝ) := -arctan t

theorem ang_anti : StrictAnti ang := fun _ _ h => neg_lt_neg (arctan_strictMono h)

theorem ang_range (t : ℝ) : -π/2 < ang t ∧ ang t < π/2 := by
  unfold ang
  constructor <;> linarith [arctan_lt_pi_div_two t,neg_pi_div_two_lt_arctan t]

variable {R : ℝ}

theorem mass_angle (hR : 2 ≤ R) {a b : ℝ} (ha : -slope R ≤ a)
    (hab : a ≤ b) (hb : b ≤ slope R) :
    massTo (tangentMeasure (triangle R)) (ang b) (ang a) = mass R a b := by
  let f (α : Angle) := ENNReal.ofReal
    (chordLength (triangle R) (exp (-1)) (α + ((π/2 : ℝ) : Angle)) ^ 2)
  have h : ∀ t ∈ Icc a b, |t| ≤ slope R :=
    fun t ht => abs_le.mpr ⟨ha.trans ht.1,ht.2.trans hb⟩
  have hpi := pi_pos
  have h1 := (ang_range b).1
  have h2 := (ang_range a).2
  have he : ang '' Icc a b = Icc (ang b) (ang a) := by
    refine Subset.antisymm ?_ (intermediate_value_Icc' hab
      (show ContinuousOn ang (Icc a b) by unfold ang; fun_prop))
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨ang_anti.antitone ht.2,ang_anti.antitone ht.1⟩
  have hd (t : ℝ) (_ : t ∈ Icc a b) :
      HasDerivWithinAt ang (-(1/(1+t^2))) (Icc a b) t :=
    (hasDerivAt_arctan t).neg.hasDerivWithinAt
  have ht : ∀ t ∈ Icc a b, 0 ≤ density R t := by
    intro t ht
    rw [← density_eq hR (h t ht)]
    positivity
  unfold massTo tangentMeasure
  rw [measureReal_def,withDensity_apply _ (arcSet_meas _ _),lift_arc f (by linarith) (by linarith),
    ← he,lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hd ang_anti.injective.injOn,
    mass,intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,
    integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall ht)) (show Measurable (density R) by unfold density; fun_prop).aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht'
  have hu := h t ht'
  unfold f ang
  rw [← Angle.coe_add,length_eq hR hu,← ENNReal.ofReal_mul (abs_nonneg _),← density_eq hR hu,
    ((hasDerivAt_arctan t).const_sub (π/2)).deriv,mul_comm]

/-- Failure of the intermediate implication after (7.7) for compact convex
sets above any area threshold. The angles use the paper's tangent convention. -/
theorem counterexample (V : ℝ) :
    ∃ (S : Set Plane) (p : Plane) (a x y b : ℝ),
      IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧ V < volume.real S ∧
      p ∈ S ∧ a < x ∧ x < y ∧ y < b ∧ b < a + π ∧
      massTo (tangentMeasure S) a b ∈ Ioc 0 4 ∧
      massTo (tangentMeasure S) a x = massTo (tangentMeasure S) a b / 3 ∧
      massTo (tangentMeasure S) x y = massTo (tangentMeasure S) a b / 3 ∧
      massTo (tangentMeasure S) y b = massTo (tangentMeasure S) a b / 3 ∧
      A S p a < 1 ∧ A S p b < 1 ∧ 1 < A S p x ∧ 1 < A S p y ∧
      p ∉ unitSet S x ∩ unitSet S y := by
  let R := |V|+2
  have hR : 2 ≤ R := by unfold R; linarith [abs_nonneg V]
  obtain ⟨hp,ha,hb,hx,hy⟩ := planar_witness hR
  obtain ⟨hq,hqs⟩ := third_bounds hR
  obtain ⟨h₁,h₂,h₃⟩ := trisection hR
  let s := slope R
  let q := third R
  have hsq : q < s := hqs
  have hqp : 0 < q := hq
  have he := mass_angle hR (a := -s) (b := s) le_rfl (by linarith) le_rfl
  refine ⟨triangle R,!₂[0,ordinate R],ang s,ang q,ang (-q),ang (-s),
    tri_compact _,tri_convex _,(triBody hR).full,?_,hp,ang_anti hsq,ang_anti (by linarith),
    ang_anti (by linarith),?_,?_,?_,?_,?_,ha,hb,hx,hy,?_⟩
  · change V < (triBody hR).V
    rw [triV]
    have h : V ≤ R := by unfold R; linarith [le_abs_self V]
    nlinarith
  · linarith [(ang_range s).1,(ang_range (-s)).2]
  · rw [he]
    refine ⟨?_,mass_bounded hR⟩
    unfold s
    rw [total_mass hR]
    exact mul_pos (mul_pos (by norm_num) (by nlinarith)) (artanh_pos (slope_mem hR))
  · rw [he,mass_angle hR (a := q) (b := s) (by change -s ≤ q; linarith) hsq.le le_rfl]
    exact h₃
  · rw [he,mass_angle hR (a := -q) (b := q) (neg_le_neg hsq.le) (by linarith) hsq.le]
    exact h₂
  · rw [he,mass_angle hR (a := -s) (b := -q) le_rfl (neg_le_neg hsq.le)
      (by change -q ≤ s; linarith)]
    exact h₁
  · exact fun h => hx.not_ge h.1.1

end
end PoissonPolygons.Pardon.TriangleAudit
