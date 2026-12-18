module
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
open MeasureTheory Set Module AffineMap
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.CapDepth
@[expose] public section

/-- Fractional power of the relative deficit, including zero at full overlap. -/
def root (d : ℕ) (τ : ℝ) : ℝ := (1-τ) ^ ((d : ℝ)⁻¹)

def factor (d : ℕ) (τ : ℝ) : ℝ := (1-root d τ)⁻¹

variable {d : ℕ} {τ : ℝ}

theorem root_spec (hd : 0 < d) (ht : τ ∈ Ioc (0:ℝ) 1) :
    0 ≤ root d τ ∧ root d τ < 1 ∧ root d τ ^ d = 1-τ := by
  have ht' := sub_nonneg.mpr ht.2
  exact ⟨Real.rpow_nonneg ht' _,Real.rpow_lt_one ht' (by linarith [ht.1]) (by positivity),
    Real.rpow_inv_natCast_pow ht' hd.ne'⟩

theorem factor_ge (hd : 0 < d) (ht : τ ∈ Ioc (0:ℝ) 1) : 1 ≤ factor d τ := by
  obtain ⟨h,h',_⟩ := root_spec hd ht
  exact (one_le_inv₀ (sub_pos.mpr h')).mpr (by linarith)

theorem choose_ratio (hd : 0 < d) (ht : τ ∈ Ioc (0:ℝ) 1)
    {t : ℝ} (h : factor d τ < t) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 < (1-r)*t ∧ 1-τ < r^d := by
  obtain ⟨hq,hq',he⟩ := root_spec hd ht
  have hp := sub_pos.mpr hq'
  have ht' : 0 < t := lt_trans (inv_pos.mpr hp) h
  have hl : 1 < (1-root d τ)*t := by
    rw [mul_comm,← div_lt_iff₀ hp,one_div]
    exact h
  have hu : root d τ < 1-1/t := by
    rw [lt_sub_comm,div_lt_iff₀ ht']
    exact hl
  obtain ⟨r,hr,hr'⟩ := exists_between hu
  refine ⟨r,hq.trans_lt hr,hr'.trans (sub_lt_self _ (by positivity)),?_,?_⟩
  · rw [← div_lt_iff₀ ht',lt_sub_comm]
    exact hr'
  · rw [← he]
    exact pow_lt_pow_left₀ hr hq hd.ne'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E}

theorem image_volume (z : E) {r : ℝ} (hr : 0 ≤ r) (U : Set E) :
    μ.real (homothety z r '' U) = r ^ finrank ℝ E * μ.real U := by
  rw [measureReal_def,Measure.addHaar_image_homothety,ENNReal.toReal_mul,
    abs_of_nonneg (pow_nonneg hr _),ENNReal.toReal_ofReal (pow_nonneg hr _)]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inside (hv : Convex ℝ S) {z x : E} (hz : z ∈ S) (hx : x ∈ S)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : homothety z r x ∈ S := by
  rw [homothety_eq_lineMap,lineMap_apply_module]
  exact hv hz hx (sub_nonneg.mpr hr') hr (by ring)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem affine_eval (f : E →ᴬ[ℝ] ℝ) (z x : E) (r : ℝ) :
    f (homothety z r x) = (1-r)*f z + r*f x := by
  rw [homothety_eq_lineMap]
  exact (f.toAffineMap.apply_lineMap z x r).trans (lineMap_apply_module _ _ _)

def below (S : Set E) (f : E →ᴬ[ℝ] ℝ) (t : ℝ) := {x | f x ≤ t} ∩ S

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inside_below {f : E →ᴬ[ℝ] ℝ} (hv : Convex ℝ S) {z x : E} {t : ℝ}
    (hz : z ∈ below S f t) (hx : x ∈ below S f t) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    homothety z r x ∈ below S f t := by
  refine ⟨?_,inside hv hz.2 hx.2 hr hr'⟩
  change f _ ≤ t
  rw [affine_eval]
  nlinarith [mul_le_mul_of_nonneg_left (show f z ≤ t from hz.1) (sub_nonneg.mpr hr'),
    mul_le_mul_of_nonneg_left (show f x ≤ t from hx.1) hr]
end
end PoissonPolygons.CapDepth
