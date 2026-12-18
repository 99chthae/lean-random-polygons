module
public import PoissonPolygons.Preliminaries.Rows
public import PoissonPolygons.Preliminaries.FiveDefs
import Mathlib.Tactic.Ring

/-! # The five estimates for Proposition 3.3, L1352–1388 -/

open MeasureTheory Real Filter
noncomputable section
namespace PoissonPolygons.Body
public section

local notation "μ[" K "]" => volume.restrict (Body.carrier K)

/-- Establish Bochner integrability before using integral monotonicity. -/
theorem dominated_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Measurable f) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ g x) :
    Integrable f μ ∧ 0 ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
  have hi : Integrable f μ := hg.mono' hf.aestronglyMeasurable (by
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2)
  exact ⟨hi, integral_nonneg_of_ae (h.mono fun _ hx => hx.1),
    integral_mono_ae hi hg (h.mono fun _ hx => hx.2)⟩

variable (K : Body) {m : ℕ} {α : Fin m → Angle} {ε D M : ℝ}

set_option maxHeartbeats 600000 in
/-- The contraction common to I₁ and I₂. -/
theorem square_row (h : K.weightEstimates ε α D)
    {f : Plane → Plane → ℝ} (hf : Measurable (Function.uncurry f))
    (hfq : ∀ᵐ x ∂μ[K], ∀ᵐ y ∂μ[K], 0 ≤ f x y ∧
      f x y ≤ M^2 * (K.q ε α y * K.B ε α x y)) :
    (∀ᵐ x ∂μ[K], Integrable (f x) μ[K]) ∧
    Integrable (fun x => (∫ y in K.carrier, f x y)^2) μ[K] ∧
    (∫ x in K.carrier, (∫ y in K.carrier, f x y)^2) ≤ M^4 * D^3 * m := by
  letI : IsFiniteMeasure μ[K] := isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  have hrow : ∀ᵐ x ∂μ[K], Integrable (f x) μ[K] ∧
      (∫ y in K.carrier, f x y)^2 ≤ (M^2 * D)^2 * K.q ε α x ^ 2 := by
    filter_upwards [hfq] with x hx
    have hc : Continuous (K.B ε α x) :=
      continuous_finset_sum _ (f := fun i y => K.weight ε (α i) x * K.weight ε (α i) y)
        (fun i _ => continuous_const.mul (K.weight_cont ε (α i)))
    have hi : Integrable (fun y => M^2 * (K.q ε α y * K.B ε α x y)) μ[K] :=
      ContinuousOn.integrableOn_compact K.compact
        (continuous_const.mul ((K.q_cont α ε).mul hc)).continuousOn
    obtain ⟨hi',hn,hu⟩ := dominated_integral hf.of_uncurry_left hi hx
    rw [integral_const_mul] at hu
    refine ⟨hi', ?_⟩
    rw [← mul_pow, mul_assoc]
    exact pow_le_pow_left₀ hn (hu.trans
      (mul_le_mul_of_nonneg_left (K.qB_row α h x) (sq_nonneg _))) 2
  have hm : Measurable (fun x => (∫ y in K.carrier, f x y)^2) :=
    (hf.stronglyMeasurable.integral_prod_right.measurable).pow_const _
  have hi : Integrable (fun x => (M^2 * D)^2 * K.q ε α x ^ 2) μ[K] :=
    ContinuousOn.integrableOn_compact K.compact
      (continuous_const.mul ((K.q_cont α ε).pow 2)).continuousOn
  obtain ⟨hi',_,hu⟩ := dominated_integral hm hi
    (hrow.mono fun x hx => ⟨sq_nonneg _,hx.2⟩)
  rw [integral_const_mul] at hu
  refine ⟨hrow.mono fun x hx => hx.1, hi', ?_⟩
  refine (hu.trans (mul_le_mul_of_nonneg_left (K.q_square α h) (sq_nonneg _))).trans_eq ?_
  ring

/-- The common envelope for I₄ and I₅ is M⁴ q(x)³ B(x,y). -/
theorem mixed_row (he : 0 < ε) (h : K.weightEstimates ε α D)
    {f : Plane × Plane → ℝ} (hf : Measurable f)
    (hfq : ∀ᵐ p ∂(μ[K]).prod μ[K], 0 ≤ f p ∧
      f p ≤ M^4 * K.q ε α p.1 ^ 3 * K.B ε α p.1 p.2) :
    Integrable f ((μ[K]).prod μ[K]) ∧
    (∫ p, f p ∂(μ[K]).prod μ[K]) ≤ M^4 * ε⁻¹ * D * m := by
  letI : IsFiniteMeasure μ[K] := isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  let g (p : Plane × Plane) := M^4 * K.q ε α p.1 ^ 3 * K.B ε α p.1 p.2
  have hc : Continuous g := (continuous_const.mul
    (((K.q_cont α ε).comp continuous_fst).pow 3)).mul (K.B_cont α ε)
  have hi : Integrable g ((μ[K]).prod μ[K]) := by
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (K.compact.prod K.compact) hc.continuousOn
  obtain ⟨hi',_,hu⟩ := dominated_integral hf hi hfq
  refine ⟨hi',hu.trans ?_⟩
  rw [integral_prod g hi]
  have hi'' : Integrable (fun x => M^4 * ε⁻¹ * K.q ε α x ^ 4) μ[K] :=
    ContinuousOn.integrableOn_compact K.compact
      (continuous_const.mul ((K.q_cont α ε).pow 4)).continuousOn
  refine (integral_mono hi.integral_prod_left hi'' ?_).trans ?_
  · intro x
    change (∫ y in K.carrier, M^4 * K.q ε α x ^ 3 * K.B ε α x y) ≤ _
    rw [integral_const_mul]
    have hn := K.q_nn α ε x
    refine (mul_le_mul_of_nonneg_left (K.B_row α h x)
      (show 0 ≤ M^4 * K.q ε α x ^ 3 by positivity)).trans_eq ?_
    ring
  · rw [integral_const_mul, mul_assoc (M^4 * ε⁻¹)]
    exact mul_le_mul_of_nonneg_left h.2.1 (by positivity)

private theorem local_bounds {a b u v : ℝ} (hM : 0 < M) (ha : 0 ≤ a ∧ a ≤ M*u)
    (hb : 0 ≤ b ∧ b ≤ M*v) (hv : 0 ≤ v) (hvu : v ≤ u) :
    a*b ≤ M^2 * (u*v) ∧ b^2 ≤ M^2 * (u*v) ∧
    b^4 ≤ M^4 * u^3 * v ∧ a^2*b^2 ≤ M^4 * u^3 * v := by
  have hu := hv.trans hvu
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)).trans_eq (by ring)
  · refine (pow_le_pow_left₀ hb.1 hb.2 2).trans ?_
    rw [mul_pow, sq v]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvu hv) (sq_nonneg _)
  · refine (pow_le_pow_left₀ hb.1 hb.2 4).trans ?_
    rw [mul_pow, show v^4 = v^3*v by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hv hvu 3) hv) (by positivity)
  · refine (mul_le_mul (pow_le_pow_left₀ ha.1 ha.2 2) (pow_le_pow_left₀ hb.1 hb.2 2)
      (sq_nonneg _) (sq_nonneg _)).trans ?_
    calc
      _ = M^4*u^2*v*v := by ring
      _ ≤ M^4*u^2*u*v := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hvu (by positivity)) hv
      _ = _ := by ring

variable (hε : 0 < ε) (hM : 0 < M) (h : K.weightEstimates ε α D)
  {a : Plane → ℝ} {b : Plane → Plane → ℝ}
  (ha : Measurable a) (hb : Measurable (Function.uncurry b))
  (hae : ∀ᵐ x ∂μ[K], 0 ≤ a x ∧ a x ≤ M*K.q ε α x)
  (hbe : ∀ᵐ p ∂(μ[K]).prod μ[K], 0 ≤ b p.1 p.2 ∧ b p.1 p.2 ≤ M*K.B ε α p.1 p.2)

include hε hM h ha hb hae hbe

set_option maxHeartbeats 600000 in
/-- Simultaneous integrability and numerical bounds, following the proof
of Proposition 3.3 after the Minkowski reduction. -/
theorem five_estimates :
    FiveIntegrable μ[K] a b ∧
    I₁ μ[K] a b ≤ M^4 * D^3 * m ∧ I₂ μ[K] b ≤ M^4 * D^3 * m ∧
    I₃ μ[K] a ≤ M^4 * D * m ∧ I₄ μ[K] b ≤ M^4 * ε⁻¹ * D * m ∧
    I₅ μ[K] a b ≤ M^4 * ε⁻¹ * D * m := by
  letI : IsFiniteMeasure μ[K] := isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  have hy : ∀ᵐ x ∂μ[K], ∀ᵐ y ∂μ[K],
      (0 ≤ a y * b x y ∧ a y * b x y ≤ M^2 * (K.q ε α y * K.B ε α x y)) ∧
      (0 ≤ b x y ^ 2 ∧ b x y ^ 2 ≤ M^2 * (K.q ε α y * K.B ε α x y)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hbe] with x hx
    filter_upwards [hx,hae] with y hby hay
    have H := local_bounds hM hay hby (K.B_nonneg ε α x y)
      ((K.B_le_q α hε x y).trans (min_le_right _ _))
    exact ⟨⟨mul_nonneg hay.1 hby.1,H.1⟩,⟨sq_nonneg _, H.2.1⟩⟩
  obtain ⟨hi₁,ho₁,hu₁⟩ := K.square_row (M := M) (f := fun x y => a y * b x y) h
    ((ha.comp measurable_snd).mul hb) (hy.mono fun _ hx => hx.mono fun _ hxy => hxy.1)
  obtain ⟨hi₂,ho₂,hu₂⟩ := K.square_row (M := M) (f := fun x y => b x y ^ 2) h
    (hb.pow_const (2:ℕ)) (hy.mono fun _ hx => hx.mono fun _ hxy => hxy.2)
  have hi : Integrable (fun x => M^4 * K.q ε α x ^ 4) μ[K] :=
    ContinuousOn.integrableOn_compact K.compact
      (continuous_const.mul ((K.q_cont α ε).pow 4)).continuousOn
  obtain ⟨ho₃,_,hu₃⟩ := dominated_integral (ha.pow_const (4:ℕ)) hi (by
    filter_upwards [hae] with x hx
    exact ⟨pow_nonneg hx.1 _, (pow_le_pow_left₀ hx.1 hx.2 4).trans_eq (mul_pow _ _ _)⟩)
  rw [integral_const_mul] at hu₃
  have hx : ∀ᵐ p ∂(μ[K]).prod μ[K],
      (0 ≤ b p.1 p.2 ^ 4 ∧ b p.1 p.2 ^ 4 ≤ M^4 * K.q ε α p.1 ^ 3 * K.B ε α p.1 p.2) ∧
      (0 ≤ a p.1 ^ 2 * b p.1 p.2 ^ 2 ∧
        a p.1 ^ 2 * b p.1 p.2 ^ 2 ≤ M^4 * K.q ε α p.1 ^ 3 * K.B ε α p.1 p.2) := by
    filter_upwards [hbe, Measure.quasiMeasurePreserving_fst.ae hae] with p hbp hap
    have H := local_bounds hM hap hbp (K.B_nonneg ε α p.1 p.2)
      ((K.B_le_q α hε p.1 p.2).trans (min_le_left _ _))
    exact ⟨⟨pow_nonneg hbp.1 _,H.2.2.1⟩,
      ⟨mul_nonneg (sq_nonneg _) (sq_nonneg _),H.2.2.2⟩⟩
  obtain ⟨ho₄,hu₄⟩ := K.mixed_row (M := M) (f := fun p => b p.1 p.2 ^ 4) hε h
    (hb.pow_const (4:ℕ)) (hx.mono fun _ hp => hp.1)
  obtain ⟨ho₅,hu₅⟩ := K.mixed_row (M := M) (f := fun p => a p.1 ^ 2 * b p.1 p.2 ^ 2) hε h
    (((ha.comp measurable_fst).pow_const (2:ℕ)).mul (hb.pow_const (2:ℕ)))
    (hx.mono fun _ hp => hp.2)
  refine ⟨⟨hi₁,hi₂,ho₁,ho₂,ho₃,ho₄,ho₅⟩,hu₁,hu₂,?_,hu₄,hu₅⟩
  rw [mul_assoc]
  exact hu₃.trans (mul_le_mul_of_nonneg_left h.2.1 (by positivity))

theorem five_integrable : FiveIntegrable μ[K] a b :=
  (K.five_estimates hε hM h ha hb hae hbe).1

theorem five_bounds :
    I₁ μ[K] a b ≤ M^4 * D^3 * m ∧ I₂ μ[K] b ≤ M^4 * D^3 * m ∧
    I₃ μ[K] a ≤ M^4 * D * m ∧ I₄ μ[K] b ≤ M^4 * ε⁻¹ * D * m ∧
    I₅ μ[K] a b ≤ M^4 * ε⁻¹ * D * m :=
  (K.five_estimates hε hM h ha hb hae hbe).2

end
end PoissonPolygons.Body
