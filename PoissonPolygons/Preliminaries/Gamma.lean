module
public import PoissonPolygons.Preliminaries.TrauthweinYukich

/-! # The extended integral terms of Remark 2.2 versus the five real integrals -/

open MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.TY
public section
open Body

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

private theorem lift_integral {g : X → ℝ} {G : X → ℝ≥0∞}
    (hi : Integrable g ν) (hn : ∀ x, 0 ≤ g x)
    (he : ∀ᵐ x ∂ν, G x = ENNReal.ofReal (g x)) :
    (∫⁻ x, G x ∂ν) = ENNReal.ofReal (∫ x, g x ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
  exact lintegral_congr_ae he

private theorem lift_square {g : X → X → ℝ} {G : X → X → ℝ≥0∞}
    (hi : ∀ᵐ x ∂ν, Integrable (g x) ν)
    (ho : Integrable (fun x => (∫ y, g x y ∂ν)^2) ν) (hn : ∀ x y, 0 ≤ g x y)
    (he : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, G x y = ENNReal.ofReal (g x y)) :
    (∫⁻ x, (∫⁻ y, G x y ∂ν)^2 ∂ν) = ENNReal.ofReal (∫ x, (∫ y, g x y ∂ν)^2 ∂ν) := by
  apply lift_integral ho (fun _ => sq_nonneg _)
  filter_upwards [hi,he] with x hx he'
  rw [lift_integral hx (hn x) he', ENNReal.ofReal_pow (integral_nonneg (hn x))]

private theorem lift_double [SFinite ν] {g : X × X → ℝ} {G : X → X → ℝ≥0∞}
    (hi : Integrable g (ν.prod ν)) (hn : ∀ p, 0 ≤ g p)
    (he : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, G x y = ENNReal.ofReal (g (x,y))) :
    (∫⁻ x, ∫⁻ y, G x y ∂ν ∂ν) = ENNReal.ofReal (∫ p, g p ∂ν.prod ν) := by
  rw [integral_prod g hi]
  apply lift_integral hi.integral_prod_left (fun x => integral_nonneg (fun y => hn (x,y)))
  filter_upwards [hi.prod_right_ae,he] with x hx he'
  exact lift_integral hx (fun y => hn (x,y)) he'

private theorem quarter {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (a^4) ^ (1/4 : ℝ) = ENNReal.ofReal a := by
  rw [ENNReal.ofReal_pow ha, ← ENNReal.rpow_natCast_mul]
  norm_num

private theorem half {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (a^4) ^ (1/2 : ℝ) = ENNReal.ofReal (a^2) := by
  rw [ENNReal.ofReal_pow ha, ← ENNReal.rpow_natCast_mul, ENNReal.ofReal_pow ha]
  norm_num

private theorem root {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ (1/2 : ℝ) = ENNReal.ofReal (√a) := by
  rw [sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg ha (by positivity)]

private theorem scaled_root (n : ℕ) [n.AtLeastTwo] {a : ℝ} (ha : 0 ≤ a) :
    OfNat.ofNat n * ENNReal.ofReal a = ENNReal.ofReal ((OfNat.ofNat n : ℝ) * a) := by
  rw [ENNReal.ofReal_mul' ha, ENNReal.ofReal_ofNat]

set_option maxHeartbeats 600000 in
/-- Each equality uses explicit integrability. This avoids assigning a zero
contribution to an infinite fourth moment or a divergent iterated integral. -/
theorem kNumerator_eq [SFinite ν] {a : X → ℝ} {b : X → X → ℝ}
    {U : X → ℝ≥0∞} {W : X → X → ℝ≥0∞}
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x y, 0 ≤ b x y)
    (hU : ∀ᵐ x ∂ν, U x = ENNReal.ofReal (a x^4))
    (hW : ∀ᵐ p ∂ν.prod ν, W p.1 p.2 = ENNReal.ofReal (b p.1 p.2 ^ 4))
    (hi : FiveIntegrable ν a b) :
    kNumerator ν U W = ENNReal.ofReal (fiveExpression ν a b) := by
  obtain ⟨hi₁,hi₂,h₁,h₂,h₃,h₄,h₅⟩ := hi
  have hw := Measure.ae_ae_of_ae_prod hW
  have e₁ : (∫⁻ x, (∫⁻ y, U y ^ (1/4 : ℝ) * W x y ^ (1/4 : ℝ) ∂ν)^2 ∂ν) =
      ENNReal.ofReal (I₁ ν a b) := by
    refine lift_square (g := fun x y => a y * b x y) hi₁ h₁
      (fun x y => mul_nonneg (ha y) (hb x y)) ?_
    filter_upwards [hw] with x hx
    filter_upwards [hx,hU] with y hy hy'
    change W x y = _ at hy
    rw [hy,hy',quarter (ha y),quarter (hb x y),ENNReal.ofReal_mul (ha y)]
  have e₂ : (∫⁻ x, (∫⁻ y, W x y ^ (1/2 : ℝ) ∂ν)^2 ∂ν) = ENNReal.ofReal (I₂ ν b) := by
    refine lift_square (g := fun x y => b x y ^ 2) hi₂ h₂ (fun _ _ => sq_nonneg _) ?_
    filter_upwards [hw] with x hx
    filter_upwards [hx] with y hy
    exact (congrArg (fun z : ℝ≥0∞ => z ^ (1/2 : ℝ)) hy).trans (half (hb x y))
  have e₃ : (∫⁻ x, U x ∂ν) = ENNReal.ofReal (I₃ ν a) :=
    lift_integral h₃ (fun x => pow_nonneg (ha x) _) hU
  have e₄ : (∫⁻ x, ∫⁻ y, W x y ∂ν ∂ν) = ENNReal.ofReal (I₄ ν b) :=
    lift_double h₄ (fun p => pow_nonneg (hb p.1 p.2) _) hw
  have e₅ : (∫⁻ x, ∫⁻ y, W x y ^ (1/2 : ℝ) * U x ^ (1/2 : ℝ) ∂ν ∂ν) =
      ENNReal.ofReal (I₅ ν a b) := by
    refine lift_double h₅ (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    filter_upwards [hw,hU] with x hx hx'
    filter_upwards [hx] with y hy
    change W x y = _ at hy
    rw [hy,hx',half (ha x),half (hb x y),mul_comm,ENNReal.ofReal_mul (sq_nonneg _)]
  have p₁ : 0 ≤ I₁ ν a b := integral_nonneg (fun _ => sq_nonneg _)
  have p₂ : 0 ≤ I₂ ν b := integral_nonneg (fun _ => sq_nonneg _)
  have p₃ : 0 ≤ I₃ ν a := integral_nonneg (fun x => pow_nonneg (ha x) _)
  have p₄ : 0 ≤ I₄ ν b := integral_nonneg (fun p => pow_nonneg (hb p.1 p.2) _)
  have p₅ : 0 ≤ I₅ ν a b := integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have cancel (t : ℝ≥0∞) : 2 * t / 2 = t := by
    rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
  unfold kNumerator γ₁ γ₂ γ₄ γ₅ γ₆ fiveExpression
  rw [e₁,e₂,e₃,e₄,e₅,cancel,root p₁,root p₂,scaled_root 4 p₃,scaled_root 8 p₄,
    scaled_root 32 p₅,root (by positivity),root (by positivity),root (by positivity)]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]

end
end PoissonPolygons.TY
