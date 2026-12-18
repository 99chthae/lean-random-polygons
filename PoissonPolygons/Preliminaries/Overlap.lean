module
public import PoissonPolygons.Preliminaries.Pardon
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter Real
open scoped ENNReal

noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open Pardon

/-- Pardon (2011), Lemma 7.4, equation (7.6). Both constants are absolute.
Quantified over bounded convex sets, with real lifts of the endpoints. -/
def Pardon74 : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ K : Set Plane, Bornology.IsBounded K →
    Convex ℝ K → ∀ θ ψ : ℝ,
    θ ≤ ψ → ψ ≤ θ + π →
      (∫ p in K, exp (-A K p θ) * exp (-A K p ψ)) ≤
        C * exp (-δ * mass K θ ψ)

/-- Passing from tangent to normal coordinates preserves the full angular range. -/
theorem overlap_one (h : Pardon74) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (K : Body) (hV : 2 ≤ K.V) (a b : ℝ),
      a ≤ b → b ≤ a + π →
      (∫ p in K.carrier, exp (-(depth (a : Angle) K p + depth (b : Angle) K p))) ≤
        C * exp (-δ * K.arcMass hV a b) := by
  obtain ⟨δ,C,hδ,hC,H⟩ := h
  refine ⟨δ,C,hδ,hC,fun K hV a b hab hba => ?_⟩
  have H' := H K.carrier K.compact.isBounded K.convex (a - π / 2) (b - π / 2) (by linarith) (by linarith)
  simpa only [A_eq, mass_eq K hV, ← Real.exp_add, ← neg_add] using H'

/-- The Hölder step in Lemma 2.2, before using any geometric bounds. -/
theorem overlap_holder (K : Body) (S : Plane → ℝ) (hS : Continuous S)
    (hpos : ∀ x, 0 ≤ S x) {ε : ℝ} (hε : 0 < ε) (h1 : ε < 1) :
    let t := ε / (2 - ε)
    (∫ x in K.carrier, exp (-ε * S x)) ≤
      (∫ x in K.carrier, exp (-S x)) ^ t *
      (∫ x in K.carrier, exp (-(ε / 2) * S x)) ^ (1 - t) := by
  intro t
  have hd : 0 < 2 - ε := by linarith
  have ht : 0 < t := div_pos hε hd
  have hu : 0 < 1 - t := sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
  have hsum : t + (1 - t) = 1 := by ring
  have he : t + (ε / 2) * (1 - t) = ε := by
    unfold t
    field_simp
    ring
  let μ := volume.restrict K.carrier
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ] using K.compact.measure_lt_top (μ := volume)⟩
  have bound (s : ℝ) (hs : 0 < s) (p : ℝ≥0∞) :
      MemLp (fun x => exp (-s * S x)) p μ := by
    apply MemLp.of_bound (by fun_prop) 1
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (hpos x)
  have hc := Real.holderConjugate_one_div ht hu hsum
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Eventually.of_forall fun x => (exp_pos _).le)
    (Eventually.of_forall fun x => (exp_pos _).le)
    (bound t ht _) (bound (ε / 2 * (1 - t)) (by positivity) _)
  have hf (x : Plane) : -t * S x + -(ε / 2 * (1 - t)) * S x = -ε * S x := by
    conv => rhs; rw [← he]
    ring
  have hx (x : Plane) : -t * S x * t⁻¹ = -S x := by
    field_simp
  have hy (x : Plane) : -(ε / 2 * (1 - t)) * S x * (1 - t)⁻¹ = -(ε / 2) * S x := by
    field_simp
  simp only [← Real.exp_add, hf, ← Real.exp_mul, hx, hy, one_div, inv_inv] at hh
  exact hh

theorem overlap_half (K : Body) (a b : Angle) {ε : ℝ} (hε : 0 < ε) :
    (∫ x in K.carrier, exp (-(ε / 2) * (depth a K x + depth b K x))) ≤ (ε / 2)⁻¹ := by
  have he := half_pos hε
  refine le_trans ?_ (integral_exp_depth_le a K he)
  have ha := depth_continuous a K
  have hb := depth_continuous b K
  apply integral_mono
  · exact ContinuousOn.integrableOn_compact K.compact (by fun_prop)
  · exact ContinuousOn.integrableOn_compact K.compact (by fun_prop)
  intro x
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (le_add_of_nonneg_right (depth_bounds b K x).1) (neg_nonpos.mpr he.le))

/-- Lemma 2.2 in real lifts, including both endpoints of the allowed range. -/
theorem lemma2_2_ordered (h : Pardon74) {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (K : Body) (hV : 2 ≤ K.V) (a b : ℝ),
      a ≤ b → b ≤ a + π →
      (∫ x in K.carrier, exp (-ε * depth (a : Angle) K x - ε * depth (b : Angle) K x)) ≤
        C * exp (-c * K.arcMass hV a b) := by
  obtain ⟨δ,C,hδ,hC,H⟩ := overlap_one h
  rcases h1.eq_or_lt with rfl|hlt
  · refine ⟨δ,C,hδ,hC,fun K hV a b hab hba => ?_⟩
    simpa only [neg_add, sub_eq_add_neg, neg_mul, one_mul, mul_one] using H K hV a b hab hba
  let t := ε / (2 - ε)
  have hd : 0 < 2 - ε := by linarith
  have ht : 0 < t := div_pos hε hd
  have hu : 0 < 1 - t := sub_pos.mpr ((div_lt_one hd).mpr (by linarith))
  refine ⟨δ * t, C ^ t * ((ε / 2)⁻¹) ^ (1 - t), by positivity, by positivity, ?_⟩
  intro K hV a b hab hba
  let S := fun x => depth (a : Angle) K x + depth (b : Angle) K x
  have hs : Continuous S := (depth_continuous _ K).add (depth_continuous _ K)
  have hp : ∀ x, 0 ≤ S x := fun x =>
    add_nonneg (depth_bounds _ K x).1 (depth_bounds _ K x).1
  have fact (x : Plane) :
      -ε * depth (a : Angle) K x - ε * depth (b : Angle) K x = -ε * S x := by
    unfold S
    ring
  simp_rw [fact]
  refine (overlap_holder K S hs hp hε hlt).trans ?_
  calc
    _ ≤ (C * exp (-δ * K.arcMass hV a b)) ^ t * ((ε / 2)⁻¹) ^ (1 - t) :=
      mul_le_mul
        (Real.rpow_le_rpow (integral_nonneg (fun _ => (exp_pos _).le))
          (H K hV a b hab hba) ht.le)
        (Real.rpow_le_rpow (integral_nonneg (fun _ => (exp_pos _).le))
          (overlap_half K a b hε) hu.le)
        (Real.rpow_nonneg (integral_nonneg (fun _ => (exp_pos _).le)) _) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hC.le (exp_pos _).le, ← Real.exp_mul,
        show -δ * K.arcMass hV a b * t = -(δ * t) * K.arcMass hV a b by ring]
      ring

/-- The angular shorter arc J, allowing either semicircle in the antipodal case. -/
def IsShortArc (α β : Angle) (J : Set Angle) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ b ≤ a + π ∧
    ((α = (a : Angle) ∧ β = (b : Angle)) ∨ (β = (a : Angle) ∧ α = (b : Angle))) ∧
    J = (fun t : ℝ => (t : Angle)) '' Icc a b

theorem shortArc_exists (α β : Angle) : ∃ J, IsShortArc α β J := by
  let a := α.toReal
  let b := a + (β - α).toReal
  have ha : α = (a : Angle) := α.coe_toReal.symm
  have hb : β = (b : Angle) := by
    simp [b, a, Angle.coe_add]
  obtain ⟨hl,hu⟩ := Angle.toReal_mem_Ioc (β - α)
  rcases le_total a b with h|h
  · exact ⟨_, a, b, h, add_le_add_right hu _, .inl ⟨ha,hb⟩, rfl⟩
  · have hh : a ≤ b + π := by unfold b; linarith
    exact ⟨_, b, a, h, hh, .inr ⟨hb,ha⟩, rfl⟩

theorem shortArc_self (α : Angle) : IsShortArc α α {α} := by
  refine ⟨α.toReal,α.toReal,le_rfl,le_add_of_nonneg_right Real.pi_pos.le,
    .inl ⟨α.coe_toReal.symm,α.coe_toReal.symm⟩,?_⟩
  simp

/-- Lemma 2.2 (`lem:overlap`), equation (2.6) (`eq:overlap`). The constants are
chosen before K, both directions, and the choice of semicircle in a tie. -/
theorem lemma2_2 (h : Pardon74) {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (K : Body) (hV : 2 ≤ K.V) (α β : Angle) (J : Set Angle),
      IsShortArc α β J →
      (∫ x in K.carrier, exp (-ε * depth α K x - ε * depth β K x)) ≤
        C * exp (-c * (K.mu hV).real J) := by
  obtain ⟨c,C,hc,hC,H⟩ := lemma2_2_ordered h hε h1
  refine ⟨c,C,hc,hC,?_⟩
  rintro K hV α β J ⟨a,b,hab,hba,hends,rfl⟩
  rcases hends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact H K hV a b hab hba
  · have symm (x : Plane) :
        -ε * depth (b : Angle) K x - ε * depth (a : Angle) K x =
        -ε * depth (a : Angle) K x - ε * depth (b : Angle) K x := by ring
    simp_rw [symm]
    exact H K hV a b hab hba

end
end PoissonPolygons.Body
