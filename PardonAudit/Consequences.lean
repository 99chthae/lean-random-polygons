module
public import PardonAudit.Intersection
public import PardonAudit.CapPlanar
public import PardonAudit.Sweep
public import PoissonPolygons.Preliminaries.Kernel
public import PoissonPolygons.Preliminaries.ShortArc

/-! # Unconditional cap, overlap and weight estimates

The depth comparison uses the homothety bound with constant 136. The angular
bounds use the verified mass estimates on half-overlapping steps.
-/

open MeasureTheory Real
noncomputable section
namespace PoissonPolygons.Pardon
public section
open Body

/-- Lemma 2.1, with constants simultaneous over all admissible containers and cuts. -/
theorem lemma2_1_verified :
    ∃ c₀ C₀ H₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < H₀ ∧
      ∀ (K : Body) (hv : 2 ≤ K.V),
        (∀ a b : ℝ, Adjacent K hv a b →
          c₀ ≤ K.arcMass hv a b ∧ K.arcMass hv a b ≤ C₀ ∧
          ∀ x ∈ K.carrier, depth b K x ≤ H₀ * (1 + depth a K x) ∧
            depth a K x ≤ H₀ * (1 + depth b K x)) ∧
        ∀ a : ℝ, ∃ b : ℝ, Adjacent K hv a b := by
  obtain ⟨c,D,hc,hD,h⟩ := adjacent_mass equation52
  obtain ⟨R,hR,hr⟩ := lemma21_depth_homothety
  refine ⟨c,D,R,hc,hD,hR, fun K hv => ⟨?_, next_exists K hv⟩⟩
  intro a b hab
  exact ⟨(h K hv a b hab).1,(h K hv a b hab).2,hr K hv a b hab.1 hab.2.1 hab.2.2⟩

end
end PoissonPolygons.Pardon

namespace PoissonPolygons.Body
public section

theorem division_exists_verified (K : Body) (hv : 2 ≤ K.V) : Nonempty (K.Division hv) :=
  K.division_exists hv Pardon.equation52

theorem angular_estimates_verified :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (K : Body) (hv : 2 ≤ K.V) (d : K.Division hv),
    (c * ((d.m : ℝ)-1) ≤ K.L hv ∧ K.L hv ≤ C * d.m) ∧
    (1 ≤ K.L hv → C⁻¹ * K.L hv ≤ (d.m : ℝ) ∧ (d.m : ℝ) ≤ (1+c⁻¹) * K.L hv) ∧
    ∀ i j : Fin d.m, i ≤ j →
      c * ((rho i j : ℝ) - 1) ≤ K.arcMass hv (d.a i) (d.a j) ∧
      c * ((rho i j : ℝ) - 1) ≤ K.arcMass hv (d.a j) (d.a i + 2*π) :=
  angular_estimates Pardon.equation52

theorem cyclic_mass_verified :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : Body) (hV : 2 ≤ T.V) (p : T.Division hV)
    (i j : Fin p.m) (J : Set Angle), IsShortArc (p.a i : Angle) (p.a j : Angle) J →
    c * ((rho i j : ℝ)-1) ≤ (T.mu hV).real J :=
  cyclic_mass Pardon.equation52

theorem overlap_input_verified : Pardon74 := Pardon.lemma74_iff.mp Pardon.lemma74

theorem overlap_one_verified :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (K : Body) (hV : 2 ≤ K.V) (a b : ℝ),
      a ≤ b → b ≤ a + π →
      (∫ p in K.carrier, exp (-(depth (a : Angle) K p + depth (b : Angle) K p))) ≤
        C * exp (-δ * K.arcMass hV a b) :=
  overlap_one overlap_input_verified

theorem lemma2_2_ordered_verified {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (K : Body) (hV : 2 ≤ K.V) (a b : ℝ),
      a ≤ b → b ≤ a + π →
      (∫ x in K.carrier, exp (-ε * depth (a : Angle) K x - ε * depth (b : Angle) K x)) ≤
        C * exp (-c * K.arcMass hV a b) :=
  lemma2_2_ordered overlap_input_verified hε h1

theorem lemma2_2_verified {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (K : Body) (hV : 2 ≤ K.V) (α β : Angle) (J : Set Angle),
      IsShortArc α β J →
      (∫ x in K.carrier, exp (-ε * depth α K x - ε * depth β K x)) ≤
        C * exp (-c * (K.mu hV).real J) :=
  lemma2_2 overlap_input_verified hε h1

theorem lemma3_2_verified {ε c₀ : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (h₀ : 0 < c₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : Body) (hV : 2 ≤ K.V) (a : ℕ → ℝ) (m : ℕ),
      0 < m → Monotone a → a 0 = 0 → a (m-1) < 2*π → 2*π ≤ a m →
      (∀ i, i+1 < m → c₀ ≤ K.arcMass hV 0 (a (i+1)) - K.arcMass hV 0 (a i)) →
      K.weightEstimates ε (fun i : Fin m => (a i.val : Angle)) D :=
  lemma3_2 overlap_input_verified hε h1 h₀

theorem weights_for_divisions_verified
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : Body) (hv : 2 ≤ K.V) (d : K.Division hv),
    K.weightEstimates ε (fun i : Fin d.m => (d.a i.val : Angle)) D :=
  weights_for_divisions Pardon.equation52 Pardon.lemma74 he he'

open Finset

theorem lemma3_2_max_verified
    {δ : ℝ} (he : 0 < δ) (he' : δ ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (T : Body) (hv : 2 ≤ T.V) (d : T.Division hv),
    let a := fun i : Fin d.m => (d.a i.val : Angle)
    univ.sup' d.nonempty (fun i => ∫ z in T.carrier, T.weight δ (a i) z) ≤ δ⁻¹ ∧
    (∫ z in T.carrier, (T.q δ a z)^4) ≤ D * (d.m : ℝ) ∧
    univ.sup' d.nonempty (fun i => ∑ j, T.gram δ a i j) ≤ D :=
  lemma3_2_max Pardon.equation52 Pardon.lemma74 he he'

end
end PoissonPolygons.Body
