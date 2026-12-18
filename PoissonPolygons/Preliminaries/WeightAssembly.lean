module
public import PoissonPolygons.Preliminaries.AngularBounds
public import PoissonPolygons.Preliminaries.ArcMass
public import PoissonPolygons.Preliminaries.Overlap

/-! # From cyclic mass to the cap weight estimates -/

open Real MeasureTheory Set
namespace PoissonPolygons.Body
public section

variable {m : ℕ} (K : Body) (hV : 2 ≤ K.V) {a : ℕ → ℝ} {c₀ : ℝ}

/-- (2.10) (`eq:cyclic-mass`) for both arcs at once, with ordered lifted endpoints.
At i=j the first mass is zero and the second is L. -/
theorem cyclic_mass_both (hm : 0 < m) (ha : Monotone a) (ha0 : a 0 = 0)
    (hcut : a (m-1) < 2*π) (hstop : 2*π ≤ a m) (h₀ : 0 < c₀)
    (hlo : ∀ i, i+1 < m → c₀ ≤ K.arcMass hV 0 (a (i+1)) - K.arcMass hV 0 (a i))
    (i j : Fin m) (hij : i ≤ j) :
    c₀ * ((rho i j : ℝ)-1) ≤ K.arcMass hV (a i) (a j) ∧
    c₀ * ((rho i j : ℝ)-1) ≤ K.arcMass hV (a j) (a i + 2*π) := by
  have hhi (k : ℕ) (_ : k < m) :
      K.arcMass hV 0 (a (k+1)) - K.arcMass hV 0 (a k) ≤ K.L hV :=
    (sub_le_self _ measureReal_nonneg).trans (measureReal_mono (subset_univ _))
  have hs := (angular_bounds_truncated hm ha0 hcut hstop (K.arcMass_mono hV)
    (K.arcMass_zero hV) (K.arcMass_full hV) h₀ hlo hhi).2.2 i j hij
  have hi : 0 ≤ a i := ha0.symm.trans_le (ha (Nat.zero_le _))
  have hj : a j ≤ 2*π := (ha (show j.val ≤ m-1 by omega)).trans hcut.le
  rw [← K.arcMass_sub hV hi (ha hij) hj, ← K.arcMass_compl hV hi (ha hij) hj]
  exact hs

/-- Select the shorter arc by angle, not by mass, in either index order. -/
theorem cyclic_short_arc (hm : 0 < m) (ha : Monotone a) (ha0 : a 0 = 0)
    (hcut : a (m-1) < 2*π) (hstop : 2*π ≤ a m) (h₀ : 0 < c₀)
    (hlo : ∀ i, i+1 < m → c₀ ≤ K.arcMass hV 0 (a (i+1)) - K.arcMass hV 0 (a i))
    (i j : Fin m) :
    ∃ J, IsShortArc (a i : Angle) (a j : Angle) J ∧
      c₀ * ((rho i j : ℝ)-1) ≤ (K.mu hV).real J := by
  have ordered (s t : Fin m) (hst : s ≤ t) :
      ∃ J, IsShortArc (a s : Angle) (a t : Angle) J ∧
        c₀ * ((rho s t : ℝ)-1) ≤ (K.mu hV).real J := by
    obtain ⟨hl,hr⟩ := K.cyclic_mass_both hV hm ha ha0 hcut hstop h₀ hlo s t hst
    rcases le_total (a t) (a s + π) with h|h
    · exact ⟨_, ⟨a s, a t, ha hst, h, Or.inl ⟨rfl,rfl⟩, rfl⟩, hl⟩
    · have hleft : 0 ≤ a s := ha0.symm.trans_le (ha (Nat.zero_le _))
      have hright : a t ≤ 2*π := (ha (show t.val ≤ m-1 by omega)).trans hcut.le
      have he : (a s : Angle) = ((a s + 2*π : ℝ) : Angle) := by
        rw [Angle.coe_add, Angle.coe_two_pi, add_zero]
      exact ⟨_, ⟨a t, a s + 2*π, by linarith, by linarith, Or.inr ⟨rfl,he⟩, rfl⟩, hr⟩
  rcases le_total i j with hij|hji
  · exact ordered i j hij
  · obtain ⟨J,⟨u,v,hu,hv,he,hJ⟩,hb⟩ := ordered j i hji
    have hr : rho i j = rho j i := by unfold rho Nat.dist; omega
    rw [hr]
    exact ⟨J,⟨u,v,hu,hv,he.symm,hJ⟩,hb⟩

/-- Lemma 3.2 (`lem:weight-integrals`). The bound works for every partition
with the first m−1 cumulative mass increments bounded below by the same c₀.
For the angular decomposition of the paper these are supplied by Lemma 2.1. -/
theorem lemma3_2 (hp : Pardon74) {ε c₀ : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (h₀ : 0 < c₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : Body) (hV : 2 ≤ K.V) (a : ℕ → ℝ) (m : ℕ),
      0 < m → Monotone a → a 0 = 0 → a (m-1) < 2*π → 2*π ≤ a m →
      (∀ i, i+1 < m → c₀ ≤ K.arcMass hV 0 (a (i+1)) - K.arcMass hV 0 (a i)) →
      K.weightEstimates ε (fun i : Fin m => (a i.val : Angle)) D := by
  obtain ⟨c,C,hc,hC,H⟩ := lemma2_2 hp hε h1
  obtain ⟨D,hD,hd⟩ := weight_estimates_of_overlap hε hc hC h₀
  refine ⟨D,hD,?_⟩
  intro K hV a m hm ha ha0 hcut hstop hlo
  choose J hshort hmass using K.cyclic_short_arc hV hm ha ha0 hcut hstop h₀ hlo
  exact hd K m _ (fun i j => (K.mu hV).real (J i j)) hmass
    (fun i j => H K hV _ _ _ (hshort i j))

end
end PoissonPolygons.Body
