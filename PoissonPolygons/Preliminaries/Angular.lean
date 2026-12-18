module
public import PoissonPolygons.Preliminaries.Partition
public import PoissonPolygons.Preliminaries.WeightAssembly
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Real
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open Pardon Real

namespace Division
variable {K : Body} {hv : 2 ≤ K.V} (d : K.Division hv)
variable {c C : ℝ}

/-- The right endpoint of I in real lifts. -/
def right (i : Fin d.m) := min (d.a (i.val+1)) (2*π)

theorem right_eq (i : Fin d.m) (hi : i.val+1 < d.m) : d.right i = d.a (i.val+1) :=
  min_eq_left (d.before _ hi).le

theorem right_last (i : Fin d.m) (hi : i.val+1 = d.m) : d.right i = 2*π :=
  min_eq_right (by rw [hi]; exact d.stop)

theorem right_gt (i : Fin d.m) : d.a i < d.right i :=
  lt_min (d.step i).1 (d.before i i.isLt)

theorem I_eq (i : Fin d.m) : d.I i =
    (fun t : ℝ => (t : Angle)) '' Icc (d.a i) (d.right i) \ {(d.right i : Angle)} := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hr : d.right i < d.a i + 2*π :=
    (min_le_left _ _).trans_lt ((d.step i).2.1.trans (by linarith [Real.pi_pos]))
  ext θ
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    change x < d.right i at hx'
    refine ⟨⟨x,⟨hx,hx'.le⟩,rfl⟩, fun he => hx'.ne ?_⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2*π) (a := d.a i)
      (x := x) (y := d.right i) ⟨hx,hx'.trans hr⟩ ⟨(d.right_gt i).le,hr⟩).mp he
  · rintro ⟨⟨x,⟨hx,hx'⟩,rfl⟩,hne⟩
    exact ⟨x,⟨hx,hx'.lt_of_ne (fun he => hne (congrArg Angle.coe he))⟩,rfl⟩

theorem I_meas (i : Fin d.m) : MeasurableSet (d.I i) := by
  rw [d.I_eq]
  exact (isCompact_Icc.image Angle.continuous_coe).measurableSet.diff (measurableSet_singleton _)

theorem I_mass (i : Fin d.m) : (K.mu hv).real (d.I i) =
    K.arcMass hv 0 (d.a (i.val+1)) - K.arcMass hv 0 (d.a i) := by
  have hr : K.arcMass hv 0 (d.a (i.val+1)) = K.arcMass hv 0 (d.right i) := by
    rcases lt_or_eq_of_le (Nat.succ_le_iff.mpr i.isLt) with h|h
    · rw [d.right_eq i h]
    · change i.val + 1 = d.m at h
      rw [d.right_last i h, h]
      exact le_antisymm ((measureReal_mono (subset_univ _)).trans_eq (K.arcMass_full hv).symm)
        (K.arcMass_mono hv d.stop)
  rw [hr,K.arcMass_sub hv (d.nonneg _) (d.right_gt i).le (min_le_right _ _),d.I_eq,
    measureReal_diff_null (by simp [measureReal_def])]
  rfl

theorem lower (bounds : MassBounds c C) (i : ℕ) (hi : i+1 < d.m) :
    c ≤ K.arcMass hv 0 (d.a (i+1)) - K.arcMass hv 0 (d.a i) := by
  rw [K.arcMass_sub hv (d.nonneg i) (d.step i).1.le (d.before _ hi).le]
  exact (bounds K hv _ _ (d.step i)).1

theorem upper (bounds : MassBounds c C) (i : ℕ) (hi : i < d.m) :
    K.arcMass hv 0 (d.a (i+1)) - K.arcMass hv 0 (d.a i) ≤ C := by
  rw [← d.I_mass ⟨i,hi⟩]
  exact (measureReal_mono (d.I_subset_J ⟨i,hi⟩)).trans (bounds K hv _ _ (d.step i)).2

theorem counts (hc : 0 < c) (bounds : MassBounds c C) :
    c * ((d.m : ℝ)-1) ≤ K.L hv ∧ K.L hv ≤ C * d.m := by
  have h := angular_bounds_truncated d.positive d.start d.last_lt d.stop
    (K.arcMass_mono hv) (K.arcMass_zero hv) (K.arcMass_full hv) hc
    (d.lower bounds) (d.upper bounds)
  exact ⟨h.1,h.2.1⟩

/-- (2.9) (`eq:m-L`), in the standing regime of L ≥ 1 at L835. -/
theorem size (hc : 0 < c) (hC : 0 < C) (bounds : MassBounds c C) (hL : 1 ≤ K.L hv) :
    C⁻¹ * K.L hv ≤ (d.m : ℝ) ∧ (d.m : ℝ) ≤ (1+c⁻¹) * K.L hv :=
  partition_size_comparison hL hc hC (d.counts hc bounds).1 (d.counts hc bounds).2

/-- Both possible directed arcs, including either choice at an antipodal tie. -/
theorem both (hc : 0 < c) (bounds : MassBounds c C) (i j : Fin d.m) (h : i ≤ j) :
    c * ((rho i j : ℝ) - 1) ≤ K.arcMass hv (d.a i) (d.a j) ∧
    c * ((rho i j : ℝ) - 1) ≤ K.arcMass hv (d.a j) (d.a i + 2*π) :=
  K.cyclic_mass_both hv d.positive d.mono.monotone d.start d.last_lt d.stop hc
    (d.lower bounds) i j h

end Division
theorem angular_estimates (h52 : Equation52) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (K : Body) (hv : 2 ≤ K.V) (d : K.Division hv),
    (c * ((d.m : ℝ)-1) ≤ K.L hv ∧ K.L hv ≤ C * d.m) ∧
    (1 ≤ K.L hv → C⁻¹ * K.L hv ≤ (d.m : ℝ) ∧ (d.m : ℝ) ≤ (1+c⁻¹) * K.L hv) ∧
    ∀ i j : Fin d.m, i ≤ j →
      c * ((rho i j : ℝ) - 1) ≤ K.arcMass hv (d.a i) (d.a j) ∧
      c * ((rho i j : ℝ) - 1) ≤ K.arcMass hv (d.a j) (d.a i + 2*π) := by
  obtain ⟨c,C,hc,hC,hb⟩ := adjacent_mass h52
  exact ⟨c,C,hc,hC,fun K hv d => ⟨d.counts hc hb,d.size hc hC hb,d.both hc hb⟩⟩


/-- All estimates of Lemma 3.2 for the actual partition. Only Pardon (5.2)
and Lemma 7.4 are needed, regardless of which successive choices are made. -/
theorem weights_for_divisions (h52 : Equation52) (h74 : Lemma74)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : Body) (hv : 2 ≤ K.V) (d : K.Division hv),
    K.weightEstimates ε (fun i : Fin d.m => (d.a i.val : Angle)) D := by
  obtain ⟨c,C,hc,_,hb⟩ := adjacent_mass h52
  obtain ⟨D,hD,H⟩ := lemma3_2 (lemma74_iff.mp h74) he he' hc
  exact ⟨D,hD,fun K hv d => H K hv d.a d.m d.positive d.mono.monotone d.start
    d.last_lt d.stop (d.lower hb)⟩

end
end PoissonPolygons.Body
