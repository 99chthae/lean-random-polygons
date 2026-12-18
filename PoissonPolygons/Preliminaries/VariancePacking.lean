module
public import PoissonPolygons.Preliminaries.MeanLowerPacking
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Pardon


/-- For each overlap tolerance the full mass is bounded by a constant
times the number of selected directions with pairwise small overlaps. -/
theorem separated_directions {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : Body) (hv : 2 ≤ K.V), ∃ (n : ℕ) (u : Fin n → Angle),
      K.L hv ≤ D * n ∧ ∀ i j, i ≠ j →
        volume.real (K.unitCap hv (u i) ∩ K.unitCap hv (u j)) < ε := by
  obtain ⟨c,B,hc,hB,H⟩ := lemma73
  let d := |log (B/ε)| / c + 1
  have hd : 0 < d := by unfold d; positivity
  have he : B * exp (-c*d) < ε := by
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),mul_comm ε,← div_lt_iff₀ hε,
      ← log_lt_iff_lt_exp (div_pos hB hε),mul_comm c]
    unfold d
    rw [add_mul,div_mul_cancel₀ _ hc.ne']
    linarith [le_abs_self (log (B/ε))]
  refine ⟨2*d,by positivity,?_⟩
  intro K hv
  let μ := tangentMeasure K.carrier
  haveI : IsFiniteMeasure μ := tangent_finite K.compact.isBounded
  haveI : NoAtoms μ := by unfold μ tangentMeasure; infer_instance
  have ht : K.L hv ≤ massTo μ 0 π + massTo μ π (2*π) := by
    have hh := massTo_diff μ pi_pos.le (show π ≤ 2*π by linarith [pi_pos])
    haveI : Fact (0 < 2 * π) := ⟨by positivity⟩
    have hu : arcSet 0 (2*π) = univ := by
      simpa [arcSet] using AddCircle.coe_image_Icc_eq (2*π) 0
    rw [massTo,hu,show μ.real univ = K.L hv from tangent_total K hv] at hh
    exact hh
  obtain ⟨a,b,hab,hπ,hL⟩ : ∃ a b : ℝ, a ≤ b ∧ b ≤ a+π ∧ K.L hv ≤ 2*massTo μ a b := by
    rcases le_total (massTo μ 0 π) (massTo μ π (2*π)) with h|h
    · exact ⟨π,2*π,by linarith [pi_pos],by linarith,by linarith⟩
    exact ⟨0,π,pi_pos.le,by linarith,by linarith⟩
  let n := ⌊massTo μ a b / d⌋₊ + 1
  have hn : massTo μ a b < n*d := (div_lt_iff₀ hd).mp (by simpa [n] using Nat.lt_floor_add_one (massTo μ a b / d))
  have ex (i : Fin n) : ∃ t ∈ Icc a b, massTo μ a t = i.val * d :=
    massTo_cut μ hab (by positivity) ((le_div_iff₀ hd).mp
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans
        (Nat.floor_le (div_nonneg measureReal_nonneg hd.le))))
  choose t hi hi' using ex
  have hpair (i j : Fin n) (hij : i < j) :
      volume.real (K.unitCap hv (auditNormal (t i)) ∩ K.unitCap hv (auditNormal (t j))) < ε := by
    have hn' : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have hgap := mul_le_mul_of_nonneg_right hn' hd.le
    have h : t i ≤ t j := by
      by_contra! h
      have u := massTo_mono μ a h.le
      rw [hi',hi'] at u
      linarith
    have hm := massTo_diff μ (hi i).1 h
    rw [hi',hi'] at hm
    have hh := H _ K.compact.isBounded K.convex (show 1 ≤ K.V by linarith)
      _ _ h (by linarith [(hi i).1,(hi j).2])
    have hu (z : ℝ) : unitSet K.carrier z = K.unitCap hv (auditNormal z) := by
      unfold unitSet unitCap
      rw [← sublevel_eq_cap]
      rfl
    rw [hu,hu] at hh
    refine hh.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hB.le) he)
    rw [exp_le_exp]
    exact mul_le_mul_of_nonpos_left (show d ≤ massTo μ (t i) (t j) by linarith) (neg_nonpos.mpr hc.le)
  refine ⟨n,fun i => auditNormal (t i),by linarith,?_⟩
  intro i j h
  rcases lt_or_gt_of_ne h with h|h
  · exact hpair i j h
  rw [inter_comm]
  exact hpair j i h

end
end PoissonPolygons.Body
