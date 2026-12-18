module
public import PoissonPolygons.Preliminaries.Weights

/-! # Deterministic estimates for the circular partition, §2.4 -/

open Real
namespace PoissonPolygons

public section

variable {m : ℕ} {a : ℕ → ℝ} {F : ℝ → ℝ} {L c C : ℝ}

/-- Sum the lower bounds on any contiguous block of untruncated intervals. -/
theorem block_mass_lower (f : ℕ → ℝ)
    (hlo : ∀ i, i+1 < m → c ≤ f (i+1) - f i)
    {i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    c * ((j:ℝ) - i) ≤ f j - f i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have prev := ih (by omega)
    have step := hlo j hj
    rw [Nat.cast_succ]
    linarith

/-- The final interval may have arbitrarily small mass. The other intervals
have mass ≥ c. The two gaps bound both candidate arc masses at antipodes.
Equations (2.9)–(2.10), in cumulative mass coordinates. -/
theorem angular_bounds_truncated
    (hm : 0 < m) (ha0 : a 0 = 0)
    (hcut : a (m-1) < 2*π) (hstop : 2*π ≤ a m)
    (hf : Monotone F) (hf0 : F 0 = 0) (hfL : F (2*π) = L)
    (hc : 0 < c) (hlo : ∀ i, i+1 < m → c ≤ F (a (i+1)) - F (a i))
    (hhi : ∀ i < m, F (a (i+1)) - F (a i) ≤ C) :
    c * ((m:ℝ)-1) ≤ L ∧ L ≤ C*m ∧ ∀ i j : Fin m, i ≤ j →
      c * ((rho i j : ℝ)-1) ≤ F (a j) - F (a i) ∧
      c * ((rho i j : ℝ)-1) ≤ L - (F (a j) - F (a i)) := by
  have hzero : F (a 0) = 0 := by rw [ha0, hf0]
  have hlast : F (a (m-1)) ≤ L := (hf hcut.le).trans_eq hfL
  have hcast : ((m-1:ℕ) : ℝ) = (m:ℝ)-1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hblock {i j : ℕ} (h : i ≤ j) (hj : j < m) := block_mass_lower (fun i => F (a i)) hlo h hj
  have hpre (i : ℕ) (hi : i < m) : c * (i:ℝ) ≤ F (a i) := by
    simpa [hzero] using hblock (Nat.zero_le i) hi
  refine ⟨?_, ?_, ?_⟩
  · rw [← hcast]
    exact (hpre (m-1) (by omega)).trans hlast
  · have hneg : ∀ i, i+1 < m+1 → -C ≤ -F (a (i+1)) - -F (a i) := by
      intro i hi
      linarith [hhi i (by omega)]
    have hu := block_mass_lower (m := m+1) (fun i => -F (a i)) hneg
      (Nat.zero_le m) (Nat.lt_succ_self m)
    simp only [hzero, Nat.cast_zero, sub_zero, neg_zero] at hu
    have := hf hstop
    linarith
  · intro i j hij
    have hn : i.val ≤ j.val := hij
    have hr : rho i j ≤ j.val - i.val := by
      unfold rho
      rw [Nat.dist_eq_sub_of_le hn]
      exact min_le_left _ _
    have hr' : rho i j + j.val ≤ m + i.val := by
      unfold rho
      rw [Nat.dist_eq_sub_of_le hn]
      omega
    constructor
    · have hreal : (rho i j : ℝ) + i.val ≤ j.val := by
        exact_mod_cast (show rho i j + i.val ≤ j.val by omega)
      exact (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans (hblock hn j.isLt)
    · have hreal : (rho i j : ℝ) + j.val ≤ (m : ℝ) + i.val := by exact_mod_cast hr'
      have hsuf := hblock (show j.val ≤ m-1 by omega) (by omega)
      rw [hcast] at hsuf
      have hsum : c * ((rho i j : ℝ)-1) ≤
          c * (((m:ℝ)-1) - j.val) + c * (i.val:ℝ) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) hc.le
      linarith [hpre i.val i.isLt]

/-- Comparison (2.9), with the constants explicit. -/
theorem partition_size_comparison (hL : 1 ≤ L) (hc : 0 < c) (hC : 0 < C)
    (hlo : c * ((m:ℝ)-1) ≤ L) (hhi : L ≤ C*m) :
    C⁻¹ * L ≤ (m:ℝ) ∧ (m:ℝ) ≤ (1+c⁻¹) * L := by
  constructor
  · exact (inv_mul_le_iff₀ hC).mpr hhi
  · rw [add_mul, one_mul, ← sub_le_iff_le_add', le_inv_mul_iff₀ hc]
    exact (mul_le_mul_of_nonneg_left (by linarith) hc.le).trans hlo

end
end PoissonPolygons
