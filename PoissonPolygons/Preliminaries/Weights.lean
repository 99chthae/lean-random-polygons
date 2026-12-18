module
public import PoissonPolygons.Preliminaries.CapIntegration
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Ring

/-! # Cyclic summation and the analytic estimates of Lemma 3.2 -/

open Finset MeasureTheory Real
noncomputable section
namespace PoissonPolygons
@[expose] public section

variable {m : ℕ}

/-- The cyclic distance of §2.4. Index zero corresponds to the first interval. -/
def rho (i j : Fin m) : ℕ :=
  min (Nat.dist i.val j.val) (m - Nat.dist i.val j.val)

theorem rho_eq_zero_iff (i j : Fin m) : rho i j = 0 ↔ i = j := by
  unfold rho Nat.dist
  omega

/-- At each positive distance there are at most two indices. The antipodal
case for even m requires no exceptional multiplicity. -/
theorem rho_card (i : Fin m) (r : ℕ) :
    #{j : Fin m | rho i j = r} ≤ 2 := by
  let dir (j : Fin m) := decide (j.val = i.val + r ∨ j.val + m = i.val + r)
  have hc : #(univ : Finset Bool) = 2 := by simp
  rw [← hc]
  apply card_le_card_of_injOn dir (fun j _ => mem_univ _)
  intro j hj k hk he
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hj hk
  simp only [dir, decide_eq_decide] at he
  unfold rho Nat.dist at hj hk
  omega

/-- One plus twice the positive part of the geometric sum in L1291–1292. -/
def rowBound (c : ℝ) : ℝ := 2 * (1 - exp (-c/3))⁻¹ - 1

variable {c C : ℝ}

theorem rowBound_pos (hc : 0 < c) : 0 < rowBound c := by
  have hd : 0 < 1 - exp (-c/3) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold rowBound
  rw [← div_eq_mul_inv, sub_pos, lt_div_iff₀ hd]
  linarith [exp_pos (-c/3)]

theorem cyclic_sum (hc : 0 < c) (i : Fin m) :
    ∑ j, exp (-c * (rho i j : ℝ) / 3) ≤ rowBound c := by
  let q := exp (-c/3)
  have hq : 0 ≤ q := (exp_pos _).le
  have hq' : q < 1 := exp_lt_one_iff.mpr (by linarith)
  have hr (j : Fin m) (_ : j ∈ univ) : rho i j ∈ range m := by
    rw [mem_range]
    unfold rho Nat.dist
    omega
  have hs : ∑ r ∈ range m, q^r ≤ (1-q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq hq']
    exact (summable_geometric_of_lt_one hq hq').sum_le_tsum _ (fun r _ => pow_nonneg hq r)
  have hh (r : ℕ) : (∑ j : Fin m with rho i j = r, exp (-c * (rho i j : ℝ) / 3)) ≤
      2 * q^r - (if r = 0 then 1 else 0) := by
    by_cases hz : r = 0
    · subst r
      have h0 : univ.filter (fun j => rho i j = 0) = {i} := by
        ext j
        simp [rho_eq_zero_iff]
        exact eq_comm
      rw [h0, sum_singleton, (rho_eq_zero_iff i i).mpr rfl]
      norm_num
    simp only [if_neg hz, sub_zero]
    calc
      _ = ∑ _j ∈ univ.filter (fun j => rho i j = r), q^r := by
        refine sum_congr rfl fun j hj => ?_
        rw [(mem_filter.mp hj).2, show q^r = exp ((r : ℝ) * (-c/3)) from
          (exp_nat_mul _ _).symm]
        congr 1
        ring
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq _)
        exact_mod_cast rho_card i r
  rw [← sum_fiberwise_of_maps_to hr]
  refine (sum_le_sum (fun r _ => hh r)).trans ?_
  rw [sum_sub_distrib, ← mul_sum, sum_ite_eq', if_pos (mem_range.mpr (Nat.zero_lt_of_lt i.isLt))]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hs (by norm_num)) le_rfl

section Weights

variable (K : Body) (h : Fin m → Plane → ℝ)
  (cont : ∀ i, Continuous (h i)) (bound : ∀ i x, h i x ∈ Set.Icc (0:ℝ) 1)
  (decay : ∀ i j, (∫ x in K.carrier, h i x * h j x) ≤ C * exp (-c * (rho i j : ℝ)))

include cont bound in
/-- Each of the three anchored Gram entries bounds the fourfold integral,
so its cube is bounded by the product of those entries (L1294–1301). -/
theorem anchored_cube (i j k l : Fin m) :
    (∫ x in K.carrier, h i x * h j x * h k x * h l x)^3 ≤
    (∫ x in K.carrier, h i x * h j x) * (∫ x in K.carrier, h i x * h k x) *
      (∫ x in K.carrier, h i x * h l x) := by
  let A (a b d : Fin m) := ∫ x in K.carrier, h i x * h a x * h b x * h d x
  have pos : 0 ≤ A j k l := by
    exact integral_nonneg fun x => mul_nonneg (mul_nonneg (mul_nonneg (bound i x).1
      (bound j x).1) (bound k x).1) (bound l x).1
  have aux (a b d : Fin m) : A a b d ≤ ∫ x in K.carrier, h i x * h a x := by
    apply integral_mono
    · exact ContinuousOn.integrableOn_compact K.compact
        ((((cont i).mul (cont a)).mul (cont b)).mul (cont d)).continuousOn
    · exact ContinuousOn.integrableOn_compact K.compact ((cont i).mul (cont a)).continuousOn
    intro x
    have hia := mul_nonneg (bound i x).1 (bound a x).1
    exact (mul_le_of_le_one_right (mul_nonneg hia (bound b x).1) (bound d x).2).trans
      (mul_le_of_le_one_right hia (bound b x).2)
  have he : A j k l = A k j l := by
    unfold A
    congr 1
    funext x
    ring
  have he' : A j k l = A l j k := by
    unfold A
    congr 1
    funext x
    ring
  change (A j k l)^3 ≤ _
  rw [pow_succ, sq]
  exact mul_le_mul (mul_le_mul (aux j k l) (he.le.trans (aux k j l)) pos
    (pos.trans (aux j k l))) (he'.le.trans (aux l j k)) pos
    (mul_nonneg (pos.trans (aux j k l)) (pos.trans (he.le.trans (aux k j l))))

include cont bound decay in
theorem anchored_decay (hC : 0 < C) (i j k l : Fin m) :
    (∫ x in K.carrier, h i x * h j x * h k x * h l x) ≤
    C * exp (-c * (rho i j : ℝ)/3) * exp (-c * (rho i k : ℝ)/3) *
      exp (-c * (rho i l : ℝ)/3) := by
  have hpos (a : Fin m) : 0 ≤ ∫ x in K.carrier, h i x * h a x :=
    integral_nonneg fun x => mul_nonneg (bound i x).1 (bound a x).1
  apply (pow_le_pow_iff_left₀ (integral_nonneg fun x => mul_nonneg (mul_nonneg
    (mul_nonneg (bound i x).1 (bound j x).1) (bound k x).1) (bound l x).1)
    (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
  refine (anchored_cube K h cont bound i j k l).trans ?_
  refine (mul_le_mul (mul_le_mul (decay i j) (decay i k) (hpos k)
    ((hpos j).trans (decay i j))) (decay i l) (hpos l) (by positivity)).trans_eq ?_
  have eq (z : ℝ) : exp (z / 3) ^ 3 = exp z := by
    rw [← exp_nat_mul]
    congr 1
    ring
  simp only [mul_pow, eq]
  ring

include cont in
theorem fourth_expansion :
    (∫ x in K.carrier, (∑ i, h i x)^4) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∫ x in K.carrier, h i x * h j x * h k x * h l x := by
  let F (i j k l : Fin m) (x : Plane) := h i x * h j x * h k x * h l x
  have he (x : Plane) : (∑ i, h i x)^4 =
      ∑ i, ∑ j, ∑ k, ∑ l, F i j k l x := by
    simp only [F, ← mul_sum, ← sum_mul]
    ring
  have hf (i j k l : Fin m) : Integrable (F i j k l) (volume.restrict K.carrier) :=
    ContinuousOn.integrableOn_compact K.compact
      ((((cont i).mul (cont j)).mul (cont k)).mul (cont l)).continuousOn
  simp only [he]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
    integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => hf i j k l)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun k _ =>
    integrable_finset_sum _ fun l _ => hf i j k l)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ fun l _ => hf i j k l)]
  refine sum_congr rfl fun k _ => ?_
  exact integral_finset_sum _ fun l _ => hf i j k l

end Weights

/-- For Lemma 3.2, deterministic summation step.
The constants depend only on the two uniform Gram decay constants. -/
theorem weight_integrals (hc : 0 < c) (hC : 0 < C) (K : Body) (h : Fin m → Plane → ℝ)
    (cont : ∀ i, Continuous (h i)) (bound : ∀ i x, h i x ∈ Set.Icc (0:ℝ) 1)
    (decay : ∀ i j, (∫ x in K.carrier, h i x * h j x) ≤ C * exp (-c * (rho i j : ℝ))) :
    (∀ i, (∑ j, ∫ x in K.carrier, h i x * h j x) ≤ C * rowBound c) ∧
    (∫ x in K.carrier, (∑ i, h i x)^4) ≤ C * (rowBound c)^3 * (m:ℝ) := by
  let z (i j : Fin m) := exp (-c * (rho i j : ℝ) / 3)
  constructor
  · intro i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (cyclic_sum hc i) hC.le)
    rw [mul_sum]
    refine sum_le_sum fun j _ => (decay i j).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [exp_le_exp]
    have hn : 0 ≤ c * (rho i j : ℝ) := by positivity
    linarith
  · rw [fourth_expansion K h cont]
    calc
      _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, C * z i j * z i k * z i l :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
          sum_le_sum fun l _ => anchored_decay K h cont bound decay hC i j k l
      _ = ∑ i, C * (∑ j, z i j)^3 := by
        refine sum_congr rfl fun i _ => ?_
        simp only [← mul_sum, ← sum_mul]
        ring
      _ ≤ ∑ _i : Fin m, C * (rowBound c)^3 := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ?_ (cyclic_sum hc i) 3) hC.le
        exact sum_nonneg fun _ _ => (exp_pos _).le
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_comm]

namespace Body

/-- The individual exponential weight in (2.11). -/
def weight (K : Body) (ε : ℝ) (α : Angle) (x : Plane) := exp (-ε * depth α K x)

/-- The weight sum in (2.11). -/
def q (K : Body) (ε : ℝ) (α : Fin m → Angle) (x : Plane) := ∑ i, K.weight ε (α i) x

/-- The Gram entries in §3.2. -/
def gram (K : Body) (ε : ℝ) (α : Fin m → Angle) (i j : Fin m) :=
  ∫ x in K.carrier, K.weight ε (α i) x * K.weight ε (α j) x

/-- Equations (3.5) and (3.6), expressed as simultaneous bounds. -/
def weightEstimates (K : Body) (ε : ℝ) (α : Fin m → Angle) (D : ℝ) : Prop :=
  (∀ i, (∫ x in K.carrier, K.weight ε (α i) x) ≤ ε⁻¹) ∧
  (∫ x in K.carrier, (K.q ε α x)^4) ≤ D * (m:ℝ) ∧
  ∀ i, ∑ j, K.gram ε α i j ≤ D

/-- Equivalence with the two max bounds as printed, for a nonempty partition. -/
theorem weightEstimates_iff_max (K : Body) (ε : ℝ) (α : Fin m → Angle)
    (D : ℝ) (hm : (univ : Finset (Fin m)).Nonempty) :
    K.weightEstimates ε α D ↔
      univ.sup' hm (fun i => ∫ x in K.carrier, K.weight ε (α i) x) ≤ ε⁻¹ ∧
      (∫ x in K.carrier, (K.q ε α x)^4) ≤ D * (m:ℝ) ∧
      univ.sup' hm (fun i => ∑ j, K.gram ε α i j) ≤ D := by
  simp [weightEstimates, sup'_le_iff]

/-- Lemma 3.2, given (2.10) and the overlap estimate (2.6) for the chosen
directions. The single constant is chosen independently of K and n. -/
theorem weight_estimates_of_overlap {ε c C c₀ : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hC : 0 < C) (h₀ : 0 < c₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : Body) (n : ℕ) (α : Fin n → Angle) (M : Fin n → Fin n → ℝ),
      (∀ i j, c₀ * ((rho i j : ℝ) - 1) ≤ M i j) →
      (∀ i j, (∫ x in K.carrier, exp (-ε * depth (α i) K x - ε * depth (α j) K x)) ≤
        C * exp (-c * M i j)) → K.weightEstimates ε α D := by
  let d := c * c₀
  let A := C * exp d
  have hd : 0 < d := mul_pos hc h₀
  have ha : 0 < A := mul_pos hC (exp_pos _)
  let R := rowBound d
  have hr : 0 < R := rowBound_pos hd
  refine ⟨max (A * R^3) (A * R), lt_max_of_lt_right (mul_pos ha hr), ?_⟩
  intro K n α M hmass hover
  let w := fun i => K.weight ε (α i)
  have cont (i : Fin n) : Continuous (w i) :=
    (continuous_const.mul (depth_continuous (α i) K)).rexp
  have bound (i : Fin n) (x : Plane) : w i x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hε.le) (depth_bounds _ K x).1)⟩
  have decay (i j : Fin n) : (∫ x in K.carrier, w i x * w j x) ≤
      A * exp (-d * (rho i j : ℝ)) := by
    calc
      _ = ∫ x in K.carrier, exp (-ε * depth (α i) K x - ε * depth (α j) K x) := by
        simp only [w, weight, sub_eq_add_neg, neg_mul, exp_add]
      _ ≤ C * exp (-c * M i j) := hover i j
      _ ≤ _ := by
        unfold A
        rw [mul_assoc, ← exp_add]
        apply mul_le_mul_of_nonneg_left _ hC.le
        rw [exp_le_exp]
        unfold d
        linarith [mul_le_mul_of_nonneg_left (hmass i j) hc.le]
  obtain ⟨row,fourth⟩ := weight_integrals hd ha K w cont bound decay
  exact ⟨fun i => integral_exp_depth_le (α i) K hε,
    fourth.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)),
    fun i => (row i).trans (le_max_right _ _)⟩

end Body
end
end PoissonPolygons
