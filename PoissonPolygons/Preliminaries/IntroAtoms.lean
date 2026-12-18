module
public import PoissonPolygons.Preliminaries.TransferGaussian
public import Mathlib.Data.Int.Interval
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons
public section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem atom_lower {Y : Ω → ℝ} (hy : Measurable Y) (t : ℝ) :
    P.real {ω | Y ω = t} ≤ 2 * normalDistance P Y := by
  apply le_of_forall_pos_le_add
  intro ε he
  let u := t-ε
  have h (x : ℝ) : |P.real {ω | Y ω ≤ x} - Transfer.Φ x| ≤ normalDistance P Y :=
    le_ciSup (normalDistance_bdd P Y) x
  have hh : |Transfer.Φ u - Transfer.Φ t| ≤ ε := by
    apply Transfer.interval he.le
    intro x _
    rw [show |u-t| = ε by unfold u; rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos he]]
    exact mul_le_of_le_one_right he.le (Transfer.density x).1
  let A := {ω | Y ω ≤ u}
  let B := {ω | Y ω = t}
  have hd : Disjoint A B := disjoint_left.mpr fun ω h₁ h₂ =>
    (show ¬ Y ω ≤ u by rw [show Y ω = t from h₂]; unfold u; linarith) h₁
  have hs : A ∪ B ⊆ {ω | Y ω ≤ t} := by
    rintro ω (h₁|h₂)
    · exact le_trans h₁ (sub_le_self _ he.le)
    exact le_of_eq h₂
  have hh' := measureReal_mono (μ:=P) hs
  rw [measureReal_union hd (hy (measurableSet_singleton t))] at hh'
  unfold A B at hh'
  linarith [(abs_le.mp (h t)).2,(abs_le.mp (h u)).1,(abs_le.mp hh).1]

theorem integer_window (m s : ℝ) (hs : 0 < s) :
    ∃ T : Finset ℤ, (T.card : ℝ) ≤ 4*s+2 ∧
      ∀ i : ℤ, |(i:ℝ)-m| < 2*s → i ∈ T := by
  let a := ⌊m-2*s⌋
  let b := ⌊m+2*s⌋
  have hab : a ≤ b := Int.floor_mono (by linarith)
  refine ⟨Finset.Icc a b,?_,?_⟩
  · have he : (((Finset.Icc a b).card : ℤ) : ℝ) = ((b+1-a : ℤ) : ℝ) :=
      congrArg Int.cast (Int.card_Icc_of_le a b (by omega))
    push_cast at he
    rw [he]
    unfold a b
    linarith [Int.lt_floor_add_one (m-2*s),Int.floor_le (m+2*s)]
  intro i hi
  rw [Finset.mem_Icc]
  obtain ⟨hl,hu⟩ := abs_lt.mp hi
  exact ⟨Int.floor_le_floor (show m-2*s ≤ (i:ℝ) by linarith) |>.trans_eq (Int.floor_intCast i),
    Int.le_floor.mpr (by linarith)⟩

theorem integer_bound {X : Ω → ℝ} (hx : Measurable X)
    (hi : ∀ ω, ∃ i : ℤ, X ω = i) (hv : 0 < variance X P) :
    3/4 ≤ (4*√(variance X P)+2)*(2*normalDistance P (standardized P X)) := by
  have hL : MemLp X 2 P := by
    by_contra hn
    exact hv.ne' (variance_of_not_memLp hx.aestronglyMeasurable hn)
  let m := ∫ ω, X ω ∂P
  let s := √(variance X P)
  have hs : 0 < s := sqrt_pos.mpr hv
  let Y := standardized P X
  have hy : Measurable Y := (hx.sub measurable_const).div_const _
  obtain ⟨T,ht,hT⟩ := integer_window m s hs
  let A := {ω | 2*s ≤ |X ω - m|}
  let B := fun i : ℤ => {ω | Y ω = ((i:ℝ)-m)/s}
  have hA : P.real A ≤ 1/4 := by
    have hh := meas_ge_le_variance_div_sq hL (show 0 < 2*s by positivity)
    have he : variance X P / (2*s)^2 = 1/4 := by
      rw [mul_pow,show s^2 = variance X P from Real.sq_sqrt hv.le]
      field_simp
      ring
    rw [he] at hh
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  have sub : univ ⊆ A ∪ ⋃ i ∈ T, B i := by
    intro ω _
    apply or_iff_not_imp_left.mpr
    intro h
    obtain ⟨i,he⟩ := hi ω
    have hh : |X ω - m| < 2*s := lt_of_not_ge h
    rw [he] at hh
    refine mem_iUnion₂.mpr ⟨i,hT i hh,?_⟩
    change (X ω - m)/s = _
    rw [he]
  have h := (measureReal_mono (μ:=P) sub).trans
    ((measureReal_union_le _ _).trans (add_le_add hA (measureReal_biUnion_finset_le T B)))
  rw [probReal_univ] at h
  have hl : 3/4 ≤ ∑ i ∈ T, P.real (B i) := by linarith
  apply (hl.trans (Finset.sum_le_sum (g:=fun _ => 2 * normalDistance P Y)
    fun i _ => atom_lower hy _)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ht (measureReal_nonneg.trans (atom_lower hy 0))

theorem integer_rate {X : Ω → ℝ} (hx : Measurable X)
    (hi : ∀ ω, ∃ i : ℤ, X ω = i) (hv : 0 < variance X P) {C ν : ℝ} (hc : 1 ≤ C)
    (hn : 1 ≤ C*ν) (hu : variance X P ≤ C*ν) :
    (1/(16*C))/√ν ≤ normalDistance P (standardized P X) := by
  have hc' : 0 < C := by linarith
  have hn' : 0 < ν := pos_of_mul_pos_right (hv.trans_le hu) hc'.le
  have hh : √(C*ν) ≤ C*√ν := by
    rw [sqrt_mul hc'.le]
    exact mul_le_mul_of_nonneg_right (by rw [sqrt_le_iff];exact ⟨hc'.le,by nlinarith⟩) (sqrt_nonneg _)
  have hlo : 1 ≤ C*√ν := le_trans (by simpa using sqrt_le_sqrt hn) hh
  have hu' := (sqrt_le_sqrt hu).trans hh
  have hd : 0 ≤ normalDistance P (standardized P X) :=
    (abs_nonneg _).trans (le_ciSup (normalDistance_bdd P (standardized P X)) 0)
  have hb := (integer_bound hx hi hv).trans (mul_le_mul_of_nonneg_right
    (show 4*√(variance X P)+2 ≤ 6*(C*√ν) by linarith) (mul_nonneg (by norm_num) hd))
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  linarith
end
end PoissonPolygons
