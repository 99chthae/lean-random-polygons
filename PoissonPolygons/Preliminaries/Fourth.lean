module
public import PoissonPolygons.Preliminaries.TruncatedTail
public import PoissonPolygons.Preliminaries.Differences

open MeasureTheory Real ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace PoissonPolygons.Moments
@[expose] public section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {R M D : Ω → ℝ} {V H A : ℝ} {E : Set Ω}

/-- Exact low-count probability from the total Poisson law. -/
theorem rare {N : Ω → ℕ} (hn : Measurable N) (hV : 0 ≤ V)
    (htotal : ∀ n : ℕ, P {ω | N ω = n} = ENNReal.ofReal (poissonPMFReal V.toNNReal n)) :
    P {ω | 3 ≤ N ω}ᶜ = ENNReal.ofReal (exp (-V)*(1+V+V^2/2)) := by
  have he : {ω | 3 ≤ N ω}ᶜ = {ω | N ω = 0} ∪ ({ω | N ω = 1} ∪ {ω | N ω = 2}) := by
    ext x; simp only [mem_compl_iff,mem_setOf_eq,mem_union]; omega
  have hm (n : ℕ) : MeasurableSet {ω | N ω = n} := hn (measurableSet_singleton n)
  rw [he,measure_union (by simp [Set.disjoint_left]; intro a; omega) ((hm _).union (hm _)),
    measure_union (by simp [Set.disjoint_left]; intro a; omega) (hm _),htotal,htotal,htotal,
    ← ENNReal.ofReal_add poissonPMFReal_nonneg poissonPMFReal_nonneg,
    ← ENNReal.ofReal_add poissonPMFReal_nonneg
      (add_nonneg poissonPMFReal_nonneg poissonPMFReal_nonneg)]
  simp only [poissonPMFReal,Real.coe_toNNReal _ hV]
  congr 1
  norm_num [Nat.factorial]
  ring

theorem rare_decay (hV : 0 ≤ V) :
    (1+V)^4 * (exp (-V)*(1+V+V^2/2)) ≤ polyC 6 * exp (-V/2) := by
  refine le_trans ?_ (poly_decay 6 hV)
  calc
    _ = (1+V)^4 * (1+V+V^2/2) * exp (-V) := by ring
    _ ≤ (1+V)^4 * (1+V)^2 * exp (-V) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
        (exp_pos _).le
    _ = _ := by ring

def fourthC (H : ℝ) := (16*H)^4 * (tailC H * exp (1/2) + polyC 6)

theorem fourthC_pos (hH : 1 ≤ H) : 0 < fourthC H := by
  unfold fourthC
  have := polyC_pos 6
  have := tailC_pos H
  positivity

theorem pointwise_majorant (hH : 1 ≤ H) (hr : ∀ ω, 0 ≤ R ω)
    (hg : ∀ᵐ ω ∂P, ω ∈ E → |D ω| ≤ 16*H*(1+R ω+M ω) ∧ (D ω ≠ 0 → A ≤ H*(1+R ω)))
    (hb : ∀ᵐ ω ∂P, ω ∉ E → |D ω| ≤ 16*H*(1+V)) :
    let t := max 0 (A/H-1)
    ∀ᵐ ω ∂P, ENNReal.ofReal (|D ω|^4) ≤
      ENNReal.ofReal ((16*H)^4) * test t (R ω) (M ω) +
      Eᶜ.indicator (fun _ => ENNReal.ofReal ((16*H*(1+V))^4)) ω := by
  intro t
  filter_upwards [hg,hb] with ω hgood hbad
  by_cases h : ω ∈ E
  · apply le_add_right
    by_cases hz : D ω = 0
    · simp [hz]
    have hpos : 0 < H := by linarith
    have ht : t ≤ R ω :=
      max_le (hr ω) (by
        rw [sub_le_iff_le_add,div_le_iff₀ hpos]
        simpa [mul_comm,add_comm] using (hgood h).2 hz)
    rw [test,if_pos ht,← ENNReal.ofReal_mul (by positivity),← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hgood h).1 4)
  · apply le_add_left
    rw [indicator_of_mem (mem_compl h)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hbad h) 4)

theorem rates (hH : 1 ≤ H) (hV : 0 ≤ V) (hA : A ≤ V) :
    (16*H)^4 * (tailC H * exp (-(max 0 (A/H-1))/2)) +
      (16*H*(1+V))^4 * (exp (-V)*(1+V+V^2/2)) ≤
      fourthC H * exp (-A/(2*H)) := by
  have hh : 0 < H := by linarith
  have he : exp (-(max 0 (A/H-1))/2) ≤ exp (1/2) * exp (-A/(2*H)) := by
    rw [← exp_add,exp_le_exp,show 1/2 + -A/(2*H) = -(A/H-1)/2 by field_simp; ring]
    linarith [le_max_right 0 (A/H-1)]
  have he' : exp (-V/2) ≤ exp (-A/(2*H)) := by
    rw [exp_le_exp,le_div_iff₀ (by positivity)]
    nlinarith
  unfold fourthC
  rw [mul_pow (16*H) (1+V),mul_assoc ((16*H)^4) ((1+V)^4),← mul_add,
    mul_assoc ((16*H)^4) (_ + _),add_mul,mul_assoc (tailC H)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left he (tailC_pos H).le)
      ((rare_decay hV).trans (mul_le_mul_of_nonneg_left he' (polyC_pos 6).le))) (by positivity)

theorem fourth_bound (hlaw : FirstLaw P R M V H) (hV : 0 ≤ V) (hH : 1 ≤ H)
    (hA : A ≤ V) (hr : ∀ ω, 0 ≤ R ω)
    (hE : MeasurableSet E) (hp : P Eᶜ = ENNReal.ofReal (exp (-V)*(1+V+V^2/2)))
    (hg : ∀ᵐ ω ∂P, ω ∈ E → |D ω| ≤ 16*H*(1+R ω+M ω) ∧ (D ω ≠ 0 → A ≤ H*(1+R ω)))
    (hb : ∀ᵐ ω ∂P, ω ∉ E → |D ω| ≤ 16*H*(1+V)) :
    (∫⁻ ω, ENNReal.ofReal (|D ω|^4) ∂P) ≤
      ENNReal.ofReal (fourthC H * exp (-A/(2*H))) := by
  refine (lintegral_mono_ae (pointwise_majorant hH hr hg hb)).trans ?_
  rw [lintegral_add_right _ (measurable_const.indicator hE.compl),
    lintegral_indicator hE.compl,lintegral_const, Measure.restrict_apply_univ,hp,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add_left (mul_le_mul_right (truncated_tail hlaw hV hH _) _) _).trans ?_
  have := tailC_pos H
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (rates hH hV hA)

end
end PoissonPolygons.Moments
