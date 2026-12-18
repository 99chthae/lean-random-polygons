module
public import PoissonPolygons.Preliminaries.Domain

/-! # Analytic reduction of Proposition 3.3

In order to separate the analytic claims from the probabilistic application,
the insertion rule and probability space are general and the numerical
normal-approximation inequality is an explicit antecedent.
-/

open MeasureTheory Real Finset
noncomputable section
namespace PoissonPolygons.Body
public section

local notation "μ[" K "]" => volume.restrict (Body.carrier K)

set_option maxHeartbeats 600000 in
/-- Uniform in the body, the division and the probability model. The intended
substitutions for z and v are the Kolmogorov distance and Var H, respectively.
The remaining implication requires the independent probabilistic argument. -/
theorem proposition3_3_reduction (h52 : Pardon.Equation52) (h74 : Pardon.Lemma74)
    {ε M : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Body) (hv : 2 ≤ K.V) (d : K.Division hv)
      (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (τ : Plane → Ω → Ω) (H : Fin d.m → Ω → ℝ),
      let α := fun i : Fin d.m => (d.a i.val : Angle)
      Measurable (Function.uncurry τ) → (∀ i, Measurable (H i)) →
      (∀ i, MemLp (H i) 2 P) →
      K.FirstBounds τ H P ε M α → K.SecondBounds τ H P ε M α →
      let S := ∑ i, H i
      let F := fun ω => S ω - ∫ u, S u ∂P
      let a := fun x => lpNorm (delta τ F x) 4 P
      let b := fun x y => lpNorm (delta₂ τ F x y) 4 P
      Measurable F ∧ MemLp F 2 P ∧ (∫ ω, F ω ∂P) = 0 ∧
      (∀ᵐ x ∂μ[K], MemLp (delta τ F x) 4 P ∧ a x ≤ M*K.q ε α x) ∧
      (∀ᵐ p ∂(μ[K]).prod μ[K], MemLp (delta₂ τ F p.1 p.2) 4 P ∧
        b p.1 p.2 ≤ M*K.B ε α p.1 p.2) ∧
      Integrable (fun p => delta τ F p.1 p.2 ^ 2) ((μ[K]).prod P) ∧
      Integrable (fun x => ∫ ω, delta τ F x ω ^ 2 ∂P) μ[K] ∧
      (∫ x in K.carrier, ∫ ω, delta τ F x ω ^ 2 ∂P) ≤ M^2 * (d.m : ℝ)^2 * K.V ∧
      Measurable a ∧ Measurable (Function.uncurry b) ∧ FiveIntegrable μ[K] a b ∧
      ∀ z v : ℝ, 0 < v → z ≤ fiveExpression μ[K] a b / v → z ≤ C * √(d.m : ℝ) / v := by
  obtain ⟨C,hC,hU⟩ := five_uniform h52 h74 hε hε' hM
  refine ⟨C,hC,?_⟩
  intro K hv d Ω _ P _ τ H α hτ hm hi h₁ h₂ S F a b
  have hS : Measurable S := by
    simpa only [S, ← sum_apply] using measurable_sum univ (fun i _ => hm i)
  have hS₂ : MemLp S 2 P := memLp_finset_sum' _ (fun i _ => hi i)
  have hF : Measurable F := hS.sub measurable_const
  have hF₂ : MemLp F 2 P := hS₂.sub (memLp_const _)
  have hF₀ : (∫ ω, F ω ∂P) = 0 := by
    unfold F
    rw [integral_sub (hS₂.integrable (by norm_num)) (integrable_const _)]
    simp
  have hA : ∀ᵐ x ∂μ[K], MemLp (delta τ F x) 4 P ∧ a x ≤ M*K.q ε α x := by
    simpa only [a,F,delta_center] using K.first_sum τ H h₁
  have hB : ∀ᵐ p ∂(μ[K]).prod μ[K], MemLp (delta₂ τ F p.1 p.2) 4 P ∧
      b p.1 p.2 ≤ M*K.B ε α p.1 p.2 := by
    simpa only [b,F,delta₂_center] using K.second_sum τ H h₂
  have hd := measurable_delta τ F hτ hF
  have ha : Measurable a := measurable_norm_four P hd
  have hb : Measurable (Function.uncurry b) :=
    measurable_norm_four P (f := fun p : Plane × Plane => delta₂ τ F p.1 p.2)
      (measurable_delta₂ τ F hτ hF)
  obtain ⟨hprod,hdom,hbound⟩ := K.first_domain hε hM hd hA
  exact ⟨hF,hF₂,hF₀,hA,hB,hprod,hdom,hbound,ha,hb,hU K hv d a b ha hb
    (hA.mono fun _ hx => ⟨lpNorm_nonneg,hx.2⟩)
    (hB.mono fun _ hx => ⟨lpNorm_nonneg,hx.2⟩)⟩

end
end PoissonPolygons.Body
