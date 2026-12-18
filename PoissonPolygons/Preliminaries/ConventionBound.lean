module
public import PoissonPolygons.Preliminaries.ConventionPoisson
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section
open Moments

/-- Section 4, lines 1485–1488. The score is N or rA. In particular, this
covers intensity one on area n and intensity n on area one. -/
theorem convention_robust {C : ℝ} (hC : 0 ≤ C) (K : Body)
    {r : ℝ} (hr : 0 < r) {P : Measure K.States} [IsProbabilityMeasure P]
    (hp : IsPoisson P K.counting (ENNReal.ofReal r • volume.restrict K.carrier))
    {F G : K.States → ℝ} (hF : F = K.vertices ∨ F = (fun s => r*K.areaMissed s))
    (hg : Measurable G) (he : ∀ s, 3 ≤ s.val.pts.card → F s = G s)
    (hb : ∀ s, s.val.pts.card < 3 → |G s| ≤ C * (r*K.V)) :
    let n := r*K.V
    let D := 10*(C+2)^2 * polyC 6
    MemLp G 2 P ∧
    |(∫ s, F s ∂P) - ∫ s, G s ∂P| ≤ D*exp (-n/2) ∧
    |(∫ s, F s ^ 2 ∂P) - ∫ s, G s ^ 2 ∂P| ≤ D*exp (-n/2) ∧
    |variance F P - variance G P| ≤ D*exp (-n/2) := by
  intro n D
  have hn : 0 ≤ n := (mul_pos hr K.V_pos).le
  let B := (C+2)*(1+n)
  have hc : 2+n ≤ B := by unfold B; nlinarith
  have hv : 1 ≤ B := by linarith
  obtain ⟨hl,hm,hu⟩ := convention_scores hr hp hF
  let S := {s : K.States | 3 ≤ s.val.pts.card}ᶜ
  have h₀ : ∀ s ∈ S, |F s| ≤ B ∧ |G s| ≤ B := by
    intro s hs
    have h : s.val.pts.card < 3 := lt_of_not_ge hs
    exact ⟨(hu s h).trans hc,(hb s h).trans (show C*n ≤ B by unfold B;nlinarith)⟩
  obtain ⟨hL,h₁,h₂,h₃⟩ := Convention.perturb hl hg hv (hm.trans (show n ≤ B by linarith))
    K.enough_meas.compl (fun s hs => he s (not_not.mp hs)) h₀
  have h : 10*B^2 * P.real S ≤ D*exp (-n/2) := by
    have hd := rare_decay hn
    have hx : (1+n)^2 ≤ (1+n)^4 := pow_le_pow_right₀ (by linarith) (by decide)
    have H := (mul_le_mul_of_nonneg_right hx (by positivity :
      0 ≤ exp (-n)*(1+n+n^2/2))).trans hd
    have hS : P.real S = exp (-n)*(1+n+n^2/2) := (convention_count hr hp).2.2
    rw [hS]
    unfold D B
    convert mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 10*(C+2)^2) using 1 <;> ring
  exact ⟨hL,h₁.trans ((mul_le_mul_of_nonneg_right (by nlinarith) measureReal_nonneg).trans h),
    h₂.trans ((mul_le_mul_of_nonneg_right (by nlinarith) measureReal_nonneg).trans h),h₃.trans h⟩
end
end PoissonPolygons.Body
