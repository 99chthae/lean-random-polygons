module
public import PoissonPolygons.Preliminaries.GrowthIntroRates
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open scoped NNReal Classical symmDiff
open MeasurableSpace Outside
namespace Growth
open Pardon

variable (h9 : Section9Full.{0}) (h14 : Equation14.{0}) (h12 : Moment2012.{0})
  (h39 : Equation39) (hTY : TY.Theorem21Remark22.{0,0,0,0})
  (K : Body) (P : ℝ → Measure K.States)
  (hp : ∀ r : ℝ, 0 < r → IsProbabilityMeasure (P r) ∧
    IsPoisson (P r) K.counting (ENNReal.ofReal r • volume.restrict K.carrier))

include h9 h14 h12 h39 hTY hp

/-- All stable expectation orders transfer, with a matching lower estimate
for the vertex distance and only an upper estimate for the area distance. -/
theorem prescribed {g : ℝ → ℝ} (hs : Stable K.V g)
    (h : Comparable (binMean K) (fun n => g n)) :
    Comparable (fun r => mean K (P r)) g ∧
    Rates K P (fun r => 1/√(g r)) ∧ Rates K (bin K) (fun n => 1/√(g n)) := by
  have ht := transfer h9 h14 h12 K P hp hs h
  exact ⟨ht,(poisson_rates h9 h14 hTY K P hp).2.trans ht.invSqrt,
    (bin_rates h9 h14 h12 h39 hTY K).2.trans h.invSqrt⟩

/-- Joint implication for all real powers. This covers the three parameter
families listed in the introduction whenever a corresponding body is given. -/
theorem intermediate (β γ : ℝ)
    (h : Comparable (binMean K) (fun n => profile β γ n)) :
    Comparable (fun r => mean K (P r)) (profile β γ) ∧
    Rates K P (profile (-β/2) (-γ/2)) ∧
    Rates K (bin K) (fun n => profile (-β/2) (-γ/2) n) := by
  obtain ⟨ht,h₁,h₂⟩ := prescribed h9 h14 h12 h39 hTY K P hp
    (profile_stable K.V_pos β γ) h
  refine ⟨ht,h₁.congr ?_,h₂.congr ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with r hr
    exact profile_rate β γ hr
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact profile_rate β γ (by exact_mod_cast hn)

/-- No polynomial exponent for the standardized vertex distance, in either
model, if the binomial expected vertex count has no exponent. -/
theorem oscillating (hn : ¬ ∃ α, Exponent (binMean K) (fun n => n) α) :
    (¬ ∃ α, Exponent (fun r => mean K (P r)) id α) ∧
    (¬ ∃ β, Exponent (fun r => distance K K.vertices (P r)) id β) ∧
    (¬ ∃ β, Exponent (fun n => distance K K.vertices (bin K n)) (fun n => n) β) := by
  have ht := transfer_no_exponent h9 h14 h12 K P hp hn
  obtain ⟨hm,h₁⟩ := poisson_rates h9 h14 hTY K P hp
  obtain ⟨hb,h₂⟩ := bin_rates h9 h14 h12 h39 hTY K
  exact ⟨ht,no_exponent h₁.1 hm tendsto_id ht,
    no_exponent h₂.1 hb tendsto_natCast_atTop_atTop hn⟩

end Growth
end
end PoissonPolygons.Body
