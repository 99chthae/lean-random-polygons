module
public import PoissonPolygons.Preliminaries.BinHull
public import PoissonPolygons.Preliminaries.TransferK
public import PoissonPolygons.Preliminaries.Realization
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

theorem score_of_hulls {n : ℕ} {F : K.States → ℝ}
    (h : F = K.vertices ∨ F = (fun s => (n:ℝ)*K.areaMissed s)) :
    Measurable F ∧ ∀ z ∉ {z : K.States × K.States | K.stateHull z.1 ≠ K.stateHull z.2},
      F z.1 = F z.2 := by
  obtain ⟨hn,ha⟩ := K.statistics_measurable
  rcases h with rfl|rfl
  · refine ⟨hn,?_⟩
    intro z hz
    have e : K.stateHull z.1 = K.stateHull z.2 := not_ne_iff.mp hz
    exact congrArg (fun S : Set Plane => ((S.extremePoints ℝ).ncard : ℝ)) e
  · refine ⟨measurable_const.mul ha,?_⟩
    intro z hz
    have e : K.stateHull z.1 = K.stateHull z.2 := not_ne_iff.mp hz
    exact congrArg (fun S => (n:ℝ)*volume.real (K.carrier \ S)) e

theorem wet_cdf (h39 : Pardon.Equation39) (n : ℕ) (hv : K.V = 1)
    {W : Set Plane} (hm : MeasurableSet W) (hs : W ⊆ K.carrier)
    {E : Set K.States} (hE : MeasurableSet E)
    (hvx : ∀ s ∉ E, (K.stateHull s).extremePoints ℝ ⊆ W)
    {F : K.States → ℝ} (hF : Measurable F)
    (hf : ∀ s t, K.stateHull s = K.stateHull t → F s = F t) (u : ℝ) :
    |(K.binLaw n).real {s | F s ≤ u} - (K.poissonLaw n).real {s | F s ≤ u}| ≤
      volume.real W + (K.binLaw n).real E + (K.poissonLaw n).real E := by
  obtain ⟨R,hr,h₁,h₂,H⟩ := K.wet_hulls h39 n hv hm hs hE hvx
  haveI := K.bin_prob hv n
  haveI := K.poisson_prob hv n
  have hW := measure_ne_top_of_subset hs (K.compact.measure_ne_top (μ:=volume))
  have HH := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨hW,measure_ne_top _ _⟩,measure_ne_top _ _⟩) H
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hW,measure_ne_top _ _⟩) (measure_ne_top _ _),
    ENNReal.toReal_add hW (measure_ne_top _ _)] at HH
  refine le_trans ?_ HH
  have ht := measurableSet_le hF (measurable_const (a:=u))
  rw [measureReal_def,measureReal_def,← h₁,← h₂,Measure.map_apply measurable_fst ht,
    Measure.map_apply measurable_snd ht]
  apply Transfer.coupled (P:=R)
  intro z hz
  change F z.1 ≤ u ↔ F z.2 ≤ u
  rw [hf z.1 z.2 (not_ne_iff.mp hz)]

end
end PoissonPolygons.Body
