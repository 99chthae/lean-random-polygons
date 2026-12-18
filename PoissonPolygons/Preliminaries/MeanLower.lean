module
public import PoissonPolygons.Preliminaries.MeanLowerSum
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Pardon Config


open Slot

/-- Two uniform mean lower bounds. On each disjoint piece of the sampled
wet region, the same expected contribution is certified by an empty cap
for missed area and an isolated generator for the number of vertices. -/
theorem mean_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : Body) (hV : 2 ≤ T.V) (P : Measure T.States)
    [IsProbabilityMeasure P], T.IsUnitPoisson P → ∀ X : T.States → ℝ,
      X = T.vertices ∨ X = T.areaMissed → c * T.L hV ≤ ∫ s, X s ∂P := by
  obtain ⟨D,hD,H⟩ := half_packing
  refine ⟨exp (-(1/2)) / D,by positivity,?_⟩
  intro K hv P _ hp X hX
  obtain ⟨m,t,B,hd,hm,hs,hL⟩ := H K hv
  obtain ⟨d⟩ := K.division_exists hv equation52
  obtain ⟨hn,ha⟩ := K.global_measurable d
  let C (i : Fin m) := cap (t i) K (K.halfArea hv)
  have hc (i : Fin m) : ∃ t r, C i = cap t K r := ⟨_,_,rfl⟩
  have hc' (i : Fin m) : MeasurableSet (C i) := cut_meas _ _ _
  have hem (n : ℕ) (i : Fin m) : MeasurableSet (event K (B i) (C i) n) :=
    Slot.measurable (hm i) (hc' i) n
  have he (n : ℕ) (i : Fin m) : P.real (event K (B i) (C i) n) =
      exp (-(1/2)) * volume.real (B i) ^ n / n.factorial := by
    rw [event_mass hp (hm i) (hc' i) (hs i) (fun _ h => h.2)]
    unfold C
    rw [cap_area]
    rfl
  have hl : exp (-(1/2)) / D * K.L hv ≤ ∑ i, exp (-(1/2)) * volume.real (B i) := by
    rw [← Finset.mul_sum,div_mul_eq_mul_div,div_le_iff₀ hD,mul_assoc,mul_comm _ D]
    exact mul_le_mul_of_nonneg_left hL (exp_pos _).le
  apply hl.trans
  rcases hX with rfl|rfl
  · have hi : Integrable K.vertices P := (hp.card_sq.integrable (by norm_num)).mono'
      hn.aestronglyMeasurable (Filter.Eventually.of_forall fun s => by
        change ‖(vertexCount s.val.pts : ℝ)‖ ≤ (s.val.pts.card : ℝ)
        rw [norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast vertexCount_le_card _)
    have h := lower_sum _ (hem 1) (fun _ => 1) hi (vertex_sum B C hd hs hc)
    simpa only [he,pow_one,Nat.factorial_one,Nat.cast_one,div_one,mul_one] using h
  · have hi : Integrable K.areaMissed P := (integrable_const K.V).mono'
      ha.aestronglyMeasurable (Filter.Eventually.of_forall fun s => by
        rw [norm_of_nonneg (show 0 ≤ K.areaMissed s from measureReal_nonneg)]
        exact measureReal_mono diff_subset K.compact.measure_ne_top)
    have h := lower_sum _ (hem 0) (fun i => volume.real (B i)) hi (missed_sum B C hd hm hs hc)
    simpa only [he,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one] using h

end
end PoissonPolygons.Body
