module
public import PoissonPolygons.Preliminaries.MeanLowerEvent
public import PoissonPolygons.Preliminaries.MainScaling
public import PardonAudit.Sweep
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Pardon Config

variable (K : Body) (hv : 2 ≤ K.V)


namespace Slot

variable {K : Body} {P : Measure K.States} [IsProbabilityMeasure P]

theorem lower_sum {m : ℕ} (events : Fin m → Set K.States)
    (hm : ∀ i, MeasurableSet (events i)) (w : Fin m → ℝ)
    {F : K.States → ℝ} (hi : Integrable F P)
    (h : ∀ s, (∑ i, (events i).indicator (fun _ => w i) s) ≤ F s) :
    (∑ i, P.real (events i) * w i) ≤ ∫ s, F s ∂P := by
  have hh (i : Fin m) : Integrable ((events i).indicator (fun _ => w i)) P :=
    (integrable_const _).indicator (hm i)
  have ht := integral_mono (integrable_finset_sum Finset.univ (fun i _ => hh i)) hi h
  rw [integral_finset_sum _ (fun i _ => hh i)] at ht
  refine le_trans ?_ ht
  apply Finset.sum_le_sum
  intro i _
  rw [integral_indicator (hm i),setIntegral_const,smul_eq_mul]
omit [IsProbabilityMeasure P] in
theorem missed_sum {m : ℕ} (B C : Fin m → Set Plane)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (hm : ∀ i, MeasurableSet (B i))
    (hs : ∀ i, B i ⊆ C i) (hc : ∀ i, ∃ t r, C i = cap t K r) (s : K.States) :
    (∑ i, (event K (B i) (C i) 0).indicator (fun _ => volume.real (B i)) s) ≤ K.areaMissed s := by
  let W (i : Fin m) := (K.carrier \ convexHull ℝ (s.val.pts : Set Plane)) ∩ B i
  have hW (i : Fin m) : MeasurableSet (W i) :=
    (K.compact.measurableSet.diff (s.val.pts.finite_toSet.isCompact_convexHull.isClosed.measurableSet)).inter (hm i)
  have hD : Pairwise (fun i j => Disjoint (W i) (W j)) :=
    fun _ _ h => (hd h).mono inter_subset_right inter_subset_right
  have hF (i : Fin m) : volume (W i) ≠ ∞ :=
    measure_ne_top_of_subset (inter_subset_left.trans diff_subset) K.compact.measure_ne_top
  refine le_trans ?_ (measureReal_mono (μ := volume) (iUnion_subset
    (fun i => show W i ⊆ K.carrier \ convexHull ℝ (s.val.pts : Set Plane) from inter_subset_left))
    (measure_ne_top_of_subset diff_subset K.compact.measure_ne_top))
  rw [measureReal_iUnion_fintype hD hW hF]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : s ∈ event K (B i) (C i) 0
  · obtain ⟨t,r,he⟩ := hc i
    rw [indicator_of_mem h]
    rw [he] at h
    exact measureReal_mono (subset_inter ((hs i).trans (he.symm ▸ missed h)) Subset.rfl) (hF i)
  rw [indicator_of_notMem h]
  exact measureReal_nonneg

omit [IsProbabilityMeasure P] in
theorem vertex_sum {m : ℕ} (B C : Fin m → Set Plane)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hs : ∀ i, B i ⊆ C i) (hc : ∀ i, ∃ t r, C i = cap t K r) (s : K.States) :
    (∑ i, (event K (B i) (C i) 1).indicator (fun _ => (1:ℝ)) s) ≤ K.vertices s := by
  let V := (convexHull ℝ (s.val.pts : Set Plane)).extremePoints ℝ
  have hf : V.Finite := s.val.pts.finite_toSet.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  let W (i : Fin m) := V ∩ B i
  have hD : Pairwise (fun i j => Disjoint (W i) (W j)) :=
    fun _ _ h => (hd h).mono inter_subset_right inter_subset_right
  have hF (i : Fin m) : (W i).Finite := hf.inter_of_left _
  have hcard := ncard_le_ncard (iUnion_subset (fun i => show W i ⊆ V from inter_subset_left)) hf
  rw [ncard_iUnion_of_finite hF hD,finsum_eq_sum_of_fintype] at hcard
  have hr : (∑ i, ((W i).ncard : ℝ)) ≤ K.vertices s := by
    change _ ≤ (V.ncard : ℝ)
    exact_mod_cast hcard
  refine le_trans ?_ hr
  apply Finset.sum_le_sum
  intro i _
  by_cases h : s ∈ event K (B i) (C i) 1
  · obtain ⟨t,r,he⟩ := hc i
    rw [indicator_of_mem h]
    rw [he] at h
    have hh := (ncard_pos (hF i)).mpr (vertex (B := B i) (a := t) (r := r) (by rw [← he];exact hs i) h)
    exact_mod_cast Nat.succ_le_of_lt hh
  rw [indicator_of_notMem h]
  exact Nat.cast_nonneg _

end Slot
end
end PoissonPolygons.Body
