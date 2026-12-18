module
public import PoissonPolygons.Preliminaries.MixSingle
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical ComplexConjugate RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

theorem mix_joint (hv : K.V = 1) (n : ℝ≥0) (m : ℕ) (A : Fin m → Set Plane)
    (ha : ∀ i, MeasurableSet (A i)) (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (t : Fin m → ℝ) :
    (∫ s, waves (∑ i, t i * K.number (A i) s) ∂K.poiMix (volume.restrict K.carrier) n) =
      ∏ i, charFun ((K.poiMix (volume.restrict K.carrier) n).map (K.number (A i))) (t i) := by
  haveI := K.uniform_prob hv
  let g (i : Fin m) := (A i).indicator (fun _ => waves (t i) - 1)
  have hg (i) : Integrable (g i) (volume.restrict K.carrier) :=
    (integrable_const _).indicator (ha i)
  have hg' : Integrable (fun x => ∑ i, g i x) (volume.restrict K.carrier) :=
    integrable_finset_sum _ (fun i _ => hg i)
  rw [K.mix_generate hv n _ (fun x => (∑ i, g i x) + 1)]
  · rw [integral_add hg' (integrable_const _),integral_finset_sum _ (fun i _ => hg i)]
    simp only [g, integral_indicator (ha _),measureReal_restrict_apply_univ,Complex.real_smul,
      integral_const,probReal_univ,one_smul,add_sub_cancel_right,
      Finset.mul_sum,Complex.exp_sum, K.char_number hv n (ha _)]
  · have hm (i) := K.number_meas (ha i)
    apply waves_meas.comp
    exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul (hm i))
  · intro s; exact waves_norm _
  · simp
  · intro s x hx hs
    dsimp only
    simp_rw [K.number_add (ha _) hx hs, mul_add,Finset.sum_add_distrib,waves_add]
    by_cases h : ∃ i, x ∈ A i
    · obtain ⟨i,hi⟩ := h
      have hh (j) (hj : j ≠ i) : x ∉ A j := fun h' => Set.disjoint_left.mp (hd hj) h' hi
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hh j hj]) (by simp),
        Finset.sum_eq_single (f := fun j => g j x) i (fun j _ hj => by simp [g,hh j hj]) (by simp)]
      simp [g,hi]
    · push Not at h
      simp [h,g]
end
end PoissonPolygons.Body
