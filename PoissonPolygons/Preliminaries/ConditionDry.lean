module
public import PoissonPolygons.Preliminaries.ConditionTilt
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

def missesDry (t : ℝ) : Set K.States := {s | ¬ K.carrier \ K.wet t ⊆ K.stateHull s}

theorem missesDry_meas {t : ℝ} (ht : 0 ≤ t) : MeasurableSet (K.missesDry t) := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense Plane
  let T := D ∩ (K.carrier \ K.wet t)
  have he : K.missesDry t = ⋃ x ∈ T, {s | x ∉ K.stateHull s} := by
    ext s
    simp only [mem_iUnion,mem_setOf_eq,missesDry]
    constructor
    · intro h
      have hh : IsClosed (K.stateHull s) := s.val.pts.finite_toSet.isCompact_convexHull.isClosed
      obtain ⟨x,ha,hb⟩ := Set.not_subset.mp h
      obtain ⟨y,⟨hc,he⟩,hy⟩ := hd.inter_open_nonempty _
        ((K.wet_compl_open ht).sdiff hh) ⟨x,ha,hb⟩
      exact ⟨y,⟨hy,hc⟩,he⟩
    · rintro ⟨x,hx,h⟩ hs
      exact h (hs hx.2)
  rw [he]
  refine MeasurableSet.biUnion (hD.mono inter_subset_left) ?_
  intro x _
  exact (measurable_prodMk_right K.hull_mem_meas).compl

theorem large_count_dry (hv : K.V = 1) {n k : ℕ} (hn : 6 ≤ n)
    (ht : 2*wetLevel n < 1) (hk : n ≤ 2*k) :
    K.binLaw k (K.missesDry (2*wetLevel n)) ≤ ENNReal.ofReal (8 / (n:ℝ)^3) := by
  have hh := half_threshold hn hk
  obtain ⟨E,_,he,_,h⟩ := K.wet_bad_log hv (show 3 ≤ k by omega) (hh.trans_lt ht)
  refine (measure_mono (show K.missesDry (2*wetLevel n) ⊆ E from ?_)).trans
    (he.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro s hs
    by_contra h'
    apply hs
    exact (diff_subset_diff_right (show K.wet (wetLevel k) ⊆ K.wet (2*wetLevel n) from by
      rintro x ⟨hx,a,ha⟩
      exact ⟨hx,a,ha.trans hh⟩)).trans (h s h')
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have H := pow_le_pow_left₀ hn'.le (show (n:ℝ) ≤ 2*k by exact_mod_cast hk) 3
    linarith
end
end PoissonPolygons.Body
