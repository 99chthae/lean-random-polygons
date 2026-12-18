module
public import PoissonPolygons.Preliminaries.TotalLaw
public import PoissonPolygons.Preliminaries.CountFamily

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Config

variable {K : Body} {P : Measure K.States}

theorem IsUnitPoisson.pair_counts (hp : K.IsUnitPoisson P) {A B : Set Plane}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B) (m n : ℕ) :
    P ({s | count A s.val = m} ∩ {s | count B s.val = n}) =
      poissonPMF ((volume.restrict K.carrier) A).toNNReal m *
      poissonPMF ((volume.restrict K.carrier) B).toNNReal n := by
  let f : Fin 2 → Set Plane := ![A,B]
  have hm (i : Fin 2) : MeasurableSet (f i) := by fin_cases i <;> assumption
  have hd' : Pairwise (fun i j => Disjoint (f i) (f j)) := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact hd
    · exact hd.symm
    · exact (h rfl).elim
  have hi := (hp.independent 2 f hm hd').indepFun (show (0:Fin 2) ≠ 1 by decide)
  have he := hi.measure_inter_preimage_eq_mul {(m : ℝ≥0∞)} {(n : ℝ≥0∞)}
    (measurableSet_singleton _) (measurableSet_singleton _)
  rw [← hp.finite A hA m,← hp.finite B hB n]
  change P ({s | K.counting s A = m} ∩ {s | K.counting s B = n}) =
    P {s | K.counting s A = m} * P {s | K.counting s B = n} at he
  simp only [K.counting_apply _ _ hA,K.counting_apply _ _ hB,Nat.cast_inj] at he ⊢
  exact he

namespace Strip

def below (K : Body) (a : Angle) (t : ℝ) :=
  {x ∈ K.carrier | depth a K x ≤ t}

def R {K : Body} (a : Angle) (s : K.States) := minDepth K a s.val

def N {K : Body} (a : Angle) (t : ℝ) (s : K.States) := count (below K a t) s.val

variable (a : Angle) {t c : ℝ}
local notation "μ[" K "]" => volume.restrict (Body.carrier K)

theorem below_meas (K : Body) (t : ℝ) : MeasurableSet (below K a t) :=
  K.compact.measurableSet.inter (measurableSet_le (depth_continuous a K).measurable measurable_const)

theorem R_meas : Measurable (R (K := K) a) := (minDepth_meas K a).comp measurable_subtype_coe

theorem N_meas (c : ℝ) : Measurable (N (K := K) a c) :=
  (count_meas (below_meas a K c)).comp measurable_subtype_coe

theorem below_vol (ht : t ∈ Icc 0 K.V) :
    μ[K] (below K a t) = ENNReal.ofReal t := by
  rw [Measure.restrict_apply (below_meas a K t),
    inter_eq_self_of_subset_left (show below K a t ⊆ K.carrier from fun _ h => h.1)]
  have he : below K a t = cap a K ⟨t,ht⟩ := by rw [← sublevel_eq_cap]; ext; exact and_comm
  rw [he,← ofReal_measureReal (ne_of_lt (measure_lt_top_mono
    (show cap a K ⟨t,ht⟩ ⊆ K.carrier from he ▸ fun _ h => h.1) K.compact.measure_lt_top)),cap_area]

theorem void_iff (s : K.States) (ht : t < K.V) :
    t < R a s ↔ N a t s = 0 := by
  suffices hh : R a s ≤ t ↔ 0 < N a t s by simpa [not_le] using not_congr hh
  unfold R N count
  rw [ncard_pos (s.val.pts.finite_toSet.inter_of_left _)]
  constructor
  · intro h
    unfold minDepth at h
    split at h
    next hs =>
      obtain ⟨x,hx,he⟩ := s.val.pts.exists_mem_eq_inf' hs (depth a K)
      exact ⟨x,hx,s.property hx,he.ge.trans h⟩
    exact False.elim (ht.not_ge h)
  · rintro ⟨x,hx,_,hb⟩
    rw [minDepth,dif_pos (show s.val.pts.Nonempty from ⟨x,hx⟩)]
    exact (Finset.inf'_le (depth a K) hx).trans hb

theorem R_le_of_N (s : K.States) {n : ℕ} (h : N a c s = n+1) :
    R a s ≤ c := by
  by_contra! h'
  have hv := (minDepth_bounds K a s.val).2
  exact Nat.succ_ne_zero n (h.symm.trans ((void_iff a s (h'.trans_le hv)).mp h'))

theorem N_law (hp : K.IsUnitPoisson P) (hc : c ∈ Icc 0 K.V) (n : ℕ) :
    P {s | N a c s = n} = poissonPMF c.toNNReal n := by
  have he := hp.finite _ (below_meas a K c) n
  rw [below_vol a hc] at he
  simpa only [K.counting_apply _ _ (below_meas a K c),Nat.cast_inj] using he

theorem strip_event (hp : K.IsUnitPoisson P) (ht : 0 ≤ t) (htc : t < c)
    (hc : c ≤ K.V) (n : ℕ) :
    P {s | t < R a s ∧ N a c s = n} =
      ENNReal.ofReal (exp (-c) * (c-t)^n / (n.factorial:ℝ)) := by
  have hsub : below K a t ⊆ below K a c := fun x hx => ⟨hx.1,hx.2.trans htc.le⟩
  have hv := below_vol a (K := K) (t := t) ⟨ht,htc.le.trans hc⟩
  have hs : μ[K] (below K a c \ below K a t) = ENNReal.ofReal (c-t) := by
    rw [measure_diff hsub (below_meas _ _ _).nullMeasurableSet
      (by rw [hv]; finiteness),hv,below_vol a ⟨ht.trans htc.le,hc⟩,ENNReal.ofReal_sub _ ht]
  have he : {s : K.States | t < R a s ∧ N a c s = n} =
      {s | count (below K a t) s.val = 0} ∩
        {s | count (below K a c \ below K a t) s.val = n} := by
    ext s
    simp only [mem_setOf_eq,mem_inter_iff,void_iff a s (htc.trans_le hc),N]
    apply and_congr_right
    intro hz
    unfold count at *
    rw [ncard_eq_zero (s.val.pts.finite_toSet.inter_of_left _)] at hz
    have hdiff : (s.val.pts : Set Plane) ∩ (below K a c \ below K a t) =
        (s.val.pts : Set Plane) ∩ below K a c := by
      ext z
      refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun hh => ?_⟩⟩
      exact (show z ∉ (s.val.pts : Set Plane) ∩ below K a t by rw [hz]; simp) ⟨h.1,hh⟩
    rw [hdiff]
  rw [he,hp.pair_counts (below_meas _ _ _) ((below_meas _ _ _).diff (below_meas _ _ _))
    disjoint_sdiff_right 0 n,hv,hs]
  change ENNReal.ofReal (poissonPMFReal t.toNNReal 0) *
    ENNReal.ofReal (poissonPMFReal (c-t).toNNReal n) = _
  rw [← ENNReal.ofReal_mul poissonPMFReal_nonneg,poissonPMFReal,poissonPMFReal,
    Real.coe_toNNReal _ ht,Real.coe_toNNReal _ (sub_nonneg.mpr htc.le),pow_zero,mul_one,
    Nat.factorial_zero,Nat.cast_one,div_one,← mul_div_assoc,← mul_assoc,← exp_add,
    show -t + -(c-t) = -c by ring]

end Strip
end
end PoissonPolygons.Body
