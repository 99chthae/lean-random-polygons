module
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Tactic.Linarith

/-! # Affine coordinates for a cap in finite dimension -/

open MeasureTheory Set
noncomputable section
namespace PoissonPolygons.CapDepth
@[expose] public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {S : Set E} {u : E →L[ℝ] ℝ} {a : ℝ}

/-- Closing an arbitrary convex set changes it only on a Haar-null set. -/
theorem closure_ae (hv : Convex ℝ S) : closure S =ᵐ[μ] S :=
  closure_ae_eq_of_null_frontier (hv.addHaar_frontier μ)

/-- The same null set works after imposing any collection of cuts. -/
theorem closure_inter_real (hv : Convex ℝ S) (B : Set E) :
    μ.real (B ∩ closure S) = μ.real (B ∩ S) := by
  unfold Measure.real
  exact congrArg ENNReal.toReal (measure_congr
    (Filter.EventuallyEq.rfl.inter (closure_ae μ hv)))

theorem level_null (hu : u ≠ 0) (t : ℝ) : μ {x | u x = t} = 0 := by
  let L := (affineSpan ℝ ({t} : Set ℝ)).comap u.toLinearMap.toAffineMap
  have mem (x : E) : x ∈ L ↔ u x = t := by
    rw [AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton]
    rfl
  have proper : L ≠ ⊤ := by
    intro h
    have he (x : E) := (mem x).mp (by simp [h])
    exact hu (ContinuousLinearMap.ext fun x => (he x).trans ((he 0).symm.trans (map_zero u)))
  exact measure_mono_null (fun x hx => (mem x).mpr hx)
    (Measure.addHaar_affineSubspace μ L proper)

/-- The maximum supporting value strictly exceeds a positive-volume cut.
This covers flat supporting faces and requires no boundary regularity. -/
theorem support_gap (hc : IsCompact S) (hu : u ≠ 0)
    (hp : 0 < μ.real ({x | a ≤ u x} ∩ S)) :
    ∃ z ∈ S, a < u z ∧ ∀ x ∈ S, u x ≤ u z := by
  have hn : S.Nonempty := by
    by_contra he
    simp [not_nonempty_iff_eq_empty.mp he,measureReal_def] at hp
  obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn hn u.continuous.continuousOn
  refine ⟨z,hz,?_,isMaxOn_iff.mp hm⟩
  by_contra! h
  have hsub : {x | a ≤ u x} ∩ S ⊆ {x | u x = a} :=
    fun x hx => le_antisymm ((hm hx.2).trans h) hx.1
  have he := measure_mono_null hsub (level_null μ hu a)
  simp [measureReal_def,he] at hp

/-- Height above the supporting hyperplane in units of cap height. Convexity
and properness belong to the cap comparison problem. This construction
already works for every positive-volume cut of a compact set. -/
theorem cap_frame (hc : IsCompact S) (_hv : Convex ℝ S) (hu : u ≠ 0)
    (hp : 0 < μ.real ({x | a ≤ u x} ∩ S))
    (_hl : μ.real ({x | a ≤ u x} ∩ S) < μ.real S) :
    ∃ f : E →ᴬ[ℝ] ℝ, (∀ x ∈ S, 0 ≤ f x) ∧ (∃ x ∈ S, f x = 0) ∧
      (∀ x, f x ≤ 1 ↔ a ≤ u x) ∧ (∀ x y, f x ≤ f y ↔ u y ≤ u x) := by
  obtain ⟨z,hz,ha,hm⟩ := support_gap μ hc hu hp
  have hd := sub_pos.mpr ha
  let f : E →ᴬ[ℝ] ℝ :=
    (u z - a)⁻¹ • (ContinuousAffineMap.const ℝ E (u z) - u.toContinuousAffineMap)
  have he (x : E) : f x = (u z - u x) / (u z - a) := by
    rw [div_eq_inv_mul]
    rfl
  refine ⟨f,?_,⟨z,hz,?_⟩,?_,?_⟩
  · intro x hx
    rw [he]
    exact div_nonneg (sub_nonneg.mpr (hm x hx)) hd.le
  · rw [he,sub_self,zero_div]
  · intro x
    rw [he,div_le_iff₀ hd,one_mul,sub_le_sub_iff_left]
  · intro x y
    rw [he,he,div_le_div_iff_of_pos_right hd,sub_le_sub_iff_left]

end
end PoissonPolygons.CapDepth
