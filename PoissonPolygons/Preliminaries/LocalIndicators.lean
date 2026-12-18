module
public import PoissonPolygons.Preliminaries.GeneralPosition

open MeasureTheory Set Real Filter
noncomputable section
namespace PoissonPolygons.Body.Division
@[expose] public section
open Config
open scoped Classical
variable {K : Body} {hV : 2 ≤ K.V} (d : K.Division hV)
variable {P : Measure K.States} [IsProbabilityMeasure P]
variable (i : Fin d.m) {F : K.States → ℝ} {H₀ : ℝ}

local notation "μ" => volume.restrict K.carrier

/-- The order of the two almost-everywhere quantifiers matters. All
interval endpoints, including the truncated right endpoint, hold simultaneously. -/
theorem endpoints_ae (hp : K.IsUnitPoisson P) :
    ∀ᵐ p ∂(μ).prod μ, ∀ᵐ s ∂P, ∀ j : Fin d.m,
      ∀ θ ∈ ({(d.a j : Angle), (d.right j : Angle)} : Set Angle),
        InjOn (proj θ) ((K.insertAt p.1 (K.insertAt p.2 s)).val.pts : Set Plane) := by
  let T (j : Fin d.m) := ({(d.a j : Angle), (d.right j : Angle)} : Set Angle)
  have hc (j : Fin d.m) : (T j).Countable := (countable_singleton _).insert _
  have hall : ∀ᵐ p ∂(μ).prod μ, ∀ j, ∀ θ ∈ T j, ∀ᵐ s ∂P,
      InjOn (proj θ) ((K.insertAt p.1 (K.insertAt p.2 s)).val.pts : Set Plane) :=
    ae_all_iff.mpr fun j => (ae_ball_iff (hc j)).mpr fun θ _ => proj_second_ae (hp.proj_inj θ)
  exact hall.mono fun _ h => ae_all_iff.mpr fun j => (ae_ball_iff (hc j)).mpr (h j)

/-- Manuscript pointwise estimates, with indicators on both sides.
The same cap of the original state controls all three insertions. -/
theorem indicator_bounds (hp : K.IsUnitPoisson P) (hF : F = d.N i ∨ F = d.A i)
    (h₀ : 0 < H₀) (hc : DepthComparison H₀) :
    ∀ᵐ p ∂(μ).prod μ, ∀ᵐ s ∂P,
      let E := {t : K.States | 3 ≤ t.val.pts.card}
      let C := localCap K (d.a i) (enlargement H₀) (minDepth K (d.a i) s.val)
      let U := localU K (d.a i) (enlargement H₀) s.val
      |delta K.insertAt F p.1 s| * E.indicator (fun _ => (1:ℝ)) s ≤
        16 * enlargement H₀ * U * C.indicator (fun _ => (1:ℝ)) p.1 ∧
      |delta₂ K.insertAt F p.1 p.2 s| * E.indicator (fun _ => (1:ℝ)) s ≤
        16 * enlargement H₀ * U * (C ×ˢ C).indicator (fun _ => (1:ℝ)) p := by
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  have ht : ∀ᵐ x ∂μ, x ∈ K.carrier := ae_restrict_mem K.compact.measurableSet
  filter_upwards [d.endpoints_ae hp,Measure.quasiMeasurePreserving_fst.ae ht,
    Measure.quasiMeasurePreserving_snd.ae ht] with p h hx hy
  filter_upwards [h,hp.full_ae] with s hθ hf
  intro E C U
  have hi := hθ i (d.a i) (mem_insert _ _)
  have hi' := hi
  rw [insertAt_comm s hx hy] at hi'
  have hu : 0 < U := localU_pos _ _ _ _
  have hH := zero_lt_one.trans_le (enlargement_ge H₀)
  by_cases hs : s ∈ E
  · rw [indicator_of_mem hs,mul_one,mul_one]
    have hfull := hf hs
    have hg := hi'.mono (show ((K.insertAt p.1 s).val.pts : Set Plane) ⊆
      (K.insertAt p.2 (K.insertAt p.1 s)).val.pts from insertAt_subset _ hy)
    constructor
    · by_cases hm : p.1 ∈ C
      · rw [indicator_of_mem hm,mul_one]
        exact (d.pointwise_first i hF h₀ hc hfull hx hg).1
      rw [indicator_of_notMem hm,mul_zero,
        d.delta_off i hF h₀ hc hfull (Finset.Subset.refl _) hx hg hm,abs_zero]
    · by_cases hm : p ∈ C ×ˢ C
      · rw [indicator_of_mem hm,mul_one]
        exact (d.pointwise_second i hF h₀ hc hfull hx hy hi).1
      rw [indicator_of_notMem hm,mul_zero,d.delta₂_off i hF h₀ hc hfull hx hy hi hm,abs_zero]
  rw [indicator_of_notMem hs,mul_zero,mul_zero]
  exact ⟨mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _),
    mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)⟩

end
end PoissonPolygons.Body.Division
