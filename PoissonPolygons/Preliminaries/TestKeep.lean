module
public import PoissonPolygons.Preliminaries.TestProb
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body.TestData
@[expose] public section
variable {K : Body} {c : ℝ} (d : TestData K c) {P : Measure K.States} [IsProbabilityMeasure P]

theorem keep_eq {A : Set Plane} (hm : MeasurableSet A) {s : K.States}
    (h : K.counting s A = 0) : K.keep Aᶜ s = s := by
  rw [K.counting_apply _ _ hm,Nat.cast_eq_zero] at h
  have he : (s.val.pts : Set Plane) ∩ A = ∅ :=
    (Set.ncard_eq_zero (s.val.pts.finite_toSet.inter_of_left A)).mp h
  apply Subtype.ext
  change (K.keep Aᶜ s).val.pts = s.val.pts
  ext x
  simp only [keep,Config.pts,Finset.mem_filter, and_iff_left_iff_imp]
  intro hx ha
  have hx' : x ∈ (s.val.pts : Set Plane) ∩ A := ⟨hx,ha⟩
  rw [he] at hx'
  exact hx'

theorem keep_twice (A : Set Plane) (s : K.States) :
    K.keep A (K.keep A s) = K.keep A s := by
  apply Subtype.ext
  change (s.val.pts.filter (· ∈ A)).filter (· ∈ A) = s.val.pts.filter (· ∈ A)
  simp [Finset.filter_filter]

theorem keep_integrable (hp : K.IsUnitPoisson P) {F : K.States → ℝ}
    (hF : Measurable F) (hi : Integrable F P) :
    Integrable (fun s => F (K.keep d.Dᶜ s)) P := by
  let G := fun s => F (K.keep d.Dᶜ s)
  have hg : Measurable G := hF.comp (K.keep_meas d.mD.compl)
  have H : IndepFun G (hit d.D 0) P := independent hp d.mD hg
    (fun s => by simp [G,keep_twice]) (bit_meas 0)
  have h0 : ¬hit d.D 0 =ᵐ[P] (0 : K.States → ℝ) := by
    intro he
    have hz := integral_congr_ae he
    rw [hit_integral d.mD] at hz
    have hh := (exp_pos _).trans_le (d.pzero hp d.mD d.dU)
    rw [hz] at hh
    simp at hh
  apply H.integrable_left_of_integrable_mul _ hg.aestronglyMeasurable
    (hit_meas d.mD 0).aestronglyMeasurable h0
  have he : G * hit d.D 0 = {s | K.counting s d.D = 0}.indicator F := by
    funext s
    by_cases h : K.counting s d.D = 0
    · simp [G,hit,bit,Set.indicator,h,keep_eq d.mD h]
    · simp [hit,bit,Set.indicator,h]
  rw [he]
  exact hi.indicator (hit_set d.mD 0)

theorem weighted (P : Measure K.States) [IsProbabilityMeasure P] {F : K.States → ℝ}
    (hi : Integrable F P) : Integrable (fun s => F s * d.T P s) P := by
  refine hi.norm.mono' (hi.aestronglyMeasurable.mul (d.meas P).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul,Real.norm_eq_abs (d.T P s)]
  exact mul_le_of_le_one_right (norm_nonneg _) (d.bound P s)
end
end PoissonPolygons.Body.TestData
