module
public import PoissonPolygons.Preliminaries.Restricted
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Function.FactorsThrough
open MeasureTheory MeasurableSpace Set
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

def counting (s : K.States) : Measure Plane := ∑ x ∈ s.val.pts, Measure.dirac x

theorem counting_apply (s : K.States) (B : Set Plane) (_hb : MeasurableSet B) :
    K.counting s B = (Config.count B s.val : ℝ≥0∞) := by
  rw [counting,Measure.finset_sum_apply]
  have he : (s.val.pts : Set Plane) ∩ B = ↑(s.val.pts.filter (· ∈ B)) := by ext; simp
  simp only [Measure.dirac_apply, Set.indicator, Pi.one_apply, Config.count,he,
    ncard_coe_finset,Finset.sum_boole]

instance counting_finite (s : K.States) : IsFiniteMeasure (K.counting s) :=
  ⟨by rw [K.counting_apply _ _ MeasurableSet.univ]; finiteness⟩

theorem counting_meas : Measurable K.counting := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp_rw [fun s => K.counting_apply s B hB]
  exact (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
    ((Config.count_meas hB).comp measurable_subtype_coe)

theorem counting_insert (x : Plane) (hx : x ∈ K.carrier) (s : K.States) (hn : x ∉ s.val.pts) :
    K.counting (K.insertAt x s) = K.counting s + Measure.dirac x := by
  rw [counting,K.insertAt_pts x hx,Finset.sum_insert hn,add_comm]
  rfl

theorem counting_inj : Function.Injective K.counting := by
  intro s t h
  apply Subtype.ext
  change s.val.pts = t.val.pts
  ext x
  have he := congrArg (fun m : Measure Plane => m {x}) h
  simp only [counting,Measure.finset_sum_apply,Measure.dirac_apply,Set.indicator,
    mem_singleton_iff, Pi.one_apply,Finset.sum_ite_eq'] at he
  split_ifs at he <;> simp_all

theorem counting_sigma :
    (inferInstance : MeasurableSpace K.States) =
    MeasurableSpace.comap K.counting inferInstance := by
  refine le_antisymm ?_ K.counting_meas.comap_le
  change MeasurableSpace.comap (Subtype.val : K.States → Config) (generateFrom
    {U | ∃ B : Set Plane, MeasurableSet B ∧ ∃ A : Set ℕ, U = Config.count B ⁻¹' A}) ≤ _
  rw [comap_generateFrom]
  apply generateFrom_le
  rintro _ ⟨_,⟨B,hB,A,rfl⟩,rfl⟩
  let V := (fun n : ℕ => (n : ℝ≥0∞)) '' A
  refine measurableSet_comap.mpr ⟨_, Measure.measurable_coe hB
    ((Set.to_countable A).image (fun n : ℕ => (n : ℝ≥0∞))).measurableSet, ?_⟩
  ext s
  change K.counting s B ∈ V ↔ Config.count B s.val ∈ A
  rw [K.counting_apply s B hB]
  simp [V]

theorem measurable_extension (H : K.States → ℝ) (hh : Measurable H) :
    ∃ f : Measure Plane → ℝ, Measurable f ∧ H = f ∘ K.counting := by
  have h : Measurable[MeasurableSpace.comap K.counting inferInstance] H := by
    rw [← K.counting_sigma]
    exact hh
  exact h.exists_eq_measurable_comp

def extendScore (H : K.States → ℝ) : Measure Plane → ℝ :=
  if h : Measurable H then (K.measurable_extension H h).choose else
    Function.extend K.counting H (fun _ => 0)

theorem extendScore_meas (H : K.States → ℝ) (hh : Measurable H) :
    Measurable (K.extendScore H) := by
  rw [extendScore,dif_pos hh]
  exact (K.measurable_extension H hh).choose_spec.1

theorem extendScore_counting (H : K.States → ℝ) (s : K.States) :
    K.extendScore H (K.counting s) = H s := by
  unfold extendScore
  split
  · next h => exact (congrFun (K.measurable_extension H h).choose_spec.2 s).symm
  · exact K.counting_inj.extend_apply _ _ _
end
end PoissonPolygons.Body
