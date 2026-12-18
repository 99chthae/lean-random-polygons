module
public import PoissonPolygons.Preliminaries.SimplePoisson

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

/-- The subconfiguration retained on a Borel set. -/
def keep (B : Set Plane) (s : K.States) : K.States :=
  ⟨s.val.pts.filter (· ∈ B), fun _ hx => s.property (Finset.mem_filter.mp hx).1⟩

theorem keep_count {B A : Set Plane} (hB : MeasurableSet B) (hA : MeasurableSet A) (s : K.States) :
    K.counting (K.keep B s) A = K.counting s (A ∩ B) := by
  rw [counting_apply _ _ _ hA,counting_apply _ _ _ (hA.inter hB)]
  congr 1
  unfold Config.count
  congr 1
  ext x
  simp [keep,Config.pts]
  tauto

namespace Outside
abbrev Test := {A : Set Plane // MeasurableSet A}

def field (B : Set Plane) := MeasurableSpace.comap (fun s => K.counting s B) inferInstance

theorem field_le {B : Set Plane} (hb : MeasurableSet B) :
    field K B ≤ (inferInstance : MeasurableSpace K.States) :=
  ((Measure.measurable_coe hb).comp K.counting_meas).comap_le

def fields (B : Set Plane) (t : Finset Test) :=
  ⨆ A ∈ t, field K (A.val ∩ B)

theorem fields_mono (B : Set Plane) : Monotone (fields K B) := by
  intro t u htu
  exact iSup_le fun A => iSup_le fun h => le_iSup_of_le A (le_iSup_of_le (htu h) le_rfl)

theorem keep_le {B : Set Plane} (hB : MeasurableSet B) :
    MeasurableSpace.comap (K.keep B) inferInstance ≤ ⨆ t, fields K B t := by
  conv_lhs => arg 2; rw [K.counting_sigma]
  rw [comap_comp]
  apply Measurable.comap_le
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [Function.comp_apply,keep_count K hB hA]
  apply Measurable.of_comap_le
  let a : Test := ⟨A,hA⟩
  refine le_iSup_of_le ({a} : Finset Test) ?_
  unfold fields
  exact le_iSup_of_le a (le_iSup_of_le (Finset.mem_singleton_self a) le_rfl)

variable (B : Set Plane) (t : Finset Test)

def atom (v : t → Bool) : Set Plane :=
  B ∩ ⋂ i : t, if v i then i.val.val else i.val.valᶜ

theorem atom_meas (hb : MeasurableSet B) (v : t → Bool) :
    MeasurableSet (atom B t v) := by
  refine hb.inter (MeasurableSet.iInter fun i => ?_)
  split
  · exact i.val.property
  · exact i.val.property.compl

theorem atom_disj : Pairwise (Function.onFun Disjoint (atom B t)) := by
  intro u v huv
  apply disjoint_left.mpr
  intro x hx hy
  apply huv
  ext i
  have h := mem_iInter.mp hx.2 i
  have h' := mem_iInter.mp hy.2 i
  cases hu : u i <;> cases hv : v i <;> simp_all

theorem atom_union (i : t) :
    (⋃ v : {v : t → Bool // v i = true}, atom B t v.val) = i.val.val ∩ B := by
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp hx
    refine ⟨?_,hv.1⟩
    simpa [v.property] using mem_iInter.mp hv.2 i
  · rintro ⟨hx,hb⟩
    let v : t → Bool := fun j => decide (x ∈ j.val.val)
    refine mem_iUnion.mpr ⟨⟨v,decide_eq_true hx⟩,hb,mem_iInter.mpr fun j => ?_⟩
    change x ∈ if decide (x ∈ j.val.val) then j.val.val else j.val.valᶜ
    split
    · exact of_decide_eq_true (by assumption)
    · exact fun h => (by assumption : ¬decide (x ∈ j.val.val) = true) (decide_eq_true h)
end Outside
end
end PoissonPolygons.Body
