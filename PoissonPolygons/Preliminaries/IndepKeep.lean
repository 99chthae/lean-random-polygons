module
public import PoissonPolygons.Preliminaries.IndepAtoms

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

namespace Outside

theorem fields_le {B : Set Plane} (hB : MeasurableSet B) (t : Finset Test) :
    fields K B t ≤ (inferInstance : MeasurableSpace K.States) :=
  iSup_le fun A => iSup_le fun _ => field_le K (A.property.inter hB)

theorem atoms_le {B : Set Plane} (hB : MeasurableSet B) (t : Finset Test) :
    fields K B t ≤ ⨆ v, field K (atom B t v) := by
  refine iSup_le fun A => iSup_le fun hA => ?_
  let i : t := ⟨A,hA⟩
  let V := {v : t → Bool // v i = true}
  let m := ⨆ v, field K (atom B t v)
  have he (s : K.States) : K.counting s (A.val ∩ B) = ∑' v : V, K.counting s (atom B t v.val) := by
    refine Eq.trans (congrArg (K.counting s) (atom_union B t i).symm) ?_
    exact measure_iUnion (fun _ _ h => atom_disj B t (fun e => h (Subtype.ext e)))
      (fun v => atom_meas B t hB v.val)
  unfold field
  apply Measurable.comap_le
  simp_rw [he]
  apply Measurable.ennreal_tsum
  intro v
  exact Measurable.of_comap_le (show field K (atom B t v.val) ≤ m from
    le_iSup (fun u => field K (atom B t u)) v.val)

def split (B : Set Plane) (t : Finset Test) : Option (t → Bool) → Set Plane
  | none => B
  | some v => atom Bᶜ t v

theorem split_meas {B : Set Plane} (hb : MeasurableSet B) (t : Finset Test)
    (i : Option (t → Bool)) : MeasurableSet (split B t i) := by
  cases i with
  | none => exact hb
  | some v => exact atom_meas _ _ hb.compl _

theorem split_disj (B : Set Plane) (t : Finset Test) :
    Pairwise (Function.onFun Disjoint (split B t)) := by
  rintro (_|u) (_|v) h
  · exact (h rfl).elim
  · exact disjoint_left.mpr fun x hx hy => hy.1 hx
  · exact disjoint_left.mpr fun x hx hy => hx.1 hy
  · exact atom_disj Bᶜ t (fun e => h (congrArg some e))

variable {K} {P : Measure K.States}

theorem finite_indep (hp : K.IsUnitPoisson P) {B : Set Plane} (hb : MeasurableSet B)
    (t : Finset Test) : Indep (fields K Bᶜ t) (field K B) P := by
  let I := Option (t → Bool)
  let e := (Fintype.equivFin I).symm
  have hi : iIndepFun (fun (i : I) (s : K.States) => K.counting s (split B t i)) P :=
    iIndepFun.of_precomp e.surjective (hp.independent _ (fun j => split B t (e j))
      (fun j => split_meas hb t _) (fun _ _ h => split_disj B t (e.injective.ne h)))
  let m := fun i : I => field K (split B t i)
  have h : iIndep m P := hi
  have hs : Disjoint ({none}ᶜ : Set I) {none} := disjoint_compl_left
  have H := indep_iSup_of_disjoint (fun i => field_le K (split_meas hb t i)) h hs
  apply indep_of_indep_of_le_right (indep_of_indep_of_le_left H ?_)
  · exact le_iSup_of_le none (le_iSup_of_le (mem_singleton _) le_rfl)
  · refine (atoms_le K hb.compl t).trans (iSup_le fun v => ?_)
    exact le_iSup_of_le (some v) (le_iSup_of_le (by simp) le_rfl)

end Outside

open Outside
theorem keep_meas {B : Set Plane} (hB : MeasurableSet B) : Measurable (K.keep B) :=
  Measurable.of_comap_le ((keep_le K hB).trans (iSup_le (fields_le K hB)))

variable {K} {P : Measure K.States} [IsProbabilityMeasure P]

theorem IsUnitPoisson.indep_keep (hp : K.IsUnitPoisson P) {B : Set Plane}
    (hB : MeasurableSet B) : IndepFun (fun s => K.counting s B) (K.keep Bᶜ) P := by
  have hi := indep_iSup_of_monotone (finite_indep hp hB)
    (fields_le K hB.compl) (field_le K hB) (fields_mono K Bᶜ)
  exact (indep_of_indep_of_le_left hi (keep_le K hB.compl)).symm

end
end PoissonPolygons.Body
