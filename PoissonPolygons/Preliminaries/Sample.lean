module
public import PoissonPolygons.Preliminaries.Binomial
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

def sample : (n : ℕ) → (Fin n → Plane) → K.States
  | 0, _ => K.blank
  | n+1, x => K.insertAt (x 0) (sample n fun i => x i.succ)

theorem sample_meas (n : ℕ) : Measurable (K.sample n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ht : Measurable (fun x : Fin (n+1) → Plane => fun i : Fin n => x i.succ) := by fun_prop
    exact K.insertAt_meas.comp ((measurable_pi_apply 0).prodMk (ih.comp ht))

theorem sample_pts {n : ℕ} (x : Fin n → Plane) (hx : ∀ i, x i ∈ K.carrier) :
    ((K.sample n x).val.pts : Set Plane) = range x := by
  induction n with
  | zero => simp [sample,blank,Config.pts]
  | succ n ih =>
    rw [sample,K.insertAt_pts _ (hx 0),Finset.coe_insert,ih _ (fun i => hx i.succ)]
    ext a
    simp [Fin.exists_fin_succ,eq_comm]

theorem sample_map (μ : Measure Plane) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.pi (fun _ : Fin n => μ)).map (K.sample n) = K.iidLaw μ n := by
  induction n with
  | zero =>
    change Measure.map (fun _ : Fin 0 → Plane => K.blank) _ = Measure.dirac K.blank
    rw [Measure.map_const,measure_univ,one_smul]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Plane) 0
    have h : (Measure.pi (fun _ : Fin (n+1) => μ)).map e =
        μ.prod (Measure.pi fun _ : Fin n => μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).map_eq
    change _ = (μ.prod (K.iidLaw μ n)).map (Function.uncurry K.insertAt)
    have H := Measure.map_prod_map μ (Measure.pi fun _ : Fin n => μ)
      measurable_id (K.sample_meas n)
    rw [Measure.map_id,ih] at H
    rw [H,← h,Measure.map_map (measurable_id.prodMap (K.sample_meas n)) e.measurable,
      Measure.map_map K.insertAt_meas ((measurable_id.prodMap (K.sample_meas n)).comp e.measurable)]
    congr 1

end
end PoissonPolygons.Body
