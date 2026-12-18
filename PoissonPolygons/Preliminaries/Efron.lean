module
public import PoissonPolygons.Preliminaries.SampleLaw
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

def splitPoint {n : ℕ} (i : Fin (n+1)) (x : Fin (n+1) → Plane) : Plane × K.States :=
  (x i, K.sample n fun j => x (i.succAbove j))

local notation "μ" => volume.restrict K.carrier

theorem splitPoint_law (hv : K.V = 1) {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (K.splitPoint i) (Measure.pi (fun _ => μ)) ((μ).prod (K.binLaw n)) := by
  haveI := K.uniform_prob hv
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  have hm : Measurable (Prod.map (id : Plane → Plane) (K.sample n)) :=
    measurable_id.prodMap (K.sample_meas n)
  refine ⟨hm.comp he.measurable,?_⟩
  have H := Measure.map_prod_map μ (Measure.pi fun _ : Fin n => μ)
    measurable_id (K.sample_meas n)
  rw [Measure.map_id,K.sample_map] at H
  exact (Measure.map_map hm he.measurable).symm.trans (by rw [he.map_eq]; exact H.symm)

def uncovered := {p : Plane × K.States | p.1 ∉ K.stateHull p.2}

theorem uncovered_meas : MeasurableSet K.uncovered :=
  (measurable_swap K.hull_mem_meas).compl

theorem uncovered_prob (hv : K.V = 1) (n : ℕ) :
    ((μ).prod (K.binLaw n)).real K.uncovered = ∫ s, K.areaMissed s ∂K.binLaw n := by
  haveI := K.uniform_prob hv
  haveI := K.bin_prob hv n
  rw [Measure.real,Measure.prod_apply_symm K.uncovered_meas,← integral_toReal
    (measurable_measure_prodMk_right K.uncovered_meas).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [Measure.restrict_apply' K.compact.measurableSet,inter_comm]
  rfl

theorem sample_good (hv : K.V = 1) (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin (n+1) => μ),
      ∀ i, x i ∈ K.carrier ∧ x i ∉ (K.splitPoint i x).2.val.pts := by
  haveI := K.uniform_prob hv
  haveI := K.bin_prob hv n
  rw [ae_all_iff]
  intro i
  let S := {p : Plane × K.States | p.1 ∈ K.carrier ∧ p.1 ∉ p.2.val.pts}
  have hm : MeasurableSet S := (measurable_fst K.compact.measurableSet).inter
    (((measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)) Config.mem_meas).compl)
  have he := K.splitPoint_law hv i
  apply (ae_map_iff he.measurable.aemeasurable hm).mp
  rw [he.map_eq,ae_iff]
  change ((μ).prod (K.binLaw n)) Sᶜ = 0
  rw [Measure.prod_apply_symm hm.compl]
  refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans (by simp)
  refine ae_of_all _ fun s => ?_
  exact ae_iff.mp ((ae_restrict_mem K.compact.measurableSet).and (K.collision_null s))
end
end PoissonPolygons.Body
