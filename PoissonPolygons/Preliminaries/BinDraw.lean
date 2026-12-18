module
public import PoissonPolygons.Preliminaries.BinLaw
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

variable (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P : Measure K.States) [IsProbabilityMeasure P]

omit [IsProbabilityMeasure μ] in
theorem draw_apply {S : Set K.States} (h : MeasurableSet S) :
    K.draw μ P S = ∫⁻ x, P (K.insertAt x ⁻¹' S) ∂μ := by
  rw [draw,Measure.map_apply K.insertAt_meas h,Measure.prod_apply (K.insertAt_meas h)]
  rfl

theorem insert_comm (x y : Plane) (s : K.States) :
    K.insertAt x (K.insertAt y s) = K.insertAt y (K.insertAt x s) := by
  by_cases hx : x ∈ K.carrier
  · by_cases hy : y ∈ K.carrier
    · apply Subtype.ext
      change (K.insertAt x (K.insertAt y s)).val.pts = (K.insertAt y (K.insertAt x s)).val.pts
      rw [K.insertAt_pts x hx,K.insertAt_pts y hy,K.insertAt_pts y hy,K.insertAt_pts x hx]
      exact Finset.insert_comm _ _ _
    simp [insertAt,hx,hy]
  simp [insertAt,hx]

theorem insert_meas (x : Plane) : Measurable (K.insertAt x) :=
  K.insertAt_meas.comp measurable_prodMk_left

theorem draw_comm : K.draw μ (K.draw ν P) = K.draw ν (K.draw μ P) := by
  ext S hS
  have hm : Measurable (fun z : (Plane × Plane) × K.States =>
      K.insertAt z.1.1 (K.insertAt z.1.2 z.2)) :=
    K.insertAt_meas.comp (measurable_fst.fst.prodMk (K.insertAt_meas.comp
      (measurable_fst.snd.prodMk measurable_snd)))
  let f (x y : Plane) := P (K.insertAt y ⁻¹' (K.insertAt x ⁻¹' S))
  have hf : Measurable (Function.uncurry f) := measurable_measure_prodMk_left (hm hS)
  rw [draw_apply _ _ _ hS,draw_apply _ _ _ hS]
  simp_rw [draw_apply _ _ _ (K.insert_meas _ hS)]
  refine (lintegral_lintegral_swap (μ:=μ) (ν:=ν) hf.aemeasurable).trans ?_
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro x
  apply congrArg P
  ext s
  exact iff_of_eq (congrArg (· ∈ S) (K.insert_comm x y s))

theorem draw_repeat (n : ℕ) :
    K.draw ν (K.repeatDraw μ n P) = K.repeatDraw μ n (K.draw ν P) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatDraw,draw_comm,ih,repeatDraw]

theorem draw_sum {ι : Type} [Countable ι] (a : ι → ℝ≥0∞)
    (Q : ι → Measure K.States) [∀ i, IsProbabilityMeasure (Q i)] :
    K.draw μ (Measure.sum fun i => a i • Q i) =
      Measure.sum fun i => a i • K.draw μ (Q i) := by
  unfold draw
  rw [Measure.prod_sum_right,Measure.map_sum K.insertAt_meas.aemeasurable]
  congr 1
  funext i
  rw [← Measure.prod_swap,Measure.prod_smul_left,Measure.map_smul,Measure.prod_swap,
    Measure.map_smul]

theorem draw_mix (p q : ℝ≥0∞) :
    K.draw (p • μ + q • ν) P = p • K.draw μ P + q • K.draw ν P := by
  rw [draw,Measure.add_prod,Measure.map_add _ _ K.insertAt_meas,
    Measure.prod_smul_left,Measure.prod_smul_left,Measure.map_smul,Measure.map_smul]
  rfl
end
end PoissonPolygons.Body
