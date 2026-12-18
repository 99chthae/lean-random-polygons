module
public import PoissonPolygons.Preliminaries.Counting
public import PoissonPolygons.Preliminaries.TrauthweinYukich

/-! # The diffuse finite-set process and the counting-measure differences -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

local notation "μ[" K "]" => volume.restrict (Body.carrier K)
variable (K : Body) (P : Measure K.States)

/-- The disjoint count law for the manuscript's unit-intensity Poisson process.
The probability measure condition on P is supplied separately. -/
structure IsUnitPoisson : Prop where
  independent : IndependentCounts P K.counting
  finite : ∀ A, MeasurableSet A → ∀ n : ℕ,
    P {s | K.counting s A = n} = poissonPMF ((μ[K]) A).toNNReal n

theorem IsUnitPoisson.isPoisson {K : Body} {P : Measure K.States} (h : K.IsUnitPoisson P) :
    IsPoisson P K.counting μ[K] := by
  letI : IsFiniteMeasure μ[K] := isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  exact ⟨K.counting_meas,
    fun s => ⟨inferInstance, fun A hA => Or.inr ⟨_,K.counting_apply s A hA⟩⟩,
    h.independent, fun A hA _ => h.finite A hA,
    fun A _ hA => False.elim ((measure_ne_top μ[K] A) hA)⟩

/-- The extension is evaluated only on simple configurations in the absence
of collisions. -/
theorem first_identification (F : K.States → ℝ) (s : K.States)
    {x : Plane} (hx : x ∈ K.carrier) (hn : x ∉ s.val.pts) :
    TY.D K.counting (K.extendScore F) x s = delta K.insertAt F x s := by
  rw [TY.D, ← K.counting_insert x hx s hn, K.extendScore_counting, K.extendScore_counting]
  rfl

theorem second_identification (F : K.States → ℝ) (s : K.States)
    {x y : Plane} (hx : x ∈ K.carrier) (hy : y ∈ K.carrier)
    (hn : x ∉ s.val.pts) (hn' : y ∉ s.val.pts) (hne : x ≠ y) :
    TY.D₂ K.counting (K.extendScore F) x y s = delta₂ K.insertAt F x y s := by
  have hn'' : x ∉ (K.insertAt y s).val.pts := by
    rw [K.insertAt_pts y hy]
    simp [hne,hn]
  have hxy : K.counting s + Measure.dirac x + Measure.dirac y =
      K.counting (K.insertAt x (K.insertAt y s)) := by
    rw [K.counting_insert x hx _ hn'',K.counting_insert y hy _ hn',add_right_comm]
  unfold TY.D₂ delta₂ delta
  rw [hxy, ← K.counting_insert x hx s hn, ← K.counting_insert y hy s hn']
  simp only [K.extendScore_counting]
  ring

variable [IsProbabilityMeasure P]

theorem first_identification_ae (F : K.States → ℝ) :
    ∀ᵐ p ∂(μ[K]).prod P,
      TY.D K.counting (K.extendScore F) p.1 p.2 = delta K.insertAt F p.1 p.2 := by
  letI : IsFiniteMeasure μ[K] := isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  have h : ∀ᵐ p ∂P.prod μ[K], p.2 ∈ K.carrier ∧ p.2 ∉ p.1.val.pts := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · exact Filter.Eventually.of_forall fun s =>
        (ae_restrict_mem K.compact.measurableSet).and (K.collision_null s)
    · exact (measurable_snd K.compact.measurableSet).inter
        ((measurable_snd.prodMk (measurable_subtype_coe.comp measurable_fst))
          Config.mem_meas).compl
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae h] with p hp
  exact K.first_identification F p.2 hp.1 hp.2

theorem second_identification_ae (F : K.States → ℝ) :
    ∀ᵐ p ∂((μ[K]).prod μ[K]).prod P,
      TY.D₂ K.counting (K.extendScore F) p.1.1 p.1.2 p.2 =
        delta₂ K.insertAt F p.1.1 p.1.2 p.2 := by
  letI : IsFiniteMeasure μ[K] := isFiniteMeasure_restrict.mpr K.compact.measure_lt_top.ne
  have h : ∀ᵐ p ∂P.prod ((μ[K]).prod μ[K]),
      (p.2.1 ∈ K.carrier ∧ p.2.2 ∈ K.carrier) ∧
      (p.2.1 ∉ p.1.val.pts ∧ p.2.2 ∉ p.1.val.pts ∧ p.2.1 ≠ p.2.2) := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · have hK := ae_restrict_mem (μ := (volume : Measure Plane)) K.compact.measurableSet
      exact Filter.Eventually.of_forall fun s => ((Measure.quasiMeasurePreserving_fst.ae hK).and
        (Measure.quasiMeasurePreserving_snd.ae hK)).and (K.collision_pair_null s)
    · have h₁ : Measurable (fun p : K.States × Plane × Plane => p.2.1) :=
        measurable_fst.comp measurable_snd
      have h₂ : Measurable (fun p : K.States × Plane × Plane => p.2.2) :=
        measurable_snd.comp measurable_snd
      have hs : Measurable (fun p : K.States × Plane × Plane => p.1.val) :=
        measurable_subtype_coe.comp measurable_fst
      exact ((h₁ K.compact.measurableSet).inter (h₂ K.compact.measurableSet)).inter
        (((h₁.prodMk hs) Config.mem_meas).compl.inter
          (((h₂.prodMk hs) Config.mem_meas).compl.inter (measurableSet_eq_fun h₁ h₂).compl))
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae h] with p hp
  exact K.second_identification F p.2 hp.1.1 hp.1.2 hp.2.1 hp.2.2.1 hp.2.2.2

end
end PoissonPolygons.Body
