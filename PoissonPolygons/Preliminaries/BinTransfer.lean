module
public import PoissonPolygons.Preliminaries.BinCDF
public import PoissonPolygons.Preliminaries.WassMain
public import PoissonPolygons.Preliminaries.TransferWBound

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Transfer
public section
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {R : Measure (Ω × Ω')} [IsProbabilityMeasure R]

theorem marginal_stats {μ : Measure Ω'} {t : Ω → Ω'} (ht : Measurable t)
    (h : P.map t = μ) [IsProbabilityMeasure P] {F : Ω' → ℝ} (hf : Measurable F) :
    (∫ x, F (t x) ∂P) = (∫ y, F y ∂μ) ∧
    variance (F ∘ t) P = variance F μ ∧
    normalDistance P (standardized P (F ∘ t)) = normalDistance μ (standardized μ F) ∧
    TY.wasserstein P (standardized P (F ∘ t)) = TY.wasserstein μ (standardized μ F) := by
  subst μ
  haveI : IsProbabilityMeasure (P.map t) := Measure.isProbabilityMeasure_map ht.aemeasurable
  have he (x : Ω) : F (t x) = 1 * (F ∘ t) x := by simp
  obtain ⟨hv,hk⟩ := Body.standardized_push (P:=P) ht hf zero_lt_one he
  have hw := (Body.wasserstein_push (P:=P) ht hf zero_lt_one he).2
  simp only [one_pow,one_mul] at hv
  exact ⟨(integral_map ht.aemeasurable hf.aestronglyMeasurable).symm,hv.symm,hk.symm,hw.symm⟩

variable (h₁ : R.map Prod.fst = P) (h₂ : R.map Prod.snd = Q)
    {X : Ω → ℝ} {Y : Ω' → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (hu : 0 < variance X P) (hv : 0 < variance Y Q)
    {S : Set (Ω × Ω')} (hs : MeasurableSet S) (hz : ∀ z ∉ S, X z.1 = Y z.2)
    {r : ℝ}

include h₁ h₂ hx hy hu hv hz in
theorem marginalK (h : normalDistance Q (standardized Q Y) ≤ r) :
    normalDistance P (standardized P X) ≤
      r + R.real S + (|(∫ ω, X ω ∂P) - ∫ ω, Y ω ∂Q| +
      |√(variance X P) - √(variance Y Q)|) / √(variance Y Q) +
      |√(variance X P) - √(variance Y Q)| / √(variance X P) := by
  obtain ⟨ia,va,ka,_⟩ := marginal_stats measurable_fst h₁ hx
  obtain ⟨ib,vb,kb,_⟩ := marginal_stats measurable_snd h₂ hy
  rw [← ka,← va,← vb,← ia,← ib]
  exact kolmogorov (hu.trans_eq va.symm) (hv.trans_eq vb.symm) hz (kb.le.trans h)

include h₁ h₂ hx hy hu hv hs hz in
theorem marginalW (hr : 0 ≤ r)
    (h : TY.wasserstein Q (standardized Q Y) ≤ ENNReal.ofReal r) :
    TY.wasserstein P (standardized P X) ≤ ENNReal.ofReal
      (r + (√(3 * (variance X P + variance Y Q +
        ((∫ ω, X ω ∂P) - ∫ ω, Y ω ∂Q)^2) * R.real S) +
        |(∫ ω, X ω ∂P) - ∫ ω, Y ω ∂Q| +
        |√(variance X P) - √(variance Y Q)|) / √(variance Y Q)) := by
  obtain ⟨ia,va,_,wa⟩ := marginal_stats measurable_fst h₁ hx
  obtain ⟨ib,vb,_,wb⟩ := marginal_stats measurable_snd h₂ hy
  have mx : MemLp (X ∘ Prod.fst) 2 R := by
    by_contra hn
    exact (hu.trans_eq va.symm).ne' (variance_of_not_memLp
      (hx.comp measurable_fst).aestronglyMeasurable hn)
  have my : MemLp (Y ∘ Prod.snd) 2 R := by
    by_contra hn
    exact (hv.trans_eq vb.symm).ne' (variance_of_not_memLp
      (hy.comp measurable_snd).aestronglyMeasurable hn)
  rw [← wa,← va,← vb,← ia,← ib]
  exact wasserstein mx my (hu.trans_eq va.symm) (hv.trans_eq vb.symm) hs hz hr (wb.le.trans h)
end
end PoissonPolygons.Transfer
