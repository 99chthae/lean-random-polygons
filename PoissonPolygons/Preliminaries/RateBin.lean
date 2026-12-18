module
public import PoissonPolygons.Preliminaries.RateAssembly
public import PoissonPolygons.Preliminaries.RateRescale
public import PoissonPolygons.Preliminaries.RateJoint
public import PoissonPolygons.Preliminaries.RateHull
public import PoissonPolygons.Preliminaries.BinTransfer
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
public section

/-- Joint binomial rate, reduced to the coupling and the Poisson law of the
mixture. The constants are simultaneous for both metrics and both scores. -/
theorem binomial_estimates (h9 : Pardon.Section9Full.{0}) (h14 : Pardon.Equation14.{0})
    (h12 : Pardon.Moment2012.{0}) (hTY : TY.Theorem21Remark22.{0,0,0,0})
    (hHull : HullRate)
    (hp : ∀ (K : Body), K.V = 1 → ∀ n : ℕ, IsPoisson (K.poissonLaw n) K.counting
      (ENNReal.ofReal (n:ℝ) • volume.restrict K.carrier)) :
    ∃ C : ℝ, ∃ m : ℕ, 0 < C ∧ 2 ≤ m ∧ ∀ n : ℕ, m ≤ n → ∀ (K : Body) (F : K.States → ℝ),
      F = K.vertices ∨ F = K.areaMissed →
      let P := K.iidLaw K.uniformDraw n
      let ν := ∫ s, K.vertices s ∂P
      0 < ν ∧ 0 < variance F P ∧ normalDistance P (standardized P F) ≤ C/√ν ∧
        TY.wasserstein P (standardized P F) ≤ ENNReal.ofReal (C/√ν) := by
  obtain ⟨A,i,_,H⟩ := hHull
  obtain ⟨B,j,J⟩ := poisson_joint_unit h9 hTY
  obtain ⟨C,m,hC,hmax,hm,M⟩ := binomial_moments h9 h14 h12 (max A B)
  obtain ⟨hA,hB⟩ := max_le_iff.mp hmax
  have hc : 0 < C := zero_lt_one.trans_le hC
  let U := Rate.kFactor C * (2*C)
  let W := Rate.wFactor C * (2*C)
  refine ⟨max U W,max m (max i j),lt_max_of_lt_left (by unfold U Rate.kFactor;positivity),
    hm.trans (le_max_left _ _),?_⟩
  intro n hn S X hX
  obtain ⟨hnm,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hi,hj⟩ := max_le_iff.mp hn'
  have hn₂ := hm.trans hnm
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨K,hV,F,hF,eN,eV,eK,eW⟩ := S.binomial_rescale (by omega : 0 < n) X hX
  haveI := K.poisson_prob hV n
  have hp' := hp K hV n
  let ν := ∫ s, K.vertices s ∂K.poissonLaw n
  obtain ⟨hl,hs,hν,hg,hz,G⟩ := M n hnm K hV _ hp'
  obtain ⟨hy,hv,hx,hu,hU,hV'⟩ := G F hF
  obtain ⟨R,hR,hr,ht,hpR⟩ := H n hi K hV
  haveI := hR
  have hpC := hpR.trans (mul_le_mul_of_nonneg_right hA
    (rpow_nonneg (div_nonneg (log_nonneg hn₁) (Nat.cast_nonneg _)) _))
  obtain ⟨hk,hw⟩ := J n hj K hV _ hp' F hF
  have hb : B/√ν ≤ C/√ν := div_le_div_of_nonneg_right hB (sqrt_nonneg _)
  obtain ⟨hf,he⟩ := K.score_of_hulls hF
  have hk' := Transfer.marginalK hr ht hf hf hU hV' he (hk.trans hb)
  have hw' := Transfer.marginalW hr ht hf hf hU hV' K.hull_equal_meas.compl he
    (show 0 ≤ C/√ν by positivity) (hw.trans (ENNReal.ofReal_le_ofReal hb))
  dsimp only
  rw [eN,eK,eW]
  refine ⟨(div_pos (zero_lt_one.trans_le hν) (by positivity)).trans_le hz.1,eV hU,?_,?_⟩
  · exact hk'.trans ((Rate.kolmogorov hC hn₁ hν hg hy hv hx hu hs hz hpC).trans
      (div_le_div_of_nonneg_right (le_max_left U W) (sqrt_nonneg _)))
  exact hw'.trans (ENNReal.ofReal_le_ofReal ((Rate.wasserstein hC hn₁ hν hg hy hv hx hu hs hz hl hpC).trans
    (div_le_div_of_nonneg_right (le_max_right U W) (sqrt_nonneg _))))

end
end PoissonPolygons.Body
