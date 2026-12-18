module
public import PoissonPolygons.Preliminaries.BinRealization
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section


/-- Corollary 1.2 together with Remark 4.1 on the original sample range. -/
theorem binomial_sample (h9 : Pardon.Section9Full.{0}) (h14 : Pardon.Equation14.{0})
    (h12 : Pardon.Moment2012.{0}) (hTY : TY.Theorem21Remark22.{0,0,0,0})
    (h39 : Pardon.Equation39) :
    ∃ C : ℝ, ∃ m : ℕ, 0 < C ∧ 2 ≤ m ∧ ∀ n : ℕ, m ≤ n → ∀ K : Body,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Fin n → Ω → Plane), (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = K.uniformDraw) →
        let hull := fun ω => convexHull ℝ (range (fun i => X i ω))
        let N := fun ω => (((hull ω).extremePoints ℝ).ncard : ℝ)
        let A := fun ω => volume.real (K.carrier \ hull ω)
        ∀ F : Ω → ℝ, F = N ∨ F = A →
          let ν := ∫ ω, N ω ∂P
          0 < ν ∧ 0 < variance F P ∧ normalDistance P (standardized P F) ≤ C/√ν ∧
          TY.wasserstein P (standardized P F) ≤ ENNReal.ofReal (C/√ν) := by
  obtain ⟨C,m,hC,hm,H⟩ := binomial_realization h9 h14 h12 hTY h39
  refine ⟨C,m,hC,hm,?_⟩
  intro n hn K Ω _ P _ X hx hi hu hull N A F hF
  have he := K.cloud_pts X hx hu
  have hn' : N =ᵐ[P] K.vertices ∘ K.cloud X := by
    filter_upwards [he] with ω hw
    simp only [N,hull,Function.comp_apply,vertices,vertexCount,hw]
  have ha : A =ᵐ[P] K.areaMissed ∘ K.cloud X := by
    filter_upwards [he] with ω hw
    simp only [A,hull,Function.comp_apply,areaMissed,missed,hw]
  obtain ⟨G,hg,h⟩ : ∃ G : Ω → ℝ, (G = K.vertices ∘ K.cloud X ∨
      G = K.areaMissed ∘ K.cloud X) ∧ F =ᵐ[P] G := by
    rcases hF with rfl|rfl
    · exact ⟨_,Or.inl rfl,hn'⟩
    exact ⟨_,Or.inr rfl,ha⟩
  have hs : standardized P F =ᵐ[P] standardized P G := by
    filter_upwards [h] with ω hw
    simp only [standardized,centered,hw,integral_congr_ae h,variance_congr h]
  have hk : normalDistance P (standardized P F) = normalDistance P (standardized P G) := by
    apply iSup_congr
    intro t
    rw [measureReal_congr (show {ω | standardized P F ω ≤ t} =ᵐ[P]
      {ω | standardized P G ω ≤ t} from hs.mono (fun ω hw => by change (standardized P F ω ≤ t) = (standardized P G ω ≤ t); rw [hw]))]
  have hw : TY.wasserstein P (standardized P F) = TY.wasserstein P (standardized P G) := by
    apply iSup_congr
    intro f
    rw [integral_congr_ae (show (fun ω => f.val (standardized P F ω)) =ᵐ[P]
      (fun ω => f.val (standardized P G ω)) from hs.mono fun _ he' => congrArg f.val he')]
  dsimp only
  rw [variance_congr h,hk,hw,integral_congr_ae hn']
  exact H n hn K Ω P X hx hi hu G hg
end
end PoissonPolygons.Body
