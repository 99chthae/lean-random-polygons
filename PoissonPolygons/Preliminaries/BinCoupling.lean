module
public import PoissonPolygons.Preliminaries.BinMix
public import PoissonPolygons.Preliminaries.BinThin
public import PoissonPolygons.Preliminaries.BinDry
public import PoissonPolygons.Preliminaries.CountTV
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

open WetCoupling

theorem mix_dry (ν : Measure Plane) [IsProbabilityMeasure ν] {W : Set Plane}
    (hm : MeasurableSet W) (hn : ν W = 0) (r : ℝ≥0) :
    ∀ᵐ s ∂K.poiMix ν r, K.dry W s := by
  rw [ae_iff,poiMix,Measure.sum_apply _ (show MeasurableSet {a | ¬ K.dry W a} from
    (K.dry_meas hm).compl),ENNReal.tsum_eq_zero]
  intro j
  rw [Measure.smul_apply,smul_eq_mul,ae_iff.mp (K.iid_dry ν hm hn j),mul_zero]

theorem wet_coupling (h39 : Pardon.Equation39) (n : ℕ) (hv : K.V = 1)
    {W : Set Plane} (hm : MeasurableSet W) (hs : W ⊆ K.carrier) :
    ∃ R : Measure (K.States × K.States), IsProbabilityMeasure R ∧
      R.map Prod.fst = K.binLaw n ∧ R.map Prod.snd = K.poissonLaw n ∧
      ∀ S, MeasurableSet S → (∀ z, K.wetAgree W z → z ∉ S) → R S ≤ volume W := by
  haveI := K.bin_prob hv n
  haveI := K.poisson_prob hv n
  by_cases hp : volume W < 1
  case neg =>
    refine ⟨(K.binLaw n).prod (K.poissonLaw n),inferInstance,?_,?_,?_⟩
    · simp [Measure.map_fst_prod]
    · simp [Measure.map_snd_prod]
    exact fun _ _ _ => prob_le_one.trans (le_of_not_gt hp)
  obtain ⟨μ,ν,hμ,hν,hn,he⟩ := K.two_draws hv hm hs hp
  let p := (volume W).toNNReal
  let q := 1-p
  have ep : (p : ℝ≥0∞) = volume W := ENNReal.coe_toNNReal (ne_top_of_lt hp)
  have pl : p ≤ 1 := by rw [← ENNReal.coe_le_coe,ep,ENNReal.coe_one];exact hp.le
  have pq : p+q = 1 := add_tsub_cancel_of_le pl
  have eq : (q : ℝ≥0∞) = 1-volume W := by rw [← ep];simp [q]
  rw [← eq,← ep] at he
  let a := binMass p q n
  let b := fun i => poissonPMF (n*p) i
  let M := fun i => K.joint μ (K.iidLaw ν (n-i)) (K.poiMix ν (n*q)) i
  haveI : IsProbabilityMeasure ((p : ℝ≥0∞) • μ + (q : ℝ≥0∞) • ν) := he ▸ K.uniform_prob hv
  have hL : K.binLaw n = mix a (fun i => (M i).map Prod.fst) := by
    simp only [binLaw,he,bin_split,mix,M,joint_fst,a,wetDry]
  have hR : K.poissonLaw n = mix b (fun i => (M i).map Prod.snd) := by
    rw [K.poisson_split μ ν p q pq n he hv]
    simp only [mix,b,M,joint_snd]
  haveI hM (i : ℕ) : IsProbabilityMeasure (M i) := by unfold M;infer_instance
  haveI hF (i : ℕ) : IsProbabilityMeasure ((M i).map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  have ha : ∑' i, a i = 1 := by
    rw [← mix_total a (fun i => (M i).map Prod.fst),← hL,measure_univ]
  have ht := h39 n p pl
  rw [ep,← eq,← ep] at ht
  obtain ⟨R,hR',h₁,h₂,H⟩ := combine a b M ha (poissonPMF (n*p)).tsum_coe ht
  refine ⟨R,hR',h₁.trans hL.symm,h₂.trans hR.symm,?_⟩
  intro S hS h'
  rw [← ep]
  exact H S hS (fun i => K.joint_agree μ _ _ (K.iid_dry ν hm hn _) (K.mix_dry ν hm hn _) i hS h')
end
end PoissonPolygons.Body
