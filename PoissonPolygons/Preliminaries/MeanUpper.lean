module
public import PoissonPolygons.Preliminaries.MainUnit
public import PoissonPolygons.Preliminaries.Arrival
public import PoissonPolygons.Preliminaries.GeneralPosition
public import PardonAudit.Consequences

open MeasureTheory Set Real ProbabilityTheory Filter
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Moments Config
variable {K : Body} {P : Measure K.States} [IsProbabilityMeasure P]

def meanBound := 1 + rootC (enlargement 136) ^ 2

theorem Division.local_upper {hv : 2 ≤ K.V} (d : K.Division hv)
    (hp : K.IsUnitPoisson P) (i : Fin d.m) {F : K.States → ℝ}
    (hF : F = d.N i ∨ F = d.A i) : (∫ s, F s ∂P) ≤ meanBound := by
  let H := enlargement 136
  have hh : 1 ≤ H := enlargement_ge _
  obtain ⟨hl,hu⟩ := difference_four (A:=0) (B:=0) (hp.arrivalLaw (d.a i) H hh)
    K.V_pos.le hh K.V_pos.le (by norm_num)
    (fun s => (minDepth_bounds K (d.a i) s.val).1)
    K.enough_meas hp.totalLaw.rare_prob (d.local_meas i hF).aemeasurable
    (by
      filter_upwards [hp.full_ae] with s hs h
      have h₁ := d.good_envelope i hF (by norm_num : (0:ℝ) < 136) Pardon.depth136
        (hs h) s (Finset.Subset.refl _) (by omega)
      have h₂ := localU_pos K (d.a i) H s.val
      have h₃ := (minDepth_bounds K (d.a i) s.val).1
      refine ⟨?_,fun _ => mul_nonneg (by linarith) (by linarith)⟩
      change |F s| ≤ 16*H*localU K (d.a i) H s.val
      change |F s| ≤ 4*(H*localU K (d.a i) H s.val) at h₁
      nlinarith)
    (Eventually.of_forall fun s hs => by
      have h := d.small_envelope i hF 136 (lt_of_not_ge hs) s (Finset.Subset.refl _) (by omega)
      change |F s| ≤ 4*(H*(1+K.V)) at h
      nlinarith [K.V_pos])
  simp only [mul_zero,exp_zero,mul_one] at hu
  obtain ⟨hi,hb⟩ := integral_sq_le_four hl
  have h := integral_mono (hl.integrable (by norm_num)) ((integrable_const (1:ℝ)).add hi)
    (show F ≤ (fun _ => (1:ℝ)) + (fun x => F x ^ 2) from fun s => by
      simp only [Pi.add_apply]; nlinarith [sq_nonneg (F s - 1)])
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) hi,integral_const] at h
  simp only [probReal_univ,one_smul] at h
  exact h.trans (add_le_add le_rfl (hb.trans (pow_le_pow_left₀ lpNorm_nonneg hu 2)))

theorem mean_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Body) (hv : 2 ≤ K.V) (P : Measure K.States)
      [IsProbabilityMeasure P], K.IsUnitPoisson P →
      ∀ F, F = K.vertices ∨ F = K.areaMissed → (∫ s, F s ∂P) ≤ C * K.L hv := by
  obtain ⟨b,_,hb,_,bounds⟩ := Pardon.adjacent_mass Pardon.equation52
  have hm : 0 < meanBound := by unfold meanBound; positivity
  refine ⟨meanBound * (3/(2*b)),by positivity,?_⟩
  intro K hv P _ hp F hF
  obtain ⟨d⟩ := K.division_exists hv Pardon.equation52
  have aux (G : Fin d.m → K.States → ℝ) (hg : ∀ i, G i = d.N i ∨ G i = d.A i)
      (hi : ∀ i, MemLp (G i) 2 P) (he : ∀ s, (∑ i, G i s) = F s) :
      (∫ s, F s ∂P) ≤ meanBound * (3/(2*b)) * K.L hv := by
    simp_rw [← he]
    rw [integral_finset_sum _ (fun i _ => (hi i).integrable (by norm_num))]
    refine (Finset.sum_le_sum (fun i _ => d.local_upper hp i (hg i))).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_comm _ meanBound,mul_assoc]
    exact mul_le_mul_of_nonneg_left (d.size_without_cutoff hb bounds).2 hm.le
  rcases hF with rfl|rfl
  · exact aux d.N (fun _ => Or.inl rfl) (d.N_sq hp.card_sq) (fun s => (d.decompose s).1)
  exact aux d.A (fun _ => Or.inr rfl) (d.A_sq P) (fun s => (d.decompose s).2)
end
end PoissonPolygons.Body
