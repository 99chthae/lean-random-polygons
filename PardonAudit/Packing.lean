module
public import PardonAudit.Samples

open MeasureTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section

/-- Integrated square form of Cauchy–Schwarz, optimized at height 2D. -/
theorem packing {n : ℕ} (U : Set Plane) (hf : volume U ≠ ∞)
    (s : Fin n → Set Plane) (hs : ∀ i, MeasurableSet (s i))
    (hsub : ∀ i, s i ⊆ U) (ha : ∀ i, volume.real (s i) = 1/2)
    {D : ℝ} (hd : 0 < D) (hr : ∀ i, ∑ j, volume.real (s i ∩ s j) ≤ D) :
    (n : ℝ) ≤ 4 * D * volume.real U := by
  let f (i : Fin n) := (s i).indicator (1 : Plane → ℝ)
  let F (x : Plane) := ∑ i, f i x
  have hi (i : Fin n) : IntegrableOn (f i) U volume :=
    (integrable_indicator_iff (hs i)).mpr
      (integrableOn_const (measure_ne_top_of_subset (hsub i) hf)) |>.integrableOn
  have hi' : IntegrableOn F U volume := integrable_finset_sum _ (fun i _ => hi i)
  have he {A : Set Plane} (hm : MeasurableSet A) (h : A ⊆ U) :
      ∫ x in U, A.indicator (1 : Plane → ℝ) x = volume.real A := by
    rw [integral_indicator_one hm,measureReal_restrict_apply hm,inter_eq_self_of_subset_left h]
  have h1 : ∫ x in U, F x = (n:ℝ) * (1/2) := by
    unfold F
    rw [integral_finset_sum _ (fun i _ => hi i)]
    simp [f,fun i => he (hs i) (hsub i),ha]
  let g (i j : Fin n) := (s i ∩ s j).indicator (1 : Plane → ℝ)
  have hg (i j : Fin n) : IntegrableOn (g i j) U volume :=
    (integrable_indicator_iff ((hs i).inter (hs j))).mpr
      (integrableOn_const (measure_ne_top_of_subset (inter_subset_left.trans (hsub i)) hf))
      |>.integrableOn
  have hg' (i : Fin n) : IntegrableOn (fun x => ∑ j, g i j x) U volume :=
    integrable_finset_sum _ (fun j _ => hg i j)
  have hsq : (fun x => F x ^ 2) = fun x => ∑ i, ∑ j, g i j x := by
    funext x
    simp only [F,sq,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : x ∈ s i <;> by_cases k : x ∈ s j <;> simp [g,f,h,k]
  have h2 : (∫ x in U, F x ^ 2) ≤ (n:ℝ) * D := by
    rw [hsq,integral_finset_sum _ (fun i _ => hg' i)]
    calc
      _ ≤ ∑ _i : Fin n, D := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_finset_sum _ (fun j _ => hg i j)]
        simp only [g,fun j => he ((hs i).inter (hs j)) (inter_subset_left.trans (hsub i))]
        exact hr i
      _ = _ := by simp
  have hsq' : IntegrableOn (fun x => F x ^ 2) U volume := by
    rw [hsq]
    exact integrable_finset_sum _ (fun i _ => hg' i)
  have h := integral_mono ((hi'.const_mul (4*D)).sub hsq')
    (integrableOn_const (C := 4*D^2) hf)
    (fun x => show 4*D * F x - F x ^ 2 ≤ 4*D^2 by nlinarith [sq_nonneg (F x - 2*D)])
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hi'.const_mul _) hsq',integral_const_mul,h1,setIntegral_const,smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ hd
  linarith

end
end PoissonPolygons.Pardon
