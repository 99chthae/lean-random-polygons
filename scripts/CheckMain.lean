import PoissonPolygons.Preliminaries.BinSample
import PoissonPolygons.Preliminaries.SectionNine
import PardonAudit.CapEquality
import PardonAudit.ExampleOriginal
import PardonAudit.Equality
import PardonAudit.Extra
import PardonAudit.Sharp
import PoissonPolygons.Preliminaries.Realization
import PardonAudit.Standard
import PardonAudit.Growth
import PardonAudit.TriangleMass

/-! Independent signature check for Theorem 1.1 at manuscript lines 85–97.
Expand both scores, normalization, intensity, threshold and the Kolmogorov distance. -/

open PoissonPolygons MeasureTheory ProbabilityTheory Set Real

example (h9 : Pardon.Section9.{0}) (hTY : TY.Theorem21Remark22.{0,0,0,0}) :
    ∃ C V₀ : ℝ, 0 < C ∧ 0 < V₀ ∧ ∀ (K : Body) (r : ℝ),
      0 < r → V₀ ≤ r * volume.real K.carrier →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (η : Ω → K.States), Measurable η →
      IsPoisson P (fun ω => ∑ x ∈ (η ω).val.pts, Measure.dirac x)
        (ENNReal.ofReal r • volume.restrict K.carrier) →
      let hull := fun ω => convexHull ℝ ((η ω).val.pts : Set Plane)
      let N := fun ω => (((hull ω).extremePoints ℝ).ncard : ℝ)
      let A := fun ω => volume.real (K.carrier \ hull ω)
      ∀ F : Ω → ℝ, F = N ∨ F = A →
        0 < variance F P ∧
        (⨆ t : ℝ, |P.real {ω | (F ω - ∫ u, F u ∂P) / √(variance F P) ≤ t} -
          (gaussianReal 0 1).real (Iic t)|) ≤ C / √(∫ ω, N ω ∂P) :=
  Body.uniform_berry_esseen_realization h9 hTY

#print axioms Pardon.TriangleAudit.counterexample
#print axioms Pardon.standardPosition
#print axioms Pardon.lemma36
#print axioms Pardon.lemma37
#print axioms Pardon.lemma21_depth_direct
#print axioms Pardon.equation52
#print axioms Pardon.lemma2_1_verified
#print axioms Body.division_exists_verified
#print axioms Body.angular_estimates_verified
#print axioms Body.cyclic_mass_verified
#print axioms Pardon.lemma73
#print axioms Pardon.lemma74
#print axioms Body.overlap_input_verified
#print axioms Body.overlap_one_verified
#print axioms Body.lemma2_2_ordered_verified
#print axioms Body.lemma2_2_verified
#print axioms Body.lemma3_2_verified
#print axioms Body.weights_for_divisions_verified
#print axioms Body.lemma3_2_max_verified
#print axioms Body.lemma3_1
#print axioms Body.proposition3_3_verified
#print axioms Body.unit_berry_esseen
#print axioms Body.uniform_berry_esseen
#print axioms Body.uniform_berry_esseen_realization

#print axioms CapDepth.compare_depths
#print axioms CapDepth.euclidean
#print axioms Pardon.depth136
#print axioms Pardon.Sweep.quarter_optimal
#print axioms Pardon.Sweep.half_optimal
#print axioms Pardon.Sweep.central_quarter
#print axioms Pardon.Sweep.central_half

-- Check the review proposition with no closedness or boundary regularity.
open scoped RealInnerProductSpace symmDiff
section
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

example (hd : 1 ≤ d) (K : Set E) (hb : Bornology.IsBounded K) (hc : Convex ℝ K)
    (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (a b s τ : ℝ) (hs : 0 < s) (hV : s < volume.real K) (ht : 0 < τ) (ht' : τ ≤ 1)
    (ha : volume.real {x ∈ K | ⟪u,x⟫ ≥ a} = s)
    (hw' : volume.real {x ∈ K | ⟪w,x⟫ ≥ b} = s)
    (ho : volume.real ({x ∈ K | ⟪u,x⟫ ≥ a} ∩ {x ∈ K | ⟪w,x⟫ ≥ b}) ≥ τ*s)
    (p : E) (hp : p ∈ K) :
    let A := fun v : E => volume.real {x ∈ K | ⟪v,x⟫ ≥ ⟪v,p⟫}
    let B : ℝ := 1 / (1 - (1-τ)^(1/(d : ℝ)))
    A w ≤ B^(2*d) * max s (A u) ∧ A u ≤ B^(2*d) * max s (A w) := by
  have eq (v : E) (r : ℝ) : {x ∈ K | ⟪v,x⟫ ≥ r} = {x | r ≤ ⟪v,x⟫} ∩ K := by
    ext x
    exact and_comm
  dsimp only
  simp only [eq] at ha hw' ho ⊢
  exact CapDepth.euclidean hd hb hc hu hw ⟨hs,hV⟩ ⟨ht,ht'⟩ ha hw' ho p hp
end

open Pardon.Sweep in
example {a b : ℝ} (ha : a ≤ b) (hb : b ≤ a + π) :
    volume.real (capOne disk.carrier a ∆ capOne disk.carrier b) = radius^2 * (b-a) := by
  rw [disk_quarter ha hb,disk_integral]
  ring

example (K : Body) (hv : 2 ≤ K.V) (a b : Angle) (h : Pardon.Half K hv a b)
    (p : Plane) (hp : p ∈ K.carrier) :
    Body.depth b K p < 136 * max 1 (Body.depth a K p) :=
  (Pardon.half_depth K hv a b h p hp).1.trans_lt
    (mul_lt_mul_of_pos_right CapDepth.factor_lt (lt_max_of_lt_left zero_lt_one))

example : Pardon.Section9 := Body.section9
#print axioms Pardon.Sweep.AreaScale.quarter
#print axioms Pardon.Sweep.AreaScale.quarter_iff
#print axioms Pardon.Sweep.AreaScale.chord_midpoint
#print axioms Pardon.Sweep.AreaScale.semicircle
#print axioms Pardon.Sweep.AreaScale.bisectors
#print axioms Pardon.Sweep.AreaScale.longer
#print axioms Pardon.Sweep.Example.original_set
#print axioms Pardon.Sweep.Example.original_large
#print axioms Pardon.Sweep.Example.original_asymmetry
#print axioms Pardon.Sweep.Example.original_cap
#print axioms Pardon.Sweep.Example.original_overlap
#print axioms Pardon.Sweep.Example.original_length
#print axioms Pardon.Sweep.Example.original_mass
#print axioms Pardon.Sweep.Example.half_optimal_large
#print axioms Body.mean_upper
#print axioms Body.mean_lower
#print axioms Body.polygon_variance
#print axioms Body.section9

/- Expand the law, the raw hull, both statistics and both distances.
This test also checks the arbitrary sample space universe. -/
example (h9 : Pardon.Section9Full.{0}) (h14 : Pardon.Equation14.{0})
    (h12 : Pardon.Moment2012.{0}) (hTY : TY.Theorem21Remark22.{0,0,0,0})
    (h39 : Pardon.Equation39) :
    ∃ C : ℝ, ∃ m : ℕ, 0 < C ∧ 2 ≤ m ∧ ∀ n : ℕ, m ≤ n → ∀ K : Body,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Fin n → Ω → Plane), (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i, P.map (X i) = (volume K.carrier)⁻¹ • volume.restrict K.carrier) →
        let hull := fun ω => convexHull ℝ (range (fun i => X i ω))
        let N := fun ω => (((hull ω).extremePoints ℝ).ncard : ℝ)
        let A := fun ω => volume.real (K.carrier \ hull ω)
        ∀ F : Ω → ℝ, F = N ∨ F = A →
          let S := fun ω => (F ω - ∫ u, F u ∂P) / √(variance F P)
          let ν := ∫ ω, N ω ∂P
          0 < ν ∧ 0 < variance F P ∧
          (⨆ t : ℝ, |P.real {ω | S ω ≤ t} - (gaussianReal 0 1).real (Iic t)|) ≤ C/√ν ∧
          (⨆ f : {f : ℝ → ℝ // LipschitzWith 1 f},
            ENNReal.ofReal |(∫ ω, f.val (S ω) ∂P) - ∫ z, f.val z ∂gaussianReal 0 1|) ≤
            ENNReal.ofReal (C/√ν) :=
  Body.binomial_sample h9 h14 h12 hTY h39

#print axioms Body.binomial_sample
#print axioms Body.remark4_1_poisson
