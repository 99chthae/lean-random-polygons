module
public import PoissonPolygons.Preliminaries.SimplePoisson

/-! # Pardon (2011), (1.4) and §9, and the large-body comparison -/

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
namespace PoissonPolygons
@[expose] public section

namespace Pardon

/-- A unit-intensity Poisson process on an arbitrary bounded convex set,
represented by the measurable finite point set on a probability space. -/
def PolygonProcess {Ω : Type*} [MeasurableSpace Ω] (S : Set Plane) (P : Measure Ω)
    (η : Ω → Config) : Prop :=
  Measurable η ∧ (∀ᵐ ω ∂P, ((η ω).pts : Set Plane) ⊆ S) ∧
  IsPoisson P (fun ω => ∑ x ∈ (η ω).pts, Measure.dirac x) (volume.restrict S)

def polygonN (s : Config) : ℝ := vertexCount s.pts
def polygonA (S : Set Plane) (s : Config) : ℝ :=
  volume.real (S \ convexHull ℝ (s.pts : Set Plane))

/-- Pardon, opening lines of §9 through (9.1). This is sufficient
for the main theorem and precedes the covariance argument. -/
def Section9 : Prop :=
  ∃ c C V₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < V₀ ∧ ∀ S : Set Plane, BoundedConvex S →
    V₀ ≤ volume.real S → ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (η : Ω → Config), PolygonProcess S P η →
      ∀ X : Ω → ℝ, X = polygonN ∘ η ∨ X = polygonA S ∘ η →
      let L := (tangentMeasure S).real univ
      (∫ ω, X ω ∂P) ∈ Icc (c*L) (C*L) ∧ c*L ≤ variance X P

/-- Pardon, §9, the comparisons with μₖ of the full tangent circle.
Both the expectation comparison and both variance directions occur there. -/
def Section9Full : Prop :=
  ∃ c C V₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < V₀ ∧ ∀ S : Set Plane, BoundedConvex S →
    V₀ ≤ volume.real S → ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (η : Ω → Config), PolygonProcess S P η →
      ∀ X : Ω → ℝ, X = polygonN ∘ η ∨ X = polygonA S ∘ η →
      let L := (tangentMeasure S).real univ
      (∫ ω, X ω ∂P) ∈ Icc (c*L) (C*L) ∧ variance X P ∈ Icc (c*L) (C*L)

/-- Pardon (1.4) concerns the expectation of the missed area A. -/
def Equation14 : Prop :=
  ∃ c C V₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < V₀ ∧ ∀ S : Set Plane, BoundedConvex S →
    V₀ ≤ volume.real S → ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (η : Ω → Config), PolygonProcess S P η →
      (∫ ω, polygonA S (η ω) ∂P) ∈
        Icc (c * log (volume.real S)) (C * volume.real S ^ (1/3 : ℝ))

theorem tangent_total (K : Body) (hv : 2 ≤ K.V) :
    (tangentMeasure K.carrier).real univ = K.L hv := by
  simp only [tangentMeasure, chordLength_eq K hv, Body.L, Body.mu, measureReal_def,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact congrArg ENNReal.toReal (lintegral_add_right_eq_self
    (fun a => ENNReal.ofReal ((K.ell hv a)^2)) ((π/2 : ℝ) : Angle))

end Pardon

namespace Body
open Pardon

def vertices (K : Body) (s : K.States) : ℝ := vertexCount s.val.pts
def areaMissed (K : Body) (s : K.States) : ℝ := K.missed s.val.pts

theorem IsUnitPoisson.polygonProcess {K : Body} {P : Measure K.States}
    (hp : K.IsUnitPoisson P) : PolygonProcess K.carrier P Subtype.val :=
  ⟨measurable_subtype_coe, Filter.Eventually.of_forall (fun s => s.property), hp.isPoisson⟩

private theorem comparison_aux (Q : ℝ → ℝ → ℝ → Prop)
    (h9 : ∃ c C v : ℝ, 0 < c ∧ 0 < C ∧ 0 < v ∧
      ∀ S : Set Plane, BoundedConvex S → v ≤ volume.real S →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (η : Ω → Config), PolygonProcess S P η →
      ∀ X : Ω → ℝ, X = polygonN ∘ η ∨ X = polygonA S ∘ η →
      let L := (tangentMeasure S).real univ
      (∫ ω, X ω ∂P) ∈ Icc (c*L) (C*L) ∧ Q (c*L) (C*L) (variance X P))
    (h14 : Equation14.{0}) :
    ∃ c C V₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ V₀ ∧ ∀ (K : Body) (hv : 2 ≤ K.V),
      V₀ ≤ K.V → ∀ (P : Measure K.States) [IsProbabilityMeasure P], K.IsUnitPoisson P →
      1 ≤ K.L hv ∧ ∀ X : K.States → ℝ, X = K.vertices ∨ X = K.areaMissed →
        (∫ s, X s ∂P) ∈ Icc (c*K.L hv) (C*K.L hv) ∧
        Q (c*K.L hv) (C*K.L hv) (variance X P) := by
  obtain ⟨c,C,v,hc,hC,_,H⟩ := h9
  obtain ⟨a,_,w,ha,_,_,G⟩ := h14
  refine ⟨c,C,max 2 (max v (max w (exp (C/a)))),hc,hC,le_max_left _ _,?_⟩
  intro K hv hV P _ hp
  rcases max_le_iff.mp hV with ⟨_,hV'⟩
  rcases max_le_iff.mp hV' with ⟨hv',hV''⟩
  rcases max_le_iff.mp hV'' with ⟨hw,he⟩
  have hb : BoundedConvex K.carrier := ⟨K.compact.isBounded,K.convex⟩
  have h := H K.carrier hb hv' K.States P Subtype.val hp.polygonProcess
  simp only [tangent_total K hv] at h
  refine ⟨?_,h⟩
  have hlog := (G K.carrier hb hw K.States P Subtype.val hp.polygonProcess).1
  have hul := (h K.areaMissed (Or.inr rfl)).1.2
  have hle : C ≤ log K.V * a := (div_le_iff₀ ha).mp ((le_log_iff_exp_le K.V_pos).mpr he)
  rw [mul_comm] at hle
  have hh : C ≤ C * K.L hv := hle.trans (hlog.trans hul)
  exact (mul_le_mul_iff_right₀ hC).mp (by rwa [mul_one])

/-- (2.8) and the threshold L ≥ 1. The log bound is applied to A, using
the upper comparison E[A] ≤ C L before deducing the lower bound on L. -/
theorem pardon_comparison (h9 : Section9Full.{0}) (h14 : Equation14.{0}) :
    ∃ c C V₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ V₀ ∧ ∀ (K : Body) (hv : 2 ≤ K.V),
      V₀ ≤ K.V → ∀ (P : Measure K.States) [IsProbabilityMeasure P], K.IsUnitPoisson P →
      1 ≤ K.L hv ∧ ∀ X : K.States → ℝ, X = K.vertices ∨ X = K.areaMissed →
        (∫ s, X s ∂P) ∈ Icc (c*K.L hv) (C*K.L hv) ∧
        variance X P ∈ Icc (c*K.L hv) (C*K.L hv) :=
  comparison_aux (fun l u v => v ∈ Icc l u) h9 h14

/-- Only the bounds used by the final proof. -/
theorem pardon_lower (h9 : Section9.{0}) (h14 : Equation14.{0}) :
    ∃ c C V₀ : ℝ, 0 < c ∧ 0 < C ∧ 2 ≤ V₀ ∧ ∀ (K : Body) (hv : 2 ≤ K.V),
      V₀ ≤ K.V → ∀ (P : Measure K.States) [IsProbabilityMeasure P], K.IsUnitPoisson P →
      1 ≤ K.L hv ∧ ∀ X : K.States → ℝ, X = K.vertices ∨ X = K.areaMissed →
        (∫ s, X s ∂P) ∈ Icc (c*K.L hv) (C*K.L hv) ∧
        c*K.L hv ≤ variance X P :=
  comparison_aux (fun l _ v => l ≤ v) h9 h14

end Body
end
end PoissonPolygons
