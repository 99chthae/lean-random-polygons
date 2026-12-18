module
public import PoissonPolygons.Preliminaries.IndepKeep
public import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

structure TestData (c : ℝ) where
  U : Set Plane
  A : Set Plane
  B : Set Plane
  D : Set Plane
  mU : MeasurableSet U
  mA : MeasurableSet A
  mB : MeasurableSet B
  mD : MeasurableSet D
  sub : U ⊆ K.carrier
  aU : A ⊆ U
  bU : B ⊆ U
  dU : D ⊆ U
  ab : Disjoint A B
  ad : Disjoint A D
  bd : Disjoint B D
  vol : volume.real U = 1
  va : c ≤ volume.real A
  vb : c ≤ volume.real B
  vd : c ≤ volume.real D

namespace TestData
variable {K} {c : ℝ} (d : TestData K c) (P : Measure K.States)

def rest := d.U \ (d.A ∪ d.B ∪ d.D)

theorem mr : MeasurableSet d.rest := d.mU.diff ((d.mA.union d.mB).union d.mD)

def bit (n x : ℝ≥0∞) : ℝ := if x = n then 1 else 0
def hit (A : Set Plane) (n : ℝ≥0∞) (s : K.States) := bit n (K.counting s A)

def prob (A : Set Plane) (n : ℝ≥0∞) := P.real {s | K.counting s A = n}

def good (s : K.States) := hit d.A 1 s * (hit d.B 1 s * hit d.rest 0 s)

def T (s : K.States) :=
  d.good s * (prob P d.D 0 * hit d.D 1 s - prob P d.D 1 * hit d.D 0 s)

def eps (c : ℝ) := c * exp (-1) * ((c * exp (-1)) * ((c * exp (-1)) * (exp (-1) * (c * exp (-1)))))

theorem eps_pos {c : ℝ} (hc : 0 < c) : 0 < eps c := by unfold eps; positivity

theorem bit_meas (n : ℝ≥0∞) : Measurable (bit n) :=
  Measurable.ite (measurableSet_singleton n) measurable_const measurable_const

theorem hit_meas {A : Set Plane} (h : MeasurableSet A) (n : ℝ≥0∞) :
    Measurable (hit (K:=K) A n) :=
  (bit_meas n).comp ((Measure.measurable_coe h).comp K.counting_meas)

theorem good_meas : Measurable d.good :=
  (hit_meas d.mA 1).mul ((hit_meas d.mB 1).mul (hit_meas d.mr 0))

theorem meas : Measurable (d.T P) :=
  d.good_meas.mul ((measurable_const.mul (hit_meas d.mD 1)).sub
    (measurable_const.mul (hit_meas d.mD 0)))

theorem hit_mem (A : Set Plane) (n : ℝ≥0∞) (s : K.States) :
    hit A n s ∈ Icc (0:ℝ) 1 := by unfold hit bit; split <;> simp

theorem good_mem (s : K.States) : d.good s ∈ Icc (0:ℝ) 1 := by
  have aux {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
      a*b ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg ha.1 hb.1,
      (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩
  exact aux (hit_mem _ _ _) (aux (hit_mem _ _ _) (hit_mem _ _ _))

theorem bound [IsProbabilityMeasure P] (s : K.States) : |d.T P s| ≤ 1 := by
  have aux (n m : ℝ≥0∞) : prob P d.D n * hit d.D m s ∈ Icc (0:ℝ) 1 := by
    have h : prob P d.D n ≤ 1 := measureReal_le_one
    exact ⟨mul_nonneg measureReal_nonneg (hit_mem _ _ _).1,
      (mul_le_of_le_one_right measureReal_nonneg (hit_mem _ _ _).2).trans h⟩
  rw [T,abs_mul,abs_of_nonneg (d.good_mem s).1]
  apply (mul_le_of_le_one_left (abs_nonneg _) (d.good_mem s).2).trans
  exact abs_le.mpr ⟨by linarith [(aux 0 1).1,(aux 1 0).2],
    by linarith [(aux 0 1).2,(aux 1 0).1]⟩

theorem hit_keep {Q A : Set Plane} (hQ : MeasurableSet Q) (hA : MeasurableSet A)
    (h : Disjoint Q A) (n : ℝ≥0∞) (s : K.States) :
    hit A n (K.keep Qᶜ s) = hit A n s := by
  rw [hit,hit,K.keep_count hQ.compl hA,inter_eq_self_of_subset_left
    (show A ⊆ Qᶜ from disjoint_left.mp h.symm)]

theorem locality {Q : Set Plane} (hQ : MeasurableSet Q) (h : Disjoint Q d.U) (s : K.States) :
    d.T P (K.keep Qᶜ s) = d.T P s := by
  simp only [T,good,hit_keep hQ d.mA (h.mono_right d.aU),hit_keep hQ d.mB (h.mono_right d.bU),
    hit_keep hQ d.mD (h.mono_right d.dU),hit_keep hQ d.mr (h.mono_right diff_subset)]

end TestData
end
end PoissonPolygons.Body
