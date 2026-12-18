module
public import PoissonPolygons.Preliminaries.BinDraw
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
variable (K : Body)

def binMass (p q : ℝ≥0∞) (n k : ℕ) := (n.choose k : ℝ≥0∞) * p^k * q^(n-k)

theorem binMass_succ (p q : ℝ≥0∞) (n k : ℕ) :
    binMass p q (n+1) (k+1) = p * binMass p q n k + q * binMass p q n (k+1) := by
  unfold binMass
  rw [Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right,pow_succ]
  by_cases h : k < n
  · rw [show n-k = n-(k+1)+1 by omega,pow_succ]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1)]
    simp
    ring

variable (μ ν : Measure Plane) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def wetDry (k j : ℕ) := K.repeatDraw μ k (K.iidLaw ν j)

instance wetDry_prob (k j : ℕ) : IsProbabilityMeasure (K.wetDry μ ν k j) := by
  unfold wetDry
  infer_instance

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem wet_step (k j : ℕ) : K.draw μ (K.wetDry μ ν k j) = K.wetDry μ ν (k+1) j := rfl
theorem dry_step (k j : ℕ) : K.draw ν (K.wetDry μ ν k j) = K.wetDry μ ν k (j+1) :=
  K.draw_repeat μ ν (K.iidLaw ν j) k

theorem bin_split (p q : ℝ≥0∞) [IsProbabilityMeasure (p • μ + q • ν)] (n : ℕ) :
    K.iidLaw (p • μ + q • ν) n =
      Measure.sum fun k => binMass p q n k • K.wetDry μ ν k (n-k) := by
  induction n with
  | zero =>
    ext S hS
    rw [Measure.sum_apply _ hS,tsum_eq_single 0]
    · simp [binMass]
      rfl
    · intro k hk
      simp [binMass,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
  | succ n ih =>
    change K.draw (p • μ + q • ν) (K.iidLaw (p • μ + q • ν) n) = _
    rw [draw_mix,ih,draw_sum,draw_sum]
    ext S hS
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.sum_apply _ hS,
      wet_step,dry_step]
    let f := fun k => binMass p q n k * K.wetDry μ ν (k+1) (n-k) S
    let g := fun k => binMass p q n k * K.wetDry μ ν k (n-k+1) S
    let z := fun k => binMass p q (n+1) k * K.wetDry μ ν k (n+1-k) S
    change p * (∑' k, f k) + q * (∑' k, g k) = ∑' k, z k
    rw [tsum_eq_zero_add' (f:=g) ENNReal.summable,tsum_eq_zero_add' (f:=z) ENNReal.summable,
      mul_add,← add_assoc,add_comm _ (q * g 0),add_assoc]
    have h₀ : q * g 0 = z 0 := by simp [z,g,binMass,pow_succ]; ring
    rw [h₀,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
    congr 1
    apply tsum_congr
    intro k
    simp only [f,g,z,binMass_succ,Nat.add_sub_add_right,add_mul,mul_assoc]
    by_cases h : k < n
    · rw [show n-(k+1)+1 = n-k by omega]
    · simp [binMass,Nat.choose_eq_zero_of_lt (by omega : n < k+1)]
end
end PoissonPolygons.Body
