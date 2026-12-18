module
public import PoissonPolygons.Preliminaries.GrowthIntroScale
public import PoissonPolygons.Preliminaries.GrowthIntroProfile
public import PoissonPolygons.Preliminaries.ExtremalFixed
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open scoped NNReal Classical symmDiff
open MeasurableSpace Outside
namespace Growth
open Pardon

variable (h9 : Section9Full.{0}) (h14 : Equation14.{0}) (h12 : Moment2012.{0})
  (K : Body) (P : ℝ → Measure K.States)
  (hp : ∀ r : ℝ, 0 < r → IsProbabilityMeasure (P r) ∧
    IsPoisson (P r) K.counting (ENNReal.ofReal r • volume.restrict K.carrier))

theorem Comparable.comp {ι κ : Type} [Preorder ι] [Preorder κ] {f g : ι → ℝ} {a : κ → ι}
    (h : Comparable f g) (ht : Tendsto a atTop atTop) :
    Comparable (fun i => f (a i)) (fun i => g (a i)) := by
  obtain ⟨A,B,hA,hB,H⟩ := h
  exact ⟨A,B,hA,hB,ht.eventually H⟩

/-- Stability at the two integers bracketing the rescaled intensity. -/
def Stable (v : ℝ) (g : ℝ → ℝ) : Prop :=
  Comparable (fun r : ℝ => g ⌊r*v⌋₊) g ∧ Comparable (fun r : ℝ => g ⌈r*v⌉₊) g

theorem profile_stable {v : ℝ} (hv : 0 < v) (β γ : ℝ) : Stable v (profile β γ) := by
  have hh : Tendsto (fun r : ℝ => r*v) atTop atTop := tendsto_id.atTop_mul_const hv
  constructor
  · apply profile_scale
    refine ⟨v/2,v,by positivity,hv,?_⟩
    filter_upwards [hh.eventually (eventually_ge_atTop 2),eventually_gt_atTop 0] with r hr h
    exact ⟨h,by simp only [id_eq];linarith [Nat.lt_floor_add_one (r*v)],
      by simp only [id_eq];linarith [Nat.floor_le (mul_pos h hv).le]⟩
  apply profile_scale
  refine ⟨v,2*v,hv,by positivity,?_⟩
  filter_upwards [hh.eventually (eventually_ge_atTop 2),eventually_gt_atTop 0] with r hr h
  exact ⟨h,by simp only [id_eq];linarith [Nat.le_ceil (r*v)],
    by simp only [id_eq];linarith [Nat.ceil_lt_add_one (mul_pos h hv).le]⟩

include h9 h14 h12 hp

theorem transfer {g : ℝ → ℝ} (hs : Stable K.V g)
    (h : Comparable (binMean K) (fun n => g n)) :
    Comparable (fun r => mean K (P r)) g := by
  have hh : Tendsto (fun r : ℝ => r*K.V) atTop atTop := tendsto_id.atTop_mul_const K.V_pos
  obtain ⟨a,_,ha,_,H⟩ := (h.comp (tendsto_nat_ceil_atTop.comp hh)).trans hs.2
  obtain ⟨_,b,_,hb,G⟩ := (h.comp (tendsto_nat_floor_atTop.comp hh)).trans hs.1
  obtain ⟨C,hC,U⟩ := sandwich_body h9 h14 h12 K
  refine ⟨a/C,C*b,by positivity,by positivity,?_⟩
  filter_upwards [H,G,U,eventually_gt_atTop 0] with r hr gr ur h₀
  obtain ⟨hP,hQ⟩ := hp r h₀
  have hu := ur _ hQ
  rw [div_mul_eq_mul_div,mul_assoc]
  exact ⟨hr.1,(div_le_div_of_nonneg_right hr.2.1 hC.le).trans hu.1,
    hu.2.trans (mul_le_mul_of_nonneg_left gr.2.2 hC.le)⟩

theorem transfer_no_exponent (hn : ¬ ∃ α, Exponent (binMean K) (fun n => n) α) :
    ¬ ∃ β, Exponent (fun r => mean K (P r)) id β := by
  rintro ⟨β,hβ⟩
  let r := fun n : ℕ => (n:ℝ) / K.V
  have ht : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.atTop_div_const K.V_pos
  obtain ⟨C,hC,U⟩ := sandwich_body h9 h14 h12 K
  obtain ⟨_,m,_,_,V⟩ := intro_moments h9 h14
  have hm : Tendsto (fun n => r n*K.V) atTop atTop := ht.atTop_mul_const K.V_pos
  have hc : Comparable (fun n => mean K (P (r n))) (binMean K) := by
    refine ⟨1/C,C,by positivity,hC,?_⟩
    filter_upwards [ht.eventually U,ht.eventually (eventually_gt_atTop 0),
      hm.eventually (eventually_ge_atTop m)] with n hu h₀ hm
    obtain ⟨hP,hQ⟩ := hp (r n) h₀
    have hh := hu _ hQ
    have he : r n*K.V = n := div_mul_cancel₀ _ K.V_pos.ne'
    rw [he,Nat.floor_natCast,Nat.ceil_natCast] at hh
    rw [div_mul_eq_mul_div,one_mul]
    refine ⟨?_,hh⟩
    have hpos : 0 < mean K (P (r n)) := zero_lt_one.trans_le (V K (r n) h₀ hm _ hQ).1
    exact pos_of_mul_pos_right (hpos.trans_le hh.2) hC.le
  have hr := hc.exponent ht (hβ.comp ht)
  refine hn ⟨β,?_⟩
  unfold Exponent at hr ⊢
  have he := hr.mul (show Tendsto (fun n : ℕ => log (r n)/log n) atTop (𝓝 1) by
    have hu := (tendsto_const_nhds (x := log K.V)).div_atTop
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    apply (show Tendsto (fun n : ℕ => 1-log K.V/log n) atTop (𝓝 1) by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hu).congr'
    filter_upwards [eventually_gt_atTop 1] with n hn
    have h : 1 < (n:ℝ) := by exact_mod_cast hn
    rw [show r n = _ from rfl,log_div (by linarith) K.V_pos.ne',sub_div,div_self (log_pos h).ne'])
  rw [mul_one] at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
  exact div_mul_div_cancel₀ (log_pos hn).ne'

end Growth
end
end PoissonPolygons.Body
