module
public import PoissonPolygons.Preliminaries.WetProb
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section


def wetLevel (n : ℕ) := 4096*π*log n/n

theorem wetLevel_pos {n : ℕ} (hn : 3 ≤ n) : 0 < wetLevel n := by
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := log_pos (show 1 < (n:ℝ) by linarith)
  unfold wetLevel
  positivity

theorem wet_bad (K : Body) (hv : K.V = 1) {n : ℕ} (hn : 3 ≤ n)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) (hm : 4096*π ≤ n*t) :
    ∃ E : Set K.States, MeasurableSet E ∧
      K.binLaw n E ≤ ENNReal.ofReal (n * exp (-(n:ℝ)*t/2)) ∧
      K.poissonLaw n E ≤ ENNReal.ofReal (n * exp (-(n:ℝ)*t/2)) ∧
      ∀ s ∉ E, K.carrier \ K.wet t ⊆ convexHull ℝ (s.val.pts : Set Plane) := by
  obtain ⟨W,hW,he⟩ := K.wet_grid hv hn ht ht' hm
  let E := ⋃ i, {s | K.dry (W i) s}
  have hh (P : Measure K.States) (hP : ∀ i, P {s | K.dry (W i) s} ≤
      ENNReal.ofReal (exp (-(n:ℝ)*t/2))) :
      P E ≤ ENNReal.ofReal (n * exp (-(n:ℝ)*t/2)) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hP).trans ?_)
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  have hx (i) : exp (-(n:ℝ)*volume.real (W i)) ≤ exp (-(n:ℝ)*t/2) :=
    exp_le_exp.mpr (by nlinarith [(hW i).2.2])
  refine ⟨E,MeasurableSet.iUnion (fun i => K.dry_meas (hW i).1),hh _ ?_,hh _ ?_,?_⟩
  · intro i
    rw [K.wet_draw hv (hW i).1 (hW i).2.1]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (hx i)
    rw [neg_mul,← mul_neg,exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr
      ((measureReal_mono (hW i).2.1 K.compact.measure_ne_top).trans_eq hv))
      (by linarith [add_one_le_exp (-volume.real (W i))]) _
  · intro i
    rw [K.wet_void hv (hW i).1 (hW i).2.1]
    exact ENNReal.ofReal_le_ofReal (hx i)
  · intro s hs
    apply he
    intro i
    by_contra! h
    exact hs (mem_iUnion.mpr ⟨i,fun x hx hx' => h x hx' hx⟩)

theorem wet_bad_log (K : Body) (hv : K.V = 1) {n : ℕ} (hn : 3 ≤ n)
    (ht' : wetLevel n < 1) :
    ∃ E : Set K.States, MeasurableSet E ∧
      K.binLaw n E ≤ ENNReal.ofReal (1 / (n:ℝ)^3) ∧
      K.poissonLaw n E ≤ ENNReal.ofReal (1 / (n:ℝ)^3) ∧
      ∀ s ∉ E, K.carrier \ K.wet (wetLevel n) ⊆ convexHull ℝ (s.val.pts : Set Plane) := by
  have hn' : 3 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have he : n*wetLevel n = 4096*π*log n := by unfold wetLevel; field_simp
  have hl : 1 ≤ log n := (le_log_iff_exp_le hp).mpr (exp_one_lt_three.le.trans hn')
  obtain ⟨E,hE,h₁,h₂,h₃⟩ := K.wet_bad hv hn (wetLevel_pos hn) ht'
    (by rw [he]; nlinarith [pi_pos])
  have ha : n * exp (-(n:ℝ)*wetLevel n/2) ≤ 1 / (n:ℝ)^3 := by
    calc
      _ ≤ n * exp (-((4:ℕ)*log n)) := by
        apply mul_le_mul_of_nonneg_left _ hp.le
        apply exp_le_exp.mpr
        rw [neg_mul,he]
        norm_num
        nlinarith [pi_gt_three]
      _ = _ := by rw [exp_neg,exp_nat_mul,exp_log hp];field_simp
  exact ⟨E,hE,h₁.trans (ENNReal.ofReal_le_ofReal ha),h₂.trans (ENNReal.ofReal_le_ofReal ha),h₃⟩

end
end PoissonPolygons.Body
