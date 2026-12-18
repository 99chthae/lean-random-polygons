module
public import PoissonPolygons.Preliminaries.WetGrid
public import PoissonPolygons.Preliminaries.BinDry
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open scoped NNReal Classical

variable (K : Body) (hv : K.V = 1) {W : Set Plane}
    (hm : MeasurableSet W) (hs : W ⊆ K.carrier)
include hv hm hs

theorem wet_draw (n : ℕ) :
    K.binLaw n {s | K.dry W s} = ENNReal.ofReal ((1-volume.real W)^n) := by
  let R := volume.restrict K.carrier
  haveI : IsProbabilityMeasure R := K.uniform_prob hv
  have he : R W = volume W := by rw [show R = _ from rfl,Measure.restrict_apply hm,
    inter_eq_self_of_subset_left hs]
  have hw : R Wᶜ = ENNReal.ofReal (1-volume.real W) := by
    rw [prob_compl_eq_one_sub hm,Measure.real,← he,ENNReal.ofReal_sub _
      ENNReal.toReal_nonneg,ENNReal.ofReal_one,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  induction n with
  | zero =>
    change Measure.dirac K.blank _ = _
    rw [Measure.dirac_apply' _ (K.dry_meas hm)]
    simp [blank,dry,Config.pts]
  | succ k ih =>
    haveI := K.bin_prob hv k
    change (R.prod (K.binLaw k)).map (Function.uncurry K.insertAt) _ = _
    have eq : Function.uncurry K.insertAt ⁻¹' {s | K.dry W s} = Wᶜ ×ˢ {s | K.dry W s} := by
      ext z
      change K.dry W (K.insertAt z.1 z.2) ↔ z.1 ∉ W ∧ K.dry W z.2
      by_cases hz : z.1 ∈ K.carrier
      · simp only [dry,K.insertAt_pts _ hz,Finset.mem_insert]
        grind
      have hh : z.1 ∉ W := fun hw => hz (hs hw)
      simp [insertAt,hz,hh]
    have hu : 0 ≤ 1-volume.real W :=
      sub_nonneg.mpr ((measureReal_mono hs K.compact.measure_ne_top).trans_eq hv)
    rw [Measure.map_apply K.insertAt_meas (K.dry_meas hm),eq,Measure.prod_prod,
      hw,ih,pow_succ',ENNReal.ofReal_mul hu]

theorem wet_void (n : ℕ) :
    K.poissonLaw n {s | K.dry W s} = ENNReal.ofReal (exp (-(n:ℝ)*volume.real W)) := by
  let q : ℝ≥0 := ⟨1-volume.real W,sub_nonneg.mpr
    ((measureReal_mono hs K.compact.measure_ne_top).trans_eq hv)⟩
  have e (k : ℕ) : poissonPMF n k * ENNReal.ofReal ((1-volume.real W)^k) =
      ENNReal.ofReal (exp (-(n:ℝ)*volume.real W)) * poissonPMF (n*q) k := by
    change ENNReal.ofReal (poissonPMFReal n k) * _ = _ * ENNReal.ofReal (poissonPMFReal (n*q) k)
    rw [← ENNReal.ofReal_mul poissonPMFReal_nonneg,← ENNReal.ofReal_mul (exp_pos _).le]
    apply congrArg ENNReal.ofReal
    simp only [poissonPMFReal,NNReal.coe_mul,NNReal.coe_natCast,show (q:ℝ) = 1-volume.real W from rfl,
      mul_div_assoc',← mul_assoc,← exp_add]
    rw [show -(n:ℝ)*volume.real W + -(n*(1-volume.real W)) = -(n:ℝ) by ring,mul_pow]
    ring
  simp only [poissonLaw,Measure.sum_apply _ (K.dry_meas hm),Measure.smul_apply,smul_eq_mul,
    K.wet_draw hv hm hs,e,ENNReal.tsum_mul_left,PMF.tsum_coe,mul_one]

end
end PoissonPolygons.Body
