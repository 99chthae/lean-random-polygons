module
public import PardonAudit.NormalizeTriangle
public import PoissonPolygons.Preliminaries.Visible
public import PoissonPolygons.Preliminaries.Adjacent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
open MeasureTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body

variable (K : Body) (hv : 1 < K.V)

def unit : Icc 0 K.V := ⟨1,zero_le_one,hv.le⟩
def U (a : ℝ) := cap a K (unit K hv)
def length (a : Angle) := Metric.diam (K.chord a (unit K hv))
def massI (a b : ℝ) := ∫ t in a..b, length K hv t ^ 2

theorem unit_sub (a : ℝ) : U K hv a ⊆ K.carrier := fun _ h => h.2

theorem cutting_cont : Continuous (fun t : ℝ => ((t : Angle),K.level t (unit K hv))) := by
  let f : ℝ → Angle × Icc 0 K.V := fun t => (t,unit K hv)
  have hc : Continuous f := Angle.continuous_coe.prodMk continuous_const
  have hc2 := K.continuous_level.comp hc
  exact Angle.continuous_coe.prodMk hc2

theorem overlap_cont (a : ℝ) :
    Continuous (fun t : ℝ => volume.real (U K hv a ∩ U K hv t)) := by
  apply ((K.continuous_clipped (unit_sub K hv a)).comp (cutting_cont K hv)).congr
  intro t
  apply congrArg volume.real
  ext x
  change (_ ∧ x ∈ U K hv a) ↔ x ∈ U K hv a ∧ x ∈ U K hv t
  exact ⟨fun h => ⟨h.2,h.1,(unit_sub K hv a h.2)⟩,fun h => ⟨h.2.1,h.1⟩⟩

def g (a : ℝ) (x : Plane) := proj (a : Angle) x - K.level a (unit K hv)

theorem signs {a b : ℝ} {x : Plane} (hx : x ∈ U K hv a \ U K hv b) :
    x ∈ K.carrier ∧ 0 ≤ g K hv a x ∧ g K hv b x < 0 :=
  ⟨hx.1.2,sub_nonneg.mpr hx.1.1,sub_neg.mpr (lt_of_not_ge (fun h => hx.2 ⟨h,hx.1.2⟩))⟩

theorem wedge (a b : ℝ) {q : ℝ} (hq : 0 < q)
    (h : ∀ x ∈ U K hv a \ U K hv b, g K hv a x - g K hv b x < q) :
    |sin (b-a)| * volume.real (U K hv a \ U K hv b) ≤ q^2 / 2 := by
  let L := Frame.axes !₂[cos a,-cos b] !₂[sin a,-sin b]
  let z : Plane := !₂[-K.level a (unit K hv),K.level b (unit K hv)]
  let M := Frame.axes !₂[q,0] !₂[0,q]
  have sub : (fun p => p+z) '' (L '' (U K hv a \ U K hv b)) ⊆ M '' Frame.simplex := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨_,ha,hb⟩ := signs K hv hx
    refine ⟨!₂[g K hv a x/q,-g K hv b x/q],?_,?_⟩
    · change g K hv a x/q ∈ Icc (0:ℝ) 1 ∧ -g K hv b x/q ∈ Ioo (0:ℝ) (1-g K hv a x/q)
      refine ⟨⟨div_nonneg ha hq.le,(div_le_iff₀ hq).mpr (by linarith [h x hx])⟩,
        div_pos (neg_pos.mpr hb) hq,?_⟩
      rw [lt_sub_iff_add_lt,← add_div,div_lt_iff₀ hq]
      linarith [h x hx]
    · ext i
      fin_cases i <;> simp [M,L,z,Frame.axes_apply,g,VisibleArc.proj_real,hq.ne'] <;> ring
  have hh := measure_mono (μ := volume) sub
  rw [image_add_right,measure_preimage_add_right,Measure.addHaar_image_linearMap,
    Measure.addHaar_image_linearMap,Frame.simplex_volume] at hh
  have hd : L.det = -sin (b-a) := by
    simp [L,Frame.axes_det,Frame.cross,sin_sub]
    ring
  have hm : M.det = q^2 := by simp [M,Frame.axes_det,Frame.cross,sq]
  rw [hd,hm,abs_neg,abs_of_nonneg (sq_nonneg q)] at hh
  have he := ENNReal.toReal_mono (by finiteness) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] at he
  simpa [measureReal_def,div_eq_mul_inv] using he

theorem normal_dist {a b : ℝ} (h : a ≤ b) :
    ‖normal (a : Angle) - normal (b : Angle)‖ ≤ b-a := by
  have hh : ⟪normal (a : Angle),normal (b : Angle)⟫ = cos (b-a) := by
    rw [← proj_eq,VisibleArc.proj_real]
    simp [normal,cos_sub]
  have he : ‖normal (a : Angle) - normal (b : Angle)‖^2 = (2 * sin ((b-a)/2))^2 := by
    rw [norm_sub_sq_real,norm_normal,norm_normal,hh]
    have hc := cos_two_mul' ((b-a)/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
    nlinarith [cos_sq_add_sin_sq ((b-a)/2)]
  have ht : |sin ((b-a)/2)| ≤ |(b-a)/2| := abs_sin_le_abs
  rw [abs_of_nonneg (by linarith : 0 ≤ (b-a)/2)] at ht
  have hl := abs_le.mp ht
  nlinarith [hl.1,hl.2,norm_nonneg (normal (a : Angle) - normal (b : Angle))]
end
end PoissonPolygons.Pardon.Sweep
