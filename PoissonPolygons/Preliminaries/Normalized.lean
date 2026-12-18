module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PoissonPolygons.Preliminaries.Depth
public import PoissonPolygons.Preliminaries.ProjectionCone
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.VietorisTopology

/-! The boundedness step of the single-cap discussion at L708–723.
This separate argument starts after the affine normalization. -/

open MeasureTheory Real Set TopologicalSpace
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
open Body

theorem vertical (p : Plane) : proj firstDir p = p 1 := by
  simp [firstDir,outward,VisibleArc.proj_real]

/-- Every intervening horizontal line contains its central point by convexity.
The unit base contributes its midpoint, including at the bottom level. -/
theorem center_mem {K : Body} {h y : ℝ} (hb : !₂[(1:ℝ)/2,0] ∈ K.carrier)
    (ht : !₂[(1:ℝ)/2,h] ∈ K.carrier) (hy : y ∈ Icc 0 h) :
    !₂[(1:ℝ)/2,y] ∈ K.carrier := by
  rcases hy.1.eq_or_lt with he|he
  · rwa [← he]
  have hh := he.trans_le hy.2
  have ht' := K.convex hb ht (sub_nonneg.mpr ((div_le_one hh).mpr hy.2))
    (div_nonneg he.le hh.le) (sub_add_cancel 1 (y/h))
  convert ht' using 1
  ext i
  fin_cases i <;> simp <;> field_simp
  ring

/-- The area under the apex is at least half the height. The horizontal
slice parameter y/h gives two affine side points, including the base. -/
theorem normalized_height {K : Body} {h : ℝ}
    (hl : !₂[(0:ℝ),0] ∈ K.carrier) (hr : !₂[(1:ℝ),0] ∈ K.carrier)
    (ht : !₂[(1:ℝ)/2,h] ∈ K.carrier) (ha : volume.real (cut firstDir K 0) = 1) :
    h ≤ 2 := by
  by_cases hh : 0 < h
  · let f (y : ℝ) := y/h/2
    let g (y : ℝ) := 1 - y/h/2
    let T := regionBetween f g (Icc 0 h)
    have hm : MeasurableSet T :=
      measurableSet_regionBetween (by unfold f; fun_prop) (by unfold g; fun_prop) measurableSet_Icc
    have hu : MeasurePreserving (fun p : Plane => (p 1,p 0)) volume volume :=
      Measure.measurePreserving_swap.comp ((volume_preserving_finTwoArrow ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)))
    have hs : (fun p : Plane => (p 1,p 0)) ⁻¹' T ⊆ cut firstDir K 0 := by
      intro p hp
      change p 1 ∈ Icc 0 h ∧ p 0 ∈ Ioo (p 1/h/2) (1-p 1/h/2) at hp
      refine ⟨show 0 ≤ proj firstDir p by rw [vertical]; exact hp.1.1,?_⟩
      let u := p 1/h
      have u₀ : 0 ≤ u := div_nonneg hp.1.1 hh.le
      have h₁ : u/2 < p 0 := hp.2.1
      have h₂ : p 0 < 1-u/2 := hp.2.2
      have hu' : 0 < 1-u := by linarith
      let x := (p 0-u/2)/(1-u)
      have hx : 0 ≤ x := div_nonneg (by linarith) hu'.le
      have hx' : x ≤ 1 := (div_le_one hu').mpr (by linarith)
      have hb := K.convex hl hr (sub_nonneg.mpr hx') hx (sub_add_cancel 1 x)
      have hp' := K.convex hb ht hu'.le u₀ (sub_add_cancel 1 u)
      convert hp' using 1
      ext i
      fin_cases i
      · simp [x]
        field_simp
        ring
      · simp [u,hh.ne']
    have hv (y : ℝ) (hy : y ∈ Icc 0 h) : f y ≤ g y := by
      unfold f g
      linarith [(div_le_one hh).mpr hy.2]
    have he : volume T = ENNReal.ofReal (h/2) := by
      change volume.prod volume (regionBetween f g (Icc 0 h)) = _
      rw [volume_regionBetween_eq_integral
        (ContinuousOn.integrableOn_compact isCompact_Icc (by unfold f; fun_prop))
        (ContinuousOn.integrableOn_compact isCompact_Icc (by unfold g; fun_prop))
        measurableSet_Icc hv,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hh.le]
      have he : g - f = fun y => 1 - h⁻¹*y := by
        funext y
        simp only [Pi.sub_apply,g,f,div_eq_mul_inv]
        ring
      rw [he,intervalIntegral.integral_sub intervalIntegrable_const
        ((show Continuous (fun x : ℝ => h⁻¹*x) by fun_prop).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul _ (fun x : ℝ => x),integral_id,
        intervalIntegral.integral_const,smul_eq_mul]
      congr 1
      field_simp
      ring
    have hi := measureReal_mono (μ := volume) hs (cut_finite firstDir K 0)
    rw [ha,measureReal_def,hu.measure_preimage hm.nullMeasurableSet,he,
      ENNReal.toReal_ofReal (by positivity)] at hi
    linarith
  · linarith

def normalized (S : NonemptyCompacts Plane) : Prop :=
  ∃ (K : Body) (h : ℝ), 2 ≤ K.V ∧
    !₂[(0:ℝ),0] ∈ K.carrier ∧ !₂[(1:ℝ),0] ∈ K.carrier ∧ !₂[(1:ℝ)/2,h] ∈ K.carrier ∧
    depth firstDir K !₂[(1:ℝ)/2,0] = 1 ∧ width K.carrier firstDir !₂[(1:ℝ)/2,0] = 1 ∧
    (S : Set Plane) = cut firstDir K 0 ∧ ∀ p ∈ S, p 1 ≤ h

theorem normalized_box (h37 : Lemma37) {S : NonemptyCompacts Plane} (hs : normalized S)
    {p : Plane} (hp : p ∈ S) : |p 0 - 1/2| ≤ 2 ∧ p 1 ∈ Icc 0 2 := by
  obtain ⟨K,h,hv,hl,hr,ht,hd,hw,hS,hmax⟩ := hs
  have hb : !₂[(1:ℝ)/2,0] ∈ K.carrier := by
    have hc := K.convex hl hr (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)
    convert hc using 1
    ext i
    fin_cases i <;> norm_num
  have hh := normalized_height hl hr ht (by
    unfold depth tailArea at hd
    simpa [vertical] using hd)
  have hy := hmax p hp
  have hcut : p ∈ cut firstDir K 0 := hS ▸ (show p ∈ (S : Set Plane) from hp)
  have hy' : 0 ≤ p 1 := (vertical p) ▸ (show 0 ≤ proj firstDir p from hcut.1)
  have hu : depth firstDir K p ≤ 1 := by
    rw [← hd]
    apply PoissonPolygons.depth_mono_proj
    simpa [vertical] using hy'
  have hf := h37 K.carrier ⟨K.compact.isBounded,K.convex⟩ firstDir
    (exp (-1)) (exp (-depth firstDir K p)) (exp_pos _) (exp_le_exp.mpr (neg_le_neg hu))
    (exp_le_one_iff.mpr (neg_nonpos.mpr (depth_bounds _ _ _).1))
    (by rw [one_div,log_inv,log_exp,neg_neg,mul_one]; exact hv)
  have hbase := f_at_point (a := firstDir) hb (by linarith)
  rw [hd,hw] at hbase
  rw [hbase,f_at_point hcut.2 (by linarith),mul_one] at hf
  let q : Plane := !₂[1/2,p 1]
  have hq : q ∈ K.carrier := center_mem hb ht ⟨hy',hy⟩
  have he : proj firstDir q = proj firstDir p := by simp [vertical,q]
  have hdist : dist p q ≤ width K.carrier firstDir p :=
    Metric.dist_le_diam_of_mem (K.compact.isBounded.subset inter_subset_left)
      ⟨hcut.2,rfl⟩ ⟨hq,he⟩
  refine ⟨le_trans ?_ (hdist.trans hf),hy',hy.trans hh⟩
  rw [dist_eq_norm]
  simp [EuclideanSpace.norm_eq,Fin.sum_univ_two,q,Real.sqrt_sq_eq_abs]

theorem normalized_precompact (h37 : Lemma37) :
    IsCompact (closure {S : NonemptyCompacts Plane | normalized S}) := by
  have h := NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall (0 : Plane) 4)
  refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
  intro S hs p hp
  obtain ⟨hx,hy⟩ := normalized_box h37 hs hp
  rw [Metric.mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  apply Real.sqrt_le_iff.mpr
  rw [abs_le] at hx
  simp only [Real.norm_eq_abs,sq_abs]
  exact ⟨by norm_num, by nlinarith [hy.1,hy.2]⟩


/-- Translation of the geometric normalization in the text, with the entire
cutting chord specified by its Euclidean coordinates. -/
theorem normalized_of_unit_chord {K : Body} (hv : 2 ≤ K.V)
    {S : NonemptyCompacts Plane} (hs : (S : Set Plane) = cut firstDir K 0)
    (ha : volume.real (S : Set Plane) = 1)
    (hc : ∀ p : Plane, p 1 = 0 → (p ∈ K.carrier ↔ p 0 ∈ Icc 0 1))
    {h : ℝ} (ht : !₂[(1:ℝ)/2,h] ∈ S) (hm : ∀ p ∈ S, p 1 ≤ h) :
    normalized S := by
  let l : Plane := !₂[0,0]
  let r : Plane := !₂[1,0]
  have hl : l ∈ K.carrier := (hc l rfl).mpr ⟨le_rfl,zero_le_one⟩
  have hr : r ∈ K.carrier := (hc r rfl).mpr ⟨zero_le_one,le_rfl⟩
  have hu : !₂[(1:ℝ)/2,h] ∈ cut firstDir K 0 := hs ▸ ht
  refine ⟨K,h,hv,hl,hr,hu.2,?_,?_,hs,hm⟩
  · rw [hs] at ha
    simpa [depth,tailArea,vertical] using ha
  unfold width
  simp only [vertical]
  change Metric.diam {z ∈ K.carrier | z 1 = 0} = 1
  have hd (p q : Plane) (hp : p 1 = 0) (hq : q 1 = 0) :
      dist p q = |p 0 - q 0| := by
    rw [dist_eq_norm]
    simp [EuclideanSpace.norm_eq,Fin.sum_univ_two,hp,hq,Real.sqrt_sq_eq_abs]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one ?_) ?_
  · intro p hp q hq
    rw [hd p q hp.2 hq.2,abs_le]
    obtain ⟨ha,hb⟩ := (hc p hp.2).mp hp.1
    obtain ⟨ha',hb'⟩ := (hc q hq.2).mp hq.1
    constructor <;> linarith
  · have hh : dist l r = 1 := by rw [hd l r rfl rfl]; simp [l,r]
    rw [← hh]
    exact Metric.dist_le_diam_of_mem (K.compact.isBounded.subset inter_subset_left)
      ⟨hl,rfl⟩ ⟨hr,rfl⟩

end
end PoissonPolygons.Pardon
