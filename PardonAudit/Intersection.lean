module
public import PardonAudit.Repair
public import PardonAudit.Normalize
public import PardonAudit.Endpoint
public import PardonAudit.Dyadic
public import PardonAudit.Transport

/-! # Unit-cap intersection and the weighted overlap integral -/

open MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
open Body Lift

theorem unit_cap_compact (K : Body) (hv : 1 < K.V) (a : Angle) :
    IsCompact (cap a K ⟨1,zero_le_one,hv.le⟩) :=
  K.compact.inter_left (isClosed_le continuous_const (proj a).continuous)

theorem unit_cap_convex (K : Body) (hv : 1 < K.V) (a : Angle) :
    Convex ℝ (cap a K ⟨1,zero_le_one,hv.le⟩) :=
  (convex_halfSpace_ge (proj a).isLinear _).inter K.convex

theorem unit_cap_image (K : Body) (hv : 1 < K.V) {T : Transform}
    (hd : (lin T).det = 1) (hv' : 1 < (imageBody T K).V)
    {a b : Angle} (ha : Carries T a b) {p : Plane}
    (hp : p ∈ cap a K ⟨1,zero_le_one,hv.le⟩) :
    T p ∈ cap b (imageBody T K) ⟨1,zero_le_one,hv'.le⟩ := by
  rw [← sublevel_eq_cap] at hp ⊢
  refine ⟨?_,mem_image_of_mem T hp.2⟩
  change depth b (imageBody T K) (T p) ≤ 1
  rw [depth_image (affine_preserving T hd) ha]
  exact hp.1

theorem normalized_length {w L r : ℝ} (hr : 0 < r) (h : w ≤ 64*r^2)
    (hL : 0 ≤ L) (hl : L ≤ 16 / r) : w * L^2 ≤ 16384 := by
  have he := pow_le_pow_left₀ (mul_nonneg hL hr.le) ((le_div_iff₀ hr).mp hl) 2
  calc
    _ ≤ 64*r^2 * L^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = 64 * (L*r)^2 := by ring
    _ ≤ 64 * 16^2 := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = _ := by norm_num

/-- Pardon (2011), Lemma 7.3. The direction measure is that of the original
bounded set. Closure is used for normalization and gives an upper bound on
the transported mass. -/
theorem lemma73 : Lemma73 := by
  obtain ⟨c,B,hc,hB,H⟩ := dyadic_overlap (C := 16384) (by norm_num)
  refine ⟨c,max 1 B,hc,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro S hs hcv _hv a b hab hb
  rcases le_or_gt (volume.real S) 1 with hm|hm
  · have hf : volume S ≠ ⊤ :=
      measure_ne_top_of_subset subset_closure hs.isCompact_closure.measure_ne_top
    have hu : unitSet S a ∩ unitSet S b ⊆ S := inter_subset_left.trans inter_subset_right
    rw [(small hs hm a b).2,mul_zero,exp_zero,mul_one]
    exact (measureReal_mono hu hf).trans (hm.trans (le_max_left _ _))
  have hz := hcv.addHaar_frontier (volume : Measure Plane)
  have he := closure_ae_eq_of_null_frontier hz
  have hi : (interior S).Nonempty := by
    by_contra! h'
    have h₀ := measure_interior_of_null_frontier hz
    rw [h',measure_empty] at h₀
    simp [measureReal_def,← h₀] at hm
    linarith
  let K : Body := ⟨closure S,hs.isCompact_closure,hcv.closure,
    hi.mono (interior_mono subset_closure)⟩
  have hV : 1 < K.V := by
    change 1 < volume.real (closure S)
    rwa [measureReal_def,measure_congr he]
  have hae : K.carrier =ᵐ[volume] S := he
  have ha (p : Plane) (t : ℝ) : A S p t = depth (n t) K p := by
    unfold A areaAt depth tailArea cut
    simp only [measureReal_def]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hae] with z hz'
    exact propext (and_congr Iff.rfl (iff_of_eq hz'.symm))
  let U (t : ℝ) := cap (n t) K ⟨1,zero_le_one,hV.le⟩
  let E := U a ∩ U b
  have hsub (t : ℝ) : unitSet S t ⊆ U t := by
    intro p hp
    unfold U
    rw [← sublevel_eq_cap]
    exact ⟨le_trans (ha p t).symm.le hp.1,subset_closure hp.2⟩
  have hec : IsCompact E :=
    (unit_cap_compact K hV (n a)).inter (unit_cap_compact K hV (n b))
  have hev : Convex ℝ E :=
    (unit_cap_convex K hV (n a)).inter (unit_cap_convex K hV (n b))
  refine (measureReal_mono (inter_subset_inter (hsub a) (hsub b)) hec.measure_ne_top).trans ?_
  have hw : volume.real E ≤ 1 :=
    (measureReal_mono inter_subset_left (unit_cap_compact K hV (n a)).measure_ne_top).trans_eq
      (cap_area (n a) K ⟨1,zero_le_one,hV.le⟩)
  rcases le_or_gt (volume.real E) 0 with hw₀|hw₀
  · exact hw₀.trans (mul_nonneg (hB.le.trans (le_max_right _ _)) (exp_pos _).le)
  obtain ⟨T,hd,r,hr,hw',hdisk⟩ := normalize64 hec hev hw₀
  obtain ⟨u,v,huv,hv',hu,hv'',hM⟩ :=
    Lift.transport K hV (show S ⊆ K.carrier from subset_closure) ha hab hb T hd
  let Q := imageBody T K
  have hQ : 1 < Q.V := hV.trans_eq (area_image (affine_preserving T hd) K.carrier).symm
  have hd' : Metric.closedBall (0 : Plane) r ⊆
      cap u Q ⟨1,zero_le_one,hQ.le⟩ ∩ cap v Q ⟨1,zero_le_one,hQ.le⟩ := by
    intro z hz'
    obtain ⟨p,hp,rfl⟩ := hdisk hz'
    exact ⟨unit_cap_image K hV hd hQ hu hp.1,unit_cap_image K hV hd hQ hv'' hp.2⟩
  obtain ⟨β,hβ⟩ := endpoint_bound Q hQ huv hv' hr hd'
  let L := fun t : ℝ => chordLength Q.carrier (exp (-1)) t
  have hL (t : ℝ) : 0 ≤ L t := by
    unfold L chordLength
    split
    · exact Metric.diam_nonneg
    exact le_rfl
  refine (H u v (volume.real E) L β huv hv' hw₀ hw ?_).trans ?_
  · intro t ht
    obtain ⟨hl,i,hi'⟩ := hβ t ht
    exact ⟨normalized_length hr hw' (hL t) hl,i,hi'.trans (by norm_num)⟩
  exact mul_le_mul (le_max_right _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hM (neg_nonpos.mpr hc.le))) (exp_pos _).le
        (hB.le.trans (le_max_right _ _))

theorem lemma74 : Lemma74 := lemma74_of_lemma73 lemma73

end
end PoissonPolygons.Pardon
