module
public import PoissonPolygons.Preliminaries.Pardon
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases

open MeasureTheory Set Real
noncomputable section

namespace PoissonPolygons.Pardon
@[expose] public section

open Body

abbrev Transform := Plane ≃ᴬ[ℝ] Plane

abbrev lin (T : Transform) := T.toAffineEquiv.linear.toLinearMap

theorem lin_sub (T : Transform) (x y : Plane) :
    lin T (x - y) = T x - T y :=
  T.toAffineEquiv.toAffineMap.linearMap_vsub x y

theorem volume_affine (T : Transform) (h : |(lin T).det| = 1) (S : Set Plane) :
    volume (T '' S) = volume S := by
  have he : T '' S = (fun x => x + T 0) '' (lin T '' S) := by
    rw [Set.image_image]
    have eq (x : Plane) : lin T x + T 0 = T x := by
      simpa using congrArg (fun z => z + T 0) (lin_sub T x 0)
    simp_rw [eq]
  rw [he, image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap, h]
  simp

/-- The extra transport fact is proved locally from the determinant. -/
theorem affine_preserving (T : Transform) (h : (lin T).det = 1) :
    MeasurePreserving T volume volume := by
  refine ⟨T.continuous.measurable,?_⟩
  ext S hS
  rw [Measure.map_apply T.continuous.measurable hS]
  have he := volume_affine T (by rw [h,abs_one]) (T ⁻¹' S)
  rw [image_preimage_eq _ T.surjective] at he
  exact he.symm

def imageBody (T : Transform) (K : Body) : Body where
  carrier := T '' K.carrier
  compact := K.compact.image T.continuous
  convex := K.convex.affine_image T.toAffineEquiv.toAffineMap
  full := by
    change (interior (T.toHomeomorph '' K.carrier)).Nonempty
    rw [← T.toHomeomorph.image_interior]
    exact K.full.image _

def Carries (T : Transform) (a b : Angle) : Prop :=
  ∀ x y, proj a x ≤ proj a y ↔ proj b (T x) ≤ proj b (T y)

theorem area_image {T : Transform} (hT : MeasurePreserving T volume volume) (s : Set Plane) :
    volume.real (T '' s) = volume.real s := by
  have h := hT.measure_preimage_emb T.toHomeomorph.measurableEmbedding (T '' s)
  rw [Set.preimage_image_eq _ T.injective] at h
  exact congrArg ENNReal.toReal h.symm

theorem depth_image {T : Transform} {a b : Angle} (hT : MeasurePreserving T volume volume)
    (h : Carries T a b) (K : Body) (x : Plane) :
    depth b (imageBody T K) (T x) = depth a K x := by
  have eq : cut b (imageBody T K) (proj b (T x)) = T '' cut a K (proj a x) := by
    ext z
    constructor
    · rintro ⟨hl, y, hy, rfl⟩
      exact ⟨y, ⟨(h x y).mpr hl, hy⟩, rfl⟩
    · rintro ⟨y, ⟨hl, hy⟩, rfl⟩
      exact ⟨(h x y).mp hl, y, hy, rfl⟩
  rw [depth, tailArea, eq, area_image hT]
  rfl

abbrev one (K : Body) (hv : 2 ≤ K.V) : Icc 0 K.V := K.oneArea hv

def Half (K : Body) (hv : 2 ≤ K.V) (a b : Angle) : Prop :=
  volume.real (cap a K (one K hv) ∩ cap b K (one K hv)) = 1/2

theorem half_image {T : Transform} {a b c d : Angle} (hT : MeasurePreserving T volume volume)
    (ha : Carries T a c) (hb : Carries T b d) {K : Body} {hv : 2 ≤ K.V}
    (h : Half K hv a b) (hv' : 2 ≤ (imageBody T K).V) : Half (imageBody T K) hv' c d := by
  have eq {p q : Angle} (hp : Carries T p q) :
      cap q (imageBody T K) (one _ hv') = T '' cap p K (one K hv) := by
    rw [← sublevel_eq_cap, ← sublevel_eq_cap]
    ext z
    constructor
    · rintro ⟨hl, y, hy, rfl⟩
      change depth q (imageBody T K) (T y) ≤ 1 at hl
      rw [depth_image hT hp] at hl
      exact ⟨y, ⟨hl,hy⟩, rfl⟩
    · rintro ⟨y, ⟨hl,hy⟩, rfl⟩
      refine ⟨?_, y, hy, rfl⟩
      change depth q (imageBody T K) (T y) ≤ 1
      rwa [depth_image hT hp]
  rw [Half, eq ha, eq hb, ← image_inter T.injective, area_image hT]
  exact h

def mirrorIso : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := !₂[x 0, -x 1]
  invFun x := !₂[x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

def mirror : Transform := mirrorIso.toContinuousLinearEquiv.toContinuousAffineEquiv

theorem mirror_dir (a : ℝ) : Carries mirror (a : Angle) ((-a : ℝ) : Angle) := by
  have eq (x : Plane) : proj ((-a : ℝ) : Angle) (mirror x) = proj (a : Angle) x := by
    change proj _ (!₂[x 0, -x 1] : Plane) = _
    simp [proj_eq, EuclideanSpace.inner_eq_star_dotProduct, normal, dotProduct, Fin.sum_univ_two]
  intro x y
  rw [eq, eq]

/-- The area and width through p. The angle argument is the outer normal. -/
abbrev depthAt (S : Set Plane) (a : Angle) (p : Plane) := areaAt S p a

def width (S : Set Plane) (a : Angle) (p : Plane) :=
  Metric.diam {z ∈ S | proj a z = proj a p}

/-- Pardon (3.1), in the rotated parameter. The chord is the level set of depth.
The zero branch at exp(-area) matters for bodies with a flat opposite face. -/
abbrev f (S : Set Plane) (a : Angle) (x : ℝ) := chordLength S x a

def BoundedConvex (S : Set Plane) : Prop := Bornology.IsBounded S ∧ Convex ℝ S

/-- Pardon, Lemma 3.6 (where the quotient is defined). -/
def Lemma36 : Prop :=
  ∀ (S : Set Plane), BoundedConvex S → ∀ (a : Angle) (x y : ℝ),
    0 < y → y ≤ x → x < 1 → f S a y / √(-log y) ≤ f S a x / √(-log x)

/-- Pardon, Lemma 3.7. -/
def Lemma37 : Prop :=
  ∀ (S : Set Plane), BoundedConvex S → ∀ (a : Angle) (x y : ℝ),
    0 < x → x ≤ y → y ≤ 1 → 2 * log (1/x) ≤ volume.real S → f S a y ≤ 2 * f S a x

theorem f_at_point {K : Body} {a : Angle} {p : Plane} (hp : p ∈ K.carrier)
    (hlt : depth a K p < K.V) :
    f K.carrier a (exp (-depth a K p)) = width K.carrier a p := by
  have hh : exp (-volume.real K.carrier) < exp (-depth a K p) :=
    exp_lt_exp.mpr (neg_lt_neg hlt)
  rw [f, chordLength, if_pos hh, one_div, log_inv, log_exp, neg_neg, width]
  congr 1
  ext x
  change x ∈ K.carrier ∧ depth a K x = depth a K p ↔
    x ∈ K.carrier ∧ proj a x = proj a p
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨hx, (tail_strict a K).injOn (mem_image_of_mem _ hx) (mem_image_of_mem _ hp) h⟩
  · rintro ⟨hx,h⟩
    exact ⟨hx, congrArg (tailArea a K) h⟩

theorem width_bound (h36 : Lemma36) (h37 : Lemma37)
    {K : Body} (hv : 2 ≤ K.V) {a : Angle} {p : Plane} (hp : p ∈ K.carrier)
    (hlt : depth a K p < K.V) {R : ℝ} (hR : 1 ≤ R) (hu : f K.carrier a (exp (-1)) ≤ R) :
    width K.carrier a p ^ 2 ≤ 4 * R ^ 2 * (1 + depth a K p) := by
  have hK : BoundedConvex K.carrier := ⟨K.compact.isBounded, K.convex⟩
  have hd := (depth_bounds a K p).1
  have hw : 0 ≤ width K.carrier a p := Metric.diam_nonneg
  rcases le_total (depth a K p) 1 with h|h
  · have hb := h37 _ hK a (exp (-1)) (exp (-depth a K p)) (exp_pos _)
      (exp_le_exp.mpr (neg_le_neg h)) (exp_le_one_iff.mpr (neg_nonpos.mpr hd))
      (by rw [one_div, log_inv, log_exp, neg_neg, mul_one]; exact hv)
    rw [f_at_point hp hlt] at hb
    have hu' : width K.carrier a p ≤ 2 * R := by linarith
    nlinarith [mul_nonneg (sq_nonneg R) hd]
  · have hb := h36 _ hK a (exp (-1)) (exp (-depth a K p)) (exp_pos _)
      (exp_le_exp.mpr (neg_le_neg h)) (exp_lt_one_iff.mpr (by norm_num))
    rw [f_at_point hp hlt, log_exp, log_exp, neg_neg, neg_neg, sqrt_one, div_one] at hb
    have hu' := (div_le_iff₀ (sqrt_pos.2 (zero_lt_one.trans_le h))).mp (hb.trans hu)
    have hs := pow_le_pow_left₀ hw hu' 2
    rw [mul_pow, sq_sqrt hd] at hs
    nlinarith [mul_nonneg (sq_nonneg R) hd]

def H (a : Angle) (p : Plane) := {z | proj a p ≤ proj a z}
def C (S : Set Plane) (a : Angle) (p : Plane) := H a p ∩ S

/-- Outward normal belonging to Pardon's oriented tangent angle t. -/
def outward (t : ℝ) : Angle := ((t + π/2 : ℝ) : Angle)

abbrev firstDir := outward 0
abbrev secondDir := outward (π/2)

/-- Pardon, §6, p. 12 before (6.3). The two caps can come from different bodies.
The middle compatibility conditions are those of Definition 5.3. -/
def StandardPosition : Prop :=
  ∀ (S U : Set Plane), BoundedConvex S → BoundedConvex U →
    2 ≤ volume.real S → 2 ≤ volume.real U →
    ∀ (t u : ℝ), t < u → u < t + π →
    ∀ (x y : Plane), x ∈ S → y ∈ U →
    depthAt S (outward t) x = 1 → depthAt U (outward u) y = 1 →
    volume.real (C S (outward t) x ∩ C U (outward u) y) = 1/2 →
    H (outward t) x ∩ C U (outward u) y = C S (outward t) x ∩ C U (outward u) y →
    C S (outward t) x ∩ H (outward u) y = C S (outward t) x ∩ C U (outward u) y →
    ∃ T : Transform, T.toAffineEquiv.linear.toLinearMap.det = 1 ∧
      Carries T (outward t) firstDir ∧ Carries T (outward u) secondDir ∧
      width (T '' S) firstDir (T x) = width (T '' U) secondDir (T y)

/-- Pardon, §6, p. 13. Uniform flat-part bounds and (6.7) in Figure 8 coordinates.
Keep the angle and cotangent as printed. The positive part is taken locally. -/
def Equation67 : Prop :=
  ∃ R ω : ℝ, 1 ≤ R ∧ 0 < ω ∧ ∀ (S : Set Plane), BoundedConvex S →
    2 ≤ volume.real S → ∀ (x y : Plane), x ∈ S → y ∈ S →
    depthAt S firstDir x = 1 → depthAt S secondDir y = 1 →
    volume.real (C S firstDir x ∩ C S secondDir y) = 1/2 →
    width S firstDir x = width S secondDir y →
    width S firstDir x ≤ R ∧ width S secondDir y ≤ R ∧
    ∀ p ∈ S, volume.real (C S secondDir p \ C S firstDir p) ≤
      (2 + R^2 + R^2 * cot ω) + width S firstDir p ^ 2 * cot ω

theorem unit_point (K : Body) (hv : 2 ≤ K.V) (a : Angle) :
    ∃ x ∈ K.carrier, depth a K x = 1 ∧ C K.carrier a x = cap a K (one K hv) := by
  let r := one K hv
  obtain ⟨⟨x,hx,he⟩, ha⟩ := (level_exists_unique a K r.property).choose_spec.1
  refine ⟨x, hx, ?_, ?_⟩
  · rw [depth, he]
    exact ha
  · change cut a K (proj a x) = _
    rw [he]
    rfl

theorem small_cut_area {K : Body} (a b : Angle) (p : Plane) :
    depth b K p ≤ depth a K p + volume.real (C K.carrier b p \ C K.carrier a p) := by
  have ha : volume.real (C K.carrier b p ∩ C K.carrier a p) ≤ depth a K p :=
    measureReal_mono inter_subset_right (cut_finite a K _)
  have he : volume.real (C K.carrier b p \ C K.carrier a p) +
      volume.real (C K.carrier b p ∩ C K.carrier a p) = depth b K p :=
    measureReal_diff_add_inter (cut_meas a K _) (cut_finite b K _)
  linarith

theorem bound_arithmetic {a b d w R k : ℝ} (ha : 0 ≤ a)
    (hk : 0 ≤ k) (h1 : b ≤ a + d) (h2 : d ≤ (2 + R^2 + R^2*k) + w^2*k)
    (h3 : w^2 ≤ 4 * R^2 * (1+a)) :
    b ≤ (1 + (2 + R^2 + R^2*k) + 4*R^2*k) * (1+a) := by
  have B : 0 ≤ 2 + R^2 + R^2*k := by positivity
  linarith [mul_nonneg B ha, mul_le_mul_of_nonneg_right h3 hk]

theorem one_direction (h36 : Lemma36) (h37 : Lemma37) (hs : StandardPosition)
    (h67 : Equation67) :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (K : Body) (hv : 2 ≤ K.V) (a b : ℝ),
      a < b → b < a + π → Half K hv a b →
      ∀ p ∈ K.carrier, depth b K p ≤ H₀ * (1 + depth a K p) := by
  obtain ⟨R,ω,hR,_,he⟩ := h67
  let k := max (cot ω) 0
  have hk : 0 ≤ k := le_max_right _ _
  have hw : cot ω ≤ k := le_max_left _ _
  refine ⟨1 + (2 + R^2 + R^2*k) + 4*R^2*k, by positivity, ?_⟩
  intro K hv a b hab hba hc p hp
  obtain ⟨x,hx,ha,cx⟩ := unit_point K hv a
  obtain ⟨y,hy,hb,cy⟩ := unit_point K hv b
  have hK : BoundedConvex K.carrier := ⟨K.compact.isBounded, K.convex⟩
  have norm := hs _ _ hK hK hv hv (a-π/2) (b-π/2) (by linarith) (by linarith) x y hx hy
  simp only [outward, sub_add_cancel] at norm
  obtain ⟨T,hdet,hTa,hTb,heq⟩ := norm ha hb (by rw [cx, cy]; exact hc)
    (by unfold C; ext z; simp only [mem_inter_iff]; tauto)
    (by unfold C; ext z; simp only [mem_inter_iff]; tauto)
  have ht := affine_preserving T hdet
  let L := imageBody T K
  have hvL : 2 ≤ L.V := hv.trans (area_image ht K.carrier).symm.le
  have hLa : depth firstDir L (T x) = 1 := (depth_image ht hTa K x).trans ha
  have hLb : depth secondDir L (T y) = 1 := (depth_image ht hTb K y).trans hb
  have hLC : volume.real (C L.carrier firstDir (T x) ∩ C L.carrier secondDir (T y)) = 1/2 := by
    have unit_eq {z : Plane} {d : Angle} (hz : z ∈ K.carrier) (hd : depth d L (T z) = 1) :
        C L.carrier d (T z) = cap d L (one L hvL) := by
      have hh := (level_exists_unique d L (one L hvL).property).choose_spec.2
        (proj d (T z)) ⟨mem_image_of_mem _ (mem_image_of_mem T hz), hd⟩
      change cut d L (proj d (T z)) = _
      rw [hh]
      rfl
    rw [unit_eq hx hLa, unit_eq hy hLb]
    exact half_image ht hTa hTb hc hvL
  have hTx : T x ∈ L.carrier := mem_image_of_mem _ hx
  have hTp : T p ∈ L.carrier := mem_image_of_mem _ hp
  obtain ⟨hxu,_,hd⟩ := he L.carrier ⟨L.compact.isBounded,L.convex⟩ hvL (T x) (T y)
    hTx (mem_image_of_mem _ hy) hLa hLb hLC heq
  have hu : f L.carrier firstDir (exp (-1)) ≤ R := by
    rwa [← hLa, f_at_point hTx (show depth firstDir L (T x) < L.V by linarith)]
  rw [← depth_image ht hTa, ← depth_image ht hTb]
  have h0 := (depth_bounds firstDir L (T p)).1
  rcases lt_or_ge (depth firstDir L (T p)) L.V with hlt | hlt
  · exact bound_arithmetic h0 hk (small_cut_area firstDir secondDir (T p)) ((hd (T p) hTp).trans
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left hw (sq_nonneg _))))
      (width_bound h36 h37 hvL hTp hlt hR hu)
  · have h1 : 1 ≤ 1 + (2 + R^2 + R^2*k) + 4*R^2*k := by
      linarith [sq_nonneg R, mul_nonneg (sq_nonneg R) hk]
    exact ((depth_bounds secondDir L (T p)).2.trans hlt).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by positivity) h1))

/-- Lemma 2.1, equation (2.5) (`eq:depth-comparison`). The same uniform
constant works for both orders and for all points, including on flat faces. -/
theorem lemma21_depth (h36 : Lemma36) (h37 : Lemma37) (hs : StandardPosition)
    (h67 : Equation67) :
    ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ (K : Body) (hv : 2 ≤ K.V) (a b : ℝ),
      a < b → b < a + π → Half K hv a b →
      ∀ p ∈ K.carrier, depth b K p ≤ H₀ * (1 + depth a K p) ∧
        depth a K p ≤ H₀ * (1 + depth b K p) := by
  obtain ⟨H₀,hH,h⟩ := one_direction h36 h37 hs h67
  refine ⟨H₀,hH,?_⟩
  intro K hv a b hab hba hc p hp
  refine ⟨h K hv a b hab hba hc p hp, ?_⟩
  have hm : MeasurePreserving mirror volume volume := mirrorIso.measurePreserving
  have hv' : 2 ≤ (imageBody mirror K).V := hv.trans (area_image hm K.carrier).symm.le
  have hc' : Half K hv b a := by rw [Half, inter_comm]; exact hc
  have hm' := half_image hm (mirror_dir b) (mirror_dir a) hc' hv'
  have he := h _ hv' (-b) (-a) (by linarith) (by linarith) hm' (mirror p)
    (mem_image_of_mem mirror hp)
  rwa [depth_image hm (mirror_dir a), depth_image hm (mirror_dir b)] at he

end
end PoissonPolygons.Pardon
