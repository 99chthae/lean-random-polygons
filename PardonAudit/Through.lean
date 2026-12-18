module
public import PardonAudit.Packing
public import PoissonPolygons.Preliminaries.ProjectionCone

open MeasureTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
open Body

def auditNormal (t : ℝ) : Angle := ((t + π/2 : ℝ) : Angle)
def through (K : Body) (p : Plane) (t : ℝ) := cut (auditNormal t) K (proj (auditNormal t) p)
def low (K : Body) (t r : ℝ) := (depth (auditNormal t) K ⁻¹' Iic r) ∩ K.carrier

variable (K : Body)

theorem low_meas (t r : ℝ) : MeasurableSet (low K t r) :=
  ((depth_continuous _ _).measurable measurableSet_Iic).inter K.compact.measurableSet

theorem through_sub {a b t : ℝ} (hb : b ≤ a + π) (ht : t ∈ Icc a b) (p : Plane) :
    through K p t ⊆ through K p a ∪ through K p b := by
  intro z hz
  have he : proj (auditNormal a) p ≤ proj (auditNormal a) z ∨
      proj (auditNormal b) p ≤ proj (auditNormal b) z := by
    rcases (ht.1.trans ht.2).eq_or_lt with he|ha
    · have h := ht.1.antisymm (ht.2.trans_eq he.symm)
      subst t
      exact Or.inl hz.1
    rcases hb.eq_or_lt with rfl|hs
    · have h (x : Plane) : proj (auditNormal (a+π)) x = -proj (auditNormal a) x := by
        unfold auditNormal
        rw [VisibleArc.proj_turn (a+π/2) (a+π+π/2),show a+π+π/2-(a+π/2) = π by ring]
        simp
      rw [h,h,neg_le_neg_iff]
      exact le_total _ _
    · exact proj_endpoint (a := a+π/2) (b := b+π/2) (t := t+π/2)
        (by linarith) (by linarith) ⟨by linarith [ht.1],by linarith [ht.2]⟩ hz.1
  exact he.imp (fun h => ⟨h,hz.2⟩) (fun h => ⟨h,hz.2⟩)

theorem depth_le_sum {a b t : ℝ} (hb : b ≤ a + π) (ht : t ∈ Icc a b) (p : Plane) :
    depth (auditNormal t) K p ≤ depth (auditNormal a) K p + depth (auditNormal b) K p :=
  (measureReal_mono (through_sub K hb ht p)
    (measure_union_ne_top (cut_finite _ _ _) (cut_finite _ _ _))).trans (measureReal_union_le _ _)

theorem low_sub {t : ℝ} {p : Plane} (hp : p ∈ K.carrier)
    (h : 1/2 ≤ depth (auditNormal t) K p) : low K t (1/2) ⊆ through K p t := by
  intro z hz
  refine ⟨?_,hz.2⟩
  by_contra! h'
  have he := tail_strict (auditNormal t) K (mem_image_of_mem _ hz.2)
    (mem_image_of_mem _ hp) (lt_of_not_ge h')
  exact he.not_ge (le_trans (show depth (auditNormal t) K z ≤ 1/2 from hz.1) h)

def PairDecay (μ : Measure Angle) (c B : ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → b ≤ a + π →
    volume.real (low K a 1 ∩ low K b 1) ≤ B * exp (-c * massTo μ a b)

variable {μ : Measure Angle} [IsFiniteMeasure μ] [NoAtoms μ] {c B : ℝ}

theorem high (hV : 1 ≤ K.V) (hc : 0 < c) (hB : 0 < B) (hd : PairDecay K μ c B)
    {a b u v : ℝ} (hb : b ≤ a + π) (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v)
    {p : Plane} (hp : p ∈ K.carrier)
    (hall : ∀ t ∈ Icc u v, 1/2 ≤ depth (auditNormal t) K p) :
    massTo μ u v ≤ 4 * (B * rowBound c) *
      (depth (auditNormal a) K p + depth (auditNormal b) K p) := by
  obtain ⟨n,t,hn,ht,ht'⟩ := samples μ huv
  let s (i : Fin n) := low K (t i) (1/2)
  have he (i j : Fin n) (hij : i ≤ j) :
      volume.real (s i ∩ s j) ≤ B * exp (-c * (rho i j : ℝ) / 3) := by
    obtain ⟨hi,hj⟩ := ht' i j hij
    have hh := hd _ _ hi (by linarith [(ht i).1,(ht j).2])
    have hs (k : Fin n) : s k ⊆ low K (t k) 1 :=
      fun x hx => ⟨le_trans (show depth _ K x ≤ 1/2 from hx.1) (by norm_num),hx.2⟩
    refine (measureReal_mono (inter_subset_inter (hs i) (hs j))
      (measure_ne_top_of_subset (inter_subset_left.trans inter_subset_right)
        K.compact.measure_lt_top.ne)).trans (hh.trans ?_)
    apply mul_le_mul_of_nonneg_left _ hB.le
    rw [exp_le_exp]
    nlinarith [show 0 ≤ (rho i j : ℝ) by positivity]
  have hr (i : Fin n) : ∑ j, volume.real (s i ∩ s j) ≤ B * rowBound c := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (cyclic_sum hc i) hB.le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rcases le_total i j with h|h
    · exact he i j h
    · rw [inter_comm,show rho i j = rho j i by unfold rho; rw [Nat.dist_comm]]
      exact he j i h
  have hs (i : Fin n) := (low_sub K hp (hall _ (ht i))).trans
    (through_sub K hb ⟨hu.trans (ht i).1,(ht i).2.trans hv⟩ p)
  have ha (i : Fin n) : volume.real (s i) = 1/2 := by
    let r : Icc 0 K.V := ⟨1/2, by norm_num, by linarith⟩
    simpa only [s,low,← sublevel_eq_cap,r] using cap_area (auditNormal (t i)) K r
  have hD := mul_pos hB (rowBound_pos hc)
  exact hn.le.trans ((packing _ (measure_union_ne_top (cut_finite _ _ _) (cut_finite _ _ _))
    s (fun i => low_meas _ _ _) hs ha hD hr).trans
      (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (by positivity)))

end
end PoissonPolygons.Pardon
