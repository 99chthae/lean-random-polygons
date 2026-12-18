module
public import PoissonPolygons.Preliminaries.Polygon
public import PoissonPolygons.Preliminaries.SideBijection

open Real Set Filter Topology TopologicalSpace
noncomputable section
namespace PoissonPolygons
@[expose] public section

namespace Polygon

theorem h_cont_joint : Continuous (fun p : Polygon × Angle => p.1.h p.2) := by
  have hc : Continuous (fun Q : Polygon => Q.val) :=
    continuous_subtype_val (p := fun S : Shape =>
      (interior (S : Set Plane)).Nonempty ∧ ∃ s : Finset Plane,
      convexHull ℝ (s : Set Plane) = (S : Set Plane))
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ := tendsto_iff_dist_tendsto_zero.mp ((hc.comp continuous_fst).tendsto p)
  have h₂ := tendsto_iff_dist_tendsto_zero.mp ((p.1.h_cont.comp continuous_snd).tendsto p)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (by simpa only [add_zero] using h₁.add h₂)
  apply Eventually.of_forall
  intro q
  refine (dist_triangle _ (p.1.h q.2) _).trans (add_le_add_left ?_ _)
  simpa only [NNReal.coe_one,one_mul] using
    (support_lipschitz q.2).dist_le_mul q.1.val p.1.val

theorem mem_iff_all (Q : Polygon) (z : Plane) :
    z ∈ Q.carrier ↔ ∀ θ, proj θ z ≤ Q.h θ := by
  refine ⟨fun hz θ => le_support Q.val.isCompact hz θ, fun hs => ?_⟩
  rw [← Q.hull]
  by_contra he
  obtain ⟨θ,hθ⟩ := exists_visible he
  exact ((Q.visible_iff z θ).mp hθ).not_ge (hs θ)

theorem isClosed_mem {X : Type} [TopologicalSpace X] {q : X → Polygon} {z : X → Plane}
    (hq : Continuous q) (hz : Continuous z) : IsClosed {x | z x ∈ (q x).carrier} := by
  simp only [mem_iff_all, setOf_forall]
  refine isClosed_iInter fun θ => isClosed_le ?_ ((h_cont_shape θ).comp hq)
  exact (proj θ).continuous.comp hz

end Polygon

/-- Project a closed relation along witnesses restricted to an open set. -/
theorem measurableSet_exists_open_closed {X Y : Type}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    {U : Set Y} (hU : IsOpen U) {R : Set (X × Y)} (hR : IsClosed R) :
    MeasurableSet {x | ∃ y ∈ U, (x,y) ∈ R} := by
  letI := hU.locallyCompactSpace
  obtain ⟨K,hK,he⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr
    (inferInstance : SigmaCompactSpace U)
  rw [← he]
  have hi : {x | ∃ y ∈ ⋃ n, K n, (x,y) ∈ R} =
      ⋃ n, Prod.fst '' {p : X × K n | (p.1,p.2.val) ∈ R} := by
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨n,⟨x,⟨y,hn⟩⟩,hxy,rfl⟩
    · intro h
      obtain ⟨n,⟨z,y⟩,hy,rfl⟩ := mem_iUnion.mp h
      exact ⟨y.val,mem_iUnion.mpr ⟨n,y.property⟩,hy⟩
  rw [hi]
  apply MeasurableSet.iUnion
  intro n
  letI := isCompact_iff_compactSpace.mp (hK n)
  exact (isClosedMap_fst_of_compactSpace _ (hR.preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).measurableSet

namespace Polygon

/-- Each side witness gives one lifted angle and two points of its face. -/
abbrev SideWitness (n : ℕ) := Fin n → ℝ × Plane × Plane

def admissible (n : ℕ) (b : ℝ) : Set (SideWitness n) :=
  {w | (∀ j, (w j).1 < b ∧ (w j).2.1 ≠ (w j).2.2) ∧
    ∀ j k, j ≠ k → ((w j).1 : Angle) ≠ ((w k).1 : Angle)}

theorem isOpen_admissible (n : ℕ) (b : ℝ) : IsOpen (admissible n b) := by
  unfold admissible
  rw [setOf_and]
  apply IsOpen.inter
  · rw [setOf_forall]
    refine isOpen_iInter_of_finite fun j => ?_
    rw [setOf_and]
    exact (isOpen_lt (continuous_apply j).fst continuous_const).inter
      (isOpen_ne_fun (continuous_apply j).snd.fst (continuous_apply j).snd.snd)
  · simp only [setOf_forall]
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k => ?_
    exact isOpen_iInter_of_finite fun _ =>
      isOpen_ne_fun (Angle.continuous_coe.comp (continuous_apply j).fst)
        (Angle.continuous_coe.comp (continuous_apply k).fst)

def faceRelation (n : ℕ) (a : ℝ) : Set (Polygon × SideWitness n) :=
  {p | ∀ j, a ≤ (p.2 j).1 ∧
    ((p.2 j).2.1 ∈ p.1.carrier ∧ proj (p.2 j).1 (p.2 j).2.1 = p.1.h (p.2 j).1) ∧
    ((p.2 j).2.2 ∈ p.1.carrier ∧ proj (p.2 j).1 (p.2 j).2.2 = p.1.h (p.2 j).1)}

set_option maxHeartbeats 450000 in
theorem isClosed_face {X : Type} [TopologicalSpace X] {q : X → Polygon}
    {t : X → ℝ} {z : X → Plane} (hq : Continuous q) (ht : Continuous t)
    (hz : Continuous z) :
    IsClosed {x | z x ∈ (q x).carrier ∧ proj (t x) (z x) = (q x).h (t x)} := by
  rw [setOf_and]
  have ha := Angle.continuous_coe.comp ht
  have hp : Continuous (fun x => proj (t x) (z x)) := by
    simp only [proj_eq]
    exact hz.inner (Body.continuous_normal.comp ha)
  have hh := h_cont_joint.comp (hq.prodMk ha)
  change Continuous (fun x => (q x).h (t x)) at hh
  exact (isClosed_mem hq hz).inter (isClosed_eq hp hh)

theorem isClosed_faceRelation (n : ℕ) (a : ℝ) : IsClosed (faceRelation n a) := by
  unfold faceRelation
  rw [setOf_forall]
  refine isClosed_iInter fun j => ?_
  have hw : Continuous (fun p : Polygon × SideWitness n => p.2 j) :=
    (continuous_apply j).comp continuous_snd
  rw [setOf_and,setOf_and]
  refine (isClosed_le continuous_const hw.fst).inter (IsClosed.inter ?_ ?_)
  · exact isClosed_face continuous_fst hw.fst hw.snd.fst
  · exact isClosed_face continuous_fst hw.fst hw.snd.snd

theorem ncard_ge_iff (Q : Polygon) (a b : ℝ) (n : ℕ) :
    n ≤ {θ | SideNormal Q.gen θ ∧ θ ∈ (fun t : ℝ => (t : Angle)) '' Ico a b}.ncard ↔
      ∃ w ∈ admissible n b, (Q,w) ∈ faceRelation n a := by
  let S := {θ | SideNormal Q.gen θ ∧ θ ∈ (fun t : ℝ => (t : Angle)) '' Ico a b}
  have hfull : (interior (convexHull ℝ (Q.gen : Set Plane))).Nonempty := Q.hull.symm ▸ Q.full
  have hf : S.Finite := (sideNormal_finite hfull).subset fun _ h => h.1
  letI := hf.fintype
  change n ≤ S.ncard ↔ _
  rw [ncard_def,encard,ENat.card_eq_coe_fintype_card,ENat.toNat_coe]
  conv_lhs => rw [← Fintype.card_fin n]
  constructor
  · intro hn
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hn
    have hex (j : Fin n) : ∃ t : ℝ, t ∈ Ico a b ∧ (t : Angle) = (f j).val :=
      (f j).property.2
    choose t ht he using hex
    have hp (j : Fin n) : {x ∈ Q.carrier | proj (t j) x = Q.h (t j)}.Nontrivial := by
      have hh := (sideNormal_iff_face Q.gen (f j).val).mp (f j).property.1
      rw [Q.hull,← he j] at hh
      exact hh
    choose x hx y hy hxy using hp
    refine ⟨fun j => (t j,x j,y j),⟨fun j => ⟨(ht j).2,hxy j⟩,?_⟩,
      fun j => ⟨(ht j).1,hx j,hy j⟩⟩
    intro j k hjk h
    exact hjk (f.injective (Subtype.ext ((he j).symm.trans (h.trans (he k)))))
  · rintro ⟨w,⟨hw,hd⟩,hr⟩
    have hs (j : Fin n) : ((w j).1 : Angle) ∈ S := by
      refine ⟨?_,(w j).1,⟨(hr j).1,(hw j).1⟩,rfl⟩
      rw [sideNormal_iff_face,Q.hull]
      exact ⟨_,(hr j).2.1,_,(hr j).2.2,(hw j).2⟩
    exact Fintype.card_le_of_injective (fun j => (⟨_, hs j⟩ : S)) fun j k h =>
      Classical.byContradiction fun hjk => hd j k hjk (congrArg Subtype.val h)

end Polygon

namespace Body.Division
variable {K : Body} {hV : 2 ≤ K.V} (d : K.Division hV)

theorem measurable_sideCount (i : Fin d.m) :
    Measurable fun Q : Polygon => {θ | SideNormal Q.gen θ ∧ θ ∈ d.I i}.ncard := by
  apply measurable_of_Ici
  intro n
  have he : {Q : Polygon | n ≤ {θ | SideNormal Q.gen θ ∧ θ ∈ d.I i}.ncard} =
      {Q : Polygon | ∃ w ∈ Polygon.admissible n (d.right i),
        (Q,w) ∈ Polygon.faceRelation n (d.a i)} :=
    Set.ext fun Q => Q.ncard_ge_iff (d.a i) (d.right i) n
  change MeasurableSet {Q : Polygon | n ≤ {θ | SideNormal Q.gen θ ∧ θ ∈ d.I i}.ncard}
  rw [he]
  exact measurableSet_exists_open_closed (Polygon.isOpen_admissible n (d.right i))
    (Polygon.isClosed_faceRelation n (d.a i))

theorem measurable_localCount (i : Fin d.m) :
    Measurable fun Q : Polygon => d.localCount i Q.gen := by
  have he (Q : Polygon) := d.localCount_full i (s := Q.gen) (by rw [Q.hull]; exact Q.full)
  simp_rw [he]
  exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (d.measurable_sideCount i)

end Body.Division
end
end PoissonPolygons
