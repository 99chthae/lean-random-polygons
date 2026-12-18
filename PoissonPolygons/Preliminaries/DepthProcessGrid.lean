module
public import PoissonPolygons.Preliminaries.DepthProcessFixed
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal NNReal Classical
noncomputable section
namespace PoissonPolygons.Body.Strip
@[expose] public section
variable {K : Body} {P : Measure K.States} [IsProbabilityMeasure P] (a : Angle)

def future (g : ℝ → ℝ) (s t : K.States) :=
  (R a s,K.afterDepth a (g (R a s)) t)

theorem future_meas {X : Type*} [MeasurableSpace X] {u v : X → K.States}
    (hu : Measurable u) (hv : Measurable v) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun x => future a g (u x) (v x)) :=
  ((R_meas a).comp hu).prodMk ((K.afterDepth_meas a).comp
    ((hg.comp ((R_meas a).comp hu)).prodMk hv))

theorem future_grid (hp : K.IsUnitPoisson P) {e : ℝ → ℕ} (he : Measurable e)
    {c : ℕ → ℝ} (hl : ∀ r ∈ Icc 0 K.V, r ≤ c (e r))
    {B : Set (ℝ × K.States)} (hB : MeasurableSet B) :
    P {s | future a (c ∘ e) s s ∈ B} =
      (P.prod P) {p | future a (c ∘ e) p.1 p.2 ∈ B} := by
  let D (i : ℕ) := B ∩ {z | e z.1 = i}
  have hm (i : ℕ) : MeasurableSet (D i) :=
    hB.inter ((he.comp measurable_fst) (measurableSet_singleton i))
  have hd : Pairwise (Function.onFun Disjoint D) := fun _ _ h =>
    disjoint_left.mpr fun _ h₁ h₂ => h (h₁.2.symm.trans h₂.2)
  have heq : B = ⋃ i, D i := by ext; simp [D]
  have hg := (measurable_of_countable c).comp he
  let f (s : K.States) := future a (c ∘ e) s s
  let k (p : K.States × K.States) := future a (c ∘ e) p.1 p.2
  change P (f ⁻¹' B) = (P.prod P) (k ⁻¹' B)
  rw [heq,preimage_iUnion,preimage_iUnion,
    measure_iUnion (fun _ _ h => (hd h).preimage f)
      (fun i => (future_meas a measurable_id measurable_id hg) (hm i)),
    measure_iUnion (fun _ _ h => (hd h).preimage k)
      (fun i => (future_meas a measurable_fst measurable_snd hg) (hm i))]
  refine tsum_congr fun i => ?_
  have hi : Measurable (K.afterDepth a (c i)) :=
    K.keep_meas ((depth_continuous a K).measurable measurableSet_Ioi)
  have H := future_fixed a hp (c i)
  rw [Measure.restrict_map (R_meas _) measurableSet_Iic,
    Measure.map_prod_map _ _ (R_meas _) hi,Measure.restrict_prod_eq_prod_univ] at H
  have E := congrArg (fun μ : Measure (ℝ × K.States) => μ (D i)) H
  dsimp only at E
  rw [Measure.map_apply ((R_meas a).prodMk hi) (hm i),
    Measure.restrict_apply (((R_meas a).prodMk hi) (hm i)),
    Measure.map_apply ((R_meas a).prodMap hi) (hm i),
    Measure.restrict_apply (((R_meas a).prodMap hi) (hm i))] at E
  have hh (s t : K.States) :
      future a (c ∘ e) s t ∈ D i ↔ (R a s,K.afterDepth a (c i) t) ∈ D i ∧ R a s ≤ c i := by
    have hu := hl _ (Config.minDepth_bounds K a s.val)
    change R a s ≤ c (e (R a s)) at hu
    by_cases h : e (R a s) = i
    · rw [h] at hu
      simp only [future,Function.comp_apply,h,and_iff_left hu]
    simp [future,D,h]
  refine Eq.trans (congrArg P (Set.ext fun s => hh s s)) (E.trans ?_)
  apply congrArg (P.prod P)
  ext p
  exact (and_congr_right (fun _ => and_iff_left (mem_univ _))).trans (hh p.1 p.2).symm

theorem future_stable (s t : K.States) :
    ∀ᶠ m in atTop, future a (grid K.V m ∘ cell id m) s t = future a id s t := by
  have h : id (R a s) ∈ Icc 0 K.V := Config.minDepth_bounds K a s.val
  have hall : ∀ᶠ m in atTop, ∀ x ∈ t.val.pts,
      grid K.V m (cell id m (R a s)) < depth a K x ↔ R a s < depth a K x := by
    apply (eventually_all_finite t.val.pts.finite_toSet).mpr
    intro x _
    by_cases hx : R a s < depth a K x
    · filter_upwards [(grid_limit h).eventually (gt_mem_nhds hx)] with m hm
      exact iff_of_true hm hx
    · exact Eventually.of_forall fun m =>
        iff_of_false (not_lt.mpr ((le_of_not_gt hx).trans (grid_upper h.2 m))) hx
  filter_upwards [hall] with m hm
  refine Prod.ext rfl (Subtype.ext ?_)
  change (K.afterDepth a (grid K.V m (cell id m (R a s))) t).val.pts =
    (K.afterDepth a (R a s) t).val.pts
  ext x
  simp only [afterDepth,keep,Config.pts,Finset.mem_filter,mem_preimage,mem_Ioi]
  exact and_congr_right (hm x)

theorem future_law (hp : K.IsUnitPoisson P) :
    P.map (fun s => future a id s s) =
      (P.prod P).map (fun p => future a id p.1 p.2) := by
  ext B hB
  have hm (m : ℕ) : Measurable (cell id m) := by unfold cell;fun_prop
  have hg (m : ℕ) := (measurable_of_countable (grid K.V m)).comp (hm m)
  have H (g : ℝ → ℝ) (hg : Measurable g) : Measurable (fun s : K.States => future a g s s) :=
    future_meas a measurable_id measurable_id hg
  rw [Measure.map_apply (H id measurable_id) hB,
    Measure.map_apply (future_meas a measurable_fst measurable_snd measurable_id) hB]
  apply tendsto_nhds_unique
    (measure_limit (μ:=P) (E:=fun m => {s | future a (grid K.V m ∘ cell id m) s s ∈ B})
      (fun m => H _ (hg m) hB)
      (H _ measurable_id hB)
      (fun s => (future_stable a s s).mono fun _ he => iff_of_eq (congrArg (· ∈ B) he)))
  refine (measure_limit (μ:=P.prod P) (E:=fun m =>
    {p | future a (grid K.V m ∘ cell id m) p.1 p.2 ∈ B})
    (fun m => future_meas a measurable_fst measurable_snd (hg m) hB)
    (future_meas a measurable_fst measurable_snd measurable_id hB)
    (fun p => (future_stable a p.1 p.2).mono fun _ he =>
      iff_of_eq (congrArg (· ∈ B) he))).congr' (Eventually.of_forall fun m => ?_)
  exact (future_grid a hp (hm m) (c:=grid K.V m) (fun r h => grid_upper (g:=id) (r:=r) h.2 m) hB).symm
end
end PoissonPolygons.Body.Strip
