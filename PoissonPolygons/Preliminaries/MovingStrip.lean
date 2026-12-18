module
public import PoissonPolygons.Preliminaries.StripLaw
public import Mathlib.MeasureTheory.Function.Floor

open MeasureTheory Real Set Filter Topology
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body.Strip
@[expose] public section
open Config

def randomCount {K : Body} (a : Angle) (g : ℝ → ℝ) (s : K.States) :=
  N a (g (R a s)) s

variable {K : Body} {P : Measure K.States} (a : Angle)

theorem randomCount_meas {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (randomCount (K := K) a g) := by
  let B := {p : K.States × Plane | p.2 ∈ K.carrier ∧
    depth a K p.2 ≤ g (R a p.1)}
  have hb : MeasurableSet B :=
    (measurable_snd K.compact.measurableSet).inter
      (measurableSet_le ((depth_continuous a K).measurable.comp measurable_snd)
        (hg.comp ((R_meas a).comp measurable_fst)))
  exact count_meas_family (K := K) (g := fun s : K.States => s) measurable_id hb

theorem finite_strip_law [IsProbabilityMeasure P] (hp : K.IsUnitPoisson P)
    {e : ℝ → ℕ} (he : Measurable e) {c : ℕ → ℝ} (hc : ∀ i, c i ∈ Icc 0 K.V)
    (hl : ∀ r ∈ Ioc 0 K.V, r ≤ c (e r))
    (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    P {s | R a s ∈ B ∧ randomCount a (c ∘ e) s = n+1} =
      ∫⁻ r in B ∩ Ioc 0 K.V, density n (c (e r)) r := by
  let U := fun i => B ∩ {r | e r = i}
  have hu (i : ℕ) : MeasurableSet (U i) := hB.inter (he (measurableSet_singleton i))
  let D := fun i => U i ∩ Ioc 0 K.V
  let E := fun i => {s : K.States | R a s ∈ U i ∧ N a (c i) s = n+1}
  have heq : {s : K.States | R a s ∈ B ∧ randomCount a (c ∘ e) s = n+1} = ⋃ i, E i := by
    ext s
    constructor
    · exact fun h => mem_iUnion.mpr ⟨e (R a s),⟨h.1,rfl⟩,h.2⟩
    · intro h
      obtain ⟨i,⟨hb,rfl⟩,h⟩ := mem_iUnion.mp h
      exact ⟨hb,h⟩
  have heq' : B ∩ Ioc 0 K.V = ⋃ i, D i := by
    ext r
    simp [D,U,and_assoc]
  have hm (i : ℕ) : MeasurableSet (E i) :=
    ((R_meas a) (hu i)).inter ((N_meas a (c i)) (measurableSet_singleton _))
  have hd (i : ℕ) : MeasurableSet (D i) := (hu i).inter measurableSet_Ioc
  rw [heq,heq',measure_iUnion (fun i j hij =>
    disjoint_left.mpr fun _ hi hj => hij (hi.1.2.symm.trans hj.1.2)) hm,
    lintegral_iUnion hd (fun i j hij =>
      disjoint_left.mpr fun _ hi hj => hij (hi.1.2.symm.trans hj.1.2))]
  apply tsum_congr
  intro i
  have ht : U i ∩ Ioc 0 (c i) = D i := by
    ext r
    constructor
    · exact fun h => ⟨h.1,h.2.1,h.2.2.trans (hc i).2⟩
    · intro h
      exact ⟨h.1,h.2.1,by rw [← show e r = i from h.1.2]; exact hl r h.2⟩
  unfold E
  rw [fixed_strip_law a hp (hc i) n (hu i),ht]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (hd i)] with r hr
  rw [show e r = i from hr.1.2]

def grid (V : ℝ) (m k : ℕ) : ℝ := min V (k / ((m:ℝ)+1))

def cell (g : ℝ → ℝ) (m : ℕ) (r : ℝ) : ℕ := ⌈g r * ((m:ℝ)+1)⌉₊

theorem grid_bounds (K : Body) (m k : ℕ) : grid K.V m k ∈ Icc 0 K.V :=
  ⟨le_min K.V_pos.le (by positivity), min_le_left _ _⟩

theorem grid_upper {g : ℝ → ℝ} {r V : ℝ} (h : g r ≤ V) (m : ℕ) :
    g r ≤ grid V m (cell g m r) :=
  le_min h ((le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr (Nat.le_ceil _))

theorem grid_limit {g : ℝ → ℝ} {r V : ℝ} (h : g r ∈ Icc 0 V) :
    Tendsto (fun m => grid V m (cell g m r)) atTop (𝓝 (g r)) := by
  have ht : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have he := (tendsto_nat_ceil_mul_div_atTop h.1).comp ht
  simpa only [min_eq_right h.2] using (tendsto_const_nhds (x := V)).min he

theorem randomCount_limit (s : K.States) {g : ℝ → ℝ}
    (h : g (R a s) ∈ Icc 0 K.V) :
    ∀ᶠ m in atTop, randomCount a (grid K.V m ∘ cell g m) s = randomCount a g s := by
  have hall : ∀ᶠ m in atTop, ∀ x ∈ s.val.pts,
      depth a K x ≤ grid K.V m (cell g m (R a s)) ↔ depth a K x ≤ g (R a s) := by
    apply (eventually_all_finite s.val.pts.finite_toSet).mpr
    intro x _
    by_cases hx : depth a K x ≤ g (R a s)
    · exact Eventually.of_forall fun m => iff_of_true (hx.trans (grid_upper h.2 m)) hx
    · filter_upwards [(grid_limit h).eventually (gt_mem_nhds (lt_of_not_ge hx))] with m hm
      exact iff_of_false (not_le.mpr hm) hx
  filter_upwards [hall] with m hm
  unfold randomCount N count
  congr 1
  ext x
  exact and_congr_right fun hx => and_congr_right fun _ => hm x hx

end
end PoissonPolygons.Body.Strip
