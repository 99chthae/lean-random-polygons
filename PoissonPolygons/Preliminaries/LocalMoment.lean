module
public import PoissonPolygons.Preliminaries.Pointwise
public import PoissonPolygons.Preliminaries.LpFourth

open MeasureTheory Real ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section
open Config Moments

/-- Law of the total number of distinct points. This must be established
for the configuration obtained from the simple Poisson process. -/
def TotalLaw (K : Body) (P : Measure K.States) : Prop :=
  ∀ n : ℕ, P {s | s.val.pts.card = n} = poissonPMF K.V.toNNReal n

/-- Exact first arrival and enlarged-cap count law at one direction. -/
def ArrivalLaw (K : Body) (P : Measure K.States) (a : Angle) (H : ℝ) : Prop :=
  FirstLaw P (fun s => minDepth K a s.val) (fun s => localM K a H s.val) K.V H

variable {K : Body} {P : Measure K.States}

theorem enough_meas (K : Body) : MeasurableSet {s : K.States | 3 ≤ s.val.pts.card} :=
  measurableSet_le measurable_const (card_meas.comp measurable_subtype_coe)

theorem TotalLaw.rare_prob (hp : K.TotalLaw P) :
    P {s | 3 ≤ s.val.pts.card}ᶜ = ENNReal.ofReal (exp (-K.V)*(1+K.V+K.V^2/2)) :=
  rare (N := fun s : K.States => s.val.pts.card) (card_meas.comp measurable_subtype_coe)
    K.V_pos.le hp

namespace Division
variable {hv : 2 ≤ K.V} (d : K.Division hv) (i : Fin d.m)
  {F : K.States → ℝ} {H₀ : ℝ} {x y : Plane}

theorem local_meas (hF : F = d.N i ∨ F = d.A i) : Measurable F := by
  rcases hF with rfl|rfl
  · exact d.N_meas i
  exact d.A_meas i

theorem first_moment_bound (hF : F = d.N i ∨ F = d.A i)
    (h₀ : 0 < H₀) (hc : DepthComparison H₀)
    (hp : K.TotalLaw P) (ha : K.ArrivalLaw P (d.a i) (enlargement H₀))
    (hf : ∀ᵐ s ∂P, 3 ≤ s.val.pts.card → s.val ∈ Config.full) (hx : x ∈ K.carrier)
    (hi : ∀ᵐ s ∂P, InjOn (proj (d.a i)) ((K.insertAt x s).val.pts : Set Plane)) :
    MemLp (delta K.insertAt F x) 4 P ∧ lpNorm (delta K.insertAt F x) 4 P ≤
      rootC (enlargement H₀) * K.weight (epsilon (enlargement H₀)) (d.a i) x := by
  have hd := measurable_delta K.insertAt F K.insertAt_meas (d.local_meas i hF)
  obtain ⟨hl,hu⟩ := depth_bounds (d.a i) K x
  refine difference_four ha K.V_pos.le (enlargement_ge H₀) hu
    (by linarith : depth (d.a i) K x ≤ 2*depth (d.a i) K x)
    (fun s => (minDepth_bounds K (d.a i) s.val).1)
    K.enough_meas hp.rare_prob (hd.of_uncurry_left (x := x)).aemeasurable ?_ ?_
  · filter_upwards [hf,hi] with s hfull hinj
    exact fun hs => d.pointwise_first i hF h₀ hc (hfull hs) hx hinj
  · exact Eventually.of_forall fun s hs => d.small_first i hF H₀ (lt_of_not_ge hs) hx

theorem second_moment_bound (hF : F = d.N i ∨ F = d.A i)
    (h₀ : 0 < H₀) (hc : DepthComparison H₀)
    (hp : K.TotalLaw P) (ha : K.ArrivalLaw P (d.a i) (enlargement H₀))
    (hf : ∀ᵐ s ∂P, 3 ≤ s.val.pts.card → s.val ∈ Config.full)
    (hx : x ∈ K.carrier) (hy : y ∈ K.carrier)
    (hi : ∀ᵐ s ∂P, InjOn (proj (d.a i))
      ((K.insertAt x (K.insertAt y s)).val.pts : Set Plane)) :
    MemLp (delta₂ K.insertAt F x y) 4 P ∧ lpNorm (delta₂ K.insertAt F x y) 4 P ≤
      rootC (enlargement H₀) * K.weight (epsilon (enlargement H₀)) (d.a i) x *
        K.weight (epsilon (enlargement H₀)) (d.a i) y := by
  have hd := measurable_delta₂ K.insertAt F K.insertAt_meas (d.local_meas i hF)
  let a := depth (d.a i) K x
  let b := depth (d.a i) K y
  have hu : max a b ≤ K.V := max_le (depth_bounds _ _ _).2 (depth_bounds _ _ _).2
  rw [weight,weight,mul_assoc,← exp_add,← mul_add]
  refine difference_four ha K.V_pos.le (enlargement_ge H₀) hu
    (by linarith [le_max_left a b,le_max_right a b] : a+b ≤ 2*max a b)
    (fun s => (minDepth_bounds K (d.a i) s.val).1)
    K.enough_meas hp.rare_prob ?_ ?_ ?_
  · exact (hd.comp (measurable_const (a := (x,y)) |>.prodMk measurable_id)).aemeasurable
  · filter_upwards [hf,hi] with s hfull hinj
    exact fun hs => d.pointwise_second i hF h₀ hc (hfull hs) hx hy hinj
  · exact Eventually.of_forall fun s hs => d.small_second i hF H₀ (lt_of_not_ge hs) hx hy

end Division
end
end PoissonPolygons.Body
