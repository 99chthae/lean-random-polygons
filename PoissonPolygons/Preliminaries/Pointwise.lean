module
public import PoissonPolygons.Preliminaries.LocalInsertion

open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons
@[expose] public section
open Config

namespace Body
variable {K : Body} {s : K.States} {x y : Plane} {F : K.States → ℝ} {B : ℝ}

/-- Only the original configuration and extensions by at most two
distinct points are needed, even if insertion hits an existing point. -/
theorem first_of_envelope (hx : x ∈ K.carrier)
    (h : ∀ t : K.States, s.val.pts ⊆ t.val.pts →
      t.val.pts.card ≤ s.val.pts.card + 2 → |F t| ≤ 4 * B) :
    |delta K.insertAt F x s| ≤ 16 * B := by
  have h₁ := h s (Finset.Subset.refl _) (by omega)
  have h₂ := h (K.insertAt x s) (insertAt_subset s hx) ((insertAt_card s hx).trans (by omega))
  exact (abs_sub _ _).trans (by linarith [abs_nonneg (F s)])

theorem second_of_envelope (hx : x ∈ K.carrier) (hy : y ∈ K.carrier)
    (h : ∀ t : K.States, s.val.pts ⊆ t.val.pts →
      t.val.pts.card ≤ s.val.pts.card + 2 → |F t| ≤ 4 * B) :
    |delta₂ K.insertAt F x y s| ≤ 16 * B := by
  have h₁ := h s (Finset.Subset.refl _) (by omega)
  have h₂ := h (K.insertAt x s) (insertAt_subset s hx) ((insertAt_card s hx).trans (by omega))
  have h₃ := h (K.insertAt y s) (insertAt_subset s hy) ((insertAt_card s hy).trans (by omega))
  have h₄ := h (K.insertAt x (K.insertAt y s))
    (Finset.Subset.trans (insertAt_subset s hy) (insertAt_subset _ hx))
    ((insertAt_card _ hx).trans (Nat.add_le_add_right (insertAt_card s hy) 1))
  unfold delta₂ delta
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
  linarith

namespace Division
variable {hV : 2 ≤ K.V} (d : K.Division hV)
variable (i : Fin d.m) {H₀ : ℝ}

theorem good_envelope (hF : F = d.N i ∨ F = d.A i)
    (h₀ : 0 < H₀) (hc : DepthComparison H₀) (hs : s.val ∈ Config.full)
    (t : K.States) (ht : s.val.pts ⊆ t.val.pts) (hcard : t.val.pts.card ≤ s.val.pts.card + 2) :
    |F t| ≤ 4 * (enlargement H₀ * localU K (d.a i) (enlargement H₀) s.val) := by
  have hu := localU_pos K (d.a i) (enlargement H₀) s.val
  have hH := enlargement_ge H₀
  have hr := (minDepth_bounds K (d.a i) s.val).1
  have hm := Nat.cast_nonneg (α := ℝ) (localM K (d.a i) (enlargement H₀) s.val)
  rcases hF with rfl|rfl
  · rw [abs_of_nonneg (show 0 ≤ d.N i t from d.localCount_nonneg _ _)]
    refine (d.localCount_envelope i h₀ hc hs ht hcard).trans ?_
    have h := le_mul_of_one_le_left hu.le hH
    unfold localU at *
    linarith
  rw [abs_of_nonneg (show 0 ≤ d.A i t from d.localArea_nonneg _ _)]
  refine (d.localArea_envelope i h₀ hc hs ht).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by unfold localU; linarith) (zero_le_one.trans hH)

theorem small_envelope (hF : F = d.N i ∨ F = d.A i) (H₀ : ℝ) (hs : s.val.pts.card < 3)
    (t : K.States) (_ht : s.val.pts ⊆ t.val.pts) (hcard : t.val.pts.card ≤ s.val.pts.card + 2) :
    |F t| ≤ 4 * (enlargement H₀ * (1+K.V)) := by
  have hv := K.V_pos
  have h := le_mul_of_one_le_left (show 0 ≤ 1 + K.V by positivity) (enlargement_ge H₀)
  rcases hF with rfl|rfl
  · rw [abs_of_nonneg (show 0 ≤ d.N i t from d.localCount_nonneg _ _)]
    refine (d.localCount_le i _).trans ?_
    have hc : vertexCount t.val.pts ≤ 4 := (vertexCount_le_card _).trans (by omega)
    have hc' : (vertexCount t.val.pts : ℝ) ≤ 4 := by exact_mod_cast hc
    linarith
  rw [abs_of_nonneg (show 0 ≤ d.A i t from d.localArea_nonneg _ _)]
  exact (d.localArea_le_volume i _).trans (by linarith)

theorem small_first (hF : F = d.N i ∨ F = d.A i) (H₀ : ℝ) (hs : s.val.pts.card < 3)
    (hx : x ∈ K.carrier) :
    |delta K.insertAt F x s| ≤ 16 * enlargement H₀ * (1+K.V) := by
  rw [mul_assoc]
  exact first_of_envelope hx (d.small_envelope i hF H₀ hs)

theorem small_second (hF : F = d.N i ∨ F = d.A i) (H₀ : ℝ) (hs : s.val.pts.card < 3)
    (hx : x ∈ K.carrier) (hy : y ∈ K.carrier) :
    |delta₂ K.insertAt F x y s| ≤ 16 * enlargement H₀ * (1+K.V) := by
  rw [mul_assoc]
  exact second_of_envelope hx hy (d.small_envelope i hF H₀ hs)

theorem pointwise_first (hF : F = d.N i ∨ F = d.A i)
    (h₀ : 0 < H₀) (hc : DepthComparison H₀) (hs : s.val ∈ Config.full)
    (hx : x ∈ K.carrier)
    (hi : InjOn (proj (d.a i)) ((K.insertAt x s).val.pts : Set Plane)) :
    |delta K.insertAt F x s| ≤ 16 * enlargement H₀ * localU K (d.a i) (enlargement H₀) s.val ∧
    (delta K.insertAt F x s ≠ 0 →
      depth (d.a i) K x ≤ enlargement H₀ * (1 + minDepth K (d.a i) s.val)) := by
  constructor
  · rw [mul_assoc]
    exact first_of_envelope hx (d.good_envelope i hF h₀ hc hs)
  intro hne
  by_contra hn
  exact hne (d.delta_off i hF h₀ hc hs (Finset.Subset.refl _) hx hi (fun h => hn h.2))

theorem pointwise_second (hF : F = d.N i ∨ F = d.A i)
    (h₀ : 0 < H₀) (hc : DepthComparison H₀) (hs : s.val ∈ Config.full)
    (hx : x ∈ K.carrier) (hy : y ∈ K.carrier)
    (hi : InjOn (proj (d.a i)) ((K.insertAt x (K.insertAt y s)).val.pts : Set Plane)) :
    |delta₂ K.insertAt F x y s| ≤ 16 * enlargement H₀ * localU K (d.a i) (enlargement H₀) s.val ∧
    (delta₂ K.insertAt F x y s ≠ 0 →
      max (depth (d.a i) K x) (depth (d.a i) K y) ≤
        enlargement H₀ * (1 + minDepth K (d.a i) s.val)) := by
  constructor
  · rw [mul_assoc]
    exact second_of_envelope hx hy (d.good_envelope i hF h₀ hc hs)
  intro hne
  by_contra hn
  exact hne (d.delta₂_off i hF h₀ hc hs hx hy hi (fun h => hn (max_le h.1.2 h.2.2)))

end Division
end Body
end
end PoissonPolygons
