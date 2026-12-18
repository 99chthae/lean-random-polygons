module
public import PoissonPolygons.Preliminaries.Angular

open Real MeasureTheory Set
namespace PoissonPolygons.Body
public section
open Pardon

theorem cap_nested (K : Body) (θ : Angle) {r s : Icc 0 K.V} (hrs : r ≤ s) :
    cap θ K r ⊆ cap θ K s := by
  rw [← sublevel_eq_cap, ← sublevel_eq_cap]
  exact fun _ hx => ⟨le_trans hx.1 (show (r : ℝ) ≤ s from hrs),hx.2⟩

/-- Two directed arcs shorter than one turn agree if their ordered endpoints agree. -/
theorem arcSet_unique {a b u v : ℝ} (hab : a ≤ b) (hb : b < a + 2*π)
    (huv : u ≤ v) (hv : v < u + 2*π)
    (ha : (a : Angle) = (u : Angle)) (he : (b : Angle) = (v : Angle)) :
    arcSet a b = arcSet u v := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hd : b-a = v-u := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2*π) (a := 0)
      (x := b-a) (y := v-u) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).mp
    change ((b-a : ℝ) : Angle) = ((v-u : ℝ) : Angle)
    rw [Angle.coe_sub,Angle.coe_sub,ha,he]
  ext x
  have h := translate_arc u v (a-u) x
  rw [Angle.coe_sub,ha,sub_self,add_zero,show u+(a-u) = a by ring,
    show v+(a-u) = b by linarith] at h
  exact h

variable {K : Body} {hv : 2 ≤ K.V} (d : K.Division hv) {c C : ℝ}

theorem Division.directed (hc : 0 < c) (bounds : MassBounds c C)
    (i j : Fin d.m) {u v : ℝ} (h : u ≤ v) (h' : v ≤ u + π)
    (hi : (d.a i : Angle) = (u : Angle)) (hj : (d.a j : Angle) = (v : Angle)) :
    c * ((rho i j : ℝ)-1) ≤ (K.mu hv).real (arcSet u v) := by
  have ht : v < u + 2*π := by linarith [Real.pi_pos]
  rcases le_or_gt i j with hij|hji
  · have hb : d.a j < d.a i + 2*π := by linarith [d.before j j.isLt,d.nonneg i]
    rw [← arcSet_unique (d.mono.monotone hij) hb h ht hi hj]
    exact (d.both hc bounds i j hij).1
  · have hb : d.a i ≤ d.a j + 2*π := by linarith [d.before i i.isLt,d.nonneg j]
    have he : ((d.a j + 2*π : ℝ) : Angle) = (v : Angle) := by
      rw [Angle.coe_add,Angle.coe_two_pi,add_zero,hj]
    have hs : d.a j + 2*π < d.a i + 2*π := by
      exact add_lt_add_left (d.mono hji) _
    rw [← arcSet_unique hb hs h ht hi he,show rho i j = rho j i by unfold rho Nat.dist; omega]
    exact (d.both hc bounds j i hji.le).2

/-- (2.10) for every choice of J in the statement of the overlap lemma. -/
theorem cyclic_mass (h52 : Equation52) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : Body) (hV : 2 ≤ T.V) (p : T.Division hV)
    (i j : Fin p.m) (J : Set Angle), IsShortArc (p.a i : Angle) (p.a j : Angle) J →
    c * ((rho i j : ℝ)-1) ≤ (T.mu hV).real J := by
  obtain ⟨r,D,hr,_,bounds⟩ := adjacent_mass h52
  refine ⟨r,hr,?_⟩
  rintro T hV p i j J ⟨u,v,h,h',he,rfl⟩
  rcases he with ⟨hi,hj⟩|⟨hj,hi⟩
  · exact p.directed hr bounds i j h h' hi hj
  · rw [show rho i j = rho j i by unfold rho Nat.dist; omega]
    exact p.directed hr bounds j i h h' hj hi

end
end PoissonPolygons.Body
