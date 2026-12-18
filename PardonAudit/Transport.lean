module
public import PardonAudit.LiftArc
public import PardonAudit.LiftChord
public import PardonAudit.LiftIntegral
open scoped ENNReal
open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons.Pardon.Lift
@[expose] public section

/-- Transport to closed normalized caps. Only the inequality is needed
because S may omit some endpoints of its chords. -/
theorem transport {S : Set Plane} (K : Body) (hv : 1 < K.V) (hs : S ⊆ K.carrier)
    (ha : ∀ p t, A S p t = Body.depth (n t) K p) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ a + π) (T : Transform) (hd : (lin T).det = 1) :
    ∃ u v : ℝ, u ≤ v ∧ v ≤ u + π ∧ Carries T (n a) (u : Angle) ∧
      Carries T (n b) (v : Angle) ∧ (tangentMeasure S).real (arcSet a b) ≤
        (∫⁻ s in Icc u v, ENNReal.ofReal
          ((chordLength (imageBody T K).carrier (exp (-1)) (s : Angle))^2)).toReal := by
  obtain ⟨u,v,huv,hv',hu,hw,hm,hi,hy⟩ := lift_interval T hd hab hb
  refine ⟨u+π/2,v+π/2,by linarith,by linarith,carries hd hu,carries hd hw,?_⟩
  let G := fun t => F T u t + π/2
  have hG : StrictMonoOn G (Ioo a b) :=
    fun _ hx _ hy' hxy => add_lt_add_left (hm hx hy' hxy) _
  apply integral_le (imageBody T K).compact.isBounded hb G (fun t => 1 / ‖w T t‖^2) hG.injOn
  · exact fun t ht => (derivative T u hd (hy t ht)).add_const _
  · intro t ht
    obtain ⟨h₁,h₂⟩ := hi ht
    exact ⟨by unfold G; linarith,by unfold G; linarith⟩
  · exact fun t ht => chord_le K hv hs ha hd (direction T u (hy t ht))
end
end PoissonPolygons.Pardon.Lift
