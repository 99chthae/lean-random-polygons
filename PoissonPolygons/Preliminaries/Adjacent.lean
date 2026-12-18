module
public import PoissonPolygons.Preliminaries.HalfOverlap
public import PoissonPolygons.Preliminaries.Rotation
public import PoissonPolygons.Preliminaries.Depth

open MeasureTheory Set Real
noncomputable section
namespace PoissonPolygons.Pardon
@[expose] public section
open Body

/-- Pardon (5.2) in the proof of Lemma 5.5. An arbitrary first adjacent
pair can start the chain. Unit caps are represented by points of their chords. -/
def Equation52 : Prop :=
  ∃ Y₁ Y₂ : ℝ, 0 < Y₁ ∧ Y₁ < Y₂ ∧ ∀ S : Set Plane, BoundedConvex S →
    2 ≤ volume.real S → ∀ γ : ℕ → ℝ,
    (∀ i, γ i < γ (i+1) ∧ γ (i+1) < γ i + π ∧
      ∃ x ∈ S, ∃ y ∈ S, A S x (γ i) = 1 ∧ A S y (γ (i+1)) = 1 ∧
        volume.real (C S (outward (γ i)) x ∩ C S (outward (γ (i+1))) y) = 1/2) →
    ∀ i, Y₁ < (tangentMeasure S).real (arcSet (γ i) (γ (i+1))) ∧
      (tangentMeasure S).real (arcSet (γ i) (γ (i+1))) < Y₂

def Adjacent (K : Body) (hv : 2 ≤ K.V) (a b : ℝ) : Prop :=
  a < b ∧ b < a + π ∧ Half K hv a b

theorem next_exists (K : Body) (hv : 2 ≤ K.V) (a : ℝ) : ∃ b, Adjacent K hv a b :=
  K.half_exists hv a

def MassBounds (c C : ℝ) : Prop :=
  ∀ (K : Body) (hv : 2 ≤ K.V) (a b : ℝ), Adjacent K hv a b →
    c ≤ K.arcMass hv a b ∧ K.arcMass hv a b ≤ C

theorem adjacent_mass (h : Equation52) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ MassBounds c C := by
  obtain ⟨c,D,hc,hD,H⟩ := h
  refine ⟨c,D,hc,hc.trans hD,?_⟩
  rintro K hv a b hab
  choose f hf using next_exists K hv
  let tail : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) b (fun _ x => f x)
  let t : ℕ → ℝ := fun n => Nat.casesOn n a tail
  have step (i : ℕ) : Adjacent K hv (t i) (t (i+1)) := by
    cases i with
    | zero => exact hab
    | succ i => exact hf (tail i)
  let γ (i : ℕ) := t i - π/2
  have hh := H K.carrier ⟨K.compact.isBounded,K.convex⟩ hv γ
  have h0 : c < (tangentMeasure K.carrier).real (arcSet (a-π/2) (b-π/2)) ∧
      (tangentMeasure K.carrier).real (arcSet (a-π/2) (b-π/2)) < D := by
    refine hh ?_ 0
    intro i
    obtain ⟨hl,hu,hi⟩ := step i
    obtain ⟨x,hx,ha,cx⟩ := unit_point K hv (Angle.coe (t i))
    obtain ⟨y,hy,hb,cy⟩ := unit_point K hv (Angle.coe (t (i+1)))
    unfold γ
    refine ⟨by linarith,by linarith,x,hx,y,hy,by rw [A_eq]; exact ha,by rw [A_eq]; exact hb,?_⟩
    simp only [outward,sub_add_cancel,cx,cy]
    exact hi
  rw [tangentMeasure_eq,mass_eq K hv] at h0
  exact ⟨h0.1.le,h0.2.le⟩

/-- Lemma 2.1 (`lem:adjacent-caps`). Uniform constants precede the container,
directions and point. Existence uses none of the five external inputs. -/
theorem lemma2_1 (h52 : Equation52) (h36 : Lemma36) (h37 : Lemma37)
    (hs : StandardPosition) (h67 : Equation67) :
    ∃ c₀ C₀ H₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < H₀ ∧
      ∀ (K : Body) (hv : 2 ≤ K.V),
        (∀ a b : ℝ, Adjacent K hv a b →
          c₀ ≤ K.arcMass hv a b ∧ K.arcMass hv a b ≤ C₀ ∧
          ∀ x ∈ K.carrier, depth b K x ≤ H₀ * (1 + depth a K x) ∧
            depth a K x ≤ H₀ * (1 + depth b K x)) ∧
        ∀ a : ℝ, ∃ b : ℝ, Adjacent K hv a b := by
  obtain ⟨c,D,hc,hD,h⟩ := adjacent_mass h52
  obtain ⟨R,hR,hr⟩ := lemma21_depth h36 h37 hs h67
  refine ⟨c,D,R,hc,hD,hR, fun K hv => ⟨?_, next_exists K hv⟩⟩
  intro a b hab
  exact ⟨(h K hv a b hab).1,(h K hv a b hab).2,hr K hv a b hab.1 hab.2.1 hab.2.2⟩

end
end PoissonPolygons.Pardon
