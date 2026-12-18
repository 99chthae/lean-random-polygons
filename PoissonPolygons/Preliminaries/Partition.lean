module
public import PoissonPolygons.Preliminaries.Adjacent
public import PoissonPolygons.Preliminaries.ArcMass
public import PoissonPolygons.Preliminaries.AngularBounds
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace Real
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

open Pardon Real

/-- Zero-based lifts. The first index at or past a full turn is m.
The step at m−1 retains the original right endpoint. -/
structure Division (K : Body) (hv : 2 ≤ K.V) where
  a : ℕ → ℝ
  start : a 0 = 0
  step : ∀ i, Adjacent K hv (a i) (a (i+1))
  m : ℕ
  before : ∀ i < m, a i < 2*π
  stop : 2*π ≤ a m

variable (K : Body) (hv : 2 ≤ K.V)

/-- Every successive choice crosses the seam in finite time. -/
theorem crossing {c C : ℝ} (hc : 0 < c) (bounds : MassBounds c C)
    (a : ℕ → ℝ) (start : a 0 = 0) (step : ∀ i, Adjacent K hv (a i) (a (i+1))) :
    ∃ n, 2*π ≤ a n := by
  by_contra! h
  have ha := strictMono_nat_of_lt_succ (f := a) (fun i => (step i).1)
  have hlo (n : ℕ) : c * (n:ℝ) ≤ K.arcMass hv 0 (a n) := by
    induction n with
    | zero => simp [start,K.arcMass_zero hv]
    | succ i ih =>
      have hi := (bounds K hv _ _ (step i)).1
      have hi0 := start.symm.trans_le (ha.monotone (Nat.zero_le i))
      rw [← K.arcMass_sub hv hi0 (step i).1.le (h (i+1)).le] at hi
      rw [Nat.cast_succ]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (K.L hv / c)
  have hn' := (div_lt_iff₀ hc).mp hn
  have hu := (K.arcMass_mono hv (h n).le).trans_eq (K.arcMass_full hv)
  linarith [hlo n]

theorem division_exists (h52 : Equation52) : Nonempty (K.Division hv) := by
  classical
  obtain ⟨c,C,hc,_,hb⟩ := adjacent_mass h52
  choose f hf using next_exists K hv
  let a : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) 0 (fun _ x => f x)
  have hs : ∀ i, Adjacent K hv (a i) (a (i+1)) := fun i => hf (a i)
  have hex : ∃ n : ℕ, 2 * π ≤ a n := K.crossing hv hc hb a rfl hs
  have stopEx : ∀ p : ℕ → Prop, (∃ i, p i) → ∃ n, (∀ j < n, ¬p j) ∧ p n := by
    intro p hp
    exact ⟨Nat.find hp,fun _ hj => Nat.find_min hp hj,Nat.find_spec hp⟩
  obtain ⟨n,hmin,hstop⟩ := stopEx (fun i => 2 * π ≤ a i) hex
  exact ⟨⟨a,rfl,hs,n,fun i hi => lt_of_not_ge (hmin i hi),hstop⟩⟩

namespace Division
variable {K : Body} {hv : 2 ≤ K.V} (d : K.Division hv)

theorem mono : StrictMono d.a := strictMono_nat_of_lt_succ (fun i => (d.step i).1)

theorem nonneg (i : ℕ) : 0 ≤ d.a i :=
  d.start.symm.trans_le (d.mono.monotone (Nat.zero_le i))

theorem positive : 0 < d.m := by
  by_contra! h
  have hs := d.stop
  rw [Nat.eq_zero_of_le_zero h,d.start] at hs
  linarith [Real.pi_pos]

theorem last_lt : d.a (d.m-1) < 2*π := d.before _ (Nat.sub_lt d.positive Nat.one_pos)

/-- (2.8) (`eq:intervals`). I is half open and clipped. J is closed and uncut. -/
def I (i : Fin d.m) := (fun t : ℝ => (t : Angle)) '' Ico (d.a i) (min (d.a (i+1 : ℕ)) (2*π))
def J (i : Fin d.m) := (fun t : ℝ => (t : Angle)) '' Icc (d.a i) (d.a (i+1 : ℕ))

theorem I_subset_J (i : Fin d.m) : d.I i ⊆ d.J i :=
  image_mono fun _ hx => ⟨hx.1, hx.2.le.trans (min_le_left _ _)⟩

theorem J_short (i : Fin d.m) : d.a (i.val+1) - d.a i < π := by
  linarith [(d.step i).2.1]

theorem lift_unique {x y : ℝ} (hx : x ∈ Ico 0 (2*π)) (hy : y ∈ Ico 0 (2*π))
    (he : (x : Angle) = (y : Angle)) : x = y := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2*π) (a := 0)
    (by simpa using hx : x ∈ Ico 0 (0+2*π)) (by simpa using hy)).mp he

theorem index_le (i j : Fin d.m) {θ : Angle} (hi : θ ∈ d.I i) (hj : θ ∈ d.I j) :
    i ≤ j := by
  obtain ⟨x,⟨hx,hx'⟩,rfl⟩ := hi
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := hj
  rw [lt_min_iff] at hx' hy'
  have heq := lift_unique ⟨(d.nonneg j).trans hy,hy'.2⟩ ⟨(d.nonneg i).trans hx,hx'.2⟩ he
  by_contra! h
  have hn : j.val + 1 ≤ i.val := h
  exact hy'.1.not_ge ((d.mono.monotone hn).trans (hx.trans_eq heq.symm))

theorem exists_index (θ : Angle) : ∃ i : Fin d.m, θ ∈ d.I i := by
  letI : Fact (0 < 2 * π) := ⟨by positivity⟩
  have he : (fun t : ℝ => (t : Angle)) '' Ico 0 (0 + 2*π) = univ :=
    AddCircle.coe_image_Ico_eq (2*π) 0
  rw [zero_add] at he
  obtain ⟨x,⟨hx,hx'⟩,rfl⟩ :=  (show
    θ ∈ (fun t : ℝ => (t : Angle)) '' Ico 0 (2*π) from by rw [he]; exact mem_univ _)
  classical
  have hex : ∃ i, x < d.a i := ⟨d.m,hx'.trans_le d.stop⟩
  have hn := Nat.find_spec hex
  have hb := Nat.find_min' hex (hx'.trans_le d.stop)
  have hp : Nat.find hex ≠ 0 := by
    intro h
    rw [h,d.start] at hn
    exact hx.not_gt hn
  refine ⟨⟨Nat.find hex-1, by omega⟩,x,⟨le_of_not_gt (Nat.find_min hex (by dsimp; omega)),?_⟩,rfl⟩
  dsimp
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)]
  exact lt_min hn hx'

theorem partition (θ : Angle) : ∃! i : Fin d.m, θ ∈ d.I i := by
  obtain ⟨i,hi⟩ := d.exists_index θ
  exact ⟨i,hi,fun j hj => le_antisymm (d.index_le j i hj hi) (d.index_le i j hi hj)⟩

end Division
end
end PoissonPolygons.Body
