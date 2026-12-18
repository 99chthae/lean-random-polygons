module
public import PoissonPolygons.Preliminaries.BumpVertices
public import PoissonPolygons.Preliminaries.BumpArea
public import PoissonPolygons.Preliminaries.TestData
public import PoissonPolygons.Preliminaries.Comparison
open MeasureTheory Set Real
open scoped ENNReal Classical
noncomputable section
namespace PoissonPolygons.Body.Bump
@[expose] public section
open Pardon.Frame

variable {K : Body} {c : ℝ}

theorem uniquePoint {A : Set Plane} (ha : MeasurableSet A) (s : K.States)
    (h : K.counting s A = 1) :
    ∃ x ∈ A, x ∈ s.val.pts ∧ ∀ w ∈ s.val.pts, w ∈ A → w = x := by
  rw [counting_apply _ _ _ ha] at h
  have hn : Config.count A s.val = 1 := by exact_mod_cast h
  obtain ⟨x,hx⟩ := ncard_eq_one.mp hn
  have hm : x ∈ (s.val.pts : Set Plane) ∩ A := by rw [hx];exact mem_singleton _
  exact ⟨x,hm.2,hm.1,fun w hw ha => show w ∈ ({x} : Set Plane) from hx ▸
    (show w ∈ (s.val.pts : Set Plane) ∩ A from ⟨hw,ha⟩)⟩

def Protected (d : TestData K c) : Prop :=
  ∀ x ∈ d.A, ∀ y ∈ d.B, ∀ z ∈ d.D, 8*c ≤ side x y z ∧
  ∀ w ∈ K.carrier \ d.U, 0 < side z x w ∧ 0 < side y z w ∧ side x y w < 0

theorem gain (d : TestData K c) (hc : 0 < c) (h1 : c ≤ 1) (hd : Protected d)
    {F : K.States → ℝ} (hF : F = K.vertices ∨ F = -K.areaMissed)
    (s : K.States) (ha : K.counting s d.A = 1) (hb : K.counting s d.B = 1)
    (he : K.counting s d.D = 1) (hr : K.counting s d.rest = 0) :
    F (K.keep d.Dᶜ s) + c ≤ F s := by
  obtain ⟨x,hx,hxs,xonly⟩ := uniquePoint d.mA s ha
  obtain ⟨y,hy,hys,yonly⟩ := uniquePoint d.mB s hb
  obtain ⟨z,hz,hzs,zonly⟩ := uniquePoint d.mD s he
  let t := (K.keep d.Dᶜ s).val.pts
  have mem (w : Plane) : w ∈ t ↔ w ∈ s.val.pts ∧ w ∉ d.D := by simp [t,keep,Config.pts]
  have xt := (mem x).mpr ⟨hxs,disjoint_left.mp d.ad hx⟩
  have yt := (mem y).mpr ⟨hys,disjoint_left.mp d.bd hy⟩
  have zt : z ∉ t := fun h => ((mem z).mp h).2 hz
  have eq : insert z t = s.val.pts := by
    ext w
    rw [Finset.mem_insert,mem]
    constructor
    · rintro (rfl|hw)
      · exact hzs
      exact hw.1
    intro hw
    by_cases hw' : w ∈ d.D
    · exact Or.inl (zonly w hw hw')
    exact Or.inr ⟨hw,hw'⟩
  have out (w : Plane) (hw : w ∈ t) (hx' : w ≠ x) (hy' : w ≠ y) :
      w ∈ K.carrier \ d.U := by
    obtain ⟨hw,hw'⟩ := (mem w).mp hw
    refine ⟨s.property hw,fun hu => ?_⟩
    rw [counting_apply _ _ _ d.mr] at hr
    have hn : Config.count d.rest s.val = 0 := by exact_mod_cast hr
    have he' : w ∈ d.rest := ⟨hu,fun h => h.elim
      (fun h => h.elim (fun h => hx' (xonly w hw h)) (fun h => hy' (yonly w hw h))) hw'⟩
    exact ((ncard_pos (s.val.pts.finite_toSet.inter_of_left d.rest)).mpr ⟨w,hw,he'⟩).ne' hn
  obtain ⟨hdet,H⟩ := hd x hx y hy z hz
  have hpos : 0 < side x y z := by linarith
  rcases hF with rfl|rfl
  · have hh := vertices_gain xt yt zt hpos (fun w hw hn hn' => H w (out w hw hn hn'))
    rw [eq] at hh
    change (vertexCount t : ℝ) + c ≤ (vertexCount s.val.pts : ℝ)
    exact (add_le_add le_rfl h1).trans (by exact_mod_cast hh)
  have incl : insert z (t : Set Plane) ⊆ K.carrier := by
    rw [← Finset.coe_insert,eq];exact s.property
  have hh := area_gain K xt yt incl hpos (fun w hw hn hn' => (H w (out w hw hn hn')).2.2)
  rw [eq] at hh
  change -K.missed t + c ≤ -K.missed s.val.pts
  linarith
end
end PoissonPolygons.Body.Bump
