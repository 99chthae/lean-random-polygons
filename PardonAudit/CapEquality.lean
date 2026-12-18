module
public import PardonAudit.AreaScale
public import PardonAudit.SemiCircle
open MeasureTheory Real Set
open scoped symmDiff
noncomputable section
namespace PoissonPolygons.Pardon.Sweep.AreaScale
@[expose] public section
open Body
variable (K : Body) (r : Icc 0 K.V) (hr : 0 < (r:ℝ)) (hr' : (r:ℝ) < K.V)

local notation "f" => dilate (inv_pos.mpr hr)
local notation "W" => K.scaled (inv_pos.mpr hr)
local notation "H" => large K r hr hr'

include hr hr'

theorem quarter_iff {a b : ℝ} (hab : a < b) (hπ : b ≤ a+π) :
    volume.real (cap a K r ∆ cap b K r) = mass K r a b / 4 ↔
      ∃ p : Plane, ∀ t ∈ Icc a b, proj t p = K.level t r := by
  rw [equal_iff K r hr hr', short_iff W H hab hπ]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨x,rfl⟩ := (f).surjective p
    exact ⟨x,fun t ht => (g_iff K r hr hr' t x).mp (hp t ht)⟩
  rintro ⟨p,hp⟩
  exact ⟨f p,fun t ht => (g_iff K r hr hr' t p).mpr (hp t ht)⟩

theorem chord_midpoint {a b : ℝ} (hab : a < b) (p : Plane)
    (hc : ∀ t ∈ Icc a b, proj t p = K.level t r) (t : ℝ) (ht : t ∈ Icc a b)
    (x : Plane) (hx : x ∈ K.chord t r) : p+p-x ∈ K.chord t r := by
  have hh : ∀ u ∈ Icc a b, g W H u (f p) = 0 :=
    fun u hu => (g_iff K r hr hr' u p).mpr (hc u hu)
  rw [← mem_chord K r hr hr',map_sub,map_add]
  exact concurrent_midpoint W H hab (f p) (concurrent_inside W H hab _ hh) hh t ht _
    ((mem_chord K r hr hr' t x).mpr hx)

theorem longer {a b : ℝ} (h : a+π < b) :
    volume.real (cap a K r ∆ cap b K r) < mass K r a b / 4 :=
  (quarter K r hr hr' a b (by linarith [pi_pos])).lt_of_ne fun e =>
    (long_strict W H h).ne ((equal_iff K r hr hr' a b).mp e)

omit hr' in
theorem symmetry_scale :
    (∃ p : Plane, ∀ x ∈ (W).carrier, p+p-x ∈ (W).carrier) ↔
      ∃ p : Plane, ∀ x ∈ K.carrier, p+p-x ∈ K.carrier := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨x,rfl⟩ := (f).surjective p
    exact ⟨x,(central_iff K r hr x).mp hp⟩
  rintro ⟨p,hp⟩
  exact ⟨f p,(central_iff K r hr p).mpr hp⟩

theorem semicircle (a : ℝ) :
    volume.real (cap a K r ∆ cap ((a+π : ℝ):Angle) K r) = mass K r a (a+π) / 4 ↔
      2*(r:ℝ) = K.V ∧ ∃ p : Plane, ∀ x ∈ K.carrier, p+p-x ∈ K.carrier := by
  rw [equal_iff K r hr hr',semicircle_iff W H,symmetry_scale K r hr,
    scaled_volume,← div_eq_inv_mul,div_eq_iff hr.ne',eq_comm (a:=K.V)]

theorem bisectors (h : 2*(r:ℝ) = K.V) (a : ℝ) :
    (4*K.V ≤ mass K r a (a+π) ∧ (mass K r a (a+π) = 4*K.V ↔
      ∃ p : Plane, ∀ x ∈ K.carrier, p+p-x ∈ K.carrier)) ∧
    (8*K.V ≤ mass K r a (a+2*π) ∧ (mass K r a (a+2*π) = 8*K.V ↔
      ∃ p : Plane, ∀ x ∈ K.carrier, p+p-x ∈ K.carrier)) := by
  have hw : (W).V = 2 := by rw [scaled_volume,← div_eq_inv_mul,div_eq_iff hr.ne'];linarith
  have ha := half_mass W H hw a
  have hb := full_mass W H hw a
  rw [mass_scale K r hr hr',symmetry_scale K r hr,le_inv_mul_iff₀ hr,← div_eq_inv_mul,div_eq_iff hr.ne',
    show (r:ℝ)*8 = 4*K.V by linarith,show 8*(r:ℝ) = 4*K.V by linarith] at ha
  rw [mass_scale K r hr hr',symmetry_scale K r hr,le_inv_mul_iff₀ hr,← div_eq_inv_mul,div_eq_iff hr.ne',
    show (r:ℝ)*16 = 8*K.V by linarith,show 16*(r:ℝ) = 8*K.V by linarith] at hb
  exact ⟨ha,hb⟩
end
end PoissonPolygons.Pardon.Sweep.AreaScale
