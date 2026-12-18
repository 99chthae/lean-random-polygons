module
public import PardonAudit.Subdivision
public import PoissonPolygons.Preliminaries.Scaling
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
open MeasureTheory Real Set
open scoped ENNReal symmDiff RealInnerProductSpace
noncomputable section
namespace PoissonPolygons.Pardon.Sweep.AreaScale
@[expose] public section
open Body

open scoped Pointwise
variable (K : Body) (r : Icc 0 K.V) (hr : 0 < (r:ℝ)) (hr' : (r:ℝ) < K.V)

local notation "R" => (r:ℝ)⁻¹
local notation "f" => dilate (inv_pos.mpr hr)
local notation "W" => K.scaled (inv_pos.mpr hr)

include hr' in
theorem large : 1 < (W).V := by
  rw [scaled_volume,lt_inv_mul_iff₀ hr,mul_one]
  exact hr'

theorem mem_body (x : Plane) : f x ∈ (W).carrier ↔ x ∈ K.carrier :=
  (f).injective.mem_set_image

theorem central_iff (c : Plane) :
    (∀ x ∈ (W).carrier, f c + f c - x ∈ (W).carrier) ↔
      (∀ x ∈ K.carrier, c + c - x ∈ K.carrier) := by
  constructor
  · intro h x hx
    rw [← mem_body K r hr,map_sub,map_add]
    exact h _ ((mem_body K r hr x).mpr hx)
  intro h y hy
  obtain ⟨x,hx,rfl⟩ := (show y ∈ f '' K.carrier from hy)
  rw [← map_add,← map_sub,mem_body K r hr]
  exact h _ hx

theorem cut_map (t : ℝ) (a : ℝ) : cut t W (√R * a) = f '' cut t K a := by
  have he (x : Plane) : √R * a ≤ proj t (f x) ↔ a ≤ proj t x := by
    rw [dilate_apply,map_smul,smul_eq_mul,mul_le_mul_iff_right₀ (sqrt_pos.mpr (inv_pos.mpr hr))]
  ext y
  obtain ⟨x,rfl⟩ := (f).surjective y
  rw [(f).injective.mem_set_image]
  change (_ ∧ f x ∈ (W).carrier) ↔ (_ ∧ x ∈ K.carrier)
  rw [mem_setOf_eq,mem_setOf_eq,he,mem_body K r hr]

local notation "u" => unit W (large K r hr hr')

theorem level_scale (t : ℝ) : (W).level t u = √R * K.level t r := by
  obtain ⟨⟨x,hx,hp⟩,ha⟩ := K.level_spec t r
  refine ((level_exists_unique (t : Angle) W (u).property).choose_spec.2 _
    ⟨⟨f x,(mem_body K r hr x).mpr hx,?_⟩,?_⟩).symm
  · rw [dilate_apply,map_smul,smul_eq_mul,hp]
  rw [tailArea,cut_map K r hr,dilate_area,← tailArea,ha,inv_mul_cancel₀ hr.ne']
  rfl

theorem cap_scale (t : ℝ) : U W (large K r hr hr') t = f '' cap t K r := by
  change cut t W ((W).level t u) = f '' cut t K (K.level t r)
  rw [level_scale K r hr hr',cut_map K r hr]

theorem g_iff (t : ℝ) (x : Plane) :
    g W (large K r hr hr') t (f x) = 0 ↔ proj t x = K.level t r := by
  rw [g,level_scale K r hr hr',dilate_apply,map_smul,smul_eq_mul,sub_eq_zero,
    mul_right_inj' (sqrt_pos.mpr (inv_pos.mpr hr)).ne']

theorem mem_chord (t : ℝ) (x : Plane) :
    f x ∈ (W).chord t u ↔ x ∈ K.chord t r := by
  simp only [chord,mem_setOf_eq,mem_body K r hr]
  exact and_congr_right fun _ => sub_eq_zero.symm.trans (g_iff K r hr hr' t x)

theorem chord_scale (t : ℝ) : (W).chord t u = f '' K.chord t r := by
  ext y
  obtain ⟨x,rfl⟩ := (f).surjective y
  rw [(f).injective.mem_set_image,mem_chord K r hr hr']

end
end PoissonPolygons.Pardon.Sweep.AreaScale
