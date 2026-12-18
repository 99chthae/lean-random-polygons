module
public import PardonAudit.SemiBase
public import PardonAudit.Concurrent
public import PardonAudit.Rigid
open MeasureTheory Set Real Filter Topology
open scoped ENNReal RealInnerProductSpace symmDiff
noncomputable section
namespace PoissonPolygons.Pardon.Sweep
@[expose] public section
open Body
variable (K : Body) (hv : 1 < K.V)

theorem short_iff {a b : ℝ} (hab : a < b) (hπ : b ≤ a+π) :
    8 * loss K hv a b = massI K hv a b ↔
      ∃ p : Plane, ∀ t ∈ Icc a b, g K hv t p = 0 := by
  constructor
  · intro h
    obtain ⟨p,_,hc⟩ := rigid K hv hab h
    exact ⟨p,hc⟩
  rintro ⟨p,hc⟩
  exact concurrent_eq K hv hab hπ p (concurrent_inside K hv hab p hc) hc

theorem semicircle_iff (a : ℝ) :
    8 * loss K hv a (a+π) = massI K hv a (a+π) ↔
      K.V = 2 ∧ ∃ p : Plane, ∀ x ∈ K.carrier, p+p-x ∈ K.carrier := by
  have ha : a < a+π := by linarith [pi_pos]
  constructor
  · intro he
    obtain ⟨p,hp,hc⟩ := rigid K hv ha he
    exact ⟨semi_volume K hv a p hc,p,semi_center K hv a p hp hc⟩
  rintro ⟨hV,p,hp⟩
  exact (short_iff K hv ha le_rfl).mpr ⟨p,fun t _ => center_cut K hv hV p hp t⟩

theorem semi_loss (hV : K.V = 2) (a : ℝ) : loss K hv a (a+π) = 1 := by
  rw [loss_eq,show volume.real (U K hv a ∩ U K hv (a+π)) = 0 from
    K.inter_opposite hV.ge a,sub_zero]

theorem long_strict {a b : ℝ} (h : a+π < b) : 8 * loss K hv a b < massI K hv a b := by
  have ha : a < a+π := by linarith [pi_pos]
  refine (loss_global K hv (ha.trans h).le).lt_of_ne ?_
  intro he
  have he' := sub_eq K hv he le_rfl ha.le h.le
  have hV := ((semicircle_iff K hv a).mp he').1
  have hb : loss K hv a b ≤ 1 := by rw [loss_eq]; exact sub_le_self _ measureReal_nonneg
  linarith [semi_loss K hv hV a, mass_add K hv a (a+π) b,mass_pos K hv h]

theorem half_mass (hV : K.V = 2) (a : ℝ) :
    8 ≤ massI K hv a (a+π) ∧ (massI K hv a (a+π) = 8 ↔
      ∃ p : Plane, ∀ x ∈ K.carrier, p+p-x ∈ K.carrier) := by
  have H := loss_global K hv (show a ≤ a+π by linarith [pi_pos])
  have he := semicircle_iff K hv a
  rw [semi_loss K hv hV,mul_one] at H he
  exact ⟨H,eq_comm.trans (he.trans (and_iff_right hV))⟩

theorem full_mass (hV : K.V = 2) (a : ℝ) :
    16 ≤ massI K hv a (a+2*π) ∧ (massI K hv a (a+2*π) = 16 ↔
      ∃ p : Plane, ∀ x ∈ K.carrier, p+p-x ∈ K.carrier) := by
  obtain ⟨h₁,e₁⟩ := half_mass K hv hV a
  obtain ⟨h₂,e₂⟩ := half_mass K hv hV (a+π)
  rw [show a+2*π = a+π+π by ring,← mass_add K hv a (a+π)]
  exact ⟨by linarith, fun h => e₁.mp (by linarith), fun h => by rw [e₁.mpr h,e₂.mpr h];norm_num⟩
end
end PoissonPolygons.Pardon.Sweep
