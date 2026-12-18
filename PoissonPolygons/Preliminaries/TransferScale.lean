module
public import PoissonPolygons.Preliminaries.TransferGaussian
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace PoissonPolygons.Transfer
@[expose] public section

private theorem increase (t : ℝ) {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    |Φ (a*t/b) - Φ t| ≤ |a-b|/b := by
  apply interval (by positivity)
  intro x hx
  have he : |t| ≤ |x| := by
    rcases le_total 0 t with ht|ht
    · have h : t ≤ a*t/b := (le_div_iff₀ hb).mpr (by nlinarith)
      rw [abs_of_nonneg ht]
      exact le_trans (by rcases hx with h'|h' <;> linarith : t ≤ x) (le_abs_self _)
    · have h : a*t/b ≤ t := (div_le_iff₀ hb).mpr (by nlinarith)
      rw [abs_of_nonpos ht]
      exact le_trans (by rcases hx with h'|h' <;> linarith : -t ≤ -x) (neg_le_abs _)
  rw [show a*t/b - t = (a-b)/b*t by field_simp,
    abs_mul,abs_div,abs_of_pos hb,mul_assoc]
  exact mul_le_of_le_one_right (by positivity)
    ((mul_le_mul_of_nonneg_right he (gaussianPDFReal_nonneg _ _ _)).trans (density x).2)

theorem shift (t d : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Φ ((t*a+d)/b) - Φ t| ≤ (|d|+|a-b|)/b + |a-b|/a := by
  have h : |Φ ((t*a+d)/b) - Φ (a*t/b)| ≤ |d|/b := by
    apply interval (by positivity)
    intro x _
    rw [show (t*a+d)/b - a*t/b = d/b by ring, abs_div,abs_of_pos hb]
    exact mul_le_of_le_one_right (by positivity) (density x).1
  have h' := abs_sub_le (Φ ((t*a+d)/b)) (Φ (a*t/b)) (Φ t)
  rw [add_div |d|]
  rcases le_total b a with hba|hab
  · linarith [increase t hb hba, show 0 ≤ |a-b|/a by positivity]
  · have H := increase (a*t/b) ha hab
    rw [show b*(a*t/b)/a = t by field_simp,abs_sub_comm,abs_sub_comm b a] at H
    linarith [show 0 ≤ |a-b|/b by positivity]
end
end PoissonPolygons.Transfer
