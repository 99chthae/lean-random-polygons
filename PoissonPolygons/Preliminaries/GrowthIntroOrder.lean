module
public import PoissonPolygons.Preliminaries.RatePowers
open Set Real Filter Topology
noncomputable section
namespace PoissonPolygons.Body
@[expose] public section

namespace Growth

variable {ι : Type} [Preorder ι] {f g h x : ι → ℝ}

/-- Positive two-sided order, with constants allowed to depend on the functions. -/
def Comparable (f g : ι → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ i in atTop, 0 < g i ∧ f i ∈ Icc (a*g i) (b*g i)

def Exponent (f x : ι → ℝ) (α : ℝ) :=
  Tendsto (fun i => log (f i) / log (x i)) atTop (𝓝 α)

theorem Comparable.trans (hf : Comparable f g) (hg : Comparable g h) : Comparable f h := by
  obtain ⟨a,b,ha,hb,H⟩ := hf
  obtain ⟨c,d,hc,hd,G⟩ := hg
  refine ⟨a*c,b*d,by positivity,by positivity,?_⟩
  filter_upwards [H,G] with i hi gi
  rw [mul_assoc,mul_assoc]
  exact ⟨gi.1,(mul_le_mul_of_nonneg_left gi.2.1 ha.le).trans hi.2.1,
    hi.2.2.trans (mul_le_mul_of_nonneg_left gi.2.2 hb.le)⟩

theorem Comparable.invSqrt (hf : Comparable f g) :
    Comparable (fun i => 1/√(f i)) (fun i => 1/√(g i)) := by
  obtain ⟨a,b,ha,hb,H⟩ := hf
  refine ⟨1/√b,1/√a,by positivity,by positivity,?_⟩
  filter_upwards [H] with i hi
  obtain ⟨hg,hl,hu⟩ := hi
  have hp := (mul_pos ha hg).trans_le hl
  simp only [one_div,← mul_inv,← sqrt_mul hb.le,← sqrt_mul ha.le]
  exact ⟨by positivity, (inv_le_inv₀ (by positivity) (by positivity)).mpr (sqrt_le_sqrt hu),
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (sqrt_le_sqrt hl)⟩

theorem Comparable.exponent (hf : Comparable f g) (hx : Tendsto x atTop atTop)
    {α : ℝ} (ht : Exponent f x α) : Exponent g x α := by
  obtain ⟨a,b,ha,hb,H⟩ := hf
  have e (z : ℝ) : Tendsto (fun i => log (f i)/log (x i) - log z/log (x i))
      atTop (𝓝 α) := by
    unfold Exponent at ht
    simpa using ht.sub ((tendsto_const_nhds (x := log z)).div_atTop
      (tendsto_log_atTop.comp hx))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (e b) (e a)
  · filter_upwards [H,hx.eventually (eventually_gt_atTop 1)] with i hi hxi
    obtain ⟨hg,hl,hu⟩ := hi
    have hh := log_le_log ((mul_pos ha hg).trans_le hl) hu
    rw [log_mul hb.ne' hg.ne'] at hh
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (log_pos hxi).le
  filter_upwards [H,hx.eventually (eventually_gt_atTop 1)] with i hi hxi
  obtain ⟨hg,hl,_⟩ := hi
  have hh := log_le_log (mul_pos ha hg) hl
  rw [log_mul ha.ne' hg.ne'] at hh
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (log_pos hxi).le

theorem no_exponent (hf : Comparable f (fun i => 1 / √(g i)))
    (hg : ∀ᶠ i in atTop, 0 < g i) (hx : Tendsto x atTop atTop)
    (hn : ¬ ∃ α, Exponent g x α) : ¬ ∃ β, Exponent f x β := by
  rintro ⟨β,hβ⟩
  have hh := hf.exponent hx hβ
  unfold Exponent at hh
  refine hn ⟨(-2)*β,(hh.const_mul (-2)).congr' ?_⟩
  filter_upwards [hg] with i hi
  rw [one_div,log_inv,log_sqrt hi.le]
  ring

end Growth
end
end PoissonPolygons.Body
