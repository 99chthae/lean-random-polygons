module
public import PoissonPolygons.Preliminaries.GrowthIntroOrder
open Set Real Filter Topology
noncomputable section
namespace PoissonPolygons.Body.Growth
@[expose] public section

variable {ι : Type} [Preorder ι] {f g x y : ι → ℝ}

theorem Comparable.pow (hf : Comparable f g) (p : ℝ) :
    Comparable (fun i => (f i)^p) (fun i => (g i)^p) := by
  obtain ⟨a,b,ha,hb,H⟩ := hf
  rcases le_total 0 p with hp|hp
  · refine ⟨a^p,b^p,by positivity,by positivity,?_⟩
    filter_upwards [H] with i hi
    obtain ⟨hg,hl,hu⟩ := hi
    rw [← mul_rpow ha.le hg.le,← mul_rpow hb.le hg.le]
    exact ⟨by positivity,rpow_le_rpow (mul_pos ha hg).le hl hp,
      rpow_le_rpow ((mul_pos ha hg).le.trans hl) hu hp⟩
  refine ⟨b^p,a^p,by positivity,by positivity,?_⟩
  filter_upwards [H] with i hi
  obtain ⟨hg,hl,hu⟩ := hi
  rw [← mul_rpow ha.le hg.le,← mul_rpow hb.le hg.le]
  exact ⟨by positivity,rpow_le_rpow_of_nonpos ((mul_pos ha hg).trans_le hl) hu hp,
    rpow_le_rpow_of_nonpos (mul_pos ha hg) hl hp⟩

theorem Comparable.mul (hf : Comparable f g) (hx : Comparable x y) :
    Comparable (fun i => f i*x i) (fun i => g i*y i) := by
  obtain ⟨a,b,ha,hb,H⟩ := hf
  obtain ⟨c,d,hc,hd,G⟩ := hx
  refine ⟨a*c,b*d,by positivity,by positivity,?_⟩
  filter_upwards [H,G] with i hi gi
  obtain ⟨hg,hl,hu⟩ := hi
  obtain ⟨hy,h₁,h₂⟩ := gi
  rw [mul_mul_mul_comm a,mul_mul_mul_comm b]
  exact ⟨by positivity,mul_le_mul hl h₁ (by positivity) ((mul_pos ha hg).le.trans hl),
    mul_le_mul hu h₂ ((mul_pos hc hy).le.trans h₁) (by positivity)⟩

theorem Comparable.logs (hf : Comparable f g) (hg : Tendsto g atTop atTop) :
    Comparable (fun i => log (f i)) (fun i => log (g i)) := by
  obtain ⟨a,b,ha,hb,H⟩ := hf
  refine ⟨1/2,2,by norm_num,by norm_num,?_⟩
  have ht := tendsto_log_atTop.comp hg
  filter_upwards [H,ht.eventually (eventually_ge_atTop (-2*log a)),
    ht.eventually (eventually_ge_atTop (log b)),ht.eventually (eventually_gt_atTop 0)]
    with i hi hl hu hp
  obtain ⟨hg,hl',hu'⟩ := hi
  have h₁ := log_le_log (mul_pos ha hg) hl'
  have h₂ := log_le_log ((mul_pos ha hg).trans_le hl') hu'
  rw [log_mul ha.ne' hg.ne'] at h₁
  rw [log_mul hb.ne' hg.ne'] at h₂
  simp only [Function.comp_apply] at hl hu
  exact ⟨hp,by linarith,by linarith⟩

def profile (β γ t : ℝ) := t^β * (log t)^γ

theorem profile_scale {u : ℝ → ℝ} (hu : Comparable u id) (β γ : ℝ) :
    Comparable (fun x => profile β γ (u x)) (profile β γ) :=
  (hu.pow β).mul ((hu.logs tendsto_id).pow γ)

theorem profile_rate (β γ : ℝ) {x : ℝ} (hx : 1 < x) :
    1 / √(profile β γ x) = profile (-β/2) (-γ/2) x := by
  have h := (zero_lt_one.trans hx).le
  have h' := (log_pos hx).le
  rw [profile,profile,sqrt_mul (rpow_nonneg h _),one_div,mul_inv,sqrt_eq_rpow,sqrt_eq_rpow,
    ← rpow_mul h,← rpow_mul h',← rpow_neg h,← rpow_neg h']
  ring_nf

end
end PoissonPolygons.Body.Growth
