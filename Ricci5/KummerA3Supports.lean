import Ricci5.KummerA3Geometry
import Ricci5.KummerA3Corner
import Ricci5.KummerA3AxialPath

/-! # Uniform separation of the mode supports from the lateral face -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory


namespace Scales
variable {D : ℕ → Type*}

theorem mode_radius (s : Scales D) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n in atTop, ∀ x, C*s.a n x ≤ s.R n x / 2 := by
  have lim : Tendsto (fun n => C*s.separated n) atTop (𝓝 0) := by
    simpa only [mul_zero] using! s.separates.const_mul C
  filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn x
  obtain ⟨hi,hir,hr,_⟩ := s.radii n x
  have le := (div_le_div_of_nonneg_left (s.pos n x).le hi hir).trans (s.thin n x)
  have q := (mul_le_mul_of_nonneg_left le hc).trans hn.le
  rw [←mul_div_assoc,div_le_iff₀ hr] at q
  exact q.trans_eq (by ring)

theorem modes_away {P : ℕ → Type*} {s : Scales D} (a : Sites s P)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Y Z : ℕ → Type*} [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
    (b : ∀ n, Boundary (P n) V (Y n)) (M : ∀ n, Z n → Y n)
    {C : ℝ} (hc : 0 ≤ C) (gap : ∀ n x, (b n).gap x = 1 - a.outer n x)
    (h : ∀ n v x, C * s.a n (a.base n x) < a.r n x → (b n).atPoint x (M n v) = 0) :
    ∀ᶠ n in atTop, ∀ v, (b n).Away (M n v) := by
  filter_upwards [s.mode_radius hc] with n hn v
  exact Boundary.away_of_support (r:=a.r n) (R:=s.R n ∘ a.base n) (a:=s.a n ∘ a.base n)
    (C:=C) (fun x => (s.radii n _).2.2.1) (gap n) (fun x => hn _) (h n v)

end Scales

end Ricci5.Kummer.MovingCap
