import Ricci5.KummerReadingScale

/-! # Periodic singular weight for the exterior and the two event points -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter I} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

def base (L : Setup) (t : ℝ) (x : E) := L.ρ (L.b+t,x 0)
def reach (L : Setup) (t : ℝ) (x : E) := base L t x + ρ x
def weight (L : Setup) (c t : ℝ) (x : E) := (reach L t x)^(c+1) / ρ x

omit [FlatShape] in
theorem clock (m : t ∈ Ico 0 (duration L)) (y : ℝ) : (L.b+t,y) ∈ L.domain :=
  ⟨le_add_of_nonneg_right m.1,by change L.b+t < _; exact add_lt_of_lt_sub_left m.2⟩

omit [FlatShape] in
theorem base_nonneg (L : Setup) (t : ℝ) (x : E) : 0 ≤ base L t x :=
  Real.sqrt_nonneg _

omit [FlatShape] in
theorem base_pos (m : t ∈ Ico 0 (duration L)) (x : E) : 0 < base L t x :=
  Setup.pos (clock m (x 0))

omit [FlatShape] in
theorem base_sq (m : t ∈ Ico 0 (duration L)) (x : E) :
    base L t x ^ 2 = q L.z (x 0) ^ 2 + (duration L-t) := by
  have h := σ_sq L.z (L.in_strip (Setup.mem (clock m (x 0))))
  exact h.trans (by simp only [Outside.duration]; ring)

theorem reach_pos (L : Setup) (t : ℝ) (m : 0 < ρ x) : 0 < reach L t x :=
  add_pos_of_nonneg_of_pos (base_nonneg _ _ _) m

theorem weight_pos (L : Setup) (c t : ℝ) (m : 0 < ρ x) : 0 < weight L c t x :=
  div_pos (Real.rpow_pos_of_pos (reach_pos _ _ m) _) m

theorem reach_le (m : t ∈ Ico 0 (duration L)) (x : E) :
    reach L t x ≤ 3 + physical.R :=
  add_le_add (Setup.bound (clock m (x 0))) (physical.dist_bound x)

theorem global_price (m : t ∈ Ico 0 (duration L)) (d : 0 ≤ c+1) (h : 0 < ρ x) :
    weight L c t x * ρ x ≤ (3 + physical.R)^(c+1) := by
  rw [weight,div_mul_cancel₀ _ h.ne']
  exact Real.rpow_le_rpow (reach_pos _ _ h).le (reach_le m x) d

end Ricci5.Reading
