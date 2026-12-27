import Ricci5.KummerOutsideRegular

/-! # A strictly positive spatial scale on every fixed truncated problem -/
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
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

open AxialFamily

def floor (a : Stage L) :=
  Real.sqrt L.d.floor * a.l * a.last ^ ((L.p.m:ℝ) + 1/2) / 2

theorem floor_pos (a : Stage L) : 0 < floor a := by
  have := L.d.floor_pos
  have := a.positive
  have := a.small
  unfold floor; positivity

theorem band_floor (a : Stage L) (d : t ∈ Icc 0 a.T) (x : E) :
    floor a ≤ Mark.scale (a.path t (project x).2) := by
  have b : t ∈ Ico 0 (duration L) := ⟨d.1,d.2.trans_lt a.bound⟩
  have l := clock b (x 0)
  have e : a.last ≤ L.ρ (L.b+t,x 0) := by
    apply le_of_sq_le_sq _ (Setup.pos l).le
    rw [a.squared]
    change _ ≤ base L t x ^ 2
    rw [base_sq b]
    linarith [d.2,sq_nonneg (q L.z (x 0))]
  have h := (Setup.comparable l a.small a.phase).1
  have w : a.path t (project x).2 = L.period a.l a.H (L.b+t,x 0) := by
    change AxialFamily.family L a.T a.l a.H t (Circle.exp (x 0)) = _
    rw [at_angle a.cut a.phase,stamp_on _ d]; rfl
  rw [w]
  apply le_trans _ h
  unfold floor
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans _ (Setup.reference_lower l a.small.le)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow a.positive.le e (by positivity))
    (mul_nonneg (Real.sqrt_nonneg _) a.small.le)

theorem OuterPoint.lower (h : OuterPoint a t x) : floor a ≤ ρ x :=
  (band_floor a h.time x).trans h.far

theorem OuterPoint.price (h : OuterPoint a t x) (d : 0 ≤ c+1) :
    (weight L c t x)⁻¹ ≤ physical.R / floor a ^ (c+1) := by
  rw [weight,inv_div]
  refine div_le_div₀ (by linarith [physical.size]) (physical.dist_bound x)
    (Real.rpow_pos_of_pos (floor_pos a) _) ?_
  exact Real.rpow_le_rpow (floor_pos a).le
    (h.lower.trans (le_add_of_nonneg_left (base_nonneg _ _ _))) d

end Ricci5.Reading
