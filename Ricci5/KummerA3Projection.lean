import Ricci5.KummerA3Actions

/-! # Changing the scale of a Hölder box and the material axial projection -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap
open Ricci5.CapMoments MeasureTheory
open Ricci5.PeriodMoments
variable {P Q V : Type*} [PseudoMetricSpace P] [PseudoMetricSpace Q]
  [NormedAddCommGroup V] {α B D : ℝ} {S : Set P} {T : Set Q}

theorem pull_box {f : P → V} (h : BoxBound S α f B) (ha : 0 ≤ α)
    (hb : 0 ≤ B) (hd : 1 ≤ D) (p : Q → P) (hp : MapsTo p T S)
    (lip : ∀ x ∈ T, ∀ y ∈ T, dist (p x) (p y) ≤ D * dist x y) :
    BoxBound T α (f ∘ p) (D^α*B) where
  size x hx := (h.size _ (hp hx)).trans (le_mul_of_one_le_left hb
    (Real.one_le_rpow hd ha))
  diff x hx y hy := by
    refine (h.diff _ (hp hx) _ (hp hy)).trans ?_
    have e := Real.rpow_le_rpow dist_nonneg (lip x hx y hy) ha
    rw [Real.mul_rpow (zero_le_one.trans hd) dist_nonneg] at e
    exact (mul_le_mul_of_nonneg_left e hb).trans_eq (by ring)

def Box.site (b : Box) (x : AxialPoint) : AxialPoint := ⟨b.z x,b.t x⟩

theorem Box.site_dist (b : Box) (x y : AxialPoint) :
    dist (b.site x) (b.site y) = b.a * dist x y := by
  change |b.axis+b.a*x.z-(b.axis+b.a*y.z)|+
    Real.sqrt |b.time+b.a^2*x.t-(b.time+b.a^2*y.t)| = b.a*(|x.z-y.z| + Real.sqrt |x.t-y.t|)
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,←mul_sub,←mul_sub,
    abs_mul,abs_mul,abs_of_pos b.pos,abs_of_pos (sq_pos_of_pos b.pos),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq b.pos.le,mul_add]

/-- A normal-shell estimate in b'-scaled coordinates also holds
    in every a-box with a ≤ b'. The seminorm has the extra ratio. -/
theorem Box.from_shell (b : Box) {r : ℝ} (hr : b.a ≤ r)
    {U : Set AxialPoint} {f : AxialPoint → V} (h : BoxBound U α f B)
    (ha : 0 ≤ α) (hb : 0 ≤ B)
    (hp : MapsTo (fun x => (b.site x).rescale r) b.domain U) :
    BoxBound b.domain α (fun x => f ((b.site x).rescale r)) B ∧
    ∀ x ∈ b.domain, ∀ y ∈ b.domain,
      ‖f ((b.site x).rescale r) - f ((b.site y).rescale r)‖ ≤
        B * (b.a/r)^α * dist x y ^ α := by
  have p := b.pos.trans_le hr
  have d (x y : AxialPoint) :
      dist ((b.site x).rescale r) ((b.site y).rescale r) = b.a/r * dist x y := by
    rw [AxialPoint.rescale_dist p,site_dist]
    ring
  constructor
  · have k := pull_box h ha hb le_rfl _ hp fun x _ y _ => by
      rw [d]
      exact mul_le_mul_of_nonneg_right ((div_le_one p).mpr hr) dist_nonneg
    simpa only [Function.comp_def,Real.one_rpow,one_mul] using k
  intro x hx y hy
  refine (h.diff _ (hp hx) _ (hp hy)).trans_eq ?_
  rw [d,Real.mul_rpow (div_pos b.pos p).le dist_nonneg,mul_assoc]

end Ricci5.Kummer.MovingCap
