import Ricci5.KummerCoreArithmetic
import Ricci5.KummerGaugeWeight
import Ricci5.KummerTopologicalAtlas
import Ricci5.KummerClassicalFlatKernel

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! A closed test cube in a regular window stays at least its own
radius away from each half-period. The surface weight gives a uniform
lower bound at the same scale. -/
noncomputable section
open Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Schauder GaugeWeight

private theorem window_test_lt {P : BackgroundScale} {t : Torus} {h : ℝ}
    (hh : 0 < h) (ad : Admissible P h (.window t)) : h < shapeBound * regularRadius t := by
  let x : E := fun _ => h
  have val (i : I) : ‖x i‖ = h := (Real.norm_eq_abs _).trans (abs_of_pos hh)
  have hx := (pi_norm_le_iff_of_nonneg hh.le).mpr (fun i => (val i).le)
  obtain ⟨q, hq, _⟩ := ad x (mem_closedBall_zero_iff.mpr hx)
  have small : ‖toBasis (complexCoordinates.symm q.val)‖ < regularRadius t := q.property
  rw [hq, Homeomorph.symm_apply_apply] at small
  have hi : ‖x‖ ≤ shapeBound * ‖toBasis x‖ := by simpa using basis_inv_bound (toBasis x)
  exact (val 0).symm.le.trans_lt ((norm_le_pi_norm x 0).trans_lt
    (hi.trans_lt (mul_lt_mul_of_pos_left small shape_pos)))

private theorem window_tip_distance (t : Torus) (q : windowDomain t) (b : Tip) :
    regularRadius t ≤ radius b (blowdown (windowParam t q)) := by
  let z := t + wrap (Hopf.pair q.val.1 q.val.2)
  change regularRadius t ≤ radius b (quotientPoint z)
  rw [radius_mk]
  have near : dist z t < regularRadius t := mem_ball.mp (in_window t q)
  have eq : dist (halfPeriod b) (-t) = dist t (halfPeriod b) := by
    rw [dist_comm]
    simpa only [neg_halfPeriod] using dist_neg_neg t (halfPeriod b)
  have tri := dist_triangle t (halfPeriod b) (-t)
  rw [eq] at tri
  have hr : regularRadius t ≤ dist t (-t) / 4 := min_le_right _ _
  rw [dist_comm] at near
  linarith [dist_triangle t z (halfPeriod b)]

private theorem window_weight_near {t : Torus} {q : windowDomain t} {b : Tip}
    (near : radius b (blowdown (windowParam t q)) ≤ gateRadius) :
    (regularRadius t / shapeBound) ^ 2 ≤ base (blowdown (windowParam t q)) := by
  have le := window_tip_distance t q b
  rw [base_near b near]
  let z := t + wrap (Hopf.pair q.val.1 q.val.2)
  change radius b (quotientPoint z) ≤ gateRadius at near
  change regularRadius t ≤ radius b (quotientPoint z) at le
  change _ ≤ denomAt (halfPeriod b + z)
  rw [radius_mk] at near le
  have r := (div_le_div_of_nonneg_right le shape_pos.le).trans (FlatHodge.euclideanRadius_compare (near.trans gate_le_quarter)).1
  have pos : 0 ≤ regularRadius t := le_min (by norm_num) (by positivity)
  have sq := pow_le_pow_left₀ (div_nonneg pos shape_pos.le) r 2
  rw [FlatHodge.euclideanRadius, Real.sq_sqrt (Hopf.mass_nonneg _),
    sub_eq_add_neg, neg_halfPeriod, add_comm z] at sq
  exact sq.trans (le_add_of_nonneg_right (le_max_left _ _))

theorem uniform_window_radius :
    ∃ D : ℝ, 0 < D ∧ ∀ {P : BackgroundScale} {t : Torus} {h : ℝ},
      0 < h → Admissible P h (.window t) → ∀ (x : E), x ∈ closedBall (0:E) h →
      ∀ q : windowDomain t, q.val = complexCoordinates x →
        h ≤ D * radiusAt P.a (windowParam t q) := by
  obtain ⟨l, _, hl, _, lower⟩ := outer_fourth_bounds zero_lt_one
  let r := l ^ (1/4 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hl _
  have bpos := shape_pos
  have sqpos := sq_pos_of_pos bpos
  refine ⟨max (shapeBound^2) (shapeBound * r⁻¹), sqpos.trans_le (le_max_left _ _), ?_⟩
  intro P t h hh ad _ _ q _
  have ht := window_test_lt hh ad
  have pos := (P.ha.trans_le (radius_lower P.ha (windowParam t q))).le
  by_cases near : ∃ b, radius b (blowdown (windowParam t q)) ≤ gateRadius
  · obtain ⟨b, hb⟩ := near
    let u := h / shapeBound^2
    have hu : 0 < u := div_pos hh sqpos
    have le : u ≤ regularRadius t / shapeBound := by
      dsimp [u]
      rw [div_le_div_iff₀ sqpos bpos, sq]
      exact (mul_le_mul_of_nonneg_right ht.le bpos.le).trans_eq (by ring)
    have sq := (pow_le_pow_left₀ hu.le le 2).trans (window_weight_near hb)
    have power : u^4 ≤ fourth P.a (windowParam t q) := by
      rw [show u^4 = (u^2)^2 by ring]
      exact (pow_le_pow_left₀ (sq_nonneg _) sq 2).trans (le_add_of_nonneg_left (by positivity))
    have bound := Real.rpow_le_rpow (pow_nonneg hu.le 4) power (by norm_num : (0:ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast_mul hu.le] at bound
    norm_num at bound
    exact ((div_le_iff₀' sqpos).mp bound).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) pos)
  · have out : windowParam t q ∈ exterior 1 := fun b hb =>
      near ⟨b, hb.1.trans (by core_bound)⟩
    have low := (lower (a:=0) le_rfl zero_le_one _ out).1
    have comp : fourth 0 (windowParam t q) ≤ fourth P.a (windowParam t q) :=
      add_le_add (pow_le_pow_left₀ le_rfl P.ha.le 4) le_rfl
    have weight : r ≤ radiusAt P.a (windowParam t q) :=
      Real.rpow_le_rpow hl.le (low.trans comp) (by norm_num)
    have h1 : h ≤ shapeBound := ht.le.trans (mul_le_of_le_one_right bpos.le
      ((min_le_left _ _).trans (by norm_num : (1:ℝ)/8 ≤ 1)))
    have h2 : shapeBound = shapeBound * r⁻¹ * r := by rw [mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
    exact h1.trans (h2.le.trans (mul_le_mul (le_max_right _ _) weight hr.le
      (sqpos.le.trans (le_max_left _ _))))

end Ricci5.Kummer.RealGeometry
