import Ricci5.KummerPolarInjective

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! The image is precisely the punctured affine disc bundle away from the second chart axis. -/
noncomputable section
open Set Function Matrix Filter Topology
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric EguchiHanson EguchiHanson.AngularForms RealCoordinates Forms
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false


open Real MeasureTheory

def affineCell (S : ℝ) : Set C2 := {p | radiusSq p < S ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}

theorem radial_inverse {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∃ r : ℝ, a < r ∧ r^4-a^4 = s^2 := by
  let r := √(√(a^4+s^2))
  have hr : 0 < r := by unfold r; positivity
  have e : r^4 = a^4+s^2 := by
    rw [show r^4=(r^2)^2 by ring]
    unfold r
    rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  refine ⟨r,?_,by linarith⟩
  by_contra! h
  linarith only [e,pow_le_pow_left₀ hr.le h 4,sq_pos_of_pos hs]

theorem euler_radius_sq {a : ℝ} {x : Space4} (ha : 0 < a) (hx : x ∈ EguchiHanson.chart a) :
    (radiusSq (eulerPoint a x))^2 = (x 0)^4 - a^4 :=
  (radiusSq_square _).trans (fibre_radius ha hx)

theorem polar_mem {a S : ℝ} (ha : 0 < a) (hs : 0 < S) {x : Space4}
    (hx : x ∈ polarCell a S) : eulerPoint a x ∈ affineCell S := by
  have h := polar_chart hx
  have hn (t : ℝ) : phase t ≠ 0 := norm_pos_iff.mp (by rw [phase_norm_one]; norm_num)
  refine ⟨?_,mul_ne_zero (Complex.ofReal_ne_zero.mpr (slope_positive h).ne') (hn _),
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (fibre_positive ha h).ne') (hn _)⟩
  by_contra! he
  have le := pow_le_pow_left₀ hs.le he 2
  rw [euler_radius_sq ha h] at le
  exact hx.1.2.not_ge le

theorem polar_onto {a : ℝ} (ha : 0 < a) (S : ℝ) : SurjOn (eulerPoint a) (polarCell a S) (affineCell S) := by
  intro y hy
  obtain ⟨r,hr,er⟩ := radial_inverse ha (radiusSq_pos hy.2.2)
  obtain ⟨p,hp,q,hq,ez,ew⟩ := phase_coords y.1 y.2
  let t := 2*arctan ‖y.1‖
  have ht : t ∈ Ioo 0 π := by
    unfold t
    exact ⟨by have := arctan_pos.mpr (norm_pos_iff.mpr hy.2.1); positivity,
      by linarith [arctan_lt_pi_div_two ‖y.1‖]⟩
  let x : Space4 := ![r,t,p,q]
  have hx : x ∈ polarCell a S := ⟨⟨hr,er.trans_lt
    (pow_lt_pow_left₀ hy.1 (radiusSq_nonneg _) (by decide))⟩,ht,hp,hq⟩
  have h := polar_chart hx
  refine ⟨x,hx,?_⟩
  have fst : (eulerPoint a x).1 = y.1 := by
    change (tan (2*arctan ‖y.1‖/2) : ℂ)*phase (-p) = _
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),tan_arctan,ez]
  have he : radiusSq (eulerPoint a x) = radiusSq y :=
    (sq_eq_sq₀ (radiusSq_nonneg _) (radiusSq_nonneg _)).mp ((euler_radius_sq ha h).trans er)
  unfold radiusSq at he
  rw [fst] at he
  have ns := mul_right_cancel₀ (weight_pos _).ne' he
  let v := discRoot a r*cos (t/2)^2
  have hv : 0 < v := fibre_positive ha h
  change ‖(v:ℂ)*phase (q+p)‖ = ‖y.2‖ at ns
  rw [norm_mul,phase_norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv] at ns
  refine Prod.ext fst ?_
  change (v:ℂ)*phase (q+p) = _
  rw [ns,ew]

theorem polar_image {a S : ℝ} (ha : 0 < a) (hs : 0 < S) :
    eulerPoint a '' polarCell a S = affineCell S :=
  Subset.antisymm (image_subset_iff.mpr (fun _ h => polar_mem ha hs h)) (polar_onto ha S)


end Ricci5.Kummer.EHBolt
