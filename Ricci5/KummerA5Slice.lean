import Ricci5.KummerA5LagJet

/-! # Actual spatial integrability of the Gaussian slices by Fubini and projection -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal
open AxisHeat

def normalFactor (p : Params) (t h : ℝ) (w : Normal) :=
  cut t * power t * Real.exp (-((∑ i, w i ^ 2)/(4*t))) *
    Real.sqrt (4*Real.pi*(p.a*h)) / p.a

variable {p : Params} {f : Fn} {u : Point} {j : ℕ} {t h b : ℝ}

theorem normalFactor_ne (p : Params) (d : 0 < t) (l : cut t ≠ 0) (a : 0 < h)
    (w : Normal) : normalFactor p t h w ≠ 0 := by
  have := p.speed
  have e := lt_of_le_of_ne (cut_nn t) (Ne.symm l)
  unfold normalFactor power
  exact ne_of_gt (by positivity)

theorem packet_axis (f : Fn) (a : u ∈ p.strip) (d : h ∈ past p u) (v : 0 < b)
    (e : h = b^2/p.a*t) (y : E) :
    packetFn p f u b 0 (t,y) = normalFactor p t h (coords y).2 *
      (gaussian p.a h (b*(coords y).1) * f (u.1-h,u.2-b*(coords y).1)) := by
  have s := d.1
  have l : (u.1-h,u.2-b*coord y 0) ∈ p.strip :=
    ⟨by change p.t₀ ≤ u.1-h; linarith [d.2],(sub_le_self _ s.le).trans a.2⟩
  have x := p.speed
  have q : p.a*h = b^2*t := by rw [e]; field_simp
  have r : ‖y‖^2 = (coords y).1^2 + ∑ i, (coords y).2 i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  rw [packetFn,sp,jet_nil,original_eq,original,←e,indicator_of_mem l,K,heat_apply]
  have i : 0 < t := pos_of_mul_pos_right (q ▸ mul_pos x s : 0 < b^2*t) (sq_nonneg _)
  have z : -(‖y‖^2/(4*t)) = -((∑ i, (coords y).2 i ^ 2)/(4*t)) +
      -(b*(coords y).1)^2/(4*(p.a*h)) := by rw [r,q]; field_simp; ring
  simp only [normalFactor,AxisHeat.gaussian,argument,z,Real.exp_add,gaussian,
    show coord y 0 = (coords y).1 from rfl]
  field_simp

theorem packet_axis_integrable (f : Fn) (a : u ∈ p.strip) (d : h ∈ past p u)
    (v : 0 < b) (l : cut t ≠ 0) (e : h = b^2/p.a*t)
    (m : Integrable (fun y : E => packetFn p f u b 0 (t,y))) :
    Integrable (fun x => gaussian p.a h x * f (u.1-h,u.2-x)) := by
  let g := fun y : ℝ × Normal => normalFactor p t h y.2 *
    (gaussian p.a h (b*y.1) * f (u.1-h,u.2-b*y.1))
  have s : Integrable g := by
    apply (coordinates.integrable_comp_emb coords.measurableEmbedding).mp
    simp_rw [packet_axis f a d v e] at m
    exact m
  rw [Measure.volume_eq_prod ℝ Normal] at s
  obtain ⟨w,r⟩ := s.prod_left_ae.exists
  have k : 0 < t := by
    have q := d.1
    rw [e] at q
    exact pos_of_mul_pos_right q (div_nonneg (sq_nonneg _) p.speed.le)
  apply (integrable_comp_mul_left_iff _ v.ne').mp
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (normalFactor_ne p k l d.1 w)) _).mp r

end Ricci5.Kummer.Terminal
