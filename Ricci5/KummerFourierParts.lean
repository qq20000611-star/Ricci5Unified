import Ricci5.KummerRoundCriterion

variable [flatShapeData : Ricci5.Kummer.FlatShape]

noncomputable section
open Set MeasureTheory Real Filter Topology
namespace Ricci5.EguchiHanson.Link.Mode
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-! No boundary terms on the two angle circles. -/
def coeff (w : Wave) (r : Bool) (f : Tor → ℝ) :=
  (∫ y in square, trig w r y * f y) / weight w

theorem weight_pos (w : Wave) : 0 < weight w := by unfold weight; split <;> positivity

theorem coeff_sub (w : Wave) (r : Bool) {f g : Tor → ℝ}
    (hf : ContinuousOn f square) (hg : ContinuousOn g square) :
    coeff w r (fun y => f y - g y) = coeff w r f - coeff w r g := by
  have ht := (trig_cont w r).continuousOn (s:=square)
  simp only [coeff,mul_sub,integral_sub (tor_pair ht hf) (tor_pair ht hg),sub_div]

theorem coeff_scale (w : Wave) (r : Bool) (c : ℝ) (f : Tor → ℝ) :
    coeff w r (fun y => c*f y) = c * coeff w r f := by
  unfold coeff
  simp only [mul_left_comm _ c,integral_const_mul,mul_div_assoc]

theorem parts (w : Wave) (r : Bool) (k : ℝ) {f g : Tor → ℝ}
    (hf : ContinuousOn f square) (hg : ContinuousOn g square)
    (hz : (∫ y in square, (k * trig w (!r) y) * f y + trig w r y * g y) = 0) :
    coeff w r g = -k * coeff w (!r) f := by
  have hi := tor_pair (trig_cont w (!r)).continuousOn hf
  simp only [mul_assoc] at hz
  rw [integral_add (hi.const_mul _) (tor_pair (trig_cont w r).continuousOn hg),
    integral_const_mul] at hz
  unfold coeff
  rw [← mul_div_assoc]
  congr 1
  linarith

variable {u : Form} (reg : Regular u) (w : Wave) (r : Bool) (j : Fin 3) {x : ℝ}
include reg

theorem coeff_y (hx : x ∈ polar) :
    coeff w r (fun y => dy (u j) (x,y)) =
      -(if r then (w.m : ℝ) else -w.m) * coeff w (!r) (fun y => u j (x,y)) := by
  let k := if r then (w.m : ℝ) else -w.m
  apply parts w r k (tor_cont (reg.cont j) hx) (tor_cont (reg.cy j) hx)
  let F := fun y : Tor => k * trig w (!r) y * u j (x,y) + trig w r y * dy (u j) (x,y)
  have hc : ContinuousOn F square :=
    ((continuousOn_const.mul (trig_cont w (!r)).continuousOn).mul (tor_cont (reg.cont j) hx)).add
      ((trig_cont w r).continuousOn.mul (tor_cont (reg.cy j) hx))
  have hi : Integrable F ((volume.restrict az).prod (volume.restrict az)) := by
    rw [Measure.prod_restrict]; exact tor_int hc
  change (∫ y in square, F y) = 0
  rw [Measure.volume_eq_prod,←Measure.prod_restrict,integral_prod_symm F hi]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro q hq
  apply line (g:=fun p => trig w r (p,q)*u j (x,p,q)) (by positivity)
  · intro p hp
    have d := trig_deriv w r (fun t => (t,q)) p w.m (fun d => by
      unfold ang
      simpa using ((((hasDerivAt_id' p).const_mul (w.m:ℝ)).add_const (w.n*q)).add_const d))
      (by simp_all)
    exact d.mul (reg.y j (x,p,q) ⟨hx,hp,hq⟩)
  · exact hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hp => ⟨hp,hq⟩)
  · rw [reg.seamY j x hx q hq]
    have e : ang w.m w.n (phaseOf w r) (2*π,q) =
        ang w.m w.n (phaseOf w r) (0,q) + w.m*(2*π) := by unfold ang; ring
    unfold trig waveCos
    rw [e,cos_add_int_mul_two_pi]

theorem coeff_z (hx : x ∈ polar) :
    coeff w r (fun y => dz (u j) (x,y)) =
      -(if r then (w.n : ℝ) else -w.n) * coeff w (!r) (fun y => u j (x,y)) := by
  let k := if r then (w.n : ℝ) else -w.n
  apply parts w r k (tor_cont (reg.cont j) hx) (tor_cont (reg.cz j) hx)
  let F := fun y : Tor => k * trig w (!r) y * u j (x,y) + trig w r y * dz (u j) (x,y)
  have hc : ContinuousOn F square :=
    ((continuousOn_const.mul (trig_cont w (!r)).continuousOn).mul (tor_cont (reg.cont j) hx)).add
      ((trig_cont w r).continuousOn.mul (tor_cont (reg.cz j) hx))
  change (∫ y in square, F y) = 0
  rw [Measure.volume_eq_prod,setIntegral_prod F (tor_int hc)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro p hp
  apply line (g:=fun q => trig w r (p,q)*u j (x,p,q)) (by positivity)
  · intro q hq
    have d := trig_deriv w r (fun t => (p,t)) q w.n (fun d => by
      unfold ang
      simpa using ((((hasDerivAt_id' q).const_mul (w.n:ℝ)).const_add (w.m*p)).add_const d))
      (by simp_all)
    exact d.mul (reg.z j (x,p,q) ⟨hx,hp,hq⟩)
  · exact hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hp,hq⟩)
  · rw [reg.seamZ j x hx p hp]
    have e : ang w.m w.n (phaseOf w r) (p,2*π) =
        ang w.m w.n (phaseOf w r) (p,0) + w.n*(2*π) := by unfold ang; ring
    unfold trig waveCos
    rw [e,cos_add_int_mul_two_pi]

end Ricci5.EguchiHanson.Link.Mode
