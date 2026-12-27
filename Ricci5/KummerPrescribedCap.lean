import Ricci5.KummerPrescribedSource

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Exact spatial formula on a marked cap in the prescribed coordinates.
No derivative of a choice of moving frame occurs in this formula. -/
noncomputable section
open Set Function Filter Topology MeasureTheory Matrix Metric
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume PeriodChart
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def capInput (b : Tip) (x : ℝ × FullVariables) : Period :=
  changeLabels ((x.1^8)^4) x.2.1 b

def capProfile (b : Tip) (i j : Fin 3) (x : ℝ × FullVariables) :=
  let q := x.2.1
  let v := capInput b x
  x.1^4 * ((∑ c, q c i * q c j)/2) +
    radialPart (relativeData (v,x.2.2)) / (magnitude v)^2 * (q b i * q b j)

def capSource (R : ℝ) (p : Labels) (b : Tip) (i j : Fin 3) (x : FullVariables) :=
  R^28 * capProfile b i j (R,p+x.1,x.2)

theorem cap_off (P : BackgroundScale) (b : Tip) (side : Bool) (x : affineDomain)
    (c : Tip) (hc : c ≠ b) : localDefect P c (chartParam b side x) = 0 := by
  let y := chartParam b side x
  have ht : blowdown y ∈ tipBall b :=
    (mem_tipBall_iff b _).mpr ((param_mem b side x).1.trans_le gate_le_quarter)
  apply ite_eq_right
  intro h
  have hk : radius c (blowdown y) < 1/4 := h.1.trans_lt (by norm_num [gateRadius])
  exact disjoint_left.mp (quotient_balls_disjoint hc) ((mem_tipBall_iff c _).mpr hk) ht

theorem cap_local (P : BackgroundScale) (b : Tip) (side : Bool) (x : affineDomain) :
    localDefect P b (chartParam b side x) = capD P.a P.S x - 1 := by
  rw [←P.relativeDensity_cap b side x]
  change _ = 1 + (∑ c, localDefect P c (chartParam b side x)) - 1
  rw [Finset.sum_eq_single b (fun c _ => cap_off P b side x c) (by simp),add_sub_cancel_left]

theorem cap_source_value (M : IndependentMarking) {R : ℝ} (hr : 0 < R)
    {p u : Labels} {s : Tip → Bool}
    (h : M.Realizes (relativePeriod (R^8) p (preimageShift (R^8) p u)) s)
    (reg : Regular (-((R^8)^4),p+preimageShift (R^8) p u))
    (back : changeLabels (-((R^8)^4)) (p+preimageShift (R^8) p u) = p+u)
    (b : Tip) (side : Bool) (x : affineDomain) (w : ℍ)
    (hx : radiusSq x = R^2 * Quaternion.normSq w) (i j : Fin 3) :
    let A := normalizer (R^8) (p+preimageShift (R^8) p u)
    M.axisGram A (chartParam b side x) i j - (1 : Mat) i j =
      capSource R p b i j (u,w) := by
  intro A
  let y := chartParam b side x
  let v := preimageShift (R^8) p u
  let q := p+u
  let z := p b + v b
  have zval : capInput b (R,q,w) = z := congrFun (shift_identity (R^8) p u).symm b
  have off (c : Tip) (hc : c ≠ b) : capMass (M.tip c).scale c y = 0 := by
    rw [capMass,cap_off _ b side x c hc,neg_zero,zero_div]
  have d : localDefect (M.tip b).scale b y = R^28 * radialPart (relativeData (z,w)) := by
    obtain ⟨ha,hS⟩ := M.ratios hr h b
    rw [cap_local,capD,hx,ha,hS]
    exact radial_rescaled hr (relativeData (z,w))
  have area : Real.pi*(M.tip b).scale.a^2 = (R^8)^2 * magnitude z :=
    (h b).2.1.trans (magnitude_scale _ (by positivity))
  have zp : 0 < magnitude z := pos_of_mul_pos_right
    (area ▸ mul_pos Real.pi_pos (sq_pos_of_pos (M.tip b).scale.ha)) (by positivity)
  change M.axisGram (normalizer (R^8) (p+v)) y i j - (1:Mat) i j = _
  rw [M.prescribed_source h reg back]
  simp only [centeredCap,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [Finset.sum_eq_single (f:=fun c => capMass (M.tip c).scale c y * ((p+u) c i * (p+u) c j)) b (fun c _ hc => by rw [off c hc,zero_mul]) (by simp)]
  rw [capMass,d,area]
  change (R^8)^4 * (1/2 * (∑ c, q c i*q c j) -
    (- (R^28 * radialPart (relativeData (z,w))) / ((R^8)^2 * magnitude z)^2) *
    (q b i*q b j)) = R^28 * capProfile b i j (R,q,w)
  simp only [capProfile,zval]
  field_simp
  ring

end Ricci5.Kummer.Forms.IndependentMarking
