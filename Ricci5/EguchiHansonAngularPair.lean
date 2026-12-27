import Ricci5.EguchiHansonMaterialDensity

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The two off-diagonal quadratic forms in the smooth affine coframe.
Their signs change together on the O(-2) overlap. Raising both
indices cancels the two momentum factors, also at the bolt. -/
noncomputable section
open Set Filter Topology Function
namespace Ricci5.Kummer.EHBolt
open CanonicalForm CapMetric

def angularPair (p v : C2) : ℂ := v.1*vertical p v/(CapMetric.weight p.1:ℂ)

theorem angularPair_change {p : C2} (hp : p.1≠0) (v : C2) :
    angularPair (affineChange p) (fderiv ℂ affineChange p v)= -angularPair p v := by
  have hn : (Complex.normSq p.1:ℂ)≠0 := by exact_mod_cast (Complex.normSq_pos.mpr hp).ne'
  have hw : (CapMetric.weight p.1:ℂ)≠0 := by exact_mod_cast (CapMetric.weight_pos p.1).ne'
  rw [angularPair,vertical_change hp,change_derivative hp]
  change (-(p.1^2)⁻¹*v.1)*(p.1^2/(Complex.normSq p.1:ℂ)*vertical p v)/(CapMetric.weight p.1⁻¹:ℂ)=_
  rw [weight_inv hp,Complex.ofReal_div,angularPair]
  field_simp [hp,hw,hn]

def orientedAngular (s : Bool) (p v : C2) : ℂ := if s then angularPair p v else -angularPair p v

theorem orientedAngular_change (s : Bool) {p : C2} (hp : p.1≠0) (v : C2) :
    orientedAngular (!s) (affineChange p) (fderiv ℂ affineChange p v)=orientedAngular s p v := by
  cases s <;> simp [orientedAngular,angularPair_change hp]

def raisedVector (u : ℝ) (p ξ : C2) : C2 :=
  let Q := momentum (Real.exp u) p
  let W := CapMetric.weight p.1
  let x := ((W^2/Q:ℝ):ℂ)*star ξ.1
  (x,((4*Q:ℝ):ℂ)*star ξ.2/(W:ℂ)-coefficient p*x/(W:ℂ))

theorem raised_vertical (u : ℝ) (p ξ : C2) :
    vertical p (raisedVector u p ξ)=((4*momentum (Real.exp u) p:ℝ):ℂ)*star ξ.2 := by
  have hw : (CapMetric.weight p.1:ℂ)≠0 := by exact_mod_cast (CapMetric.weight_pos p.1).ne'
  unfold raisedVector vertical; dsimp only
  field_simp [hw]; ring

def affineInner (u : ℝ) (p v w : C2) : ℂ :=
  ((momentum (Real.exp u) p/(CapMetric.weight p.1)^2:ℝ):ℂ)*star v.1*w.1+
    ((1/(4*momentum (Real.exp u) p):ℝ):ℂ)*star (vertical p v)*vertical p w

theorem raisedVector_pairs (u : ℝ) (p ξ v : C2) :
    affineInner u p (raisedVector u p ξ) v=EHMaximum.covalue p ξ v := by
  let W := CapMetric.weight p.1
  let Q := momentum (Real.exp u) p
  have w : (W:ℂ)≠0 := by exact_mod_cast (CapMetric.weight_pos p.1).ne'
  have q : (Q:ℂ)≠0 := by exact_mod_cast (momentum_pos (Real.exp_pos u) p).ne'
  rw [affineInner,raised_vertical]
  change ((Q/W^2:ℝ):ℂ)*star (((W^2/Q:ℝ):ℂ)*star ξ.1)*v.1+
    ((1/(4*Q):ℝ):ℂ)*star (((4*Q:ℝ):ℂ)*star ξ.2)*vertical p v=_
  simp only [star_mul',Complex.star_def,Complex.conj_ofReal,starRingEnd_self_apply]
  unfold EHMaximum.covalue
  push_cast
  field_simp [w,q]

def raisedAngular (p ξ : C2) : ℂ := (4*(CapMetric.weight p.1:ℂ))*star ξ.1*star ξ.2

theorem angularPair_raised (u : ℝ) (p ξ : C2) : angularPair p (raisedVector u p ξ)=raisedAngular p ξ := by
  let W := CapMetric.weight p.1
  let Q := momentum (Real.exp u) p
  have w : (W:ℂ)≠0 := by exact_mod_cast (CapMetric.weight_pos p.1).ne'
  have q : (Q:ℂ)≠0 := by exact_mod_cast (momentum_pos (Real.exp_pos u) p).ne'
  rw [angularPair,raised_vertical]
  change (((W^2/Q:ℝ):ℂ)*star ξ.1)*(((4*Q:ℝ):ℂ)*star ξ.2)/(W:ℂ)=4*(W:ℂ)*star ξ.1*star ξ.2
  push_cast; field_simp [w,q]

theorem raisedAngular_bound (u : ℝ) (p ξ : C2) : ‖raisedAngular p ξ‖≤dualEnergy u p ξ := by
  let W := CapMetric.weight p.1
  let Q := momentum (Real.exp u) p
  have wp : 0<W := CapMetric.weight_pos _
  have qp : 0<Q := momentum_pos (Real.exp_pos u) _
  have eqn : ‖raisedAngular p ξ‖=4*W*‖ξ.1‖*‖ξ.2‖ := by
    simp [raisedAngular,Complex.norm_real,Real.norm_eq_abs,abs_of_pos wp,W]
  rw [eqn]
  change _ ≤ W^2/Q*Complex.normSq ξ.1+4*Q*Complex.normSq ξ.2
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  field_simp [qp]
  nlinarith only [sq_nonneg (W*‖ξ.1‖-2*Q*‖ξ.2‖)]

end Ricci5.Kummer.EHBolt
