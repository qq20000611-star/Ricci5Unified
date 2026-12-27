import Ricci5.EguchiHansonRepresentatives
import Ricci5.EguchiHansonStaticClosed
import Ricci5.EguchiHansonClassifiedTensor

/-! Period rigidity for the concrete componentwise stationary
Lichnerowicz equation. The end bound follows from compactification. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms.FrameJet
variable {a : ℝ} {x : ℝ × Angle}
open AngularForms Ricci5.PeriodMoments.QuaternionFrame
variable {q : Coeff} {u b : Family}

theorem radial_inverse (ha : 0<a) {r : ℝ} (hr : a<r) :
    (radialLength a r)⁻¹=Real.sqrt (profile a r) := by
  have pr := ha.trans hr
  have d : profile a r=(r^4-a^4)/(r^2)^2 := by
    unfold profile
    field_simp
    <;> ring
  rw [d,Real.sqrt_div (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hr.le _)),
    Real.sqrt_sq (sq_nonneg _),radialLength,inv_div]
  rfl

theorem radial_norm (ψ s : ℝ) {w : ℍ} (h : w.re=0) :
    ‖asQ (fun k => s*skewRep ψ w k 0)‖=‖s • w‖ := by
  have eq : Quaternion.normSq (asQ (fun k => s*skewRep ψ w k 0))=Quaternion.normSq (s • w) := by
    have cs : Real.cos ψ^2=1-Real.sin ψ^2 := by linarith [Real.sin_sq_add_cos_sq ψ]
    simp [Quaternion.normSq_def',asQ,skewRep,quaternionMatrix,rotateCoeff,h,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
    ring_nf
    rw [cs]
    ring
  rw [Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_eq_norm_mul_self] at eq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [sq] using eq)

theorem CompactPair.radial_norm_eq (h : CompactPair a q u b) (ha : 0<a)
    {y : EulerShell} (m : y∈regularBox a) :
    ‖radialTerm a (representative a q) y‖=‖symbol a q y‖ := by
  change ‖asQ (fun k => (radialLength a y.1)⁻¹*skewRep y.2.2.2 (q (pull a y)) k 0)‖=_
  rw [radial_norm _ _ (h.imag _ (pull_inside ha m)),symbol,if_pos m,
    rootProfile,show (pull a y).1=shrink a y.1 from rfl,radial_shrink ha m.1,radial_inverse ha m.1]

/-- Required analytic data of the component, with no weak pairing,
classification or decay of the stationary solution assumed. -/
structure StationaryRep (a : ℝ) (q : Coeff) : Prop where
  smooth : ∀ y∈regularBox a, C2 (representative a q) (coords y)
  equation : ∀ y∈regularBox a, tensorLichnerowicz a (representative a q) (coords y)=0
  traces : ∀ n, BoxTrace a (boxFlux a (testFlux a (representative a q) n))
  gradient : ∀ n k, IntegrableOn (boxGrad a (testFlux a (representative a q) n) k) (regularBox a)

theorem StationaryRep.kernel (s : StationaryRep a q) (ha : 0<a)
    (h : CompactPair a q u b) : KernelComponent a (representative a q) := by
  obtain ⟨C,c,d⟩ := h.symbol_bound ha
  refine ⟨s.smooth,fun _ _ => Eventually.of_forall (rep_left a q),s.equation,
    s.traces,s.gradient,C,c,?_⟩
  intro y m hy
  rw [h.radial_norm_eq ha m]
  exact d y hy

theorem StationaryRep.regular (s : StationaryRep a q) (ha : 0<a)
    (h : CompactPair a q u b) : RegularPair a q u b :=
  (h.rep ha).regular ha h (s.kernel ha h)

theorem StationaryRep.period (s : StationaryRep a q) (ha : 0<a)
    (h : CompactPair a q u b) (m : x∈inside) :
    q x=coefficient a b • periodQuaternion a (radial a x.1) :=
  (s.regular ha h).value ha m

theorem stationary_representatives (ha : 0<a) {Q : Fin 3 → Coeff} {U B : Fin 3 → Family}
    (s : ∀ i, StationaryRep a (Q i)) (h : ∀ i, CompactPair a (Q i) (U i) (B i)) :
    (∀ x∈inside, inAdaptedFrame Q x=tensorMode a (periodVector B) (point a x.1 x.2)) ∧
    (∀ y∈chart a, tensorLichnerowicz a (tensorMode a (periodVector B)) y=0) :=
  classified_tensor ha (fun i => (s i).regular ha (h i))

end Ricci5.EguchiHanson.Link
