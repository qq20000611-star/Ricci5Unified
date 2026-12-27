import Ricci5.KummerRoundSmooth

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Angular periodicity and the collapsed circle at each endpoint of the polar interval. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


open Hopf Metric EHBolt Ricci5.EguchiHanson

open Ricci5.EguchiHanson.AngularForms

def angularShift (m n : ℤ) : Space4 := ![0,0,m*(2*Real.pi),n*(2*Real.pi)]

theorem euler_shift (a : ℝ) (m n : ℤ) (x : Space4) :
    eulerPoint a (x + angularShift m n) = eulerPoint a x ∧
    southEuler a (x + angularShift m n) = southEuler a x := by
  have h₁ : phase (-(x 2 + m*(2*Real.pi))) = phase (-x 2) :=
    (phase_congr_iff _ _).mpr ⟨-m,by push_cast; ring⟩
  have h₂ : phase (x 3 + n*(2*Real.pi) + (x 2 + m*(2*Real.pi))) = phase (x 3+x 2) :=
    (phase_congr_iff _ _).mpr ⟨n+m,by push_cast; ring⟩
  have h₃ : phase (x 2 + m*(2*Real.pi)) = phase (x 2) :=
    (phase_congr_iff _ _).mpr ⟨m,rfl⟩
  have h₄ : phase (x 3 + n*(2*Real.pi) + -(x 2 + m*(2*Real.pi))) = phase (x 3+ -x 2) :=
    (phase_congr_iff _ _).mpr ⟨n-m,by push_cast; ring⟩
  simp only [southEuler,Function.comp_apply,eulerPoint,reverseEuler,Pi.add_apply,angularShift,
    cons_val_zero,cons_val_one,cons_val_two,cons_val_three,head_cons,tail_cons,
    add_zero,neg_neg,h₁,h₂,h₃,h₄,and_self]

theorem smoothPull_shift (a : ℝ) (b : Tip) (w : RealCovector) (m n : ℤ) (x : Space4) :
    smoothPull a b w (x+angularShift m n) = smoothPull a b w x := by
  have inv (f : Space4 → C2) (hf : ∀ x, f (x+angularShift m n) = f x) (i : ChartIndex) :
      pullOne f (covChart w i) (x+angularShift m n) = pullOne f (covChart w i) x := by
    simp only [pullOne,hf,←fderiv_comp_add_right]
  rw [smoothPull,smoothPull,Pi.add_apply,show angularShift m n 1 = 0 from rfl,add_zero,
    inv _ (fun y => (euler_shift a m n y).1),inv _ (fun y => (euler_shift a m n y).2)]

def collapsedAxis (t : ℝ) : Space4 := EHBolt.axis 2 - Real.cos t • EHBolt.axis 3

theorem collapsed_deriv (f : Space4 → C2) {x v : Space4} (h : DifferentiableAt ℝ f x)
    (eq : ∀ t : ℝ, f (x+t • v) = f x) : fderiv ℝ f x v = 0 := by
  have d : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have c : HasDerivAt (f ∘ fun t : ℝ => x+t • v) 0 0 := by
    rw [show (f ∘ fun t : ℝ => x+t • v) = fun _ : ℝ => f x from funext eq]
    exact hasDerivAt_const _ _
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp)).unique c

theorem collapsed_pole (P : BackgroundScale) (b : Tip) (w : RealCovector)
    {x : Space4} (hr : x 0 ∈ radiiCell P.a P.S) (ht : x 1 ∈ ({0,Real.pi} : Set ℝ)) :
    smoothPull P.a b w x (collapsedAxis (x 1)) = 0 := by
  simp only [mem_insert_iff,mem_singleton_iff] at ht
  rcases ht with ht|ht
  · have d := (north_data P hr (show x 1 ∈ Ico (0:ℝ) Real.pi by simp [ht,Real.pi_pos])).1
    have z : fderiv ℝ (eulerPoint P.a) x (collapsedAxis (x 1)) = 0 := by
      apply collapsed_deriv _ (d.differentiableAt (by simp))
      intro t
      simp [eulerPoint,collapsedAxis,EHBolt.axis,ht,Fin.ext_iff]
      ring_nf
      exact Or.inl True.intro
    rw [(north_germ P.a b w (x:=x) (by rw [ht];exact Real.pi_pos)).self_of_nhds,
      pullOne,ContinuousLinearMap.comp_apply,z,map_zero]
  · have d := (north_data P (x:=reverseEuler x) hr
      (show Real.pi - x 1 ∈ Ico (0:ℝ) Real.pi by simp [ht,Real.pi_pos])).1
    have z : fderiv ℝ (southEuler P.a) x (collapsedAxis (x 1)) = 0 := by
      apply collapsed_deriv _ ((d.comp _ reverse_smooth.contDiffAt).differentiableAt (by simp))
      intro t
      simp [reverseEuler,eulerPoint,collapsedAxis,EHBolt.axis,ht,Fin.ext_iff]
    rw [(south_germ P b w hr (by rw [ht];exact Real.pi_pos)).self_of_nhds,
      pullOne,ContinuousLinearMap.comp_apply,z,map_zero]

end Ricci5.Kummer.Forms.IndependentMarking
