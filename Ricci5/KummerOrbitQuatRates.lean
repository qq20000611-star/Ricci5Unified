import Ricci5.KummerOrbitQuatRegular

variable [flatShapeData : Ricci5.Kummer.FlatShape]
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


set_option synthInstance.maxSize 8192
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric

local instance : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

namespace QuatCalc
abbrev Pairing := C2 →ₗ[ℝ] C2 →ₗ[ℝ] ℝ

def rate (L : C2 → Pairing) (p a b c : C2) :=
  fderiv ℝ (fun z => L z b c) p a

def RegularAt (L : C2 → Pairing) (p : C2) :=
  ∀ b c, DifferentiableAt ℝ (fun z => L z b c) p

theorem dual_reg {l : C2 → ChartDual} {p : C2}
    (h : ∀ v, DifferentiableAt ℝ (fun z => l z v) p) : DifferentiableAt ℝ l p := by
  have eq : l = fun z => ∑ i, l z (tangentBasis i) •
      (tangentBasis.coord i).toContinuousLinearMap := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    have e := congrArg (l z) (tangentBasis.sum_repr v)
    simp only [map_sum,map_smul,smul_eq_mul] at e
    rw [←e,_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [eq]
  exact DifferentiableAt.fun_sum fun i _ => (h _).smul (differentiableAt_const _)

theorem moving_rate {L : C2 → Pairing} {p : C2} {v : C2 → C2}
    (h : RegularAt L p) (hv : DifferentiableAt ℝ v p) (a c : C2) :
    fderiv ℝ (fun z => L z (v z) c) p a =
      rate L p a (v p) c + L p (fderiv ℝ v p a) c := by
  let l := fun z => ((L z).flip c).toContinuousLinearMap
  have hl : DifferentiableAt ℝ l p := dual_reg (fun b => h b c)
  have d := DFunLike.congr_fun (hl.hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv a
  have e := DFunLike.congr_fun (hl.hasFDerivAt.clm_apply (hasFDerivAt_const (v p) p)).fderiv a
  change fderiv ℝ (fun z => l z (v z)) p a =
    fderiv ℝ (fun z => l z (v p)) p a + l p (fderiv ℝ v p a)
  rw [d,e]
  simp [add_comm]

def alt (W : C2 → Two) (z : C2) : Pairing := twoEvaluation (W z)

theorem alt_reg {W : C2 → Two} {p : C2} (h : DifferentiableAt ℝ W p) :
    RegularAt (alt W) p := by
  intro b c
  have q := ((insertDir b).differentiableAt.comp p h).clm_apply
    (differentiableAt_const c)
  simpa only [Function.comp_def,insertDir_apply] using! q

theorem cyclic {W : C2 → Two} {p : C2} (h : DifferentiableAt ℝ W p)
    (cl : extDeriv W p = 0) (a b c : C2) :
    rate (alt W) p a b c - rate (alt W) p b a c + rate (alt W) p c a b = 0 := by
  have e := extDeriv_apply h ![a,b,c]
  have u : (0:Fin 3).removeNth ![a,b,c]=![b,c] := by funext j; fin_cases j <;> rfl
  have v : (1:Fin 3).removeNth ![a,b,c]=![a,c] := by funext j; fin_cases j <;> rfl
  have w : (2:Fin 3).removeNth ![a,b,c]=![a,b] := by funext j; fin_cases j <;> rfl
  rw [cl,Fin.sum_univ_three] at e
  simpa [u,v,w,sub_eq_add_neg] using! e.symm

theorem rate_skew (W : C2 → Two) (p a b c : C2) :
    rate (alt W) p a b c = -rate (alt W) p a c b := by
  have e : (fun z => alt W z b c) = -(fun z => alt W z c b) :=
    funext (fun z => twoEvaluation_skew (W z) b c)
  rw [rate,rate,e,fderiv_neg,_root_.neg_apply]

abbrev Operator := C2 → Module.End ℝ C2

def opRate (I : Operator) (p a b : C2) := fderiv ℝ (fun z => I z b) p a

def nijenhuis (I : Operator) (p a b : C2) :=
  opRate I p (I p a) b - opRate I p (I p b) a -
    I p (opRate I p a b - opRate I p b a)

theorem rotate_rate {I : Operator} {L R : C2 → Pairing} {p : C2}
    (hl : RegularAt L p) (hi : ∀ v, DifferentiableAt ℝ (fun z => I z v) p)
    (eq : ∀ᶠ z in 𝓝 p, ∀ v w, L z (I z v) w = R z v w) (a b c : C2) :
    rate L p a (I p b) c + L p (opRate I p a b) c = rate R p a b c := by
  rw [opRate,←moving_rate hl (hi b)]
  exact DFunLike.congr_fun (EventuallyEq.fderiv_eq (eq.mono fun z e => e b c)) a

theorem rotate_neg_rate {I : Operator} {L R : C2 → Pairing} {p : C2}
    (hl : RegularAt L p) (hi : ∀ v, DifferentiableAt ℝ (fun z => I z v) p)
    (eq : ∀ᶠ z in 𝓝 p, ∀ v w, L z (I z v) w = -R z v w) (a b c : C2) :
    rate L p a (I p b) c + L p (opRate I p a b) c = -rate R p a b c := by
  have e : (fun z => L z (I z b) c) =ᶠ[𝓝 p] -(fun z => R z b c) :=
    eq.mono fun z f => f b c
  rw [opRate,←moving_rate hl (hi b),e.fderiv_eq,fderiv_neg,_root_.neg_apply,rate]

theorem closed_pair_nijenhuis {I : Operator} {W V : C2 → Two} {p : C2}
    (hw : DifferentiableAt ℝ W p) (hv : DifferentiableAt ℝ V p)
    (cw : extDeriv W p = 0) (cv : extDeriv V p = 0)
    (hi : ∀ v, DifferentiableAt ℝ (fun z => I z v) p)
    (e : ∀ᶠ z in 𝓝 p, ∀ v w, alt W z (I z v) w = -alt V z v w)
    (f : ∀ᶠ z in 𝓝 p, ∀ v w, alt V z (I z v) w = alt W z v w)
    (x y z : C2) : alt W p (nijenhuis I p x y) z = 0 := by
  have first := rotate_neg_rate (alt_reg hw) hi e
  have second := rotate_rate (alt_reg hv) hi f
  have swap (a b : C2) : alt W p a (I p b) = -alt V p a b := by
    have sk (U : C2 → Two) (v w) : alt U p v w = -alt U p w v := twoEvaluation_skew _ _ _
    rw [sk W,e.self_of_nhds,sk V b,neg_neg]
  have mix := first z x (I p y)
  rw [swap] at mix
  rw [nijenhuis,map_sub,LinearMap.sub_apply,e.self_of_nhds,map_sub,LinearMap.sub_apply,
    map_sub,LinearMap.sub_apply]
  linarith only [first (I p x) y z,first (I p y) x z,second x y z,second y x z,
    cyclic hw cw (I p x) (I p y) z,cyclic hw cw x y z,
    cyclic hv cv (I p x) y z,cyclic hv cv (I p y) x z,mix,second z x y,
    rate_skew V p z (I p y) x]

end QuatCalc
end Ricci5.Kummer.Forms.IndependentMarking
