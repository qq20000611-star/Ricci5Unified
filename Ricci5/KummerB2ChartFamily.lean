import Ricci5.KummerB2Deform

/-! # Ricci-flat families under time-dependent transverse charts -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Local
open Schauder.SecondOrder.Change
open OrthogonalSlice (fibreRicci lieMetric)
local notation "Γ" => christoffel
variable {g h T : X → Mx} {x q : X} {F : X → X}

abbrev Maps := ℝ → X → X
def lift (P : Maps) (z : TX) : TX := (z.1, P z.1 z.2)

structure Charts (P : Maps) (x : X) : Prop where
  smooth : ∀ᶠ z in 𝓝 ((0:ℝ),x), ContDiffAt ℝ ∞ (lift P) z
  unit : IsUnit (jac (P 0) x).det

variable {f : Family} {P : Maps}

namespace Charts
variable (c : Charts P x)
include c

theorem cont : ContinuousAt (lift P) (0,x) := c.smooth.self_of_nhds.continuousAt

theorem jacobian : ∀ᶠ z : TX in 𝓝 (0,x),
    MatC ∞ (fun y : TX => jac (P y.1) y.2) z := by
  have a (i : IX) : Smooth (fun t y => P t y i) (0,x) :=
    c.smooth.mono fun _ k => contDiffAt_pi.mp k.snd i
  exact eventually_all.mpr fun i => eventually_all.mpr fun j => (a i).spatial j

theorem invertible : ∀ᶠ z : TX in 𝓝 (0,x), IsUnit (jac (P z.1) z.2).det :=
  c.jacobian.self_of_nhds.unit c.unit

theorem smooth_metric (v : Vary g T f (P 0 x)) (i j) :
    Smooth (coeff (fun t => pb (P t) (f t)) i j) (0,x) := by
  have a : ∀ᶠ z : TX in 𝓝 (0,P 0 x),
      MatC ∞ (fun y : TX => f y.1 y.2) z :=
    eventually_all.mpr fun k => eventually_all.mpr fun l => v.smooth k l
  filter_upwards [c.jacobian,c.smooth,c.cont.eventually a] with z d b r
  have s : MatC ∞ (fun y : TX => f y.1 (P y.1 y.2)) z :=
    fun k l => (r k l).comp z b
  exact ((d.transpose.mul s).mul d) i j

theorem positive (v : Vary g T f (P 0 x)) :
    ∀ᶠ z : TX in 𝓝 (0,x), (pb (P z.1) (f z.1) z.2).PosDef :=
  ((c.cont.eventually v.positive).and c.invertible).mono fun _ a => pb_pos a.1 a.2

theorem flat [FlatShape] (v : Vary g T f (P 0 x)) :
    ∀ᶠ z : TX in 𝓝 (0,x), RF (pb (P z.1) (f z.1)) z.2 := by
  filter_upwards [c.smooth,c.invertible,c.cont.eventually (v.regular.and v.flat)] with z a b r
  have d : ContDiffAt ℝ ∞ (P z.1) z.2 :=
    by
      have h := a.snd.comp z.2 ((contDiffAt_const (c:=z.1)).prodMk contDiffAt_id)
      exact h
  exact pb_ricci (d.of_le (by simp)) b r.1 r.2

end Charts

theorem MatC.pb_at [FlatShape] (s : MatC 2 T (F x)) (d : ContDiffAt ℝ 3 F x) :
    MatC 2 (pb F T) x := by
  have j : MatC 2 (jac F) x := jac_smooth d
  have k : MatC 2 (fun y => T (F y)) x :=
    fun i l => (s i l).comp x (d.of_le (by norm_num))
  exact (j.transpose.mul k).mul j

theorem Deform.pull [FlatShape] (v : Deform g T (F x))
    (s : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y) (u : IsUnit (jac F x).det) :
    Deform (pb F g) (pb F T) x := by
  obtain ⟨f,hf⟩ := v
  have c : Charts (fun _ => F) x :=
    ⟨(continuousAt_snd.eventually s).mono fun z d =>
      contDiffAt_fst.prodMk (d.comp z contDiffAt_snd),u⟩
  refine ⟨(fun t => pb F (f t)),by rw [hf.base],c.smooth_metric hf,c.positive hf,c.flat hf,?_⟩
  filter_upwards [s.self_of_nhds.continuousAt.eventually hf.velocity] with y d
  intro i j
  exact HasDerivAt.fun_sum (u:=Finset.univ) fun k _ =>
    (HasDerivAt.fun_sum (u:=Finset.univ) fun l _ =>
      (d l k).const_mul ((jac F y)ᵀ i l)).mul_const (jac F y k j)

end Local
end Ricci5.Kummer.AxialGauge
