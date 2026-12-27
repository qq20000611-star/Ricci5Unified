import Ricci5.KummerFirstOrderMatrix

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! Absorb the local variation of the coefficients into half the Dirichlet
energy. The conclusion applies to the principal part in the given chart. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

structure LocalJetTest (u : ChartVector) (U : Set C2) : Prop where
  smooth : ∀ j, ContDiff ℝ ∞ (u j)
  compact : ∀ j, HasCompactSupport (u j)
  inside : ∀ j, tsupport (u j) ⊆ U

def valueAt (u : ChartVector) (x : C2) (j : Fin 4) := u j x
def principalRows (A : C2 → SystemMatrix) (u : ChartVector) (x : C2) :=
  jetAction (A x) (firstJetAt u x)

theorem LocalJetTest.mono {u : ChartVector} {U V : Set C2} (hu : LocalJetTest u U)
    (h : U ⊆ V) : LocalJetTest u V :=
  ⟨hu.smooth,hu.compact,fun j => (hu.inside j).trans h⟩

theorem LocalJetTest.first_cont {u : ChartVector} {U : Set C2} (hu : LocalJetTest u U) :
    Continuous (firstJetAt u) := by
  apply continuous_pi
  intro i
  exact ((hu.smooth i.2).continuous_fderiv (by simp)).clm_apply continuous_const

theorem firstJetAt_zero {u : ChartVector} {z : C2} (hz : ∀ j, z ∉ tsupport (u j)) :
    firstJetAt u z = 0 := by
  funext i
  rw [firstJetAt,fderiv_of_notMem_tsupport _ (hz i.2)]
  rfl

theorem LocalJetTest.energy_integrable {u : ChartVector} {U : Set C2} (hu : LocalJetTest u U)
    {e : C2 → ℝ} (hc : ∀ x ∈ U, ContinuousAt e x)
    (hz : ∀ x, (∀ j, x ∉ tsupport (u j)) → e x = 0) :
    Integrable e windowHaar := by
  let K := ⋃ j, tsupport (u j)
  have ck : IsCompact K := isCompact_iUnion (fun j => (hu.compact j).isCompact)
  have off (x) (hx : x ∉ K) : e x = 0 := hz x fun j h => hx (mem_iUnion.mpr ⟨j,h⟩)
  have ce : Continuous e := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact hc x (hu.inside j hj)
    apply (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [ck.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact off y hy
  exact ce.integrable_of_hasCompactSupport (HasCompactSupport.intro ck off)

theorem realEnergy_cont {ι : Type} [Fintype ι] :
    Continuous (realEnergy (ι:=ι)) := by unfold realEnergy; fun_prop

theorem LocalJetTest.gradient_integrable {u : ChartVector} {U : Set C2} (hu : LocalJetTest u U) :
    Integrable (fun x => realEnergy (firstJetAt u x)) windowHaar := by
  apply hu.energy_integrable (fun _ _ => (realEnergy_cont.comp hu.first_cont).continuousAt)
  intro x hx
  simp [firstJetAt_zero hx,realEnergy]

theorem LocalJetTest.principal_integrable {u : ChartVector} {U : Set C2} (hu : LocalJetTest u U)
    {A : C2 → SystemMatrix} (ha : ∀ x ∈ U, ContinuousAt A x) :
    Integrable (fun x => realEnergy (principalRows A u x)) windowHaar := by
  apply hu.energy_integrable
  · intro x hx
    have c : Continuous (fun z : SystemMatrix × FirstJet => realEnergy (jetAction z.1 z.2)) := by
      unfold realEnergy jetAction
      fun_prop
    exact c.continuousAt.comp (f:=fun y => (A y,firstJetAt u y)) (x:=x)
      ((ha x hx).prodMk hu.first_cont.continuousAt)
  · intro x hx
    simp [principalRows,firstJetAt_zero hx,realEnergy,jetAction]

theorem local_principal_estimate (A : C2 → SystemMatrix) (p : C2) {c : ℝ}
    (hr : RankOneBound (A p) c) (U : Set C2)
    (ha : ∀ x ∈ U, ContinuousAt A x)
    (bd : ∀ x ∈ U, ∀ J : FirstJet, c * realEnergy (jetAction (A p) J) ≤
      (1/2) * realEnergy J + 2*c*realEnergy (jetAction (A x) J))
    {u : ChartVector} (hu : LocalJetTest u U) :
    (∫ x, realEnergy (firstJetAt u x) ∂windowHaar) ≤
      4*c * ∫ x, realEnergy (principalRows A u x) ∂windowHaar := by
  have gi := hu.gradient_integrable
  have pi := hu.principal_integrable ha
  have ci := hu.principal_integrable (A:=fun _ => A p) (fun _ _ => continuousAt_const)
  have step (x : C2) : c * realEnergy (jetAction (A p) (firstJetAt u x)) ≤
      (1/2) * realEnergy (firstJetAt u x) + 2*c*realEnergy (principalRows A u x) := by
    by_cases hx : x ∈ U
    · exact bd x hx _
    have zero := firstJetAt_zero (u:=u) (z:=x) (fun j h => hx (hu.inside j h))
    simp [principalRows,zero,realEnergy,jetAction]
  have e := integral_mono (ci.const_mul c) ((gi.const_mul (1/2:ℝ)).add (pi.const_mul (2*c))) step
  rw [integral_const_mul,integral_add' (gi.const_mul (1/2:ℝ)) (pi.const_mul (2*c))] at e
  simp only [integral_const_mul,principalRows] at e
  unfold principalRows
  linarith only [hr.frozen_L2 hu.smooth hu.compact,e]

end Ricci5.Kummer.Forms.IndependentMarking
