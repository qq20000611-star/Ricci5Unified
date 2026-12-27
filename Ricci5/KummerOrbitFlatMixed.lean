import Ricci5.KummerOrbitExterior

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

/-- Constant row data on an open subset. The constant need not be zero. -/
def FlatSystem (P : WedgeRows) (U : Set C2) (B : C2 → Two) : Prop :=
  ∀ x ∈ U, ContDiffAt ℝ ∞ B x ∧ extDeriv B x = 0 ∧ fderiv ℝ (P ∘ B) x = 0

def directionalTwo (v : C2) (B : C2 → Two) : C2 → Two := fun x => fderiv ℝ B x v

theorem FlatSystem.direction {P : WedgeRows} {U : Set C2} {B : C2 → Two}
    (h : FlatSystem P U B) (hu : IsOpen U) (v : C2) :
    FlatSystem P U (directionalTwo v B) := by
  have dz (z) (hz : z ∈ U) : (P ∘ directionalTwo v B) z = 0 := by
    have e := P.hasFDerivAt.comp z ((h z hz).1.differentiableAt (by simp)).hasFDerivAt
    have eq := (h z hz).2.2
    rw [e.fderiv] at eq
    exact DFunLike.congr_fun eq v
  intro x hx
  have sm : ContDiffAt ℝ ∞ (fun z => insertDir v (B z)) x :=
    (insertDir v).contDiff.contDiffAt.comp x (h x hx).1
  have g : directionalTwo v B =ᶠ[𝓝 x] dOne (fun z => insertDir v (B z)) := by
    filter_upwards [hu.mem_nhds hx] with z hz
    exact (cartan2 ((h z hz).1.differentiableAt (by simp)) (h z hz).2.1 v).symm
  have z : P ∘ directionalTwo v B =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hu.mem_nhds hx] with y hy
    exact dz y hy
  exact ⟨(dOne_smoothAt sm).congr_of_eventuallyEq g,
    g.extDeriv_eq.trans (dOne_closed sm),(z.fderiv_eq (𝕜:=ℝ)).trans (fderiv_const_apply _)⟩

def mixedTwo : List C2 → (C2 → Two) → C2 → Two
  | [], B => B
  | v :: l, B => mixedTwo l (directionalTwo v B)

def ballEnergy (r : ℝ) (B : C2 → Two) :=
  ∫ x in closedBall (0:C2) r, ‖B x‖^2 ∂windowHaar

theorem flat_mixed_estimate (P : WedgeRows) (kn : negativeKernel P)
    (m : ℕ) {r R : ℝ} (hr : 0 < r) (lt : r < R) :
    ∃ H : ℝ, 0 < H ∧ ∀ (U : Set C2), IsOpen U → closedBall (0:C2) R ⊆ U →
      ∀ (B : C2 → Two), FlatSystem P U B →
      ∀ l : List C2, l.length = m → (∀ v ∈ l, ‖v‖ ≤ 1) →
      ballEnergy r (mixedTwo l B) ≤ H * ballEnergy R B := by
  induction m generalizing R with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro U hu sub B h l len _
    obtain rfl := List.length_eq_zero_iff.mp len
    rw [one_mul,mixedTwo]
    have hi : IntegrableOn (fun x => ‖B x‖^2) (closedBall (0:C2) R) windowHaar :=
      ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) fun x hx =>
        ((h x (sub hx)).1.continuousAt.norm.pow 2).continuousWithinAt
    exact setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall (closedBall_subset_closedBall lt.le))
  | succ m ih =>
    let t := (r+R)/2
    have rt : r < t := by unfold t;linarith
    have tr : t < R := by unfold t;linarith
    obtain ⟨A,ap,est⟩ := ih rt
    let L : Set RowJetData := {(P,0)}
    have k : ∀ z ∈ L, negativeKernel z.1 := by
      intro z hz
      obtain rfl := mem_singleton_iff.mp hz
      exact kn
    obtain ⟨C,cp,bound⟩ := uniform_caccioppoli isCompact_singleton k 0 (hr.trans rt) tr
    refine ⟨A*C,by positivity,?_⟩
    intro U hu sub B h l len norm
    cases l with
    | nil => simp at len
    | cons v l =>
      have rows : MapsTo (rowJet (fun _ => P)) (closedBall (0:C2) R) L := by
        intro x _
        simp [rowJet,L]
      have z := bound (fun _ => P) rows (fun _ _ => contDiffAt_const) B
        (fun x hx => (h x (sub hx)).1) (fun x hx => (h x (sub hx)).2.1)
        v (norm v (by simp)) windowHaar inferInstance
      have eq : (∫ x in closedBall (0:C2) R, rowCost (fun _ => P) B v x ∂windowHaar) =
          ballEnergy R B := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro x hx
        change ‖fderiv ℝ (P ∘ B) x v‖^2 + ‖B x‖^2 = _
        simp [(h x (sub hx)).2.2]
      rw [eq] at z
      rw [mixedTwo,mul_assoc]
      exact (est U hu ((closedBall_subset_closedBall tr.le).trans sub) _
        (h.direction hu v) l (by simpa using len) (fun w hw => norm w (by simp [hw]))).trans
          (mul_le_mul_of_nonneg_left z ap.le)

theorem SolvesBalanceStep.first_flat_system {M : IndependentMarking} {g : GaugeMetric} {A : Mat}
    {b : SmoothPotentialTriple} (eq : M.SolvesBalanceStep g A originTriple b)
    {p : Labels} {s : Tip → Bool} (h : M.Realizes p s)
    (N : IndependentMarking) (w : Torus) [Nonempty (ChartIndex.window w).domain]
    (o : C2) {r : ℝ} (hr : 0 < r) (j : Fin 3) :
    FlatSystem (N.localRows (.window 0) 0) (M.zoomDomain (.window w) o r r)
      (scaledExact (.window w) o r r (b.val j)) := by
  let i := ChartIndex.window w
  intro x hx
  have dx : zoom o r r x ∈ i.domain := i.chart_target ▸ hx.1
  obtain ⟨sm,cl⟩ := scaledExact_regular (b.property j) dx
  refine ⟨sm,cl,?_⟩
  have ge : (N.localRows (.window 0) 0) ∘ scaledExact i o r r (b.val j) =ᶠ[𝓝 x]
      M.zoomSeed i o r r A j := by
    filter_upwards [(M.zoomDomain_open i o r r).mem_nhds hx] with z hz
    have e : M.scaledRows i o r r z = N.localRows (.window 0) 0 :=
      congrArg Prod.fst (flat_row_jet M N w o z hr)
    rw [←e]
    exact eq.scaled_eq i o hr hr j hz
  exact (ge.fderiv_eq (𝕜:=ℝ)).trans (M.flat_seed_deriv h w o r A j hx)

end Ricci5.Kummer.Forms.IndependentMarking
