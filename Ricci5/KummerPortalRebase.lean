import Ricci5.KummerPortalMove

/-! # Chart transitions recentered at the physical transverse coordinate -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Portal

open Kummer Kummer.CanonicalForm Kummer.AxisHeat Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Pencil (Sheet Stroke)
open Canvas (Room sample decode)
open BaseMetric (height lateral)
variable {T S t u r s c l M : ℝ} {z : Y} {x : E} {v w : Stroke} {a : Spin}
    {H K : Sheet C2} {b : Tip} {d : Bool} {p q : C2} {V W R F : J → Field}
    {h : Jet Room}

variable [FlatShape] {U N : Tensor} {A : Site}

open Kummer.Main (Setup)
open AxialFamily (fits patch)
open Panel (Stage)
variable {L : Setup} {i : Stage L}

open Outside (component Reads Stem Above ρ)
open CapRead (site)
variable {y u₀ : E} {B : Site} {o : Arc}

omit [FlatShape] in
theorem starts (u₀ y : E) : (Outside.slide u₀ y).φ y = u₀ := by simp [Outside.slide]

omit [FlatShape] in
theorem derivative (u₀ y z : E) :
    HasFDerivAt (Outside.slide u₀ y).φ (ContinuousLinearMap.id ℝ E) z :=
  (hasFDerivAt_id (𝕜:=ℝ) z).sub_const y |>.const_add u₀

def rebase (τ : Transition u₀) (y : E) : Transition y where
  φ := τ.φ ∘ (Outside.slide u₀ y).φ
  smooth := by
    apply ContDiffAt.comp _ _ (Outside.slide u₀ y).smooth
    rw [starts]
    exact τ.smooth
  L := τ.L
  jac := by
    have d : DifferentiableAt ℝ τ.φ ((Outside.slide u₀ y).φ y) := by
      rw [starts]
      exact τ.smooth.differentiableAt (by norm_num)
    rw [fderiv_comp _ d (derivative _ _ _).differentiableAt,starts,(derivative _ _ _).fderiv,τ.jac]
    rfl

theorem rebased (m : Reads A u₀ x) (y : E) {τ : Transition u₀}
    (e : τ.Transports (A.take U) W) :
    (rebase τ y).Transports (move x y (component U)) W := by
  have k : Tendsto (fun z => z-y) (𝓝 y) (𝓝 0) := by
    simpa using! (((continuous_id'.sub continuous_const) : Continuous fun z => z-y).continuousAt
      (x:=y)).tendsto
  have l : Tendsto (Outside.slide u₀ y).φ (𝓝 y) (𝓝 u₀) := by
    simpa only [starts] using (derivative u₀ y y).continuousAt.tendsto
  have n : ∀ᶠ a in 𝓝 u₀, DifferentiableAt ℝ τ.φ a :=
    (τ.smooth.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  filter_upwards [k.eventually m.around,l.eventually e,l.eventually n] with z g a b t
  change live (component U) (t,x+(z-y)) = assign (fderiv ℝ (τ.φ ∘ (Outside.slide u₀ y).φ) z) _
  rw [g.read,show u₀+(z-y)=(Outside.slide u₀ y).φ z from rfl,a,
    fderiv_comp _ b (derivative _ _ _).differentiableAt,(derivative _ _ _).fderiv]
  rfl

end Ricci5.Portal
