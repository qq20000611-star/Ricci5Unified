import Ricci5.KummerCoframeCurl

/-! # Exact and first-order flatness of the commutator -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Coframe

open Kummer.Residual
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : Space X → Lin W X} {δ : ℝ → W} {p : Space X} {F : Space X → Space X}
  {g h : Space X → Form (Space X)}

namespace Correction
variable (k : Correction A δ p)
include k

theorem local_eq (x y : Space X) :
    (fun t => bracket (adjust A δ) t x y) =ᶠ[𝓝 p] fun t => reduced A δ x y t (δ (q t)) := by
  filter_upwards [k.coefficient.eventually (by simp),(q (X:=X)).continuous.continuousAt.eventually
    (k.phase.eventually (by simp))] with t a b using cancellation a b x y

theorem regular (x y : Space X) :
    ContDiffAt ℝ 1 (fun t => bracket (adjust A δ) t x y) p :=
  ((k.reduced_smooth x y).clm_apply (k.phase.comp _ (q (X:=X)).contDiff.contDiffAt)
    ).congr_of_eventuallyEq (k.local_eq x y)

theorem closed (x y : Space X) : fderiv ℝ (fun t => bracket (adjust A δ) t x y) p = 0 := by
  have b : HasFDerivAt (fun t => δ (q t)) (0 : Lin (Space X) W) p := by
    have d := (k.phase.differentiableAt one_ne_zero).hasFDerivAt.comp p
      (q (X:=X)).hasFDerivAt
    rw [k.exactRate] at d
    simpa using! d
  have t := ((k.reduced_smooth x y).differentiableAt one_ne_zero).hasFDerivAt.clm_apply b
  rw [(k.local_eq x y).fderiv_eq,t.fderiv]
  simp [k.exactValue]

theorem adapted (e : Basic F (adjust A δ) g h p) :
    Adapted F (adjust A δ) (back A δ) g h p :=
  ⟨e,smooth_back k.coefficient k.phase,Eventually.of_forall (right A δ),
    k.regular,k.closed,by simp [adjust,k.exactValue],k.flat⟩

end Correction

end Ricci5.Coframe
