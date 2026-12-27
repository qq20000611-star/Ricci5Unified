import Ricci5.KummerMomentFlowFeedback

/-! # Joint continuity of the three moving profile insertions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.MomentFlow

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open CapRead Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
variable [FlatShape] {L : Setup} {c M l T t r S : ℝ} {a : Panel.Stage L} {z : Y}
    {P : FiveManifold} {x : E} {j : J} {U F : Tensor} {b : Tip}
    {I : Type*} {p : Ultrafilter I} {d : Filter I} {v : I → Tensor}
    {X : Setup.Triple} {Z : I → Setup.Triple} {y : Circle} {u : ℝ}
open Kummer.Terminal
open Kummer.PeriodFrame (magnitude)
open Panel (Stage)
open Outside (duration)

open Kummer.Residual (Form)
open Kummer.EHBolt
open CapWrite

omit [FlatShape] in
theorem varying {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {A : I → Spin →ₗ[ℝ] D} {B : Spin →ₗ[ℝ] D} {Y : I → Spin} {w : Spin}
    (h : ∀ u, Tendsto (fun i => A i u) d (𝓝 (B u))) (k : Tendsto Y d (𝓝 w)) :
    Tendsto (fun i => A i (Y i)) d (𝓝 (B w)) := by
  have e (a : Spin →ₗ[ℝ] D) (u : Spin) :
      a u = ∑ j, u j • a (Pi.basisFun ℝ (Fin 3) j) := by
    simpa only [map_sum,map_smul,Pi.basisFun_repr] using
      (congrArg a ((Pi.basisFun ℝ (Fin 3)).sum_repr u)).symm
  simp only [e (A _) (Y _),e B w]
  exact tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp k j).smul (h _)

variable {V W : I → Spin} {v₀ w : Spin}

theorem put_limit (h : Along p V v₀) (k : Tendsto W p (𝓝 w)) (b : Bool) (x : C2) :
    Tendsto (fun i => put (V i) (W i) b x) p (𝓝 (put v₀ w b x)) := by
  refine varying (A:=fun i => CapWrite.insert (V i) b x) (B:=CapWrite.insert v₀ b x) ?_ k
  intro u
  have e := smooth_put (F:=id) (x:=v₀) (A:=fun _ => x)
    h.good contDiffAt_id contDiffAt_const u b
  exact e.continuousAt.tendsto.comp h.conv

variable {D : I → Tip → Spin} {R : Tip → Spin}

theorem local_limit (h : Along p V v₀) (k : ∀ b, Tendsto (fun i => D i b) p (𝓝 (R b)))
    (A : ChartIndex) (x : C2) :
    Tendsto (fun i => localPart (V i) (D i) A x) p (𝓝 (localPart v₀ R A x)) := by
  cases A with
  | window => exact tendsto_const_nhds
  | cap b j => exact put_limit h (k b) j x

theorem inject_limit (h : Along p V v₀) (k : ∀ b, Tendsto (fun i => D i b) p (𝓝 (R b)))
    (P : FiveManifold) :
    Tendsto (fun i => injection fits (V i) P (D i)) p (𝓝 (injection fits v₀ P R)) := by
  simp_rw [injection_eq]
  let A := (BaseMetric.exists_good fits P).choose
  have e := local_limit h k A.index (A.plane P.1)
  have v := CapWrite.embed.continuous.continuousAt.tendsto.comp e
  exact (A.pick P).symm.continuous_of_finiteDimensional.continuousAt.tendsto.comp v

end Ricci5.MomentFlow
