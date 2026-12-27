import Ricci5.KummerWaveFrontOpen
import Ricci5.KummerWaveFrontAffine
import Ricci5.KummerWaveFrontZero
import Ricci5.KummerLoopProjection

/-! # Continuity requirements on the nonlinear source on the compact state space -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cascade

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Panel (Stage)
open Outside (duration)
open Kummer.Residual (Jet Sharp Form)
open Spatial (unit)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t c M l : ℝ} {R : J → Field} {D : I → J → Field}
    {L : Setup} [FlatShape] {U V F : Tensor} {v : I → Tensor} {j : J}
    {a : Stage L} {P : FiveManifold} {A : Site} {y : Circle}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
open WaveFront (left right Matches late)
open MomentFlow (raw feedback Along)
open Convey (Expanded)
open Pond (states Prepared)

variable {B δ s C : ℝ} {n : ℕ} {e : 0 ≤ c+1}

abbrev Box (L : Setup) (c l M B : ℝ) := L.states (states L c l M) l B

abbrev state (j : Box L c l M B) := j.val.1
abbrev phase (j : Box L c l M B) := j.val.2

theorem ball (r : B ≤ L.width) (j : Box L c l M B) : phase j ∈ L.ball l :=
  L.sector_ball l (L.sector_mono (mul_le_mul_of_nonneg_right r (sq_nonneg l)) j.property.2)

theorem state_cont : Continuous (state : Box L c l M B → Tensor) :=
  continuous_subtype_val.fst

theorem phase_cont : Continuous (phase : Box L c l M B → Setup.Triple) :=
  continuous_subtype_val.snd

structure Source (L : Setup) (c l M B : ℝ) (N : Box L c l M B → Tensor) : Prop where
  symmetric : ∀ j, ProductAtlas.Symmetric (N j)
  regular : ∀ j, ∀ a : Stage L, a.l = l → Forcing a.T L.p.α (N j)
  limit : ∀ t ∈ Ico 0 (duration L), ∀ j, ∀ p : Ultrafilter (Box L c l M B),
    p.toFilter ≤ 𝓝 j → MomentFlow.Follows p t (fun i => CapRead.views (N i)) (CapRead.views (N j))

theorem point (h : MomentFlow.Follows p t (fun i => CapRead.views (v i)) (CapRead.views U))
    (P : FiveManifold) : Tendsto (fun i => v i (t,P)) p (𝓝 (U (t,P))) := by
  let A := Site.base P
  have k : P ∈ A.chart.source := Site.member_base P
  have m := h A _ (A.chart.map_source k)
  have b : Tendsto (fun i : I => (i,A.chart P)) p (p.toFilter ×ˢ 𝓝 (A.chart P)) :=
    tendsto_id.prodMk tendsto_const_nhds
  have d := m.comp b
  simp only [Function.comp_def,CapRead.views,Site.take_at _ k] at d
  have l : Continuous ((A.pick P).symm : Fibre → Fibre) := (A.pick P).symm.continuous_of_finiteDimensional
  have u := l.continuousAt.tendsto.comp d
  simpa only [Function.comp_def,LinearEquiv.symm_apply_apply] using u

end Ricci5.Cascade
