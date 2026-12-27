import Ricci5.KummerWaveFrontRestrict

/-! # Open-interval equation from an arbitrary cluster point of truncated solutions -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.WaveFront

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
open MomentFlow (raw feedback Along)
open Convey (Expanded)
open Pond (states Prepared)

def Matches (L : Setup) (l : ℝ) (X : Setup.Triple) (F W : Tensor) (T : ℝ) :=
  ∀ t ∈ Ioo (duration L/2) T, ∀ A : Site, ∀ P ∈ A.chart.source,
    left L l X W A t P = right L l X F (t,P)

omit [FlatShape] in
theorem late (m : t ∈ Ioo (duration L/2) T) : t ∈ Ioo 0 T :=
  ⟨(half_pos (Outside.duration_pos L)).trans m.1,m.2⟩

theorem reply {n : ℕ} {u : Outside.Modes n}
    (h : a.Reply (TestZone.erase fits a.path F) u U) :
    Matches L a.l a.H F (Pond.trim L U) a.T := by
  intro t m A P k
  have r := late m
  have w := Ioo_subset_Icc_self r
  rw [left_trim U r,right_eq w,left,reaction_eq w,MomentFlow.path w,
    same_action (show t ∈ Ioo 0 (duration L) from ⟨r.1,r.2.trans a.bound⟩) r,
    h.late A m.1 w k,LinearEquiv.symm_apply_apply,Pi.add_apply,add_sub_cancel_right]

theorem pass {p : Ultrafilter ℝ} {v : ℝ → Tensor}
    (q : Prepared L l) (s : X ∈ L.ball l) (h : p.toFilter ≤ 𝓝[<] (duration L))
    (k : Tendsto v p (𝓝 U))
    (w : ∀ᶠ T in p, v T ∈ Pond.supply L c l M T ∧ Matches L l X F (v T) T) :
    Matches L l X F U (duration L) := by
  intro t m A P g
  obtain ⟨a,b,d⟩ := q.stage m.2
  have y : t ∈ Ioo 0 a.T := ⟨(late m).1,d⟩
  have z : ∀ᶠ T in p, a.T < T :=
    (Eventually.filter_mono h (Ioo_mem_nhdsLT a.bound)).mono fun _ l => l.1
  have u : Ward.Available p a c M v :=
    (w.and z).mono fun _ e => e.1.1.2.2 a b e.2.le
  have l := left_limit q s (Z:=fun _ => X) tendsto_const_nhds
    (Eventually.of_forall fun _ => s) u k y g
  refine tendsto_nhds_unique l ?_
  exact tendsto_const_nhds.congr' ((w.and z).mono fun _ j =>
    (j.1.2 t ⟨m.1,d.trans j.2⟩ A P g).symm)

end Ricci5.WaveFront
