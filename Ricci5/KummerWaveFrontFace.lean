import Ricci5.KummerWaveFrontLayer

/-! # One operator on the open time interval and its restriction to stages -/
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

def left (L : Setup) (l : ℝ) (X : Setup.Triple) (U : Tensor) (A : Site) (t : ℝ)
    (P : FiveManifold) :=
  (A.pick P).symm (ProductAtlas.action (Frozen.model fits (raw L l X t P.2)) U A
    (duration L) t (A.chart P)) -
    CapWrite.injection fits (raw L l X t P.2) P (fun b => - feedback L l X U b t P.2)

def right (L : Setup) (l : ℝ) (X : Setup.Triple) (F : Tensor) :=
  TestZone.erase fits (raw L l X) F

omit [FlatShape] in
theorem same (m : t ∈ Ioo 0 T) (n : t ∈ Ioo 0 S) (R : J → Field) (x : E) :
    timeRate T R (t,x) = timeRate S R (t,x) := by
  funext j
  change derivWithin _ _ t = derivWithin _ _ t
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds m.1 m.2),
    derivWithin_of_mem_nhds (Icc_mem_nhds n.1 n.2)]

theorem same_action (m : t ∈ Ioo 0 T) (n : t ∈ Ioo 0 S) (U V : Tensor) (A : Site) (x : E) :
    ProductAtlas.action U V A T t x = ProductAtlas.action U V A S t x := by
  unfold ProductAtlas.action ProductAtlas.heat
  rw [same m n]

theorem right_eq (m : t ∈ Icc 0 a.T) (F : Tensor) (P : FiveManifold) :
    right L a.l a.H F (t,P) = TestZone.erase fits a.path F (t,P) := by
  simp only [right,TestZone.erase,Pi.sub_apply,CapWrite.send,TestZone.read,MomentFlow.path m]

theorem reaction_eq (m : t ∈ Icc 0 a.T) (U : Tensor) (P : FiveManifold) :
    CapWrite.injection fits (raw L a.l a.H t P.2) P
      (fun b => - feedback L a.l a.H U b t P.2) = CapWrite.reaction fits a.path a.T U (t,P) := by
  simp only [MomentFlow.path m,MomentFlow.feedback_eq m]
  rfl

theorem left_eq (m : t ∈ Ioo 0 a.T) (k : P ∈ A.chart.source)
    (h : RegularField a.T L.p.α U) :
    left L a.l a.H U A t P = (a.valid.frame A).op a.T U (t,P) -
      CapWrite.reaction fits a.path a.T U (t,P) := by
  have n : (t,P) ∈ (a.valid.frame A).map.source := (a.valid.frame A).source.mpr k
  have e := a.valid.atlas.classical (a.valid.classical_iff.mpr h)
    (a.valid.mem A) (p:=(t,P)) ⟨Ioo_subset_Icc_self m,trivial⟩ n
  rw [left,reaction_eq (Ioo_subset_Icc_self m),MomentFlow.path (Ioo_subset_Icc_self m),
    same_action (show t ∈ Ioo 0 (duration L) from ⟨m.1,m.2.trans a.bound⟩) m,
    a.valid.eval n e]

end Ricci5.WaveFront
