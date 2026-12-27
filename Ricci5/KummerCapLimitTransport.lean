import Ricci5.KummerCapLimitBackground

/-! # Change of variables to an arbitrary fixed product metric -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLimit

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height stack)
open AxialRate (velocity accel first)
open Reframe (lift)
variable {U : Bool → J → Field} {F : J → Field} {x : E} {z : Y} {p₁ q : C2}
    {t r s u T M : ℝ} {V : ALE.Spin} {j : J} {d : Bool}

open Kummer.Residual EguchiHanson
open HeatGauge (eu)
open Spatial (standard)
open BoltFrame (encode)
variable {m n y : Space4} {w₁ w₂ : Space Space4}

namespace Model
variable [FlatShape] (k : Model V T M U)
include k

theorem intrinsic (a : t < T) (d : Bool)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {ι : Type*} [Fintype ι] (A : X ≃L[ℝ] Space5) (b : Residual.Frame X ι)
    {φ : X → Space5} {w : X} {g : X → Form X} {B : Sharp X}
    (c : ContDiffAt ℝ 3 φ w) (j : Function.Injective (fderiv ℝ φ w))
    (l : g =ᶠ[𝓝 w] Relabel.read φ (background V))
    (n : ContDiffAt ℝ 2 g w) (h : (spatial g w).Metric B) (y r : X) :
    value (velocity (U d) (t,eu (φ w))) (eu (fderiv ℝ φ w y)) (eu (fderiv ℝ φ w r)) =
      lich b (spatial g w) B (spatial (Relabel.read φ (ProductAtlas.field (U d) t)) w)
        y r := by
  let z : Y := (t,eu (φ w))
  have H := background_metric k.band z
  have D : eu.symm z.2 = φ w := eu.symm_apply_apply _
  rw [D] at H
  have N := Relabel.natural (φ:=φ) (u:=ProductAtlas.field (U d) t)
    A b (standard 5) c j (background_smooth k.band _) (field_smooth (fun i => k.slice a d i _))
      l n H h y r
  have u : (Heart.state V z).1 = spatial (background V) (φ w) :=
    congrArg (spatial (background V)) D
  rw [k.act (z:=z) a d,N,u,eu.symm_apply_apply,eu.symm_apply_apply]
  change lich _ _ _ (spatial (ProductAtlas.field (U d) t) (eu.symm z.2)) _ _ = _
  rw [D]

end Model

end Ricci5.CapLimit
