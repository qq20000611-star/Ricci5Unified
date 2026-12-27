import Ricci5.KummerA1Leibniz

/-! # Third-order fields with a second-order time derivative -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

variable {K L F G u : Scalar} {w z y : Y} {i : Dir} {a S T R U V : ℝ} {D D' : Set Y}


structure Extra (D : Set Y) (a : ℝ) (F : Scalar) : Prop where
  reg : Reg D a 3 F
  dt : Reg D a 2 (Dt F)

variable [OpenD D]

theorem Extra.sub (f : Extra D a F) (g : Extra D a G) : Extra D a (F-G) :=
  ⟨f.reg.sub g.reg,(f.dt.sub g.dt).congr (f.reg.smooth.psub g.reg.smooth none).symm⟩

theorem Extra.add (f : Extra D a F) (g : Extra D a G) : Extra D a (F+G) :=
  ⟨f.reg.add g.reg,(f.dt.add g.dt).congr (f.reg.smooth.padd g.reg.smooth none).symm⟩

theorem Extra.smul (f : Extra D a F) (c : ℝ) : Extra D a (fun z => c * F z) :=
  ⟨f.reg.smul c,(f.dt.smul c).congr (fun _ h => (f.reg.smooth.pscale c none h).symm)⟩

theorem extra_sum {ι : Type*} [Fintype ι] {A : ι → Scalar} (f : ∀ i, Extra D a (A i)) :
    Extra D a (fun z => ∑ i, A i z) :=
  ⟨reg_sum (fun i => (f i).reg),(reg_sum (fun i => (f i).dt)).congr
    (fun _ j => (pd_sum Finset.univ (fun i _ => (f i).reg.smooth) _ j).symm)⟩

end Ricci5.Kummer.AxisChart
