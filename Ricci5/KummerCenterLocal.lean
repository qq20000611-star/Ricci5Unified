import Ricci5.KummerChartLinear
import Ricci5.KummerBackgroundMass
import Ricci5.FibreDualSmooth

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Equality of rescaled components at a patch center is equivalent to
equality of the original covectors at the marked point. No regularity
of the one-forms is needed. -/
noncomputable section
open Filter Topology Metric Matrix
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric
open LocalMetric LocalMetric.ShiftedSlice

theorem patch_read_center_iff {P : BackgroundScale} {A : SchauderPatch}
    {y : Resolved} {δ : ℝ} (valid : A.valid P y δ) (hd : 0 < δ)
    (ν : ℝ) (f g : OneForm) :
    A.read P ν f A.center = A.read P ν g A.center ↔ f y = g y := by
  obtain ⟨χ,hit,_,lengths⟩ := valid.length_map hd ν (f-g)
  have eq := lengths.self_of_nhds
  rw [hit,Physical.length,legendre,Real.sq_sqrt (dual_nonneg _ _ _)] at eq
  rw [← sub_eq_zero,← Pi.sub_apply,← SchauderPatch.read_sub,
    ← sub_eq_zero (a:=f y),← Pi.sub_apply,← dual_zero_iff P y]
  constructor
  · intro hz
    rw [Bochner.pair,hz,Bochner.contract_dot,zero_dotProduct] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left
      (sq_pos_of_pos (Real.rpow_pos_of_pos valid.scale_pos ν)).ne'
  · intro hz
    rw [hz,mul_zero] at eq
    exact Bochner.zero_of_sq (valid.regular (mem_closedBall_self hd.le)) eq

end Ricci5.Kummer.RealGeometry
