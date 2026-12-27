import Ricci5.KummerB4FreezeBound
import Ricci5.KummerB4InteriorPowers

/-! # A single two-jet discrepancy controls the axial and transverse comparisons -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace SliceData
variable {z : SliceData I X} {p : I → Scale} {η : Points I → Form X}

theorem product_near (t : ∀ i, (p i).Tube)
    (o : ∀ i, (z.g i).Orthogonal (z.k i))
    (k : Nearby d (Scale.D ∘ p) z.g (fun i => Jet.const (block (z.k i) (η i)))) :
    Nearby d (Scale.m ∘ p) z.g (fun i => (z.g i).leaf.product (z.k i)) := by
  have e := k.map (P:=fun j => j.slow 0) (by fun_prop)
  simp only [frozen_zero (o _),Jet.slow_const] at e
  have b := k.chain e.symm
  refine ⟨b.left,b.right,b.dist.weaken 3 (by norm_num) ?_⟩
  intro i
  have h : (p i).shift ≤ (p i).m :=
    mul_le_of_le_one_left (p i).m_pos.le ((p i).tube_ratio (t i))
  change (p i).dh + (p i).shift ≤ 3*(p i).m
  linarith [(p i).dh_le]
end SliceData

end Ricci5.Kummer.Residual
