import Ricci5.KummerA2Covariance
import Ricci5.KummerA2Reconstruction

/-! # Convolution and reconstruction commute with each spatial symmetry -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

def Preserves (m : Motion) (r : Radius) := ∀ x, r.ρ (m.A x + m.v) = r.ρ x

variable {m : Motion} {s : ℝ} {F G : Field} {r : Radius} {b B : ℝ}

theorem kernel_invariant (m : Motion) (y : Y) : K (m.linear y) = K y := by
  simp only [K,heat_apply,gaussian,argument,Motion.linear,m.A.norm_map]

theorem bump_invariant (m : Motion) (y : Y) : bump (m.linear y) = bump y := by
  simp only [bump,ball,Motion.linear,m.A.norm_map]

theorem Preserves.tube (p : Preserves m r) (b : ℝ) : Transforms m 1 (r.tube b) := by
  intro z
  simp only [Radius.tube,Motion.apply,p _,one_mul]

theorem Transforms.average (p : Transforms m s F) (b : ℝ)
    (k : ∀ y, G (m.linear y) = G y) : Transforms m s (avg b G F) := by
  intro z
  rw [avg,←m.change,avg,←integral_const_mul]
  simp only [sample,k,m.commute,p _,mul_left_comm s]

theorem Preserves.cutoff (p : Preserves m r) (b : ℝ) : Transforms m 1 (r.χ b []) := by
  intro z
  rw [Radius.χ,Radius.χ,jet_nil,((p.tube b).average b (bump_invariant m)) z]
  ring

theorem Transforms.packet (p : Transforms m s F) (b : ℝ) :
    Transforms m s (heatPart F b []) := by
  intro z
  unfold heatPart piece
  rw [jet_nil,(p.average b (kernel_invariant m)) z]
  ring

theorem Transforms.potential (p : Transforms m s F) (f : Data F) (d : 0 < B) :
    JetRule m s (AxisHeat.potential B F) :=
  sum_rule d fun b j => (heat_coherent f).rule j (p.packet b)

theorem Transforms.rebuild (p : Transforms m s F) (f : Data F)
    (k : Preserves m r) (d : 0 < B) : JetRule m s (whitney r B F) := by
  apply sum_rule d
  intro b e
  apply (rebuild_coherent r f).rule e
  intro z
  change r.χ b [] (m.apply z) * heatPart F b [] (m.apply z) =
    s * (r.χ b [] z * heatPart F b [] z)
  rw [k.cutoff b z,p.packet b z]
  ring

end Ricci5.Kummer.AxisHeat
