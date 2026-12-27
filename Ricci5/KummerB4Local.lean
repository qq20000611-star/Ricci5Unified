import Ricci5.KummerB4Box
import Ricci5.KummerB4Compare
import Ricci5.KummerB4Comparison

/-! # Geometric inputs on the Dirichlet tube and comparison with the exact slice -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {d : Grid I} {m l s : I → ℝ}

namespace Box
variable {o : Box I X} {p : I → Scale}
variable {C : I → ℝ}

structure Data (o : Box I X) (d : Grid I) (p : I → Scale) (C : I → ℝ) : Prop where
  tube : ∀ i, (p i).Tube
  ratio : o.z.l = Scale.l ∘ p
  geometry : o.z.Geometry d (Scale.m ∘ p) (Scale.D ∘ p) (Scale.gauge ∘ p) (Scale.reg ∘ p)
  orthogonal : ∀ i, (o.z.family.g i).Orthogonal (o.z.family.k i)
  lapse : ∀ i, 0 < o.z.family.k i
  exact : ∀ i, (o.j i).Metric (o.b i)
  elliptic : ∃ c : ℝ, 0 < c ∧ ∀ i, Elliptic c (block (o.z.family.k i) (o.j i).val)
  taper : ∀ i, (p i).Leaf (C i)
  compare : Nearby d C (fun i => (o.z.family.g i).leaf) o.j
  kt : H d (Scale.reg ∘ p) o.z.kt
  dq : H d (Scale.reg ∘ p) o.z.du
  regular : H d (Scale.reg ∘ p) o.v
  cutoff : H d 1 o.κ
  correction : H d (Scale.omega ∘ p) o.w

namespace Data
variable (h : o.Data d p C)
include h

theorem near :
    Nearby d (o.z.l+C+((Scale.gauge ∘ p)+(Scale.reg ∘ p))) o.z.actual o.frozen :=
  h.geometry.freeze h.orthogonal h.exact h.lapse h.elliptic h.compare

theorem cut_bound : H d (Scale.omega ∘ p) o.cut := Cutoff.bound h.cutoff h.correction

theorem total : H d ((Scale.reg ∘ p)+(Scale.omega ∘ p)) (fun i => o.v i+o.cut i) :=
  h.regular.add' h.cut_bound

variable (a : Frame X ι) (x y : Space X)

theorem linear {u : I → ℝ} {f : Points I → ChangeField X} (m : H d u f) :
    H d u (o.lin a x y f) := by
  have t := (Base.linear_degree a.axial x y).bound h.near.right m
  rw [pow_one] at t
  exact t.congr fun _ => Base.frozen_action _ _ _ _ _ _ _

theorem embed : H d (Scale.omega ∘ p) (fun i => o.χ i * o.lin a x y o.w i) :=
  h.cutoff.fst.mul_left (h.linear a x y h.correction)

theorem commutator :
    H d (Scale.omega ∘ p) (fun i => o.lin a x y o.cut i - o.χ i * o.lin a x y o.w i) :=
  (h.linear a x y h.cut_bound).sub (h.embed a x y)
end Data

end Box

end Ricci5.Kummer.Residual
