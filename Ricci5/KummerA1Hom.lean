import Ricci5.KummerA1Lifetime

/-! # Degree loss for self-similar fields under space and time differentiation -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

namespace Sharp

variable {F G : Scalar} {a p q d r h c : ℝ} {z y x : Y} {i : Dir} {n : ℕ}

structure Hom (d : ℝ) (F : Scalar) : Prop where
  smooth : Smooth past F
  scale : ∀ r, 0 < r → ∀ z ∈ past, F (δ r z) = r^d * F z
  support : ∀ z ∈ past, width z < ‖z.2‖ → F z = 0

theorem Hom.rescale (f : Hom d F) (u : 0 < r) : Smooth past (F ∘ δ r) := by
  have s : ContDiff ℝ ∞ (δ r) := by unfold δ; fun_prop
  exact fun z v => (f.smooth _ (δ_past u v)).comp z s.contDiffAt

theorem Hom.chain (f : Hom d F) (u : 0 < r) (e : z ∈ past) (i : Dir) :
    pd i (F ∘ δ r) z = r^cost i * pd i F (δ r z) := by
  apply (f.rescale u).read i e
  simp only [Function.comp_apply,dilate_line]
  have t : line (δ r z) (r^cost i • dir i) 0 ∈ past := by simpa using δ_past u e
  simpa only [Function.comp_def,line_zero,map_smul,smul_eq_mul,pd] using!
    (f.smooth.diff t).hasFDerivAt.comp_hasDerivAt 0 (line_diff _ _ 0)

theorem Hom.deriv (f : Hom d F) (i : Dir) : Hom (d-cost i) (pd i F) := by
  refine ⟨f.smooth.partial _,?_,?_⟩
  · intro b u z e
    have k : EqOn (F ∘ δ b) (fun x => b^d * F x) past := fun _ l => f.scale _ u _ l
    have t := pd_congr k i e
    rw [f.chain u e i,f.smooth.pscale _ _ e] at t
    apply mul_left_cancel₀ (pow_ne_zero (cost i) u.ne')
    rw [t,←mul_assoc,←Real.rpow_natCast,←Real.rpow_add u,add_sub_cancel]
  intro z e l
  let D := past ∩ {x : Y | width x < ‖x.2‖}
  let _ : OpenD D := ⟨(domain_open past).inter (isOpen_lt width_cont continuous_snd.norm)⟩
  have t : EqOn F (fun _ => 0) D := fun _ j => f.support _ j.1 j.2
  rw [pd_congr t i (show z ∈ D from ⟨e,l⟩),pd_constant]

end Sharp

end Ricci5.Kummer.AxisChart
