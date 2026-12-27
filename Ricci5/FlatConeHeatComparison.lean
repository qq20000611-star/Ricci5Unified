import Ricci5.KummerConeMaximum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-! Parabolic comparison on a compact portion of the lifted punctured
four-cone times the axial line. At the last time the derivative test is
one-sided, so the estimate includes that time. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.FlatCone
open Hopf

abbrev SpaceTimeField := Source → ℝ → ℝ → ℝ

def heatOp (c : ℝ) (f : SpaceTimeField) (x : Source) (z t : ℝ) : ℝ :=
  deriv (f x z) t-c*deriv (deriv (fun y => f x y t)) z-lap (fun y => f y z t) x

theorem cylinder_maximum {c s T : ℝ} (hc : 0≤c) (f : SpaceTimeField) {S : Set (Source × ℝ)}
    (comp : IsCompact S) (cont : ContinuousOn (fun p : (Source × ℝ) × ℝ => f p.1.1 p.1.2 p.2) (S ×ˢ Icc s T))
    (start : ∀ p∈S, f p.1 p.2 s≤0)
    (edge : ∀ p∈S, p∉interior S → ∀ t∈Icc s T, f p.1 p.2 t≤0)
    (regular : ∀ p∈interior S, ∀ t∈Ioc s T, ContDiffAt ℝ 2 (fun x => f x p.2 t) p.1 ∧
      ContinuousAt (fun z => f p.1 z t) p.2 ∧ DifferentiableAt ℝ (f p.1 p.2) t)
    (strict : ∀ p∈interior S, ∀ t∈Ioc s T, heatOp c f p.1 p.2 t<0) :
    ∀ p∈S, ∀ t∈Icc s T, f p.1 p.2 t≤0 := by
  intro p hp t ht
  by_contra! pos
  obtain ⟨⟨⟨x,z⟩,τ⟩,atMax,maximal⟩ := (comp.prod isCompact_Icc).exists_isMaxOn
    (show (S ×ˢ Icc s T).Nonempty from ⟨(p,t),hp,ht⟩) cont
  have atS : (x,z)∈S := atMax.1
  have atT : τ∈Icc s T := atMax.2
  have val : 0<f x z τ := pos.trans_le (maximal (show (p,t)∈S ×ˢ Icc s T from ⟨hp,ht⟩))
  have inside : (x,z)∈interior S := by by_contra h; exact val.not_ge (edge _ atS h _ atT)
  have late : s<τ := lt_of_le_of_ne atT.1 (fun e => val.not_ge (e ▸ start _ atS))
  have reg := regular (x,z) inside τ ⟨late,atT.2⟩
  have spatial : IsLocalMax (fun y : Source × ℝ => f y.1 y.2 τ) (x,z) :=
    (show IsMaxOn (fun y : Source × ℝ => f y.1 y.2 τ) S (x,z) from
      fun y hy => maximal (show (y,τ)∈S ×ˢ Icc s T from ⟨hy,atT⟩)).isLocalMax (mem_interior_iff_mem_nhds.mp inside)
  have xm : IsLocalMax (fun w => f w z τ) x := IsLocalMax.comp_continuous (g := fun y : Source => (y,z)) (b:=x) spatial (continuous_id.prodMk continuous_const).continuousAt
  have zm : IsLocalMax (fun w => f x w τ) z := spatial.comp_continuous (continuous_const.prodMk continuous_id).continuousAt
  have tm : IsMaxOn (f x z) (Icc s T) τ := fun y hy => maximal (show ((x,z),y)∈S ×ˢ Icc s T from ⟨atS,hy⟩)
  have direction : s-τ∈posTangentConeAt (Icc s T) τ :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc s T).segment_subset atT ⟨le_rfl,atT.1.trans atT.2⟩)
  have product : (s-τ)*deriv (f x z) τ≤0 := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul] using
      tm.isLocalMaxOn.hasFDerivWithinAt_nonpos reg.2.2.hasDerivAt.hasFDerivAt.hasFDerivWithinAt direction
  have timeSign : 0≤deriv (f x z) τ := by by_contra! hn; exact (mul_pos_of_neg_of_neg (sub_neg.mpr late) hn).not_ge product
  have normal := lap_nonpos_at_max reg.1 xm
  have axial := mul_nonpos_of_nonneg_of_nonpos hc (line_second_nonpos zm reg.2.1)
  have fail := strict (x,z) inside τ ⟨late,atT.2⟩
  unfold heatOp at fail
  linarith only [timeSign,normal,axial,fail]

end Ricci5.Kummer.FlatCone
