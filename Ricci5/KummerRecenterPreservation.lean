import Ricci5.KummerRecenterConstrained
import Ricci5.CapAxialMaximum

/-! # No loss of orthogonality along the time evolution -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology

namespace Ricci5.Recenter

open EguchiHanson LocalMetric EguchiHanson.AngularForms Matrix
open EguchiHanson.AngularForms.FrameJet EguchiHanson.PeriodForm
open EguchiHanson.Link hiding divergence speed radial
open scoped ContDiff RealInnerProductSpace
variable {a b r s t w m d C : ℝ} {x : Space4} {H P : FrameJet.Field} {i j : Fin 4}

open VolumeRead CapTest Kummer.Radial Kummer.CapHeat
variable {y : EulerShell} {M D ε : ℝ} {n : ℕ}

variable {U V W : VField} {f g : Space4 → ℝ} {l : ℝ → ℝ}

open EguchiHanson.AngularForms.RadialTest hiding radial
variable {u v : ℝ → ℝ}

variable {R : ℝ} {w₀ : Fin 3 → ℝ}

open ALE (Spin fromEuler eulerJac inBasis)
open Spatial (form unit)
variable {Q T : Space4 → Mat4} {b : ℝ}

open Kummer.Residual
open ALE (Spin radius)
open Kummer.PeriodFrame (magnitude lift)
variable {I : Type*} [Fintype I] {ξ : Frame Space4 I}
  {α : Spin} {bt bz bzz : ℝ} {W₀ Wt Wz Wzz F : Space4 → Mat4}

variable {K : Family} {p : Plane}
namespace Family
variable (k : K.Regular p)

variable {r t B : ℝ} {F₀ : Plane → Slice}

structure Slab (K : Family) (ξ : Frame Space4 I) (F₀ : Plane → Slice) (r t B : ℝ) : Prop where
  order : r ≤ t
  continuous : ∀ i, ContinuousOn (K.moment i) (Icc r t ×ˢ univ)
  bound : ∀ i, ∀ s ∈ Icc r t, ∀ z, |K.moment i (s,z)| ≤ B
  init : ∀ i z, K.moment i (r,z) = 0
  solves : ∀ s ∈ Ioc r t, ∀ z, K.Solves ξ (F₀ (s,z)) (s,z)

open Kummer.FlatHeat

theorem Slab.zero (e : K.Slab ξ F₀ r t B) (i : Fin 3) (s : ℝ) (m : s ∈ Icc r t) (z : ℝ) :
    K.moment i (s,z) = 0 := by
  let f (l w : ℝ) := K.moment i (l,w)
  let u (l w : ℝ) := K.rate (l,w) i
  let v (l w : ℝ) := K.twice (l,w) i
  have b (l) (h : l ∈ Ioc r s) (w) := e.solves l ⟨h.1,h.2.trans m.2⟩ w
  have j (l) (h : l ∈ Ioc r s) (w) := (b l h w).regular.derivatives i
  have c : ContinuousOn f.uncurry (Icc r s ×ˢ univ) :=
    (e.continuous i).mono (Set.prod_mono (Icc_subset_Icc_right m.2) Subset.rfl)
  have d (l) (h : l ∈ Icc r s) (w) : |f l w| ≤ B :=
    e.bound i l ⟨h.1,h.2.trans m.2⟩ w
  have a : ∀ w, f r w = 0 := e.init i
  have g (l) (h : l ∈ Ioc r s) (w) : u l w = v l w := congrFun (b l h w).caloric i
  refine le_antisymm (axial_maximum (f:=f) (ft:=u) (fz:=fun l => deriv (f l)) (fzz:=v)
    zero_le_one m.1 c (fun l h w => (abs_le.mp (d l h w)).2)
    (fun w => (a w).le) (fun l h w => (j l h w).1)
    (fun l h w => (j l h w).2.1.hasDerivAt) (fun l h w => (j l h w).2.2)
    (fun l h w => by rw [one_mul,g l h w]) z) ?_
  have n := axial_maximum (f:=fun l w => -f l w) (ft:=fun l w => -u l w)
    (fz:=fun l w => -deriv (f l) w) (fzz:=fun l w => -v l w)
    zero_le_one m.1 c.neg (fun l h w => neg_le.mp (abs_le.mp (d l h w)).1)
    (K:=0) (fun w => by simp [a]) (fun l h w => (j l h w).1.neg)
    (fun l h w => (j l h w).2.1.hasDerivAt.neg) (fun l h w => (j l h w).2.2.neg)
    (fun l h w => by rw [one_mul,g l h w]) z
  exact neg_nonpos.mp n

end Family

end Ricci5.Recenter
