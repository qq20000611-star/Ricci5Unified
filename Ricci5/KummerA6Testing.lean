import Ricci5.KummerA6Derivative
import Ricci5.KummerA6WeakTests

/-! # Spatial test spaces with a weaker time topology and a continuous dual right hand side -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Young
open Sewing
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a b x y z γ β C D : ℝ} {f : ℝ → E} {g : ℝ → F}

variable {J K : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K] {u : ℝ → J} {v : ℝ → K}
  {ι : J →L[ℝ] E} {κ : K →L[ℝ] F} {R : ℝ → J →L[ℝ] ℝ} {S : ℝ → K →L[ℝ] ℝ}
  {B : E →L[ℝ] F →L[ℝ] ℝ}

/-- Test space J, measured by the weaker norm of E for time regularity.
    The fixed tests in this hypothesis have no dependence on time. -/
structure Tested (a b : ℝ) (B : E →L[ℝ] F →L[ℝ] ℝ) (ι : J →L[ℝ] E)
    (g : ℝ → F) (R : ℝ → J →L[ℝ] ℝ) : Prop where
  cont : ContinuousOn R (Icc a b)
  weak : ∀ w : J, Time.Weak a b (fun t => B (ι w) (g t)) (fun t => R t w)

theorem Tested.interval (j : Tested a b B ι g R) (k : Path a b β D g) (w : J)
    (i : Sewing.Sub a b x y) :
    B (ι w) (g y-g x) = ∫ t in x..y, R t w := by
  rw [map_sub]
  exact (j.weak w).increment ((B (ι w)).continuous.comp_continuousOn k.cont)
    (j.cont.clm_apply continuousOn_const) i

theorem Tested.move (j : Tested a b B ι g R) (h : Path a b γ C (ι ∘ u))
    (k : Path a b β D g) (p : 1 < γ+β) (c : ContinuousOn u (Icc a b))
    (i : Sewing.Sub a b x y) : integral B (ι ∘ u) g x y = ∫ t in x..y, R t (u t) :=
  weak_tests B ι h k p i c j.cont fun w _ _ e => j.interval k w e

theorem Tested.product (j : Tested a b B ι (κ ∘ v) R)
    (l : Tested a b B.flip κ (ι ∘ u) S) (h : Path a b γ C (ι ∘ u))
    (k : Path a b β D (κ ∘ v)) (p : 1 < γ+β)
    (c : ContinuousOn u (Icc a b)) (d : ContinuousOn v (Icc a b))
    (i : Sewing.Sub a b x y) :
    B (ι (u y)) (κ (v y)) - B (ι (u x)) (κ (v x)) =
      ∫ t in x..y, R t (u t) + S t (v t) := by
  have e := by_parts B h k p i
  rw [j.move h k p c i,l.move k h ((add_comm γ β) ▸ p) d i] at e
  exact e.symm.trans
    (intervalIntegral.integral_add (i.int (j.cont.clm_apply c)) (i.int (l.cont.clm_apply d))).symm

theorem Tested.deriv (j : Tested a b B ι (κ ∘ v) R)
    (l : Tested a b B.flip κ (ι ∘ u) S) (h : Path a b γ C (ι ∘ u))
    (k : Path a b β D (κ ∘ v)) (p : 1 < γ+β)
    (c : ContinuousOn u (Icc a b)) (d : ContinuousOn v (Icc a b)) (i : x ∈ Ioo a b) :
    HasDerivAt (fun t => B (ι (u t)) (κ (v t))) (R x (u x) + S x (v x)) x :=
  Time.deriv_of_increment ((j.cont.clm_apply c).add (l.cont.clm_apply d))
    (fun _ _ e => j.product l h k p c d e) i

end Young

end Ricci5.A6
