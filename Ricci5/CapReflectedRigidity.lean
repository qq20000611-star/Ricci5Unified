import Ricci5.CapTimeReflection
import Ricci5.CapHeatReflection

/-! A bounded ancient strong solution is constant in both product
variables. No differentiability of its image under the operator is used. -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.CapHeat
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {L : FibreOperator H} {c T t s : ℝ}

namespace HeatField

theorem axial_vanish (w : HeatField L c T) (hc : 0<c)
    {B : ℝ} (b : ∀ t≤T, ∀ z, w.energy t z≤B)
    (ht : t≤T) (z : ℝ) : w.axial t z=0 := by
  have h := (w.dz t ht z).deriv
  rw [show w.value t = fun _ => w.value t z from funext fun x => w.axial_equal hc b ht x z,
    deriv_const] at h
  exact h.symm

theorem axial₂_vanish (w : HeatField L c T) (hc : 0<c)
    {B : ℝ} (b : ∀ t≤T, ∀ z, w.energy t z≤B)
    (ht : t≤T) (z : ℝ) : w.axial₂ t z=0 := by
  have h := (w.dzz t ht z).deriv
  rw [show w.axial t = fun _ => 0 from funext fun x => w.axial_vanish hc b ht x,
    deriv_const] at h
  exact h.symm

def trajectory (w : HeatField L c T) (hc : 0<c)
    {B : ℝ} (b : ∀ t≤T, ∀ z, w.energy t z≤B) (z : ℝ) : Trajectory L T where
  value t := w.value t z
  velocity t := w.time t z
  dt t ht := w.dt t ht z
  mem t ht := w.inDomain t ht z
  equation t ht := by
    rw [w.equation t ht z,w.axial₂_vanish hc b ht z,smul_zero,zero_add]

theorem reflected_rigidity (w : HeatField L c T) (hc : 0<c)
    {B : ℝ} (b : ∀ t≤T, ∀ z, w.energy t z≤B)
    (ht : t≤T) (z y : ℝ) : w.value t z=w.value T y := by
  rw [w.axial_equal hc b ht z y]
  exact (w.trajectory hc b y).rigid (B:=B) (fun r hr => b r hr y) ht

end HeatField

end Ricci5.Kummer.CapHeat
