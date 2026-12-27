import Ricci5.KummerB4SmoothPath
import Ricci5.KummerB4Nearby

/-! # Uniform shift and mixed-force estimates from the low path jets -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]
variable [FiniteDimensional ℝ P] {I : Type*} {d d₁ : Grid I}
variable {B : Points I → Coefficient X P} {u : Points I → Low P} {w : I → ℝ}
def components (B : Coefficient X P) (u : Low P) :
    Shift X × X × X × Lin (Space X) X :=
  (B.shift u 0,B.mixed u,B.c u,B.dc u 0)

omit [FiniteDimensional ℝ P] in
@[simp] theorem components_zero (v : Low P) : components (0 : Coefficient X P) v = 0 := by
  simp only [components,Coefficient.shift,Coefficient.mixed,Coefficient.c,
    Coefficient.dc,Coefficient.ds,Coefficient.d,Coefficient.dd,Coefficient.dt,
    Coefficient.val,Prod.fst_zero,Prod.snd_zero,zero_apply,smul_zero,add_zero,sub_zero]
  have a : (slot _x => (0 : X)) = (0 : Lin (Space X) X) := by
    apply ContinuousLinearMap.ext; intro x; rfl
  have t : (slot2 _x _y => (0 : X)) = (0 : Bi (Space X) X) := by
    apply ContinuousLinearMap.ext; intro x
    apply ContinuousLinearMap.ext; intro y; rfl
  simp only [a,t]; rfl

theorem contents (h : H d w B) (k : H d 1 u) (m : ∀ i, w i ≤ 1) :
    H d w (fun i => components (B i) (u i)) := by
  have e : ContDiff ℝ 2 (fun z : Coefficient X P × Low P => components z.1 z.2) := by
    unfold components
    fun_prop
  exact (((Nearby.toZero h m).pair (Nearby.refl k h.nonneg)).map e).dist.congr
    fun i => by simp
end Weak

end Ricci5.Kummer.Residual
