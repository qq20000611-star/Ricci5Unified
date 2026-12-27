import Ricci5.KummerB4Canonical

/-! # Exact residual splitting on the resolved space and both weighted estimates -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I J K M : Type*} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {a : Frame X ι} {z : J → Zone}

namespace Mesh
variable {g : Mesh I J} {D : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : Transfer z K E (Form (Space X))} {R P : J → Form (Space X)} {S : K → E}
    {o : Box I X} {C : I → ℝ}
variable [FiniteDimensional ℝ E] {α β : ℝ} {l : Mesh M K}

def Conclusion (g : Mesh I J) (l : Mesh M K)
    (T : Transfer z K E (Form (Space X))) (R : J → Form (Space X))
    (S : K → E) (P : J → Form (Space X)) (D α β : ℝ) :=
  ∃ (EI : J → Form (Space X)) (ER : K → E),
    (∀ i, R i = T.lift S i + (z i).χ • P i + (z i).χ • EI i + T.lift ER i) ∧
    Supported (fun i => (z i).Inner) EI ∧ g.Bound (inner D) EI ∧
    Supported T.image ER ∧ l.Bound (outer D α β) ER ∧
    ∀ (M : J → Form (Space X)), Supported (fun i => (z i).Core) M →
      ∀ i, (z i).χ • (P i + M i) = (z i).χ • P i + M i

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] in
theorem Canonical.conclusion (c : Canonical g l T R S P D α β) :
    Conclusion g l T R S P D α β :=
  ⟨_,_,c.split,c.innerSupport,c.innerEstimate,
    fun y h => c.outerSupport y (mt (T.active_image (y:=y)) h),c.outerEstimate,c.mode⟩

theorem residual_splitting (e : Input g l a T R S P D α β) :
    Conclusion g l T R S P D α β :=
  e.canonical.conclusion

end Mesh

end Ricci5.Kummer.Residual
