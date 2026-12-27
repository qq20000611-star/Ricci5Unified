import Ricci5.KummerB4Unscaled
import Ricci5.KummerB4RegularPull

/-! # Obtaining the measured source and heat from undilated data -/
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
variable {h : Points I → Physical X}

theorem physical_evaluation (b : o.Data g.d g.p C) (t : o.Sound g.d)
    (u : ∀ i, (h i).Scaled (g.p i.1).s o i)
    (r : ∀ i x y, R (g.point i) x y = (h i).combined a x y)
    (p : ∀ i x y, P (g.point i) x y = (h i).heat a x y)
    (v : ∀ i, o.χ i = (z (g.point i)).χ) : Evaluation g a z o C R P :=
  ⟨b,t,fun x y i => by rw [read,r,(u i).combined],
    fun x y i => by rw [read,p,(u i).heat],v⟩

theorem scaled_lift {L : J → Form (Space X)}
    (b : Pull a.axial g.d (Scale.ε ∘ g.p) (L ∘ g.point)) :
    H g.d (Scale.reg ∘ g.p) (fun i => (g.p i.1).s^2 • L (g.point i)) := by
  have e : Small (Scale.ε ∘ g.p) := ⟨fun i => (g.p i).nn,fun i => (g.p i).small⟩
  apply ((b.bound e).scale (u:=fun i => (g.p i).s^2) (fun i => sq_nonneg _)).mono
  intro i; exact (mul_comm _ _).le
end Mesh

end Ricci5.Kummer.Residual
