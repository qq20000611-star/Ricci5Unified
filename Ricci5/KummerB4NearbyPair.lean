import Ricci5.KummerB4Nearby

/-! # Componentwise perturbation of a tuple -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I : Type*} {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [FiniteDimensional ℝ E]
variable {d : Grid I} {w u : I → ℝ} {f g : Points I → E} {l : Points I → F}

namespace Nearby
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem add {k l : Points I → E} (h : Nearby d w f g) (j : Nearby d w k l) :
    Nearby d w (fun x => f x + k x) (fun x => g x + l x) :=
  ⟨h.left.add j.left,h.right.add j.right,(h.dist.add j.dist).congr fun _ =>
    (add_sub_add_comm _ _ _ _).symm⟩

variable [FiniteDimensional ℝ F] {a b : Points I → E × F}
theorem fst (h : Nearby d w a b) : Nearby d w (fun x => (a x).1) (fun x => (b x).1) :=
  ⟨h.left.fst,h.right.fst,h.dist.fst⟩
theorem snd (h : Nearby d w a b) : Nearby d w (fun x => (a x).2) (fun x => (b x).2) :=
  ⟨h.left.snd,h.right.snd,h.dist.snd⟩

end Nearby

end Ricci5.Kummer.Residual
