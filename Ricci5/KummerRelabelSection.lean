import Ricci5.KummerRelabelProduct

/-! # Restriction to the vertical block commutes with transverse spatial jets -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Relabel

open Kummer.Residual
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {x : X} {t : ℝ} {F : Space X → Form (Space X)} {g : X → Form X}

def vertical : Lin (Form (Space X)) (Form X) :=
  bundle (fun a => a.bilinearComp up up)
    (by intro a b; ext x y; rfl) (by intro r a; ext x y; rfl)

omit [FiniteDimensional ℝ X] in
theorem horizontal (t : ℝ) : Slice (fun x : X => (t,x)) up := by
  refine ⟨by fun_prop,?_⟩
  intro x y r
  change (t,_) = (t + r • (0:ℝ),x + r • y)
  simp [ray]

theorem leaf (m : ContDiffAt ℝ 2 F (t,x)) (n : ContDiffAt ℝ 2 g x)
    (l : ∀ᶠ y in 𝓝 x, ∀ v w, g y v w = F (t,y) (up v) (up w)) :
    (spatial F (t,x)).leaf = spatial g x := by
  have e : g =ᶠ[𝓝 x] vertical ∘ F ∘ (fun x => (t,x)) := l.mono fun y h => by
    ext v w; exact h v w
  symm
  apply jet_ext
  · exact l.self_of_nhds
  · intro i j k
    have h := once (horizontal t) (m.differentiableAt (by norm_num))
      (n.differentiableAt (by norm_num)) e i
    exact DFunLike.congr_fun (DFunLike.congr_fun h j) k
  · intro i j k a
    have h := twice (horizontal t) m n e i j
    exact DFunLike.congr_fun (DFunLike.congr_fun h k) a

end Ricci5.Relabel
