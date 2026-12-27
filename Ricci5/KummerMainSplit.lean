import Ricci5.KummerMainCutoffs
import Ricci5.KummerMainCoupled
import Ricci5.KummerB4Errors
import Ricci5.Coupling

/-! # Cancellation of the two split equations at the same geometry -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion


open Residual

namespace Assembly
variable {J K E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z : J → Zone}
    {T : Transfer z K E F} {R P W : J → F} {S : K → E}

/-- Here S includes the outer nonlinearity. The two equations use exactly
the errors determined by the same transfer and the same residual. -/
theorem recombine
    (exterior : ∀ i, (z i).Far → R i = T.lift S i)
    (outer : ∀ y, S y + T.exteriorError R S P y = 0)
    (inner : ∀ i, P i + T.interiorError R S P i = W i)
    (modes : Supported (fun i => (z i).Core) W) : R = W := by
  funext i
  have c : T.lift S i + T.lift (T.exteriorError R S P) i = 0 := by
    rw [Transfer.lift,Transfer.lift,← map_add,outer,map_zero]
  have m : (z i).χ • W i = W i := by
    by_cases h : (z i).Core
    · rw [(z i).full_core h,one_smul]
    rw [modes i h,smul_zero]
  calc
    R i = _ := T.exact_split R S P exterior i
    _ = (T.lift S i + T.lift (T.exteriorError R S P) i) +
        (z i).χ • (P i + T.interiorError R S P i) := by rw [smul_add]; abel
    _ = W i := by rw [inner,c,zero_add,m]

def diffusion (p : Params) (B : Fn) (u : Point) (V : Setup.Triple) : Period :=
  fun j => heat p (V j) u - B u * V j .z u

theorem solve {s : Setup} {l : ℝ} {U : Setup.Triple} {B : Fn} {G : Fin 3 → Fn}
    (e : s.PhaseEquation l U U B G) {u : Point} (i : u ∈ s.slab.strip) :
    diffusion s.slab B u (s.field l U) = fun j => G j u := by
  funext j
  rw [diffusion,e j u i,add_sub_cancel_right]

/-- Vanishing of the value of the moment suffices on the open time
interval. Differentiating the zero trace uses only the interior jets. -/
theorem differentiate_zero {s : Setup} {μ : Setup.Triple}
    (cl : ∀ j, Terminal.Classical s.slab (μ j))
    (m : ∀ u ∈ s.domain, ∀ j, μ j .v u = 0) (u : Point) (a : u ∈ s.domain) (j) :
    μ j .t u = 0 ∧ μ j .zz u = 0 := by
  obtain ⟨t,x⟩ := u
  have g : ∀ y, μ j .v (t,y) = 0 := fun y => m _ (show (t,y) ∈ s.domain from a) j
  have k (y) : μ j .z (t,y) = 0 := by
    have h := (cl j).space t (Setup.mem a) y
    rw [show (fun y => μ j .v (t,y)) = fun _ => (0:ℝ) from funext g] at h
    exact h.unique (hasDerivAt_const _ _)
  have v := (cl j).second t (Setup.mem a) x
  rw [show (fun y => μ j .z (t,y)) = fun _ => (0:ℝ) from funext k] at v
  refine ⟨?_,v.unique (hasDerivAt_const _ _)⟩
  have w : (fun y => μ j .v (y,x)) =ᶠ[𝓝[s.slab.I] t] fun _ => (0:ℝ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds a.2)]
      with y i b using m (y,x) ⟨i.1,b⟩ j
  have y := ((hasDerivAt_const t (0:ℝ)).hasDerivWithinAt (s:=s.slab.I)).congr_of_eventuallyEq
    w (g _)
  have i := uniqueDiffOn_Icc s.slab.span t (Setup.mem a)
  exact (((cl j).time x t (Setup.mem a)).derivWithin i).symm.trans (y.derivWithin i)

end Assembly

end Ricci5.Kummer.Main
