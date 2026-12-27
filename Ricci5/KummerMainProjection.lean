import Ricci5.KummerMainSplit

/-! # Recovering vanishing multipliers from the differentiated exact moment -/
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

variable {s : Setup} {l : ℝ} {U μ : Setup.Triple} {B : Fn} {G : Fin 3 → Fn}

/-- A uniform entrywise error of d/6 in the normalized three-mode
pairing gives quantitative injectivity. -/
theorem near_diagonal {H : Matrix (Fin 3) (Fin 3) ℝ} {d : ℝ} (hd : 0 < d)
    (h : ∀ i j, |H i j - (if i = j then d else 0)| ≤ d/6)
    {v : Period} (e : H.mulVec v = 0) : v = 0 := by
  have c : ‖v‖ ≤ ‖v‖/2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖v‖/2)).mpr
    intro i
    have z : ∑ j, (H i j - (if i = j then d else 0))*v j = -(d*v i) := by
      have w : ∑ j, H i j*v j = 0 := congrFun e i
      simp only [sub_mul,Finset.sum_sub_distrib,w,ite_mul,zero_mul,Finset.sum_ite_eq,
        Finset.mem_univ,ite_true,zero_sub]
    have t : |-(d*v i)| ≤ ∑ _j : Fin 3, (d/6)*‖v‖ := by
      rw [←z]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (h i j) (by simpa using norm_le_pi_norm v j) (by positivity) (by positivity)
    rw [abs_neg,abs_mul,abs_of_pos hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul] at t
    rw [Real.norm_eq_abs]
    apply le_of_mul_le_mul_left _ hd
    push_cast at t
    linarith
  exact norm_le_zero_iff.mp (by linarith)

theorem moment_eq (cl : ∀ j, Terminal.Classical s.slab (μ j))
    (m : ∀ u ∈ s.domain, ∀ j, μ j .v u = 0) (u : Point) (a : u ∈ s.domain)
    (e : s.PhaseEquation l U U B G) :
    diffusion s.slab B u (s.field l U + μ) = fun j => G j u := by
  refine Eq.trans ?_ (solve e (Setup.mem a))
  funext j
  obtain ⟨t,x⟩ := differentiate_zero cl m u a j
  have y : μ j .z u = 0 := by
    have k := (cl j).space _ (Setup.mem a) u.2
    rw [show (fun w => μ j .v (u.1,w)) = fun _ => (0:ℝ) from
      funext fun w => m (u.1,w) a j] at k
    exact k.unique (hasDerivAt_const _ _)
  simp only [diffusion,heat,Pi.add_apply,t,x,y,add_zero]

variable {Q : (J → F) →ₗ[ℝ] Period} {insertMode : Period →ₗ[ℝ] (J → F)}
  {Λ : Period} {u : Point}

theorem eliminate (a : u ∈ s.domain) (e : s.PhaseEquation l U U B G)
    (exterior : ∀ i, (z i).Far → R i = T.lift S i)
    (outer : ∀ y, S y + T.exteriorError R S P y = 0)
    (inner : ∀ i, P i + T.interiorError R S P i = insertMode Λ i)
    (modes : Supported (fun i => (z i).Core) (insertMode Λ))
    (cl : ∀ j, Terminal.Classical s.slab (μ j))
    (m : ∀ v ∈ s.domain, ∀ j, μ j .v v = 0)
    (proj : Q R = diffusion s.slab B u (s.field l U + μ) - fun j => G j u)
    (pairing : ∀ v, Q (insertMode v) = 0 → v = 0) :
    Λ = 0 ∧ R = 0 := by
  have v := recombine exterior outer inner modes
  rw [moment_eq cl m u a e,sub_self,v] at proj
  have k := pairing _ proj
  exact ⟨k,by rw [v,k,map_zero]⟩

end Assembly

end Ricci5.Kummer.Main
