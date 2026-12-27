import Ricci5.KummerCylinderRing

/-! # Smallness, the homogeneous initial condition and vanishing limit in a new basis -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Cylinder

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {m : Mask z r R}
open AtlasHeat

variable {J : Type*} {q : I → Coeff J} {u : J → I → Field}

variable {p : Ultrafilter I} {Q : Coeff J} {L : J → Field}

variable (P : BasisChange)

theorem pull (d : D ∈ 𝓝[slab T] (change P z)) : change P ⁻¹' D ∈ 𝓝[slab T] z :=
  change_lim (g:=P) P.continuous.continuousAt d

theorem Controlled.transform (a : Controlled l T α f (change P z)) :
    Controlled l T α (fun n => f n ∘ change P) z := by
  obtain ⟨D,d,M,m,w⟩ := a
  refine ⟨_,pull P d,max M (M * stretch P^α),m.trans (le_max_left _ _),?_⟩
  filter_upwards [w] with n e
  exact ⟨fun _ b => (e.1 _ b).trans (le_max_left _ _),(osc_change P e.2).mono (le_max_right _ _)⟩

theorem Fades.transform (a : Fades l T f (change P z)) : Fades l T (fun n => f n ∘ change P) z := by
  obtain ⟨D,d,h⟩ := a
  exact ⟨_,pull P d,fun _ b => (h _ b).mono fun _ e _ m => e _ m⟩

theorem Decays.transform (a : Decays l T α f (change P z)) :
    Decays l T α (fun n => f n ∘ change P) z := by
  refine ⟨a.fade.transform P,fun ε v => ?_⟩
  have j := Real.rpow_pos_of_pos (positive P) α
  obtain ⟨D,d,h⟩ := a.flat _ (div_pos v j)
  refine ⟨_,pull P d,?_⟩
  filter_upwards [h] with n e
  simpa only [div_mul_cancel₀ _ j.ne'] using osc_change P e

theorem Admissible.transform (a : Admissible l T f (change P z)) :
    Admissible l T (fun n => f n ∘ change P) z := by
  filter_upwards [(joint_map P).eventually a] with w h
  exact ⟨h.1.comp (g:=P) P.contDiff.contDiffAt,
    Filter.Tendsto.comp h.2.1 (change_lim (g:=P) P.continuous.continuousAt),h.2.2⟩

theorem zero_transform (a : limit p f =ᶠ[𝓝[slab T] (change P z)] 0) :
    limit p (fun n => f n ∘ change P) =ᶠ[𝓝[slab T] z] 0 :=
  a.comp_tendsto (change_lim (g:=P) P.continuous.continuousAt)

end Ricci5.Cylinder
