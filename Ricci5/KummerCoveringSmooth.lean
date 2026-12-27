import Ricci5.KummerCoveringPrice
import Ricci5.KummerPencilTransport
import Ricci5.KummerPencilParameter

/-! # Smooth scalar coefficients as functions of normalized data -/
set_option maxHeartbeats 280000
set_option synthInstance.maxSize 6000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Covering

open Kummer Kummer.CanonicalForm
open Kummer.Residual (Form Space Jet Sharp spatial Frame Pullback up Shift Change Dual christ)
open Canvas (Room frame)
open ALE (Spin)
open Pencil (Sheet Stroke Input data)
open Weld (State)
variable {σ s r t α β : ℝ} {v : Spin} {u w : Stroke}
    {F P : Spin × C2 → ℝ} {H K : Sheet C2}
    {x y : C2} {p q : Room} {h : Jet Room}
    {G N : State} {d e : Balance.Data Room ℝ} {c : Change Room}
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a : D} {Q : D → Input C2} {M : D → Form Room} {J : D → Sheet C2}
    {W : D → Spin × C2 → ℝ} {U : D → Stroke} {X : D → C2}

open Pencil (Positive)

def force (b : Shift C2 × Sharp Room) := b.1.sharp b.2

theorem force_smooth : ContDiff ℝ ∞ force :=
  Residual.smooth_Shift_sharp contDiff_fst contDiff_snd

def principal (Q : Input C2) (M : Form Room) := force (Q.shift,Q.inv (M,0,0))
def wind (Q : Input C2) (M : Form Room) :=
  up Q.motion - Epoch.velocity (Q.base,Q.shift,Q.ref,Q.inv (M,0,0))

theorem principal_eq (Q : Input C2) (M : Form Room) :
    (Weld.realize Q (M,0,0)).B = principal Q M := rfl

theorem wind_eq (Q : Input C2) (M : Form Room) :
    (Weld.realize Q (M,0,0)).speed = wind Q M := rfl

variable (g : ContDiffAt ℝ ∞ Q a) (k : Positive (Q a).base.val) (h₀ : M a = 0)
    (l₀ : ContDiffAt ℝ ∞ M a)
include g k h₀ l₀

theorem derive :
    ContDiffAt ℝ ∞ (fun z => (Q z).inv (M z,0,0)) a := by
  apply Input.smooth_inv (V:=fun z => (M z,0,0)) g (l₀.prodMk contDiffAt_const)
  rw [Jet.add_val,h₀]
  change Positive ((Q a).base.val + 0)
  rwa [add_zero]

theorem sharp_smooth :
    ContDiffAt ℝ ∞ (fun z => (Weld.realize (Q z) (M z,0,0)).B) a := by
  simp only [principal_eq,principal]
  have i : ContDiffAt ℝ ∞ (fun z => (Q z).shift) a := g.snd.snd.fst
  exact force_smooth.contDiffAt.comp a (f:=fun z => ((Q z).shift,(Q z).inv (M z,0,0)))
    (i.prodMk (derive g k h₀ l₀))

theorem speed_smooth :
    ContDiffAt ℝ ∞ (fun z => (Weld.realize (Q z) (M z,0,0)).speed) a := by
  simp only [wind_eq,wind]
  have j : ContDiffAt ℝ ∞ (fun z => ((Q z).base,(Q z).shift,(Q z).ref,(Q z).inv (M z,0,0))) a :=
    g.fst.prodMk (g.snd.snd.fst.prodMk
    ((Input.smooth_ref g k).prodMk (derive g k h₀ l₀)))
  have i : ContDiffAt ℝ ∞ (fun z => (Q z).motion) a := g.snd.snd.snd.snd.snd.fst
  have b : ContDiffAt ℝ ∞ (fun z => up (Q z).motion) a :=
    (up (X:=C2)).contDiff.contDiffAt.comp a i
  exact b.sub (Epoch.velocity_smooth.contDiffAt.comp a j)

end Ricci5.Covering
