import Ricci5.KummerCascadeProjection

/-! # Periodicity and evenness of the coupled source on the open phase domain -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Cascade

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.AxisHeat ProductAtlas AtlasHeat
open Parametrix Upgrade Cylinder
open ALE (Spin)
open AxialFamily (patch fits)
open Panel (Stage)
open Outside (duration)
open Kummer.Residual (Jet Sharp Form)
open Spatial (unit)
variable {I : Type*} {d : Filter I} {p : Ultrafilter I} {z : Y} {x : E}
    {T S t c M l : ℝ} {R : J → Field} {D : I → J → Field}
    {L : Setup} [FlatShape] {U V F : Tensor} {v : I → Tensor} {j : J}
    {a : Stage L} {P : FiveManifold} {A : Site} {y : Circle}
    {X : Setup.Triple} {Z : I → Setup.Triple} {w : Spin} {W : I → Spin}
open WaveFront (left right Matches late)
open MomentFlow (raw feedback Along)
open Convey (Expanded)
open Pond (states Prepared)

variable {B δ s C : ℝ} {n : ℕ} {e : 0 ≤ c+1}
open Kummer.Terminal
variable {N : Box L c l M B → Tensor} {j₀ : Box L c l M B} {u : Point} {b : Tip}

theorem Source.parity (d : Source L c l M B N) (q : Prepared L l) (r : B ≤ L.width)
    (j : Box L c l M B) (i : Fin 3) : L.Symmetric (force N j i) := by
  have z := j.property.2
  constructor
  · intro t k y
    have m : t ∈ Icc L.slab.t₀ L.slab.T := ⟨k.1,k.2.le⟩
    have a := Setup.periodic_field z l i .t t m y
    have b := Setup.periodic_field z l i .zz t m y
    have e : Circle.exp (y+2*Real.pi) = Circle.exp y := Circle.exp_eq_exp.mpr ⟨1,by simp⟩
    simp only [force,project,Assembly.diffusion,Terminal.heat,phase,Pi.zero_apply,zero_mul,
      sub_zero,e,a,b]
  intro u k
  have g := (Setup.regular z l i).forward.deriv
  have h := Setup.even_field z l i
  have a := g.parity h .t (Setup.mem k)
  have b := g.parity h .zz (Setup.mem k)
  have e := reflect q (ball r j) (Pond.symm j.property.1) (d.symmetric j)
    (start k) (Circle.exp u.2)
  simp only [force,project,Assembly.diffusion,Terminal.heat,phase,Pi.zero_apply,zero_mul,
    sub_zero,a,b,Terminal.sign,one_mul]
  simp only [Terminal.flip,Circle.exp_neg,phase,state] at e ⊢
  rw [e]

end Ricci5.Cascade
