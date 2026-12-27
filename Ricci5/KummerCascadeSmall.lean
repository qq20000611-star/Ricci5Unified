import Ricci5.KummerCascadeFixed

/-! # Open time solution from the two uniform small-scale estimates -/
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

abbrev Universe (L : Setup) (c l M : ℝ) := Box L c l M L.width

def Admissible (L : Setup) (e : 0 ≤ c+1) (M : ℝ → ℝ)
    (R : ∀ l : ℝ, Universe L c l (M l) → Tensor) :=
  ∀ δ > (0:ℝ), ∃ s C, 0 < s ∧ 0 ≤ C ∧ ∀ᶠ l in 𝓝[>] (0:ℝ),
    Estimate L e l (M l) L.width s δ C (R l)

theorem eventual (k : (n:ℝ) < c) (b : c < n+1) {M : ℝ → ℝ}
    (z : ∀ᶠ l in 𝓝[>] 0, 0 < M l)
    {R : ∀ l : ℝ, Universe L c l (M l) → Tensor} (h : Admissible L e M R) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∃ j : Universe L c l (M l),
      Equation L l (phase j) (state j) (R l j) ∧
      L.PhaseEquation l (phase j) (phase j) 0 (L.completeForce (force (R l) j)) := by
  obtain ⟨ε,f⟩ := L.admits L.width_pos
  obtain ⟨s,δ,p,g,w⟩ := Convey.inverse (L:=L) e k b
  obtain ⟨r,C,v,u,j⟩ := h δ g
  let S := min s r
  have i : Convey.Inverse L n e S δ :=
    fun a d => w a (d.trans (min_le_left _ _))
  filter_upwards [Pond.prepared L,z,j,L.forcing u f.pos,
    Ioo_mem_nhdsGT (lt_min p v)] with l q a d x y
  have m : Estimate L e l (M l) L.width S δ C (R l) :=
    ⟨d.toSource,fun j a t g b => d.weighted j a t g (b.trans (min_le_right _ _)),d.cap⟩
  exact fixed f ⟨L.width_pos,le_rfl⟩ q i y.2 a m x.2

end Ricci5.Cascade
