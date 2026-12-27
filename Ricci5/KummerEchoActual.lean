import Ricci5.KummerEchoSecond

/-! # Identification of area rates for a truncated circle-valued family -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Echo

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics Rescaling
open Reading Panel CapLens
open ALE (Spin)
open PeriodFrame (magnitude)
open Microscope (angle atTime Grid Focus)
open AxialFamily (patch fits)
open Tracking (Track)
variable [FlatShape] {L : Setup} {n : ℕ} {p : Ultrafilter ℕ} {c : ℝ} {e : 0 ≤ c+1}
    {σ θ δ g R : ℕ → ℝ} {z y : Y} {T r t u α : ℝ} {b : Bool} {i : ℕ} {j : J}
    {v : Spin} {i₀ : Tip} {d₀ : Bool}
variable {w : GroupData (L:=L) e p n}
variable (m : Anchor w T σ δ θ g z r)

open Kummer.Terminal
open Microscope (HasOrder)
variable {P Q : ℝ → Spin} {D : Set ℝ} {u₀ u₁ u₂ : Spin} {a : Stage L}

def bt (a : Stage L) (t u : ℝ) :=
  derivWithin (fun s => CapRead.area a.path s u) (Icc 0 a.T) t
def bz (a : Stage L) (t u : ℝ) := deriv (CapRead.area a.path t) u
def bzz (a : Stage L) (t u : ℝ) := deriv (deriv (CapRead.area a.path t)) u

theorem time (h : t ∈ Icc 0 a.T) (u : ℝ) :
    CapRead.area a.path t u * bt a t u =
      dot (a.path t (Circle.exp u)) (phaseJet a t u .t) := by
  let P := fun s => a.path s (Circle.exp u)
  have d : HasDerivWithinAt P (phaseJet a t u .t) (Icc 0 a.T) t := by
    apply hasDerivWithinAt_pi.mpr
    intro j
    have k := AxialFamily.time a.cut (Setup.field_regular a.phase j).1 (z:=(t,flat (0,u))) h
    change HasDerivWithinAt (fun r => L.field a.l a.H j .v
      (AxialFamily.stamp L.slab a.T r,u)) (L.field a.l a.H j .t
      (AxialFamily.stamp L.slab a.T t,u)) _ _ at k
    rw [AxialFamily.stamp_on _ h] at k
    change HasDerivWithinAt (fun r => AxialFamily.family L a.T a.l a.H r (Circle.exp u) j) _ _ _
    simp only [AxialFamily.at_angle a.cut a.phase]
    exact k
  exact area_d d (a.valid.ready.band t (Circle.exp u)).1 (uniqueDiffOn_Icc a.cut.pos t h)

theorem space (h : t ∈ Icc 0 a.T) (u : ℝ) :
    CapRead.area a.path t u * bz a t u =
      dot (a.path t (Circle.exp u)) (phaseJet a t u .z) ∧
    CapRead.area a.path t u * bzz a t u =
      dot (phaseJet a t u .z) (phaseJet a t u .z) +
      dot (a.path t (Circle.exp u)) (phaseJet a t u .zz) - (bz a t u)^2 := by
  let P := fun r => a.path t (Circle.exp r)
  have l : (L.b+t,u) ∈ L.domain := Reading.clock ⟨h.1,h.2.trans_lt a.bound⟩ _
  have f : P = L.around a.l a.H (L.b+t,u) := by
    funext r
    unfold P Stage.path
    rw [AxialFamily.at_angle a.cut a.phase,AxialFamily.stamp_on _ h]
    rfl
  have d (r : ℝ) : HasDerivAt P (phaseJet a t r .z) r := f.symm ▸ Setup.around_d l a.phase r
  have k (r : ℝ) : ALE.regular (P r) := (a.valid.ready.band _ _).1
  refine ⟨area_deriv (d u) (k u),area_second (Q:=fun r => phaseJet a t r .z)
    d ?_ k (f.symm ▸ Setup.around_C2 l a.phase)⟩
  exact hasDerivAt_pi.mpr fun j => (Setup.field_regular a.phase j).1.second _ (Setup.mem l) u

end Ricci5.Echo
