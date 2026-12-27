import Ricci5.KummerB2Normal
import Ricci5.KummerB2Joint

/-! # Interchanging time and space derivatives on an open smooth germ -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

namespace Local
open Schauder.SecondOrder.Change
open OrthogonalSlice (fibreRicci lieMetric)
local notation "Γ" => christoffel
variable {g h T : X → Mx} {x q : X} {F : X → X}

abbrev TX := ℝ × X

def Smooth (f : ℝ → X → ℝ) (z : TX) :=
  ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (fun u : TX => f u.1 u.2) y

def dot (f : ℝ → X → ℝ) (t : ℝ) (x : X) := deriv (fun r => f r x) t
def space (f : ℝ → X → ℝ) (i : IX) (t : ℝ) (x : X) := D (f t) i x

namespace Smooth
variable {f : ℝ → X → ℝ} {z : TX} {t : ℝ}

theorem near (a : Smooth f z) : ∀ᶠ y in 𝓝 z, Smooth f y :=
  eventually_eventually_nhds.mpr a

theorem at_point (a : Smooth f z) :
    ContDiffAt ℝ ∞ (fun u : TX => f u.1 u.2) z := Filter.Eventually.self_of_nhds a

theorem time (a : Smooth f (t,x)) : ContDiffAt ℝ ∞ (fun r => f r x) t :=
  a.at_point.comp t (contDiffAt_id.prodMk (contDiffAt_const (c:=x)))

theorem fixed (a : Smooth f (t,x)) : ContDiffAt ℝ ∞ (f t) x :=
  a.at_point.comp x ((contDiffAt_const (c:=t)).prodMk contDiffAt_id)

theorem has (a : Smooth f (t,x)) : HasDerivAt (fun r => f r x) (dot f t x) t :=
  (a.time.differentiableAt (by simp)).hasDerivAt

theorem along_t (a : Smooth f z) :
    dot f z.1 z.2 = dirD (fun u : TX => f u.1 u.2) (1,0) z := by
  have d := (a.at_point.differentiableAt (by simp)).hasFDerivAt
  have e := d.comp z.1 ((hasFDerivAt_id (𝕜:=ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1))
  exact e.hasDerivAt.deriv

theorem along_x (a : Smooth f z) (i : IX) :
    space f i z.1 z.2 = dirD (fun u : TX => f u.1 u.2) (0,Pi.single i 1) z := by
  have d := (a.at_point.differentiableAt (by simp)).hasFDerivAt
  have e := d.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id (𝕜:=ℝ) z.2))
  exact congrArg (fun L : X →L[ℝ] ℝ => L (Pi.single i 1)) e.fderiv

theorem temporal (a : Smooth f z) : Smooth (dot f) z := by
  filter_upwards [a.near] with y b
  exact (((b.at_point.fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiffAt_const (c:=((1:ℝ),(0:X)))))).congr_of_eventuallyEq
      (b.near.mono fun _ k => k.along_t)

theorem spatial (a : Smooth f z) (i : IX) : Smooth (space f i) z := by
  filter_upwards [a.near] with y b
  exact (((b.at_point.fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiffAt_const (c:=((0:ℝ),(Pi.single i (1:ℝ) : X)))))).congr_of_eventuallyEq
      (b.near.mono fun _ k => k.along_x i)

theorem commute (a : Smooth f (t,x)) (i) :
    dot (space f i) t x = D (dot f t) i x := by
  have eq : (fun u : TX => space f i u.1 u.2) =ᶠ[𝓝 (t,x)]
      dirD (fun u : TX => f u.1 u.2) (0,Pi.single i 1) :=
    a.near.mono fun _ k => k.along_x i
  have et : (fun u : TX => dot f u.1 u.2) =ᶠ[𝓝 (t,x)]
      dirD (fun u : TX => f u.1 u.2) (1,0) :=
    a.near.mono fun _ k => k.along_t
  refine (a.spatial i).along_t.trans (Eq.trans ?_ (a.temporal.along_x i).symm)
  have e := dir_commute a.at_point ((0:ℝ),Pi.single i (1:ℝ)) (1,0)
  simp only [dirD] at e ⊢
  rw [eq.fderiv_eq,et.fderiv_eq]
  exact e

theorem has_space {v : X → ℝ} (a : Smooth f (t,x))
    (b : ∀ᶠ y in 𝓝 x, HasDerivAt (fun r => f r y) (v y) t) (i) :
    HasDerivAt (fun r => space f i r x) (D v i x) t := by
  have e : dot f t =ᶠ[𝓝 x] v := b.mono fun _ k => k.deriv
  rw [← partial_germ_eq e,← a.commute]
  exact (a.spatial i).has
end Smooth

end Local
end Ricci5.Kummer.AxialGauge
