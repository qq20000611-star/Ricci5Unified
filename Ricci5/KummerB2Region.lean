import Ricci5.KummerB2Uniform

/-! # Relative parameters in fixed markings

All bounds use the same coordinate chart at the two endpoints.
The convention at a coincident pair is the zero difference quotient. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}

structure Region (Ω : Type*) (m : ℕ) where
  dom : Ω → Set (Param m)
  opens : ∀ w, IsOpen (dom w)
  convex : ∀ w, Convex ℝ (dom w)

namespace Region
variable (U : Region Ω m)
structure Pt where
  w : Ω
  p : Param m
  mem : p ∈ U.dom w

structure Edge where
  w : Ω
  p : Param m
  q : Param m
  hp : p ∈ U.dom w
  hq : q ∈ U.dom w

variable {U}
namespace Edge
variable (e : U.Edge)
def left : U.Pt := ⟨e.w,e.p,e.hp⟩
def right : U.Pt := ⟨e.w,e.q,e.hq⟩
def gap : ℝ := ‖e.q-e.p‖
def inc (i : Fin m) : ℝ := e.q i-e.p i
def dir (i : Fin m) := e.gap⁻¹*e.inc i

theorem gap_nn : 0 ≤ e.gap := norm_nonneg _
theorem inc_le (i) : |e.inc i| ≤ e.gap := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (e.q-e.p) i
theorem dir_le (i) : |e.dir i| ≤ 1 := by
  rw [dir,abs_mul,abs_of_nonneg (inv_nonneg.mpr e.gap_nn)]
  exact (mul_le_mul_of_nonneg_left (e.inc_le i) (inv_nonneg.mpr e.gap_nn)).trans
    (inv_mul_le_one_of_le₀ le_rfl e.gap_nn)
end Edge
end Region

abbrev Field (Ω : Type*) (m : ℕ) (ι : Type*) := Ω → Param m → ι → X → ℝ

variable (U : Region Ω m) (f : Field Ω m ι)
def sample (t : U.Pt × ι) := f t.1.w t.1.p t.2
def before (t : U.Edge × ι) := f t.1.w t.1.p t.2
def after (t : U.Edge × ι) := f t.1.w t.1.q t.2
def slope (t : U.Edge × ι) (x : X) := t.1.gap⁻¹*(after U f t x-before U f t x)
def tangent (F : Fin m → Field Ω m ι) (t : U.Edge × ι) (x : X) :=
  ∑ i, t.1.inc i * before U (F i) t x
def rem (F : Fin m → Field Ω m ι) (t : U.Edge × ι) (x : X) :=
  (t.1.gap⁻¹)^2*(after U f t x-before U f t x-tangent U F t x)

def da (i : Fin m) : Field Ω m ι :=
  fun w p j x => D (fun q => f w q j x) i p
def dx (i : IX) : Field Ω m ι :=
  fun w p j => D (f w p j) i
def spatial (l : List IX) : Field Ω m ι :=
  fun w p j => diff l (f w p j)
def param (l : List (Fin m)) : Field Ω m ι :=
  fun w p j x => diff l (fun q => f w q j x) p

def OnRegion (U : Region Ω m) (R : ℝ) (f g : Field Ω m ι) :=
  Agree R (sample U f) (sample U g)

def Spatial (U : Region Ω m) (R : ℝ) (f : Field Ω m ι) := Uniform R (sample U f)
def Slope (U : Region Ω m) (R : ℝ) (f : Field Ω m ι) := Uniform R (slope U f)
def Second (U : Region Ω m) (R : ℝ) (f : Field Ω m ι)
    (F : Fin m → Field Ω m ι) := Uniform R (rem U f F)

/-- Taylor control, including the Lipschitz bound for the top parameter
derivative, in every transverse seminorm. -/
structure Basic (U : Region Ω m) (R : ℝ) (f : Field Ω m ι) : Prop where
  values : Spatial U R f
  lipschitz : Slope U R f

def Good (U : Region Ω m) (R : ℝ) : ℕ → Field Ω m ι → Prop
  | 0, f => Basic U R f
  | n+1, f => Basic U R f ∧ Second U R f (da f) ∧ ∀ i, Good U R n (da f i)

def Mixed (U : Region Ω m) (R : ℝ) (f : Field Ω m ι) := ∀ n, Good U R n f

end Ricci5.Kummer.AxialGauge
