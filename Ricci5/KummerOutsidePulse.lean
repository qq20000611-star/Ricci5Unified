import Ricci5.KummerOutsideExtension
import Ricci5.KummerOutsideCutoff

/-! # Finite-dimensional physical control pulses and their parity -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Outside

open Kummer Kummer.AxisHeat
open Kummer.AxisHeat.ProductLattice (tail)
open ProductAtlas
open Kummer.CanonicalForm (C2)
variable [FlatShape] {x y v : E} {t r s a T : ℝ} {p : Torus} {b : Tip}

variable {A B : Site} {u w : E} {P : FiveManifold} {g : G} {U F : Tensor}
open BaseMetric (lateral height)

variable {R D : J → Field} {j : J} {z : Y}

open AtlasHeat Parametrix
open Outer (aligned angles drive pulse)
variable {α c : ℝ} {n : ℕ}

abbrev Modes (n : ℕ) := Weighted.Controls J n odd
def wave (a T : ℝ) (v : Modes n) (j : J) :=
  drive aligned T a (Weighted.parity_sq (odd j)) (v j)

def base (a T : ℝ) (v : Modes n) (j : J) :=
  pulse (T/4) (T/2) (wave a T v j)

def input (r a T : ℝ) (n : ℕ) : Modes n →ₗ[ℝ] J → Field where
  toFun v j z := gate r z.2 * base a T v j z
  map_add' v w := by
    funext j z
    simp only [base,pulse,wave,drive,Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' t v := by
    funext j z
    simp only [base,pulse,wave,drive,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

variable (r a T : ℝ) (v : Modes n)

theorem wave_spec (j : J) :
    Outer.Wave (Outer.periods angles) (wave a T v j) ∧ Outer.Symmetric (parity j) (wave a T v j) :=
  ⟨(Outer.drive_spec aligned T a _ (v j)).1,(Outer.drive_spec aligned T a _ (v j)).2.1⟩

theorem smooth_base (j : J) : ContDiff ℝ ∞ (base a T v j) :=
  Outer.pulse_smooth (wave_spec a T v j).1.smooth _ _

theorem periodic : Periodic (input r a T n v) := by
  constructor
  · intro j t x y l
    have e := (wave_spec a T v j).1.period (x-y) l (t,y)
    rw [add_sub_cancel] at e
    change gate r x * base a T v j (t,x) = gate r y * base a T v j (t,y)
    simp only [base,pulse,gate,invariant l,e]
  intro j
  obtain ⟨k,q⟩ := (wave_spec a T v j).2
  constructor
  · intro z
    have e := k z
    rw [invert_apply] at e ⊢
    change gate r (reflect z.2) * base a T v j (z.1,reflect z.2) = parity j * (gate r z.2 * base a T v j z)
    simp only [base,pulse,e,gate,even]; ring
  intro z
  change gate r (-z.2) * base a T v j (z.1,-z.2) = gate r z.2 * base a T v j z
  simp only [base,pulse,gate,opposite,q]

end Ricci5.Outside
