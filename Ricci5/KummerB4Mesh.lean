import Ricci5.KummerB4Cover
import Ricci5.KummerB4Errors

/-! # Physical scaled norms on arbitrary near and diagonal pairs -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {I J K M : Type*} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι] {a : Frame X ι} {z : J → Zone}

structure Mesh (I J : Type*) where
  d : Grid I
  point : Points I → J
  p : I → Scale

namespace Mesh
variable {g : Mesh I J} {D : ℝ}
variable (g : Mesh I J)
def restrict (B : I → Prop) : Mesh {i // B i} J :=
  ⟨g.d.restrict B,g.point ∘ subPair B,g.p ∘ Subtype.val⟩

def Bound {E : Type*} [NormedAddCommGroup E] (W : Scale → ℝ) (F : J → E) :=
  H g.d (W ∘ g.p) (F ∘ g.point)

def read {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (R : J → Form V)
    (x y : V) (i : Points I) := (g.p i.1).s^2*R (g.point i) x y

def Medium (D : ℝ) := 0 ≤ D ∧ ∀ i, (g.p i).gain ≤ D
def cost (D : ℝ) (p : Scale) := D*(1+p.ε)
def inner (D : ℝ) (p : Scale) := cost D p * p.source
def outer (D α β : ℝ) (p : Scale) := cost D p * p.tail α β

variable {g} {E : Type*} [NormedAddCommGroup E] {W : Scale → ℝ} {F : J → E}
theorem Medium.piece (h : g.Medium D) (B : I → Prop) : (g.restrict B).Medium D :=
  ⟨h.1, fun i => h.2 i.val⟩

theorem Medium.bound (h : g.Medium D) (i : I) : (g.p i).gain ≤ cost D (g.p i) :=
  (h.2 i).trans (le_mul_of_one_le_right h.1 (le_add_of_nonneg_right (g.p i).nn))

theorem merge [Fintype M] (B : M → I → Prop) (e : ∀ i, ∃ j, B j i)
    (h : ∀ j, (g.restrict (B j)).Bound W F) : g.Bound W F :=
  H.cover B e h

theorem vanish (u : ∀ i, 0 ≤ W (g.p i)) (e : ∀ i, F (g.point i) = 0) :
    g.Bound W F :=
  (H.zero (w:=W ∘ g.p) g.d u).congr fun i => (e i).symm

theorem read_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (a : Frame V ι) {R : J → Form V}
    (f : ∀ x y, H g.d (fun i => (g.p i).s^2 * W (g.p i)) (g.read R x y)) :
    g.Bound W R := by
  apply H.tensor a
  intro x y
  exact H.remove_scale (u:=fun i => (g.p i).s^2) (f x y) (fun i => sq_pos_of_pos (g.p i).s0)
end Mesh

end Ricci5.Kummer.Residual
