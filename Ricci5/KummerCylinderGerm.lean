import Ricci5.KummerCylinderTower

/-! # Two distinct kinds of smallness near a marked point of the time slab -/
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

def UniformlyZero (l : Filter I) (f : I → Field) (D : Set Y) :=
  ∀ ε > 0, ∀ᶠ n in l, Bdd D (f n) ε

def Fades (l : Filter I) (T : ℝ) (f : I → Field) (z : Y) :=
  ∃ D ∈ 𝓝[slab T] z, UniformlyZero l f D

def Controlled (l : Filter I) (T α : ℝ) (f : I → Field) (z : Y) :=
  ∃ D ∈ 𝓝[slab T] z, ∃ M : ℝ, 0 ≤ M ∧
    ∀ᶠ n in l, Bdd D (f n) M ∧ Osc D (f n) α M

def Flat (l : Filter I) (T α : ℝ) (f : I → Field) (z : Y) :=
  ∀ ε > 0, ∃ D ∈ 𝓝[slab T] z, ∀ᶠ n in l, Osc D (f n) α ε

structure Decays (l : Filter I) (T α : ℝ) (f : I → Field) (z : Y) : Prop where
  fade : Fades l T f z
  flat : Flat l T α f z

theorem UniformlyZero.restrict (p : UniformlyZero l f D) {U : Set Y} (h : U ⊆ D) :
    UniformlyZero l f U :=
  fun _ v => (p _ v).mono fun _ q => q.restrict h

theorem Decays.bound (p : Decays l T α f z) (h : 0 < ε) :
    ∃ D ∈ 𝓝[slab T] z, ∀ᶠ n in l, Bdd D (f n) ε ∧ Osc D (f n) α ε := by
  obtain ⟨D,d,u⟩ := p.fade
  obtain ⟨S,s,v⟩ := p.flat _ h
  exact ⟨_,inter_mem d s,((u _ h).and v).mono fun _ e =>
    ⟨e.1.restrict inter_subset_left,e.2.restrict inter_subset_right⟩⟩

theorem Decays.controlled (p : Decays l T α f z) : Controlled l T α f z := by
  obtain ⟨D,d,h⟩ := p.bound one_pos
  exact ⟨_,d,_,zero_le_one,h⟩

theorem constant (l : Filter I) (h : Local T α F z) :
    Controlled l T α (fun _ => F) z := by
  obtain ⟨D,d,M,m,b,u⟩ := h
  exact ⟨D,d,M,m,Eventually.of_forall fun _ => ⟨b,u⟩⟩

theorem Decays.zero : Decays l T α (fun _ => 0) z := by
  refine ⟨⟨_,univ_mem,fun _ e => Eventually.of_forall fun _ _ _ => ?_⟩,
    fun _ e => ⟨_,univ_mem,Eventually.of_forall fun _ _ _ _ _ _ _ _ => ?_⟩⟩
  · simpa using e.le
  simp only [Pi.zero_apply,sub_zero,abs_zero]
  positivity

end Ricci5.Cylinder
