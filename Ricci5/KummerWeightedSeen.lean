import Ricci5.KummerWeightedDetection

/-! # Checking blow-up models on a dense subset suffices, including near the bolt -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Weighted

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

variable {J S A : Type} {p : Ultrafilter I} {b : Bool}
open AtlasHeat

open Puncture Outer
variable [Kummer.FlatShape] {v : I → Sample J} {Q₀ : Coeff J} {U₀ : I → ℝ}

def seen (p : Ultrafilter I) (α : ℝ) (v : I → Sample J) :=
  {y ∈ slab 1 | ∀ j, Comparison p α (fun n => (v n).field j y)}

def Visible (p : Ultrafilter I) (α : ℝ) (v : I → Sample J) (b : Bool) :=
  ∀ x ∈ region b, closure (seen p α v) ∈ 𝓝[slab 1] x

theorem Visible.null [Fintype J] (k : Fraction α) (a : Visible p α v b)
    (h : Sample.Limits p α v b Q₀) : Sample.Null p v b := by
  intro x m j
  have l := ((h.bounds x m j).bound k).lower.value
  filter_upwards [a x m,l.around] with y u r
  have : (𝓝[seen p α v] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp u
  have w : ContinuousWithinAt (fieldLimit p (Sample.read v) j) (seen p α v) y :=
    ((r.drop k.pos k.lt.le).local_limit.cont k).mono (fun _ b => b.1)
  refine tendsto_nhds_unique w.tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z a
  exact ((a.2 j).tends k).limUnder_eq.symm

omit [Kummer.FlatShape] in
theorem Visible.of_interior (h : ∀ x ∈ region b, ∀ᶠ y in 𝓝[slab 1] x,
    y.1 ∈ Ioo 0 1 → ∀ j, Comparison p α (fun n => (v n).field j y)) :
    Visible p α v b := by
  intro x m
  filter_upwards [eventually_eventually_nhdsWithin.mpr (h x m),self_mem_nhdsWithin] with y w e
  let D := Ioo (0:ℝ) 1 ×ˢ (univ : Set E)
  have a : y ∈ closure D := by
    unfold D
    rw [closure_prod_eq,closure_Ioo zero_ne_one,closure_univ]
    exact ⟨e,mem_univ _⟩
  have t : D ⊆ slab 1 := fun _ j => Ioo_subset_Icc_self j.1
  have j : (𝓝[D] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp a
  have g : seen p α v ∈ 𝓝[D] y := by
    filter_upwards [nhdsWithin_mono y t w,self_mem_nhdsWithin] with z r l using ⟨t l,r l.1⟩
  exact mem_closure_iff_nhdsWithin_neBot.mpr
    (j.mono (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr g)))

end Ricci5.Weighted
