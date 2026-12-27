import Ricci5.KummerParametrixPrincipal

/-! # Global parabolic inverse including lower order finite rank projections -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Parametrix

open Kummer.AxisHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word}

variable {I : Type*} {f g l : I → Field} {A : (I → Field) → I → Field}

variable {P₁ P₂ : I → Tower} {R : (I → Tower) → I → Field}

variable {J : Type*} [Fintype J] {a : I → J → Term I T α}

theorem buffer [Finite I] (p : 0 < C) {F : I → ℝ} (l : ∀ i, F i < C) :
    ∃ ε ∈ Ioo 0 C, ∀ i, F i < C-ε := by
  have a : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < C :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p))
  have b : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ε < C-F i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr (l i)))
  obtain ⟨ε,x,y⟩ := (a.and b).exists
  exact ⟨ε,x,fun i => by linarith [y i]⟩

theorem nonlocal_system [Finite I] (k : Fraction α) (t : 0 ≤ T) (d : 0 < B)
    (s : T ≤ B^2) (h : Timeless a)
    (l : ∀ i, ∑ j, (a i j).principal < 1/(4*roughCost B α))
    (q : Lower T α R) : Solvable T α (matrix a + R) := by
  have p : 0 < roughCost B α := zero_lt_one.trans_le (roughCost_one d k)
  obtain ⟨ε,x,y⟩ := buffer (by positivity) l
  have v : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1 :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))
  obtain ⟨δ,g,b,m⟩ := (v.and ((q (2*ε) (mul_pos (by norm_num) x.1)).and (row_tend k y))).exists
  have r : Range T α δ B := ⟨k,t,d,s,g.1,g.2⟩
  obtain ⟨C,i,u⟩ := b r
  apply ((Coupling.localRows r h m (sub_nonneg.mpr x.2.le)).add u).solvable
  calc
    _ ≤ (2*(1/(4*roughCost B α)-ε)+2*ε)*roughCost B α := by gcongr
    _ = 1/2 := by field_simp; ring

end Ricci5.Parametrix
