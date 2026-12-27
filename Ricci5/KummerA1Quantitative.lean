import Ricci5.KummerA1ChartBounds

/-! # Existence of uniform equivariant coordinates up to every terminal slab -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisChart
open AxisHeat

open scoped Matrix
variable {S T R L r U a : ℝ} {G H : MF Ix} {A P M Q : MF N} {F Z : Scalar}
  {i j l : N} {z y : Y} {k : ℕ} {D D' : Set Y} {φ ψ : Position} {d : Dir}
variable {W B : VF Ix} {b c : Ix}


structure Quantitative (S T R U L r a : ℝ) (G : MF Ix) (Z : Scalar) (A : MF N)
    (φ : Position) : Prop extends RegularChart U T R L a G Z A φ where
  positive : 0 < r
  smaller : r ≤ L
  interior : terminal S T r ⊆ cyl U T L
  boxes : ∀ z ∈ terminal S T r, 0 < rad z → Good (cyl U T L) z
  anchored : ∀ z ∈ cyl U T L, φ (center z) = 0
  distances : ∃ C, BiLip (cyl U T L) φ C
  diffeo : Diffeo (cyl U T L) φ
  flatAxis : AxisFlat (cyl U T L) (pulled G φ)
  velocity : Velocity (cyl U T L) φ (gauge φ)
  estimates : ChartBounds (cyl U T L) a G Z A φ

def AxisCharts (S T R a : ℝ) (G : MF Ix) :=
  ∀ τ ∈ Ioo S T, ∃ U ∈ Ioo S τ, ∃ L r Z A φ, Quantitative τ T R U L r a G Z A φ

theorem Invariant.coordinates (p : Fraction a) (v : 0 < R)
    (g : Invariant (cyl S T R) a 3 G) : AxisCharts S T R a G := by
  intro τ e
  obtain ⟨u,k,j⟩ := exists_between e.1
  obtain ⟨M,t,_,Z,A,φ,h⟩ := regular_chart p v k g
  obtain ⟨L,l,b,C,c⟩ := h.bilip p t
  obtain ⟨r,d,m,x,y⟩ := room_exists j l
  have a' := h.restrict b
  refine ⟨u,⟨k,j⟩,L,r,Z,A,φ,a',d,x,fun z w => m.covers d w (back_self z),
    fun z w s => ⟨s,?_,m.covers d w⟩,fun _ w => a'.origin w,⟨C,c⟩,
    a'.diffeo c,a'.flat p,a'.velocity,a'.bounds p⟩
  exact (rad_le z).trans ((terminal_mem.mp w).2.2.trans y)

theorem a1_charts (p : Fraction a) (v : 0 < R)
    (s : SM (cyl S T R) G) (b : Sym (cyl S T R) G) (l : Elliptic (cyl S T R) G)
    (i : Isometric (cyl S T R) G)
    (m : ∃ C, ∀ i j, Whole (cyl S T R) (jet (G i j)) 3 a C) :
    AxisCharts S T R a G := by
  obtain ⟨C,h⟩ := m
  exact Invariant.coordinates p v
    ⟨⟨fun i j => reg_of_norm p (s i j) (h i j),b,l⟩,i⟩

end Ricci5.Kummer.AxisChart
