import Ricci5.KummerParametrixKernel

/-! # Lossless principal threshold for arbitrarily large lower order integral terms -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {φ ψ : Ω → I → Field}

def Lower (T α : ℝ) (R : (I → Tower) → I → Field) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {B}, Range T α δ B →
    ∃ C, C ≤ ε ∧ Coupling T α δ B C R

theorem Lower.add {S : (I → Tower) → I → Field}
    (h : Lower T α R) (k : Lower T α S) : Lower T α (R+S) := by
  intro ε p
  filter_upwards [h (ε/2) (by positivity),k (ε/2) (by positivity)] with δ a b
  intro B r
  obtain ⟨C,d,e⟩ := a r
  obtain ⟨D,l,m⟩ := b r
  exact ⟨C+D,by linarith,e.add m⟩

variable {J : Type*} [Fintype J] {a : I → J → Term I T α}

theorem row_tend [Finite I] (k : Fraction α) (l : ∀ i, ∑ j, (a i j).principal < C) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ∑ j, (a i j).price δ ≤ C :=
  eventually_all.mpr fun i => (tendsto_finsetSum _ (fun j _ => (a i j).price_lim k)).eventually
    (ge_mem_nhds (l i))

theorem Kernel.lower [Finite I] (q : Kernel Ω I J T α)
    (μ : Measure Ω) [IsFiniteMeasure μ] (k : Fraction α)
    (l : ∀ i j, degree (q.model i j).word < 2) :
    Lower T α (q.integrate μ) := by
  intro ε e
  let C := ε / (2*(μ.real univ + 1))
  have p : 0 < C := by unfold C; positivity
  have w (i) : ∑ j, (q.model i j).principal < C := by
    simpa [Term.principal,fun j => (l i j).ne] using p
  filter_upwards [row_tend k w] with δ a
  intro B r
  refine ⟨_,?_,q.coupling μ r a p.le⟩
  calc
    _ ≤ 2*C*(μ.real univ+1) := by gcongr; linarith
    _ = ε := by unfold C; field_simp

theorem lower_matrix [Finite I] (k : Fraction α) (s : Timeless a)
    (l : ∀ i j, degree (a i j).word < 2) :
    Lower T α (matrix a) := by
  intro ε e
  have w (i) : ∑ j, (a i j).principal < ε/2 := by
    simpa [Term.principal,fun j => (l i j).ne] using half_pos e
  filter_upwards [row_tend k w] with δ a
  exact fun {_} r => ⟨_,by linarith,Coupling.localRows r s a (by positivity)⟩

end Ricci5.Parametrix
