import Ricci5.KummerOpticsEquation

/-! # Resolved observation equations for normalized sequences -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

open Kummer Kummer.Main Panel Reading CapLens ProductAtlas
open Stage (Scope Series)
open Kummer.CanonicalForm Kummer.CapMetric
open ALE (Spin)
variable [FlatShape] {L : Setup} {a : Stage L} {c : ℝ} {j : J} {n : ℕ}
    {U W : Tensor} {p : Ultrafilter ℕ} {B : ℕ → Stage L}
    {P : ∀ i, Probe (B i)} {C : ∀ i, Core (B i)}
    {A : ∀ i, RingAt (B i)} {e : 0 ≤ c+1}

abbrev GroupData (e : 0 ≤ c+1) (p : Ultrafilter ℕ) (n : ℕ) := Stage.Archive (CapLens.scope (L:=L) e) p n
abbrev Batch (e : 0 ≤ c+1) (p : Ultrafilter ℕ) (n : ℕ) := Series (CapLens.scope (L:=L) e) p n

instance : CoeOut (Batch (L:=L) e p n) (GroupData (L:=L) e p n) := ⟨Stage.Series.toArchive⟩

variable (w : GroupData (L:=L) e p n) (a₀ : ∀ i, RingAt (w.index i))

def sample (i : ℕ) := (chart c (a₀ i)).use (w.U i)
def load (V : ℕ → Tensor) (j : J) (i : ℕ) := forcing c (a₀ i) (V i) j

def pulse (i : ℕ) := (w.index i).pulse n (w.coeff i)
def feedback (i : ℕ) := CapWrite.reaction AxialFamily.fits (w.index i).path (w.index i).T (w.U i)
def rhs (i : ℕ) := w.F i + pulse w i + feedback w i

theorem read_eq (i : ℕ) :
    (CapLens.scope e (w.index i)).read ⟨w.index i,a₀ i⟩ = chart c (a₀ i) := by
  simp only [CapLens.scope,Reading.pull,Function.comp_apply,choose_at]
  rfl

theorem length_eq (i : ℕ) :
    (CapLens.scope e (w.index i)).length ⟨w.index i,a₀ i⟩ = radius (a₀ i) := by
  simp only [CapLens.scope,Reading.pull,Function.comp_apply,choose_at]
  rfl

theorem bound (i : ℕ) : (sample w a₀ i).Bound L.p.α 1 := by
  have h := w.estimate i ⟨w.index i,a₀ i⟩
  rw [read_eq] at h
  exact h

theorem smooth (i : ℕ) : (sample w a₀ i).SmoothOn := by
  have h := (CapLens.scope e (w.index i)).smooth _ (w.regular i) ⟨w.index i,a₀ i⟩
  rw [read_eq] at h
  exact h

theorem data (j : J) (i : ℕ) :
    Bdd (region (sample w a₀ i).initial) (load w a₀ w.F j i) (w.error i) ∧
    Osc (region (sample w a₀ i).initial) (load w a₀ w.F j i) L.p.α (w.error i) := by
  have h := w.rates i ⟨w.index i,a₀ i⟩ j
  unfold Scope.rescaled at h
  rw [read_eq,length_eq] at h
  exact h

theorem identity (w₁ : Batch (L:=L) e p n) (A₁ : ∀ i, RingAt (w₁.index i)) (i : ℕ) (m : z ∈ slab 1) (r : ‖z.2‖ ≤ 2) (j : J) :
    (sample w₁.toArchive A₁ i).law.act 1 (sample w₁.toArchive A₁ i).field j z =
      load w₁.toArchive A₁ (rhs w₁.toArchive) j i z :=
  equation (A₁ i) (w₁.reply i) m r c j

end Ricci5.Optics
