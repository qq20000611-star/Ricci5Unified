import Ricci5.KummerOpticsBatch

/-! # Quantitative chart records without a projected equation -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Meter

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

structure Record (B : ℕ → Stage L) (e : 0 ≤ c+1) (p : Ultrafilter ℕ) (V : ℕ → Tensor) where
  F : ℕ → Tensor
  error : ℕ → ℝ
  decay : Tendsto error p (𝓝 0)
  nn : ∀ j, 0 ≤ error j
  rates : ∀ j, (CapLens.scope e (B j)).measures (F j) (error j)
  present : ∀ᶠ i in p, 0 < error i ∧ V i = error i • F i

variable {V : ℕ → Tensor}

def archive (w : Optics.GroupData (L:=L) e p n) (q : Record w.index e p V) :
    Optics.GroupData (L:=L) e p n :=
  { w with
    F := q.F
    error := q.error
    decay := q.decay
    nn := q.nn
    rates := q.rates }

theorem record {κ : ℕ → ℝ} (d : Tendsto κ p (𝓝 0))
    (h : ∀ᶠ i in p, 0 < κ i ∧
      (CapLens.scope e (B i)).measures ((κ i)⁻¹ • V i) (κ i)) :
    Nonempty (Record B e p V) := by
  classical
  let S (i : ℕ) := 0 < κ i ∧ (CapLens.scope e (B i)).measures ((κ i)⁻¹ • V i) (κ i)
  refine ⟨⟨fun i => if S i then (κ i)⁻¹ • V i else 0,fun i => if S i then κ i else 0,
    d.congr' (h.mono fun i b => (ite_eq_left (show S i from b)).symm),?_,?_,?_⟩⟩
  · intro i
    split
    next b => exact b.1.le
    exact le_rfl
  · intro i
    by_cases b : S i
    · rw [ite_eq_left b,ite_eq_left b]
      exact b.2
    rw [ite_eq_right b,ite_eq_right b]
    exact (Stage.Scope.trivial _).2
  filter_upwards [h] with i b
  have v : S i := b
  simp only [ite_eq_left v,smul_inv_smul₀ b.1.ne']
  exact ⟨b.1,trivial⟩

end Ricci5.Meter
