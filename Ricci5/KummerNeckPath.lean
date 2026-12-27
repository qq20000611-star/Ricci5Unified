import Ricci5.KummerAgesChart

/-! # Parameters for the neck between the bolt scale and the slow scale -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Neck

open Kummer Kummer.AxisHeat Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas Parametrix AtlasHeat Upgrade Cylinder Optics
open Reading Panel CapLens
open ALE (Spin)
open Outside (ρ component project duration)
open Outer (gauge off physical)
open Microscope (atTime angle Focus Grid)
open Panel.Stage.Series (Scene)
open AxialFamily (patch fits)
open Lens (zoom inspect inspectAll)
variable {z y : Y} {x : E} {t r s d T M α κ : ℝ} {j : J} {i : Ix}
    {F : Field} {U : J → Field}
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Batch (L:=L) e p n} {a : Stage L}
    {σ δ θ g R : ℕ → ℝ} {X : ℕ → E} {q : C2} {b : Bool}
open Microscope (actual sample Turning Wide)
open BaseMetric (lateral height)
variable {V : Spin} {η : ℝ} {A : ℕ → Stage L} {F₀ : ∀ i, Focus (A i)}
    {τ : ℕ → ℝ}
def center (F₀ : ∀ i, Focus (A i)) (i : ℕ) := axisPt (F₀ i).u
def coeff (c : ℝ) (δ : ℕ → ℝ) (F₀ : ∀ i, Focus (A i)) (i : ℕ) :=
  δ i / (F₀ i).size^(c+1)
def data (w : Batch (L:=L) e p n) (σ δ : ℕ → ℝ) (f : ∀ i, Focus (w.index i)) :=
  Survey.value w σ δ (coeff c δ f) (center f)

structure Stretch (w : Batch (L:=L) e p n) (σ δ : ℕ → ℝ)
    (f : ∀ i, Focus (w.index i)) (b : Bool) (T t : ℝ) : Prop where
  age : Ages.Interval p (time w.toArchive) (fun i => (f i).t) σ δ b T t
  small : Tendsto δ p (𝓝 0)
  slow : Tendsto (fun i => δ i/(f i).size) p (𝓝 0)
  inner : Tendsto (fun i => (f i).mass/δ i) p (𝓝 0)

theorem thin (w : Batch (L:=L) e p n) {C : ℝ} (h : 0 < C) :
    ∀ᶠ i in p, ∀ f : Focus (w.index i), C*f.mass ≤ f.extent := by
  have d := ((L.price_zero (d:=1/2) (by norm_num) 1).comp w.small).const_mul 2
  rw [mul_zero] at d
  filter_upwards [d.eventually (ge_mem_nhds (one_div_pos.mpr h))] with i a f
  have k := (div_le_iff₀ f.long).mp (f.root_bound.trans a)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ h,mul_comm] at k
  exact (mul_le_mul_of_nonneg_left f.mass_root h.le).trans k

end Ricci5.Neck
