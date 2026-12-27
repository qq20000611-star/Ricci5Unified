import Ricci5.KummerHeartSmooth

/-! # A homogeneous ancient tensor in each of the two affine charts -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Heart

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
open Rescaling (Anchor Profile mass clock)
open CapScale (dilate)
open Microscope (phase)
variable {f : ∀ i, Focus (w.index i)} {i₀ : Tip} {d₀ : Bool} {v : Spin}

def extend (b : Bool) (F : Field) := if b then past F else F

def ancient (w : Batch (L:=L) e p n) (σ : ℕ → ℝ) (f : ∀ i, Focus (w.index i))
    (b : Bool) (i₀ : Tip) (d₀ : Bool) (j : J) :=
  extend b (solution w σ f i₀ d₀ j)

namespace Run
variable (k : Run w σ f v b T t)
include k

theorem vanish_rate (h : b = true) (i₀ : Tip) (d₀ : Bool) (j : J) (x : E) :
    rate 1 (solution w σ f i₀ d₀ j) (0,x) = 0 :=
  initial_rate (solution w σ f i₀ d₀) L.p.holder (k.age.above h) (k.second h x i₀ d₀)
    (k.trace h i₀ d₀) (v:=v) (fun u m => k.equation (z:=(u,x)) ⟨m.2,fun _ => m.1⟩ _ _ _)

theorem smooth (a : z.1 < T) (i₀ : Tip) (d₀ : Bool) (j : J) :
    Puncture.Regular (ancient w σ f b i₀ d₀ j) z := by
  cases b
  · exact k.regular ⟨a,by simp⟩ _ _ _
  rcases lt_trichotomy z.1 0 with h|h|h
  · exact negative h
  · rw [show z = (0,z.2) from Prod.ext h rfl]
    exact middle L.p.holder (fun x => k.second rfl x i₀ d₀ j)
      (k.trace rfl i₀ d₀ j) (k.vanish_rate rfl i₀ d₀ j) z.2
  exact past_reg h (k.regular ⟨a,fun _ => h⟩ _ _ _)

theorem law (a : z.1 < T) (i₀ : Tip) (d₀ : Bool) (j : J) :
    Horizon.eval (state v z) (ancient w σ f b i₀ d₀) j z = 0 := by
  cases b
  · exact k.equation ⟨a,by simp⟩ _ _ _
  change Horizon.eval _ (fun j => past (solution w σ f i₀ d₀ j)) _ _ = _
  rcases lt_trichotomy z.1 0 with h|h|h
  · simp only [Horizon.eval,Coeff.contract,past_ds,tempo_congr (past_before h)]
    simp [Puncture.tempo,past,h.not_ge]
  · have q := k.vanish_rate rfl i₀ d₀ j z.2
    have l := (k.second rfl z.2 i₀ d₀ j).smooth.self_of_nhdsWithin (by norm_num [slab])
    have u : Puncture.tempo (past (solution w σ f i₀ d₀ j)) (0,z.2) = 0 :=
      (join l (k.trace rfl _ _ j z.2) q).deriv
    have m (j : J) (x : E) : past (solution w σ f i₀ d₀ j) (0,x) = 0 := by
      simp [past,k.trace rfl]
    rw [show z = (0,z.2) from Prod.ext h rfl]
    simp [Horizon.eval,Coeff.contract,u,m,ds_zero (m _),ds_zero (ds_zero (m _) _)]
  simpa only [Horizon.eval,Coeff.contract,past_ds,tempo_congr (past_after h),past,ite_eq_left h.le]
    using k.equation ⟨a,fun _ => h⟩ i₀ d₀ j

end Run

end Ricci5.Heart
