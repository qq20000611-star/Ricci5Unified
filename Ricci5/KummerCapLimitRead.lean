import Ricci5.KummerAxialRateUniform

/-! # Limit tensors in affine bolt coordinates -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.CapLimit

open Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open ProductAtlas AtlasHeat Parametrix
open BaseMetric (lateral height stack)
open AxialRate (velocity accel first)
open Reframe (lift)
variable {U : Bool → J → Field} {F : J → Field} {x : E} {z : Y} {p₁ q : C2}
    {t r s u T M : ℝ} {V : ALE.Spin} {j : J} {d : Bool}

open Kummer.Main Heart Microscope
variable [FlatShape] {L : Setup} {c : ℝ} {p : Ultrafilter ℕ} {n : ℕ} {e : 0 ≤ c+1}
    {w : Optics.Batch (L:=L) e p n} {σ : ℕ → ℝ} {f : ∀ i, Focus (w.index i)}
    {i₀ : Tip} {b : Bool} {t₀ : ℝ}

def place (t u : ℝ) (p : C2) : Y := (t,flat (p,u))

def jac (p : C2) := lift (fderiv ℝ affineChange p)

def Glued (T : ℝ) (U : Bool → J → Field) :=
  ∀ ⦃t : ℝ⦄, t < T → ∀ (u : ℝ) (d : Bool) (q : C2), q.1 ≠ 0 →
    live (U d) (place t u q) =
      assign (jac q) (live (U (!d)) (place t u (affineChange q)))

omit [FlatShape] in
@[simp] theorem lateral_at (t u : ℝ) (q : C2) : lateral (place t u q).2 = q := by
  simp [place,lateral]

omit [FlatShape] in
@[simp] theorem height_at (t u : ℝ) (q : C2) : height (place t u q).2 = u := by
  simp [place,height]

theorem read (w : Optics.Batch (L:=L) e p n) (σ : ℕ → ℝ) (f : ∀ i, Focus (w.index i))
    (i₀ : Tip) (d : Bool) (i : ℕ) (t u : ℝ) (q : C2) :
    live (fun l => field w σ f i₀ d l i) (place t u q) =
      gain c f i • Reframe.record (scale f i) i₀ d (w.U i) (σ i+(scale f i)^2*t)
        ((f i).u+scale f i*u) q := by
  funext j
  rw [live,Heart.field,Heart.read (t:=scale f i) (f i).positive,lateral_at]
  have g : angle (base f i) (scale f i) (place t u q) = (f i).u+scale f i*u :=
    congrArg (fun r => (f i).u+scale f i*r) (height_at t u q)
  rw [g]
  rfl

end Ricci5.CapLimit
