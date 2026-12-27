import Ricci5.KummerB2Atlas
import Ricci5.KummerB2Schauder

/-! # Local compactness on the common smaller charts -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {Ω Λ : Type*} {R r α : ℝ} {f g : Ω → X → ℝ} {n m : ℕ}

variable {G : Ω → X → Mx} {A : Ω → X → Coeff} {u v F : Ω → X → X}

theorem Uniform.shrink (h : Uniform R f) (q : r ≤ R) : Uniform r f :=
  fun n => ⟨fun w x hx => h.smooth w x (ball_subset_ball q hx),
    fun l le s hs => (h n).bound l le s ⟨hs.1,hs.2.trans_le q⟩⟩

theorem ChartMetric.shrink (h : ChartMetric R G) (q : r ≤ R) : ChartMetric r G :=
  ⟨fun w x hx => h.positive w x (ball_subset_ball q hx),fun i j => (h.entries i j).shrink q,
    fun i j => (h.inverse i j).shrink q⟩

theorem Values.shrink (h : Values R u) (q : r ≤ R) : Values r u :=
  fun j s hs => h j s ⟨hs.1,hs.2.trans_le q⟩

theorem Regular.shrink (h : Regular R u) (q : r ≤ R) : Regular r u :=
  fun j w x hx => h j w x (ball_subset_ball q hx)

theorem Satisfies.shrink (h : Satisfies R G u F) (q : r ≤ R) : Satisfies r G u F :=
  fun w x hx => h w x (ball_subset_ball q hx)

theorem Controlled.comp (h : Controlled R u) (φ : Λ → Ω) :
    Controlled R (fun l => u (φ l)) := fun j => (h j).comp φ

theorem Degree.comp (h : Degree R n u) (φ : Λ → Ω) :
    Degree R n (fun l => u (φ l)) := fun j => (h j).comp φ

namespace Atlas
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]
variable {A : Atlas Ω ι V} {ν δ M : ℝ} {τ : Λ → Ω} {b : Λ → V}

theorem Test.forcing (h : ∀ l, A.Test δ (τ l) (b l) M) (m : 0 ≤ M) :
    Forcing (A.R/2) (A.fields δ τ b) := by
  intro j r hr
  have q := closedBall_subset_closedBall (x := (0:X)) hr.2.le
  exact ⟨M,m,fun t x hx => ((h t.1).bound j).value t.2 _ (q hx),
    fun t x hx y hy => ((h t.1).bound j).osc t.2 _ (q hx) _ (q hy)⟩

variable [shape : FlatShape]
theorem compactness (h : ∀ l, A.Test (ν+2) (τ l) (A.op (τ l) (b l)) 1)
    (v : Values A.R (A.fields ν τ b)) : Degree (A.R/2) 2 (A.fields ν τ b) := by
  have q := (half_lt_self A.pos).le
  exact ((A.equation ν τ b).shrink q).second ((A.charts τ).shrink q)
    ((A.regular ν τ b).shrink q) (v.shrink q) (Test.forcing h zero_le_one)

end Atlas
end Ricci5.Kummer.AxialGauge
