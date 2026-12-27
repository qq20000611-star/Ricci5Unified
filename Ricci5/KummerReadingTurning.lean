import Ricci5.KummerReadingEuclidean
import Ricci5.KummerMicroscopeAlternatives
import Ricci5.KummerTwistedTrack

/-! # Dichotomy for exterior measurements -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Reading

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder
variable {T S α M N ε t s r R : ℝ} {z y : Y} {F G : Field}
  {i j : Ix} {x : E} {D : Set Y}
variable {I : Type*} {l : Filter I} {f g : I → Field}

open Weighted
open Lens (zoom)
variable {p : Ultrafilter ℕ} {u v : I → ℝ}

open Kummer Kummer.Main Kummer.Terminal Terminal.Mirror
open Outside (duration duration_pos ρ project component)
open Outer (physical off angles)
open ProductAtlas
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {a : Panel.Stage L}
  {U W : Tensor} {K : Type}

open Panel
open Stage (Scope Series)
variable {A : Scope a K} {X : ∀ a : Stage L, Scope a K}

open Microscope
open Horizon (State packet fieldJet frozen)
open Tracking (Track)
namespace Probe
variable (q : Probe a)
variable {B : ℕ → Stage L} {Q : ∀ i, Probe (B i)}

open Kummer.CanonicalForm Kummer.CapMetric
open Outside (Above)
open ALE (Spin)
open BaseMetric (lateral)
variable {o : Spin} {η τ : ℝ} {w : C2} {q₀ : ℕ → C2}

structure TurningAt (p : Ultrafilter ℕ) (Q : ∀ i, Probe (B i)) (o : Spin)
    (η τ : ℝ) (w : C2) (q₀ : ℕ → C2) : Prop where
  h : Turning p (fun n => (Q n).focus) (fun n => (Q n).radius) o η τ
  coords : Tendsto q₀ p (𝓝 w)
  up : ∀ n, ∃ b, Above (Q n).x b ((Q n).radius • q₀ n)

theorem alternatives (p : Ultrafilter ℕ) (Q : ∀ n, Probe (B n))
    (m : Tendsto (fun n => (B n).l) p (𝓝[>] 0)) :
    Large p Q ∨ ∃ o η τ w q₀, TurningAt p Q o η τ w q₀ := by
  rcases split_scales p (fun n => (Q n).radius^2) (fun n => (Q n).focus.mass)
    (Eventually.of_forall fun n => sq_pos_of_pos (Q n).positive)
    (Eventually.of_forall fun n => (Q n).focus.positive) with h | ⟨η,_,a⟩
  · exact Or.inl ⟨m,h⟩
  right
  obtain ⟨o,v,b⟩ := Grid.select p (fun n => (Q n).focus)
  obtain ⟨τ,_,d⟩ := ultra_compact (p:=p) (u:=fun n => (Q n).focus.mass/(Q n).radius)
    (isCompact_Icc (a:=0) (b:=(shrink L)⁻¹)) (by
      filter_upwards with n
      exact ⟨div_nonneg (Q n).focus.positive.le (Q n).positive.le,
        (div_le_iff₀ (Q n).positive).mpr ((Q n).valid.far.trans (Q n).scale)⟩)
  obtain ⟨q₀,w,k,e⟩ := Horizon.axis_limit p (fun n => (Q n).x) (fun n => (Q n).radius)
    (fun n => (Q n).valid.regular) (fun n => (Q n).positive)
    (Eventually.of_forall fun n => (Q n).scale)
  exact ⟨o,η,τ,w,q₀,⟨m,Eventually.of_forall fun n => (Q n).positive,b,Mark.allowed v,a,d⟩,k,e⟩

end Probe

end Ricci5.Reading
