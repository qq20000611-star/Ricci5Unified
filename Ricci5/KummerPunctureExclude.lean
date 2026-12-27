import Ricci5.KummerPunctureModel

/-! # Excluding the three flat rescaling limits with moving terminal samples -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Puncture

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Upgrade Cylinder Outer
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {I : Type*} {l : Filter I} {f g h : I → Field} {r R : ℝ}

open AtlasHeat
variable {n m : ℕ} {c d a : ℝ}

variable {p : Ultrafilter I} {β : ℝ}

namespace Model
variable (k : Fraction α)
include k

theorem neck (q : Model p α T 0 (-1) M f) (h : z ∈ domain T) : limit p f z = 0 :=
  (q.solution k).neck q.height (q.decay k) h

theorem middle (q : Model p α 0 0 c M f) (a : (n:ℝ) < c) (j : c < n+1)
    (h : z ∈ domain 0) : limit p f z = 0 :=
  (q.solution k).middle q.height a j (q.decay k) h

def Correct (p : Ultrafilter I) (f : I → Field) (n : ℕ) (s : ℝ) :=
  ∀ j, ∃ x : I → Y, Tendsto x p (𝓝 (-2,(testPoints n s j).val)) ∧
    Tendsto (fun i => f i (x i)) p (𝓝 0)

def Flip (p : Ultrafilter I) (f : I → Field) (s : ℝ) :=
  ∀ z ∈ domain (-1), ∀ᶠ i in p, f i (inversion.apply z) = s * f i z

theorem last (q : Model p α (-1) d c M f) (a : c < n+1)
    (b : Flip p f s) (j : Correct p f n s)
    (h : z ∈ domain (-1)) : limit p f z = 0 := by
  apply (q.solution k).last q.height q.floor q.degree (q.decay k) a (s:=s) _ _ h
  · intro y m
    have e : inversion.apply y ∈ domain (-1) := ⟨m.1,by rw [flip_radius]; exact m.2⟩
    exact tendsto_nhds_unique ((q.converges k e).value.congr' (b y m))
      ((q.converges k m).value.const_mul s)
  intro i
  obtain ⟨x,t,u⟩ := j i
  exact tendsto_nhds_unique (q.observed k t ⟨by norm_num,(testPoints n s i).property⟩) u

end Model

inductive Excluded (p : Ultrafilter I) (α T : ℝ) (f : I → Field) : Prop
  | neck {M : ℝ} (q : Model p α T 0 (-1) M f)
  | middle {n : ℕ} {M c : ℝ} (v : T = 0) (q : Model p α 0 0 c M f) (a : (n:ℝ) < c) (j : c < n+1)
  | last {n : ℕ} {M c d s : ℝ} (v : T = -1) (q : Model p α (-1) d c M f)
      (a : c < n+1) (b : Model.Flip p f s) (j : Model.Correct p f n s)

theorem Excluded.zero (k : Fraction α) (h : Excluded p α T f) {x : I → Y}
    (u : Tendsto x p (𝓝 z)) (m : z ∈ domain T) : Tendsto (fun i => f i (x i)) p (𝓝 0) := by
  cases h with
  | neck q => simpa only [q.neck k m] using q.observed k u m
  | middle e q a j =>
    subst T
    simpa only [q.middle k a j m] using q.observed k u m
  | last e q a b j =>
    subst T
    simpa only [q.last k a b j m] using q.observed k u m

end Ricci5.Puncture
