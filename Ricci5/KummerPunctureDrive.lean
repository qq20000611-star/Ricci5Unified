import Ricci5.KummerPunctureGlobal

/-! # Vanishing of finite driving coefficients from an exterior blow-up sequence -/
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

open A6.Time
variable {A : E ≃L[ℝ] E} {L : Cover} {l₀ r₀ : ℝ}

variable {q : Tuning L A a T l₀ r₀ c n} {e : s*s=1} {u : I → Key n s → ℝ}

def input (q : Tuning L A a T l₀ r₀ c n) (e : s*s=1) (v : Key n s → ℝ) : Field :=
  pulse l₀ r₀ (drive q.normal T a e v)

theorem input_cont (q : Tuning L A a T l₀ r₀ c n) (e : s*s=1) (z : Y) :
    Continuous (fun v => input q e v z) := by
  unfold input pulse drive
  fun_prop

structure Global (p : Ultrafilter I) (α : ℝ) (q : Tuning L A a T l₀ r₀ c n) (e : s*s=1)
    (u : I → Key n s → ℝ) (f : I → Field) : Prop where
  coefficients : ∃ K, ∀ᶠ i in p, ‖u i‖ ≤ K
  spatial : Exterior p α T L f
  forcing : ∀ z ∈ exterior L T,
    Tendsto (fun i => deficit (f i) z - input q e (u i) z) p (𝓝 0)
  weight : ∃ M, VanishesAt p A a T c M f

theorem Global.zero (k : Fraction α) (b : Global p α q e u f) :
    Tendsto u p (𝓝 0) ∧
    ∀ z : Y, z.1 ∈ Ico 0 T → 0 < L.radius.ρ z.2 → limit p f z = 0 := by
  obtain ⟨K,r⟩ := b.coefficients
  have t : ∀ᶠ i in p, u i ∈ closedBall 0 K := r.mono fun _ h => by
    simpa only [mem_closedBall,dist_zero_right] using h
  obtain ⟨v,_,j⟩ := ultra_compact (isCompact_closedBall _ _) t
  have y : Early L T (limit p f) (input q e v) := by
    apply b.spatial.early k
    intro z m
    have i := (b.forcing z m).add (((input_cont q e z).continuousAt.tendsto).comp j)
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using i
  obtain ⟨M,h⟩ := b.weight
  obtain ⟨l,o⟩ := global_exclusion L q.normal q.periods q.pulse q.tip e v q.low y
    (b.spatial.tip k q.normal q.positive h)
  exact ⟨l ▸ j,o⟩

theorem Global.observation (k : Fraction α) (b : Global p α q e u f)
    {x : I → Y} (h : Tendsto x p (𝓝 z)) (m : z ∈ exterior L T) :
    Tendsto (fun i => f i (x i)) p (𝓝 0) := by
  have v := (b.spatial.bound _ m).germ k
  rw [(b.zero k).2 _ ⟨m.1.1.le,m.1.2⟩ m.2] at v
  exact v.comp (tendsto_id.prodMk h)

end Ricci5.Puncture
