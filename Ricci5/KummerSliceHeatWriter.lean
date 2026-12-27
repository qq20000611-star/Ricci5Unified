import Ricci5.KummerSliceHeatLinear

/-! # Insertion of integrated moment densities in a bundle of variable frames -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.SliceHeat

open Kummer.AxisHeat Parametrix AtlasHeat
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {i j : Ix} {w : Word} {x : E} {D : Set Y}

variable {ι : Type} {L : Prefixes ι T} {f g h : ι → Field}

variable {X J : Type} [TopologicalSpace X] {S : Atlas X J T α}
  {a b : Frame X J} {p : ℝ × X} {u : ι → Section X J}
open scoped Classical

variable {v w₀ : Section X J} {q : Reader S} {μ : Measure E} [IsFiniteMeasure μ]

structure Writer (S : Atlas X J T α) where
  scale : Section X J
  anchor : X → E
  coeff : Cover.Forcing S scale
  smooth : ∀ a ∈ S.frames, ∀ z ∈ a.map.target, z ∈ slab T →
    (∀ᶠ y in 𝓝[slab T] z, scale (a.map.symm y) = 0) ∨
    ContDiffAt ℝ 1 (anchor ∘ a.chart.symm) z.2

def Write (S : Atlas X J T α) (R : Section X J → Section X J) :=
  ∀ v, Strong S v → ∀ r : ℝ, EqOn (R (r • v)) (r • R v) (zone T X)

structure LinearFeedback (S : Atlas X J T α) (R : Section X J → Section X J) : Prop
    extends Feedback S R where
  scale : Write S R

namespace Writer

variable (b : Writer S)

def put (F : Field) (p : ℝ × X) := F (p.1,b.anchor p.2) • b.scale p

def send (q : Reader S) (μ : Measure E) (v : Section X J) :=
  b.put (convolve μ (q.read v))

theorem view (F : Field) (a : Frame X J) (j : J) (z : Y) :
    a.view (b.put F) j z = a.view b.scale j z * F (change (b.anchor ∘ a.chart.symm) z) := by
  rw [Frame.view,put,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem output (h : Global L α f) : Output L S (fun i => b.put (f i)) := by
  intro a i z m j d
  rcases b.smooth _ i _ m j with g|g
  · apply (Uniform.zero L α z).congr
    filter_upwards [g] with y l
    exact fun _ => by simp [Frame.view,put,l]
  apply (((h.uniform _).comp g).mul (b.coeff _ i _ m j d)).congr
  exact Eventually.of_forall fun _ _ => (b.view _ _ _ _).symm

theorem linear (k : Fraction α) (q : Reader S) (μ : Measure E) [IsFiniteMeasure μ] :
    LinearFeedback S (b.send q μ) := by
  refine ⟨⟨fun h => b.output ((q.global k h).convolve k μ),?_⟩,?_⟩
  · intro u v h l p t
    simp only [send,put,Pi.sub_apply,q.convolve_sub k h l
      (show (p.1,b.anchor p.2) ∈ slab T from t.1),sub_smul]
  intro u h r p t
  simp only [send,put,Pi.smul_apply,q.convolve_scale h
    (show (p.1,b.anchor p.2) ∈ slab T from t.1),mul_smul]

end Writer

end Ricci5.SliceHeat
