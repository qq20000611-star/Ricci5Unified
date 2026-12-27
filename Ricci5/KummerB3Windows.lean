import Ricci5.KummerB3Estimate
import Ricci5.KummerB3Global

/-! # Overlapping scaled cylinders in a common physical marking -/
noncomputable section
open Matrix
namespace Ricci5.Kummer.Projection.Tensor
open Ricci5.EguchiHanson Ricci5.EguchiHanson.AngularForms
open Ricci5.PeriodMoments.PeriodForm

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Ricci5.LocalMetric Ricci5.PeriodMoments.Harmonic
open scoped Matrix.Norms.Operator

open Graph
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace X]

variable {Ω : Type*} {a : Central Ω X} {i : ι} {β : κ → ℝ}
  {p : Axial → Matrix ι κ ℝ} {z : Ω → Axial} {c d : Ω → ℝ}
  {u : Ω → X → Point} {Z : Ω → X → Test}

/-- A common physical residual path and coefficients can be read in
any comparison frame used on a cylinder containing the observation. -/
structure Records (b : Strip a H p z i β c d u Z) (g l : Axial → ℝ) (r : Axial → ℝ → ℝ) : Prop where
  lapse : ∀ n, c n = g (z n)
  drift : ∀ n, d n = l (z n)
  germ : ∀ n, ∃ s : PeriodPath (b.atPoint n).m,
    (∀ x, s.U 0 x = pull ((b.atPoint n).test.E x) (.of (u n x).residual)) ∧
    r (z n) =ᶠ[𝓝 0] s.coord i β

def defect (p : Axial → Matrix ι κ ℝ) (i : ι) (β : κ → ℝ) (g l : Axial → ℝ)
    (r : Axial → ℝ → ℝ) (x : Axial) :=
  scalarOp (scalar i β p) x (g x) (l x) - deriv (r x) 0

/-- For every two points in the same cylinder there are observations
with that centre, the same frame comparison and the scaled distance. -/
def Covers (a : Central Ω X) (z : Ω → Axial) (S : Set Axial)
    (w : Axial → Scales) (R α : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ back x (R*(w x).a), ∀ v ∈ back x (R*(w x).a),
    ∃ n m, z n = y ∧ z m = v ∧ a.w n = w x ∧ a.z.link n m ∧
      a.z.d n m = (pd y v / (R*(w x).a))^α

variable {g l : Axial → ℝ} {r : Axial → ℝ → ℝ} {b : Strip a H p z i β c d u Z}
  {w : Axial → Scales} {α R T K : ℝ} {S : Set Axial}
omit [TopologicalSpace X] in
theorem Covers.bound (h : Covers a z S w R α) {f : Axial → ℝ}
    (e : Bounds a.z a.rhs (fun n => f (z n)) K) :
    ∀ x ∈ S, ParBound (back x (R*(w x).a)) (R*(w x).a) α f (K*(w x).rhs) := by
  intro x hx
  constructor
  · intro y hy
    obtain ⟨n,_,hy',_,hw,_⟩ := h x hx y hy y hy
    simpa only [hy',Central.rhs,hw] using e.value n
  intro y hy v hv
  obtain ⟨n,m,hy',hv',hw,hj,hd⟩ := h x hx y hy v hv
  simpa only [hy',hv',Central.rhs,hw,hd] using e.osc n m hj

variable [CompactSpace X] [OpensMeasurableSpace X] [CompleteSpace H]

namespace Records
variable (q : Records b g l r)

include q in
theorem identity (n) :
    HasDerivAt (r (z n)) (scalarOp (scalar i β p) (z n) (g (z n)) (l (z n)) -
      costAt a p z i β c u Z n) 0 := by
  rw [← q.lapse,← q.drift]
  obtain ⟨s,hs,e⟩ := q.germ n
  exact (b.along n s hs).congr_of_eventuallyEq e

include q in
theorem consistent (n) :
    costAt a p z i β c u Z n = defect p i β g l r (z n) := by
  rw [defect,(q.identity n).deriv]
  ring

include q in
theorem local_bounds (cover : Covers a z S w R α)
    (hp : MatBig a.z 1 (fun n => p (z n)))
    (low : SmallData a.domain (fun y => u y.1 y.2))
    (hv : MatBig a.z a.rate (fun n => velocity p (z n))) :
    ∃ K ≥ 1,
      ∀ x ∈ S, ParBound (back x (R*(w x).a)) (R*(w x).a) α
        (defect p i β g l r) (K*(w x).rhs) := by
  obtain ⟨K,k⟩ := (b.estimate low hp hv).congr q.consistent
  exact ⟨K,k.pos,cover.bound k⟩

include q in
theorem terminal (t : Terminal) (cover : Covers a z S w R t.α)
    (hR : 0 < R)
    (hp : MatBig a.z 1 (fun n => p (z n)))
    (low : SmallData a.domain (fun y => u y.1 y.2))
    (hv : MatBig a.z a.rate (fun n => velocity p (z n))) :
    ∃ K ≥ 0,
      ∀ x : Axial, x.2 < T → ∀ a₀ ≤ (1/2:ℝ),
        (∀ y ∈ back x (a₀*radius T x), y ∈ S ∧ t.At (w y) (radius T y)) →
        ParBound (back (0,0) a₀) 1 t.α (defect p i β g l r ∘ zoom x (radius T x))
          (K*(radius T x)^(2*t.m-1+t.β)) := by
  obtain ⟨K,k,h⟩ := q.local_bounds cover hp low hv
  have nk := zero_le_one.trans k
  refine ⟨t.zoomBound R K,?_,?_⟩
  · have := t.size_nn nk
    have := t.zoomConst_nn hR nk
    unfold Terminal.zoomBound
    positivity
  intro x ht a₀ ha ht'
  apply t.rescaled (w := w) hR nk ht ha
  intro y hy
  obtain ⟨h₁,h₂⟩ := ht' y hy
  exact ⟨hy.1.trans_lt ht,h₂,h y h₁⟩

end Records
end Ricci5.Kummer.Projection.Tensor
