import Ricci5.KummerSchauderInverse
import Ricci5.KummerPatchRegular
import Ricci5.KummerFormCluster
import Ricci5.KummerPatchPointwise
import Ricci5.KummerBallPointwiseLimit
import Ricci5.KummerBallSubsequence

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. A single global covector for data admitting bounded smooth
approximation. We first take a common pointwise cluster form, then use
a local sequence realizing that same limit on each ball. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric
open Filter Topology Metric Function Schauder.SecondOrder
open Ricci5.LocalMetric.ShiftedSlice

/-- No convergence in a Hölder norm is required. The source size of
the approximants has to stay bounded, including the chart tests. -/
def BoundedApproximation (P : BackgroundScale) {ν α : ℝ} (lo : 0 < ν)
    (ha : 0 < α) (hb : α < 1) (F : ℝ) (f : OneForm) : Prop :=
  ∃ g : ℕ → Covector P, (∀ n, sourceSize P lo ha hb (read_smooth (g n)) ≤ F) ∧
    ∀ (y : Resolved) (w : SurfaceTangent y),
      Tendsto (fun n => readForm (g n) y w) atTop (𝓝 (f y w))

/-- A common one-form on the whole surface, measured and tested in
the same scale charts as the smooth inverse. -/
structure BallSolution (P : BackgroundScale) (patch : Resolved → SchauderPatch)
    (ν α δ M N : ℝ) (u f : OneForm) : Prop where
  sup : atWeight (geometry P) ν u M
  valid : ∀ y, (patch y).valid P y δ
  bound : ∀ y, ∀ r : ℝ, r < δ → (patch y).estimate P ν α r N u
  equation : ∀ y, ∀ x ∈ ball (patch y).center δ,
    roughOne ((patch y).metric P) ((patch y).read P ν u) x = (patch y).read P (ν+2) f x

variable {P : BackgroundScale} {ν α δ C D F : ℝ} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}

/-- Local extraction need not use the same subsequence in different
charts. Its pointwise limit is already prescribed on the whole surface. -/
theorem SchauderInverse.approximation (G : SchauderInverse P lo ha hb δ C D)
    (hd : 0 < δ) (hc : 0 < C) (hD : 0 < D) {f : OneForm}
    (approximation : BoundedApproximation P lo ha hb F f) :
    ∃ u : OneForm, BallSolution P G.patch ν α δ (C*F) (D*F) u f := by
  obtain ⟨g,b,lim⟩ := approximation
  let v (n : ℕ) := readForm (G.solve (g n))
  have sup (n : ℕ) : atWeight (geometry P) ν (v n) (C*F) := fun y =>
    (sup_bound (weight_finite P ν (read_smooth (G.solve (g n))).continuous) y).trans
      ((G.estimate (g n)).trans (mul_le_mul_of_nonneg_left (b n) hc.le))
  obtain ⟨l,hl,u,le,conv,ub⟩ := form_cluster sup
  have each (y : Resolved) :
      (∀ r : ℝ, r < δ → (G.patch y).estimate P ν α r (D*F) u) ∧
      ∀ x ∈ ball (G.patch y).center δ,
        roughOne ((G.patch y).metric P) ((G.patch y).read P ν u) x =
          (G.patch y).read P (ν+2) f x := by
    let A := G.patch y
    let U (n : ℕ) := A.read P ν (v n)
    have bounds (n : ℕ) : OnBall (U n) A.center δ α (D*F) :=
      OnBall.mono (G.second y (g n)) (Set.Subset.refl _)
        (mul_le_mul_of_nonneg_left (b n) hD.le)
    obtain ⟨φ,hm,point⟩ := OnBall.pointwise_subseq (v:=A.read P ν u) le ha bounds
      (fun x _ => A.read_tendsto P ν conv x)
    refine OnBall.pointwise_limit (u:=U ∘ φ) (g:=A.metric P)
      (f:=A.read P (ν+2) f) hd ha (fun n => bounds (φ n))
      (fun _ hx => (G.valid y).regular (ball_subset_closedBall hx)) point ?_
    intro x hx
    apply ((A.read_tendsto P (ν+2) lim x).comp hm.tendsto_atTop).congr
    intro n
    exact ((G.valid y).equation (G.toCutInverse.local_equations (g (φ n))) ν
      (ball_subset_closedBall hx)).symm
  exact ⟨u,ub,G.valid,fun y => (each y).1,fun y => (each y).2⟩

/-- Uniform solvability in the scale charts for every right-hand side
that is a pointwise sequential limit of uniformly bounded smooth data. -/
theorem cut_approximation (lo : 0 < ν) (hi : ν < 2) (ha : 0 < α) (hb : α < 1) :
    ∃ ε δ C D : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < D ∧
      ∀ P : BackgroundScale, SmallScale P ε →
      ∃ G : SchauderInverse P lo ha hb δ C D,
        ∀ {F : ℝ} {f : OneForm}, BoundedApproximation P lo ha hb F f →
          ∃ u : OneForm, BallSolution P G.patch ν α δ (C*F) (D*F) u f := by
  obtain ⟨ε,δ,C,D,he,hd,h1,hc,hD,H⟩ := cut_schauder_inverse lo hi ha hb
  refine ⟨ε,δ,C,D,he,hd,h1,hc,hD,?_⟩
  intro P small
  obtain ⟨G⟩ := H P small
  exact ⟨G,fun h => G.approximation hd hc hD h⟩

end Ricci5.Kummer.RealGeometry
