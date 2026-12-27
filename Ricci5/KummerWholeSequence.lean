import Ricci5.KummerSchauderApproximation
import Ricci5.KummerBallUniqueness

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! B2. A bounded sequence of smooth sources determines its classical
solution in the pointwise limit. Any subsequence has a common cluster
form, and the equation identifies this form on every chart. -/
noncomputable section
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric
open Filter Topology Metric Function Schauder.SecondOrder
open Ricci5.LocalMetric.ShiftedSlice

variable {P : BackgroundScale} {ν α δ C D F : ℝ} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}

/-- A cluster form of the smooth solutions is a classical solution.
The sequence realizing the filter limit can be chosen separately on each ball. -/
theorem SchauderInverse.cluster_classical (G : SchauderInverse P lo ha hb δ C D)
    (hd : 0 < δ) (hD : 0 < D) {g : ℕ → Covector P} {f v : OneForm}
    (b : ∀ n, sourceSize P lo ha hb (read_smooth (g n)) ≤ F)
    (lim : ∀ (y : Resolved) (w : SurfaceTangent y),
      Tendsto (fun n => readForm (g n) y w) atTop (𝓝 (f y w)))
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (conv : ∀ (y : Resolved) (w : SurfaceTangent y),
      Tendsto (fun n => readForm (G.solve (g n)) y w) l (𝓝 (v y w))) :
    ChartSolution P G.patch ν δ v f := by
  have each (y : Resolved) :
      (∀ r : ℝ, r < δ → (G.patch y).estimate P ν α r (D*F) v) ∧
      ∀ x ∈ ball (G.patch y).center δ,
        roughOne ((G.patch y).metric P) ((G.patch y).read P ν v) x =
          (G.patch y).read P (ν+2) f x := by
    let A := G.patch y
    let U (n : ℕ) := A.read P ν (readForm (G.solve (g n)))
    have bounds (n : ℕ) : OnBall (U n) A.center δ α (D*F) :=
      OnBall.mono (G.second y (g n)) (Set.Subset.refl _)
        (mul_le_mul_of_nonneg_left (b n) hD.le)
    obtain ⟨φ,hm,point⟩ := OnBall.pointwise_subseq (v:=A.read P ν v) hl ha bounds
      (fun x _ => A.read_tendsto P ν conv x)
    refine OnBall.pointwise_limit (u:=U ∘ φ) (g:=A.metric P)
      (f:=A.read P (ν+2) f) hd ha (fun n => bounds (φ n))
      (fun _ hx => (G.valid y).regular (ball_subset_closedBall hx)) point ?_
    intro x hx
    apply ((A.read_tendsto P (ν+2) lim x).comp hm.tendsto_atTop).congr
    intro n
    exact ((G.valid y).equation (G.toCutInverse.local_equations (g (φ n))) ν
      (ball_subset_closedBall hx)).symm
  refine ⟨G.valid,?_,fun y => (each y).2⟩
  intro y x hx
  exact ((each y).1 _ (mem_ball.mp hx)).reg x (mem_closedBall.mpr le_rfl)

/-- The whole sequence of solutions converges pointwise, for any
uniformly bounded smooth approximation of the prescribed source. -/
theorem SchauderInverse.tendsto_solution (G : SchauderInverse P lo ha hb δ C D)
    (hd : 0 < δ) (hc : 0 < C) (hD : 0 < D) {g : ℕ → Covector P} {f v : OneForm}
    (b : ∀ n, sourceSize P lo ha hb (read_smooth (g n)) ≤ F)
    (lim : ∀ (y : Resolved) (w : SurfaceTangent y),
      Tendsto (fun n => readForm (g n) y w) atTop (𝓝 (f y w)))
    (hv : ChartSolution P G.patch ν δ v f) (y : Resolved) (w : SurfaceTangent y) :
    Tendsto (fun n => readForm (G.solve (g n)) y w) atTop (𝓝 (v y w)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra hn
  obtain ⟨ψ,hψ,bad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  have sup (n : ℕ) : atWeight (geometry P) ν (readForm (G.solve (g (ψ n)))) (C*F) :=
    fun z => (sup_bound (weight_finite P ν (read_smooth (G.solve (g (ψ n)))).continuous) z).trans
      ((G.estimate (g (ψ n))).trans (mul_le_mul_of_nonneg_left (b (ψ n)) hc.le))
  obtain ⟨l,hl,u,le,conv,_⟩ := form_cluster sup
  have hu := G.cluster_classical (g:=g ∘ ψ) (f:=f) (v:=u) hd hD
    (fun n => b (ψ n)) (fun z a => (lim z a).comp hψ.tendsto_atTop) le conv
  have h := conv y w
  rw [hu.unique hv hd] at h
  obtain ⟨n,near⟩ := (Metric.tendsto_nhds.mp h ε he).exists
  exact bad n near

end Ricci5.Kummer.RealGeometry
