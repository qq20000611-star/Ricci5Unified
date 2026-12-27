import Ricci5.KummerIntrinsicCounterexample

/-! # One closed solution in both the chart and intrinsic formulations

The initial slice belongs to the smoothness and evolution domains. Both
notions of extension below allow agreement just before the singular time.
-/
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace Ricci5

local notation "𝓘₅" => 𝓘(ℝ,Space5)

/-- Even eventual agreement on chart targets would bound the original peak. -/
theorem ChartRicciFlow.no_late_extension {M : Type*} [TopologicalSpace M]
    [ChartedSpace Space5 M] [IsManifold 𝓘₅ ∞ M] [CompactSpace M] [Nonempty M]
    {T : ℝ} (g : ChartRicciFlow M T) (h : 0 < T) (v : Tendsto g.peak (𝓝[<] T) atTop) :
    ¬ ∃ U : ℝ, T < U ∧ ∃ e : ChartRicciFlow M U,
      ∀ᶠ t in 𝓝[<] T, ∀ p, EqOn (e.metric p t) (g.metric p t) (chartAt Space5 p).target := by
  rintro ⟨U,d,e,j⟩
  obtain ⟨B,b⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set M))).bddAbove_image
    (e.continuousOn_riemannNorm_slab d)
  have tailI : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := Ico_mem_nhdsLT h
  obtain ⟨t,⟨k,m⟩,r⟩ := ((tailI.and j).and (v.eventually_gt_atTop B)).exists
  apply (not_lt_of_ge _) r
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨x,rfl⟩
  have c : e.riemannNorm t x = g.riemannNorm t x :=
    LocalMetric.riemannNorm_congr (chartAt Space5 x).open_target (m x) (mem_chart_target _ _)
  rw [←c]
  exact b ⟨(t,x),⟨⟨k.1,k.2.le⟩,mem_univ _⟩,rfl⟩

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1400000

namespace Kummer
/-- A concrete Kummer surface times the circle. The native tensor family reads
back to the same chart metric, including at time zero. The scalar curvatures
and the two full curvature norms agree pointwise on the whole half-open slab. -/
theorem closed_solution :
    letI : FlatShape := squareShape
    KummerK3 ∧ CompactSpace FiveManifold ∧ T2Space FiveManifold ∧
    SecondCountableTopology FiveManifold ∧ ConnectedSpace FiveManifold ∧
    IsManifold 𝓘₅ ∞ FiveManifold ∧ BoundarylessManifold 𝓘₅ FiveManifold ∧
    Module.finrank ℝ Space5 = 5 ∧
    ∃ (T : ℝ) (h : 0 < T) (g : ChartRicciFlow FiveManifold T)
      (S : SolutionOn (I:=𝓘₅) (M:=FiveManifold) (.closedOpen 0 T h)),
      IsSolutionOn S ∧
      ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘₅) ((𝓘₅).prod 𝓘(ℝ,Space5 →L[ℝ] Space5 →L[ℝ] ℝ)) ∞
        (fun p : ℝ × FiveManifold => (⟨p.2, (S.base.metric p.1).inner p.2⟩ :
          TotalSpace (Space5 →L[ℝ] Space5 →L[ℝ] ℝ)
            (fun x => TangentSpace 𝓘₅ x →L[ℝ] TangentSpace 𝓘₅ x →L[ℝ] ℝ)))
        (Ico 0 T ×ˢ (univ : Set FiveManifold)) ∧
      (∀ t ∈ Ico 0 T, ∀ (x : FiveManifold) (v w : TangentSpace 𝓘₅ x),
        HasDerivWithinAt (fun s => (S.base.metric s).inner x v w)
          (-2 * ricciTensor (I:=𝓘₅) (S.base.metric t) x v w) (Ico 0 T) t) ∧
      (∀ t ∈ Ico 0 T, ∀ p, EqOn (Intrinsic.read (S.base.metric t) p) (g.metric p t)
        (chartAt Space5 p).target) ∧
      (∀ t ∈ Ico 0 T, ∀ x, S.scalar t x = g.scalar t x ∧
        tensor04FiberNorm (S.base.metric t) x (metricRm04At (S.base.metric t) x) =
          g.riemannNorm t x) ∧
      (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |S.scalar t x| ≤ B) ∧
      Tendsto (fun t => sSup (range (fun x : FiveManifold =>
        tensor04FiberNorm (S.base.metric t) x (metricRm04At (S.base.metric t) x))))
        (𝓝[<] T) atTop ∧
      (¬ ∃ U : ℝ, T < U ∧ ∃ e : ChartRicciFlow FiveManifold U,
        ∀ᶠ t in 𝓝[<] T, ∀ p, EqOn (e.metric p t) (g.metric p t) (chartAt Space5 p).target) ∧
      ¬ ∃ (U : ℝ) (d : T < U) (R : SolutionOn (I:=𝓘₅) (M:=FiveManifold) (.closedOpen 0 U (h.trans d))),
        IsSolutionOn R ∧ R.base.metric =ᶠ[𝓝[<] T] S.base.metric := by
  let _ : FlatShape := squareShape
  obtain ⟨k,c,d,s,u,r,T,h,g,⟨B,b⟩,v,-⟩ := counterexample
  have m := TotalMetric.diverges g h v
  refine ⟨k,c,d,s,u,r,inferInstance,?_,T,h,g,TotalMetric.solution g h,
    TotalMetric.solves g h, TotalMetric.smooth g h,
    fun _ a => TotalPDE.evolution_including_initial g (TotalMetric.family g h) (TotalMetric.read g h) a,
    TotalMetric.read g h, fun t a x => ⟨TotalMetric.scalar g h a x,TotalMetric.curvature_eq g h a x⟩,
    ⟨B,?_⟩,m,g.no_late_extension h v,TotalMetric.maximal _ h m⟩
  · simp [Space5,Index5]
  intro t a x
  rw [TotalMetric.scalar g h a]
  exact b t a x

end Kummer

/-- The intrinsic existence statement uses only the real five-dimensional
model and library predicates. It does not mention any project definitions. -/
theorem closed_five_intrinsic :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (Fin 5 → ℝ) M)
      (_ : IsManifold 𝓘(ℝ,Fin 5 → ℝ) ∞ M) (_ : T2Space M) (_ : CompactSpace M),
      SecondCountableTopology M ∧ ConnectedSpace M ∧ BoundarylessManifold 𝓘(ℝ,Fin 5 → ℝ) M ∧
      ∃ (T : ℝ) (h : 0 < T)
        (S : SolutionOn (I:=𝓘(ℝ,Fin 5 → ℝ)) (M:=M) (.closedOpen 0 T h)),
        IsSolutionOn S ∧
        ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Fin 5 → ℝ))
          (𝓘(ℝ,Fin 5 → ℝ).prod 𝓘(ℝ,(Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) →L[ℝ] ℝ)) ∞
          (fun p : ℝ × M => (⟨p.2, (S.base.metric p.1).inner p.2⟩ :
            TotalSpace ((Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) →L[ℝ] ℝ)
              (fun x => TangentSpace 𝓘(ℝ,Fin 5 → ℝ) x →L[ℝ]
                TangentSpace 𝓘(ℝ,Fin 5 → ℝ) x →L[ℝ] ℝ)))
          (Ico 0 T ×ˢ (univ : Set M)) ∧
        (∀ t ∈ Ico 0 T, ∀ (x : M) (v w : TangentSpace 𝓘(ℝ,Fin 5 → ℝ) x),
          HasDerivWithinAt (fun s => (S.base.metric s).inner x v w)
            (-2 * ricciTensor (I:=𝓘(ℝ,Fin 5 → ℝ)) (S.base.metric t) x v w) (Ico 0 T) t) ∧
        (∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |S.scalar t x| ≤ B) ∧
        Tendsto (fun t => sSup (range (fun x : M =>
          tensor04FiberNorm (S.base.metric t) x (metricRm04At (S.base.metric t) x))))
          (𝓝[<] T) atTop ∧
        ¬ ∃ (U : ℝ) (d : T < U)
          (R : SolutionOn (I:=𝓘(ℝ,Fin 5 → ℝ)) (M:=M) (.closedOpen 0 U (h.trans d))),
          IsSolutionOn R ∧ R.base.metric =ᶠ[𝓝[<] T] S.base.metric := by
  let _ : Kummer.FlatShape := Kummer.squareShape
  obtain ⟨-,c,d,s,u,r,b,-,T,h,_,S,a,j,f,-,-,q,p,-,m⟩ := Kummer.closed_solution
  exact ⟨Kummer.FiveManifold,inferInstance,inferInstance,r,d,c,s,u,b,T,h,S,a,j,f,q,p,m⟩

end Ricci5
