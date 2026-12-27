import Ricci5.KummerKahlerBackground
import Ricci5.KummerConnected
import Ricci5.GlobalReduction
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Constructions.Polish.Basic

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The specific closed five-manifold for the flow reduction. Its chart model
is exactly the five real coordinate functions used by ChartRicciFlow, with
the circle coordinate first. -/
noncomputable section
open Set Function Topology MeasureTheory
open scoped Manifold
namespace Ricci5.Kummer

abbrev FiveManifold := Resolved × Circle
abbrev CircleLine := EuclideanSpace ℝ (Fin 1)
abbrev ProductCoordinates := ComplexPlane × CircleLine

instance quotientSecondCountable : SecondCountableTopology FlatQuotient :=
  TopologicalSpace.Quotient.secondCountableTopology quotientPoint_open

instance quotientBorel : BorelSpace FlatQuotient := Quotient.borelSpace

instance resolvedBorel : BorelSpace Resolved := by
  letI : BorelSpace Hopf.Ray := Pi.borelSpace
  letI : BorelSpace (Tip → Hopf.Ray) := Pi.borelSpace
  letI : BorelSpace Ambient := Prod.borelSpace
  exact inferInstanceAs (BorelSpace {x : Ambient // Fits x})

instance circleBorelMeasurable : MeasurableSpace Circle := borel _
instance circleBorel : BorelSpace Circle := ⟨rfl⟩
instance circlePathConnected : PathConnectedSpace Circle :=
  AddCircle.homeomorphCircle'.surjective.pathConnectedSpace AddCircle.homeomorphCircle'.continuous

def fiveCoordinates : ProductCoordinates ≃L[ℝ] Space5 := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun p => ![p.2 0, p.1.1.re, p.1.1.im, p.1.2.re, p.1.2.im]
    invFun := fun v => ((⟨v 1,v 2⟩,⟨v 3,v 4⟩),WithLp.toLp 2 fun _ => v 0)
    left_inv := by
      rintro ⟨⟨z,w⟩,v⟩
      apply Prod.ext
      · rfl
      · ext i
        change v 0=v i
        exact congrArg v (Subsingleton.elim _ _)
    right_inv := by intro v; funext i; fin_cases i <;> rfl
    map_add' := by intro p q; funext i; fin_cases i <;> rfl
    map_smul' := by intro c p; funext i; fin_cases i <;> simp [Complex.real_smul] }

local instance : ChartedSpace ProductCoordinates FiveManifold :=
  prodChartedSpace ComplexPlane Resolved CircleLine Circle

private def realChart (e : OpenPartialHomeomorph FiveManifold ProductCoordinates) :=
  e.trans fiveCoordinates.toHomeomorph.toOpenPartialHomeomorph

instance fiveChartedSpace : ChartedSpace Space5 FiveManifold where
  atlas := realChart '' atlas ProductCoordinates FiveManifold
  chartAt x := realChart (chartAt ProductCoordinates x)
  mem_chart_source x := ⟨mem_chart_source ProductCoordinates x,mem_univ _⟩
  chart_mem_atlas x := ⟨_,chart_mem_atlas ProductCoordinates x,rfl⟩

instance fiveRealManifold : IsManifold 𝓘(ℝ, Space5) ⊤ FiveManifold := by
  let J := 𝓘(ℝ, ProductCoordinates)
  haveI : IsManifold J ⊤ FiveManifold := by
    change IsManifold 𝓘(ℝ, ComplexPlane × CircleLine) ⊤ FiveManifold
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I:=𝓘(ℝ, ComplexPlane)) (I':=𝓡 1) (n:=⊤) Resolved Circle
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨e,he,rfl⟩ ⟨f,hf,rfl⟩ x hx
  have hs : x∈((realChart e).symm.trans (realChart f)).source := hx.1
  have hi : fiveCoordinates.symm x∈e.target := hs.1.2
  have hj : e.symm (fiveCoordinates.symm x)∈f.source := hs.2.1
  have hc : ContDiffOn ℝ ⊤ (f ∘ e.symm) (e.symm.trans f).source := by
    have H := ((contDiffGroupoid ⊤ J).compatible he hf).1
    simpa [J,contDiffPregroupoid,Function.comp_def,mfld_simps] using H
  have hat := hc.contDiffAt ((e.symm.trans f).open_source.mem_nhds ⟨hi,hj⟩)
  exact ((fiveCoordinates.contDiff.contDiffAt.comp _ hat).comp x fiveCoordinates.symm.contDiff.contDiffAt).contDiffWithinAt

/-- All geometric typeclasses in the conditional curvature theorem are
instantiated on this actual carrier. Its remaining data depend on a flow. -/
theorem finite_maximal_on_kummer_circle {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {T C K M₀ : ℝ} {m : ℕ} (hT : 0<T) (hC : 0<C) (hK : 0<K) (hm : 15≤m)
    (g : ChartRicciFlow FiveManifold T) (μ : ℝ → MeasureTheory.Measure FiveManifold)
    (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν] (kernel : ℝ → ℝ → FiveManifold → FiveManifold → ℝ)
    (form : HeatForm FiveManifold) (rep : HeatEvolutionIdentities g μ kernel)
    (calculus : HeatKernelCalculus T μ g.scalar kernel form) (sob : InitialSobolev C (μ 0) form)
    (transport : PerelmanTransport T μ g.scalar form)
    (fibres : ∀ t ∈ Ico 0 T, GluedFibreSlice Y Z (μ t) ν (g.ricciNorm t) K m)
    (initial : ∀ x, |g.scalar 0 x| ≤ M₀) (cap : AdaptedCap g) : FiniteMaximalBoundedScalarOn FiveManifold :=
  (finite_maximal_of_adapted_charts hT hC hK hm g μ ν kernel form rep calculus sob transport fibres initial cap).2

end Ricci5.Kummer
