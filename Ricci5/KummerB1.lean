import Ricci5.KummerOrbitB1FlatTorus

/-!
# B1. Marked Kummer families

The input is a four-dimensional real inner product space with an ordered
hyper-Kähler structure and any full discrete period lattice. All radii,
periods, metrics and integrals below use the original length unit.

* `PhysicalSlice` includes the actual harmonic and TT equations in its atlas.
* `CommonBounds` gives one bound for the six estimates in `SixEstimates`.
* `EstimateCover` places these estimates at every point of the selected family.
* `PhysicalCover` identifies the inner charts with the framed model.
-/
noncomputable section
open Set MeasureTheory
namespace Ricci5.Kummer
open CanonicalForm Forms Forms.IndependentMarking Forms.IndependentMarking.Length
open PeriodFrame PeriodChart

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

/-- The weighted norm on the complement of a specified closed neighborhood.
Each list of unit directions represents a relative parameter derivative.
The integrability assertion is included for every orthonormal basis. -/
def ExteriorEstimate [FlatShape] {P : BackgroundScale} {R : ℝ}
    (l a : ℝ) (s : Labels → ModeSlice P R) (u : Labels) (n : ℕ) (K N : ℝ)
    (b : Tip) (U : Set Resolved) : Prop :=
  ∀ (j : Fin 3) (v : List Labels), ShortLabels v → v.length = n →
  ∀ E : TangentBases, isFrame l (s u) E →
    let f := fun y => scaleRadius l (R^8) y ^ 2 * labelSquare s b j v u y (E y)
    IntegrableOn f Uᶜ (Length.measure l) ∧
    Real.sqrt (∫ y in Uᶜ, f y ∂Length.measure l) ≤ K * (a/N + a^2)

/-- B1 of the manuscript, lines 475–477. There is no input approximate
solution, choice of a global angular frame, or analytic estimate.
The constants, derivative bounds and small-scale cutoffs are selected
before the scale and the sixteen central period directions. -/
theorem b1 {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (H : FlatHyperKahler V)
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    let A := H.periodMap Λ
    letI := A.shape
    let l := A.lengthUnit
    H.Presentation Λ ∧ KummerK3 ∧ 0 < H.injectivityCut Λ ∧ WeightControl l ∧
    ∃ d : ModeConstants c C, ∃ ε a₀ : ℝ, ∃ K L D : ℕ → ℝ, ∃ B : ℕ → ℕ → ℝ, ∃ ρ : ℝ → ℝ,
    0 < d.d ∧ 0 < ε ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧
    (∀ n, 0 ≤ K n) ∧ (∀ n, 0 ≤ L n) ∧ (∀ n, 0 < D n) ∧ (∀ N, 0 < N → 0 < ρ N) ∧
    GluingEstimate d ε ∧ CommonBounds l d ε B ∧ PhysicalBounds l d ε ∧
    ∀ a : ℝ, ∀ ha : a ∈ Ioo (0:ℝ) a₀, ∀ ξ : Labels,
      (∀ b, magnitude (ξ b) ∈ Icc (c*a^2) (C*a^2)) →
    ∃ (R : ℝ) (P : BackgroundScale) (s : Labels → ModeSlice P R)
      (g : GluingFamily d ε (centralLabel a ξ) s),
    0 < R ∧ l*R^8 = a ∧ PhysicalFamily l d ε K L D ha.1 ξ s ∧
    EstimateCover l a B g ∧ ExactChart l ha.1 ξ s d.ball ∧
    (∀ N, 0 < N → a < ρ N → PhysicalCover l g N ∧
      ∀ b, core l b a N = blowdown ⁻¹' H.tipBall Λ b (N*a)) ∧
    (∀ side, ∀ u ∈ d.ball, ∀ n,
      ‖iteratedFDeriv ℝ n (fun v => raw l (s v) side - Length.exact l (s v) side) u‖ ≤
        D n * a^(181/32:ℝ)) ∧
    (∀ E : Labels → TangentBases, (∀ v ∈ d.ball, isFrame l (s v) (E v)) →
      ∀ u ∈ d.ball, ∀ n i k,
        ‖iteratedFDeriv ℝ n (fun v => gram l (s v) (E v) i k -
          (if i = k then 1 else 0)) u‖ ≤ L n * a^4) ∧
    ∀ u ∈ d.ball, let t := s u
      PhysicalSlice l t (ξ + a^2 • u) ∧
      (∀ side, Length.exact l t side = ξ + a^2 • u) ∧
      (∀ i w p x y, model l t i (.window w) p ![H.coords l x,H.coords l y] = H.form i x y) ∧
      LinearIndependent ℝ (t.M.modeFamily t.A t.seq t.Q) ∧
      Module.finrank ℝ (Submodule.span ℝ (range (t.M.modeFamily t.A t.seq t.Q))) = 48 ∧
      ∀ n b N, 0 < N → N*a < H.injectivityCut Λ →
        ExteriorEstimate l a s u n (K n) N b (blowdown ⁻¹' H.tipBall Λ b (N*a)) := by
  intro A
  let := A.shape
  intro l
  obtain ⟨pres,k3,res,cut,balls,_,flat⟩ := b1_hyperkahler H Λ hc hC
  obtain ⟨d,ε,a₀,K,L,D,B,ep,ap,ao,dp,kp,lp,dp',wt,uniform,bounds,common,cover,family⟩ := res
  choose! r rp cov using cover
  let ρ := fun N => min (r N) (H.injectivityCut Λ / N)
  refine ⟨pres,k3,cut,wt,d,ε,a₀,K,L,D,B,ρ,dp,ep,ap,ao,kp,lp,dp',
    fun N hn => lt_min (rp N hn) (div_pos cut hn),uniform.model,common,bounds,?_⟩
  intro a ha ξ band
  obtain ⟨R,P,s,hr,e,t,⟨g,charts⟩,tail,rawRate,geom⟩ := family a ha ξ band
  refine ⟨R,P,s,g,hr,e,t,charts,t.exactChart,?_,rawRate,t.gramJets,?_⟩
  · intro N hn small
    obtain ⟨sm,c⟩ := lt_min_iff.mp small
    exact ⟨cov N hn g (e.trans_lt sm),fun b =>
      balls b a N (mul_pos hn ha.1).le ((lt_div_iff₀' hn).mp c)⟩
  intro u hu
  obtain ⟨slice,per,dim⟩ := geom u hu
  refine ⟨slice,per,flat (s u),slice.normalized.modes.lin,dim,?_⟩
  intro n b N hn hN
  rw [←balls b a N (mul_pos hn ha.1).le hN]
  exact fun j v hv len E he => tail u hu n b j v hv len E he N hn hN

end Ricci5.Kummer
