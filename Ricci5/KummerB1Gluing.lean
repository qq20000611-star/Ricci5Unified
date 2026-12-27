import Ricci5.KummerB1InputEstimates
import Ricci5.KummerB1InputGram
import Ricci5.KummerB1InputTail
import Ricci5.KummerB1GluingParameters

/-! B1 in the input coordinates of the framed Eguchi–Hanson gluing, with both parameterizations on the same resolution. -/

noncomputable section
open Set MeasureTheory
namespace Ricci5.Kummer
open CanonicalForm Forms Forms.IndependentMarking Forms.IndependentMarking.Length
open PeriodFrame PeriodChart RealGeometry

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 8192

/-- The relative coordinate here is the gluing parameter of the manuscript.
The model has the prescribed periods ξ + a² v, before correction.
The exact integrals are smooth coordinates with error of order a⁶.
Every estimate is for the reparametrized family, with the same bounds
at all centers. For exact periods as coordinates see `b1`. -/
theorem b1_gluing {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (H : FlatHyperKahler V)
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    let A := H.periodMap Λ
    letI := A.shape
    let l := A.lengthUnit
    H.Presentation Λ ∧ KummerK3 ∧ 0 < H.injectivityCut Λ ∧ WeightControl l ∧
    ∃ d : ModeConstants c C, ∃ ε a₀ : ℝ, ∃ K L D M : ℕ → ℝ, ∃ B : ℕ → ℕ → ℝ, ∃ ρ : ℝ → ℝ,
    0 < d.d/2 ∧ 0 < ε ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧
    (∀ n, 0 ≤ K n) ∧ (∀ n, 0 < L n) ∧ (∀ n, 0 < D n) ∧ (∀ N, 0 < N → 0 < ρ N) ∧
    (∀ n k, 0 < B n k) ∧ GluingEstimate d ε ∧
    ∀ a : ℝ, ∀ ha : a ∈ Ioo (0:ℝ) a₀, ∀ ξ : Labels,
      (∀ b, magnitude (ξ b) ∈ Icc (c*a^2) (C*a^2)) →
    ∃ (R : ℝ) (P : BackgroundScale) (s : Labels → ModeSlice P R)
      (g : GluingFamily d ε (centralLabel a ξ) s),
    let φ := forwardShift (R^8) (centralLabel a ξ)
    let t := s ∘ φ
    0 < R ∧ l*R^8 = a ∧
    Substitution φ (inputBall d) d.ball M ∧
    LeftInvOn (preimageShift (R^8) (centralLabel a ξ)) φ (inputBall d) ∧
    ExactChart l ha.1 ξ s d.ball ∧ InputPeriods l a ξ (d.d/2) D t ∧
    JointOn l d t (inputBall d) ∧
    (∃ K' L' D', PhysicalFamily l d ε K' L' D' ha.1 ξ s) ∧
    (∃ B', EstimateCover l a B' g) ∧
    (∀ (i : GluingChart d ε) v, v ∈ inputBall d → ∀ n k, Along l (B n k) i φ v n k) ∧
    (∀ N, 0 < N → a < ρ N → PhysicalCover l g N ∧
      ∀ b, core l b a N = blowdown ⁻¹' H.tipBall Λ b (N*a)) ∧
    (∀ E : Labels → TangentBases, (∀ v ∈ inputBall d, isFrame l (t v) (E v)) →
      ∀ v ∈ inputBall d, ∀ n i k,
        ‖iteratedFDeriv ℝ n (fun w => gram l (t w) (E w) i k -
          (if i = k then 1 else 0)) v‖ ≤ L n * a^4) ∧
    ∀ v ∈ inputBall d, let z := t v
      PhysicalSlice l z (ξ + a^2 • φ v) ∧
      (∀ side, raw l z side = ξ + a^2 • v ∧ Length.exact l z side = ξ + a^2 • φ v) ∧
      (∀ i w p x y, model l z i (.window w) p ![H.coords l x,H.coords l y] = H.form i x y) ∧
      LinearIndependent ℝ (z.M.modeFamily z.A z.seq z.Q) ∧
      Module.finrank ℝ (Submodule.span ℝ (range (z.M.modeFamily z.A z.seq z.Q))) = 48 ∧
      ∀ n b N, 0 < N → N*a < H.injectivityCut Λ →
        ExteriorEstimate l a t v n (K n) N b (blowdown ⁻¹' H.tipBall Λ b (N*a)) := by
  intro A
  let := A.shape
  intro l
  have hl : 0 < l := A.lengthUnit_pos
  obtain ⟨pres,k3,cut,wt,d,ε,r,K',L',D',B',ρ,dp,ep,rp,ro,_,_,_,pos,g,common,_,family⟩ :=
    b1 H Λ hc hC
  obtain ⟨η,M,D,hη,hD,params⟩ := gluing_parameters d ε hl hC
  obtain ⟨L,hL,gb⟩ := inputGram d ε M hl hC
  choose K hK tail using inputClosedTail d M hl
  refine ⟨pres,k3,cut,wt,d,ε,min r η,K,L,D,M,inputBound M B',ρ,half_pos dp,ep,
    lt_min rp hη,(min_le_left _ _).trans ro,hK,hL,hD,pos,
    fun _ _ => frechetCompCost_pos _ _ _,g,?_⟩
  intro a ha ξ band
  obtain ⟨ar,ae⟩ := lt_min_iff.mp ha.2
  obtain ⟨R,P,s,q,hr,e,f,cover,ex,eh,_,_,geom⟩ := family a ⟨ha.1,ar⟩ ξ band
  obtain ⟨sub,left,ip⟩ := params ⟨ha.1,ae⟩ (ar.le.trans ro) e q
  refine ⟨R,P,s,q,hr,e,sub,left,ex,ip,sub.joint f.smooth,⟨K',L',D',f⟩,⟨B',cover⟩,
    fun i _ hv => sub.estimates hl hc g common i hv,eh,?_,?_⟩
  · intro E he v hv n i k
    exact (gb sub q E he v hv n i k).trans_eq (by rw [e])
  intro v hv z
  obtain ⟨sl,per,flat,lin,dim,_⟩ := geom _ (sub.maps hv)
  obtain ⟨_,rawEq⟩ := ip.1
  refine ⟨sl,fun side => ⟨(rawEq v hv).2 side,per side⟩,flat,lin,dim,?_⟩
  intro n b N hn hN
  have bound := tail n sub q hv
  rw [e] at bound
  rw [←H.closedBall_identity Λ b (mul_pos hn ha.1).le hN]
  exact fun j w hw len E he => bound b j w hw len E he N hn hN

end Ricci5.Kummer
