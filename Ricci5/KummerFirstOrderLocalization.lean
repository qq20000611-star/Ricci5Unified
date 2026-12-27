import Ricci5.KummerFirstOrderCutoff

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A compactly supported equation in the whole real coordinate space.
Only test forms supported in the elliptic neighborhood enter the estimate. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

structure CompactMatrixSystem (A : C2 → SystemMatrix) (w q : ChartVector)
    (V : Set C2) (K : ℝ) : Prop where
  op : IsOpen V
  positive : 0 < K
  smooth : ContDiff ℝ ∞ A
  compact : HasCompactSupport A
  unknown : ∀ j, MemLp (w j) 2 windowHaar ∧ HasCompactSupport (w j) ∧ tsupport (w j) ⊆ V
  source : ∀ k, MemLp (q k) 2 windowHaar ∧ HasCompactSupport (q k) ∧ tsupport (q k) ⊆ V
  estimate : ChartEstimate A V K
  weak : MatrixWeakOn A w q univ

theorem ChartEstimate.restrict_congr {A B : C2 → SystemMatrix} {U V : Set C2} {K : ℝ}
    (h : ChartEstimate A U K) (sub : V ⊆ U) (eq : EqOn A B V) :
    ChartEstimate B V K := by
  intro u hu
  have e : divergenceRows A u = divergenceRows B u := by
    funext x k
    unfold divergenceRows
    apply Finset.sum_congr rfl
    intro d _
    have f : (fun z => A z k d * u d.2 z) = fun z => B z k d * u d.2 z := by
      funext z
      by_cases hz : z ∈ V
      · rw [eq hz]
      rw [image_eq_zero_of_notMem_tsupport (fun a => hz (hu.inside d.2 a)),mul_zero,mul_zero]
    rw [f]
  rw [←e]
  exact h u (hu.mono sub)

theorem MatrixWeakOn.coeff_congr {A B : C2 → SystemMatrix} {w q : ChartVector}
    {U V : Set C2} (h : MatrixWeakOn A w q U) (eq : EqOn A B V)
    (supp : ∀ j, tsupport (w j) ⊆ V) : MatrixWeakOn B w q U := by
  refine ⟨h.1,?_⟩
  intro k φ hs hc ht
  have e : matrixTest A w φ k = matrixTest B w φ k := by
    funext x
    by_cases hx : x ∈ V
    · unfold matrixTest
      rw [eq hx]
    have z (j) : w j x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun a => hx (supp j a))
    simp [matrixTest,jetAction,pureJet,valueAt,z]
  rw [←e]
  exact h.2 k φ hs hc ht

theorem LocalSystemData.localize {A : C2 → SystemMatrix} {w q : ChartVector} {U : Set C2}
    {K : ℝ} (h : LocalSystemData A w q U K) {p : C2} (hp : p ∈ U) :
    ∃ (B : C2 → SystemMatrix) (v r : ChartVector) (V : Set C2),
      p ∈ V ∧ V ⊆ U ∧ EqOn A B V ∧ CompactMatrixSystem B v r V K ∧
      ∀ᶠ x in 𝓝 p, (∀ j, v j x = w j x) ∧ (∀ j, r j x = q j x) := by
  obtain ⟨ψ,sp,cp,tp,one⟩ := system_cutoff_exists (h.op.mem_nhds hp)
  let B : C2 → SystemMatrix := fun x => ψ x • A x
  have sb : ContDiff ℝ ∞ B := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact sp.contDiffAt.smul (h.coefficients x hx)
    apply (contDiffAt_const (c:=(0:SystemMatrix))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun a => hx (tp a))] with z hz
    change ψ z = 0 at hz
    simp only [B,hz,zero_smul]
  have cb : HasCompactSupport B := cp.smul_right
  obtain ⟨V,sub,op,ctr⟩ := mem_nhds_iff.mp (inter_mem (h.op.mem_nhds hp) one)
  have vu : V ⊆ U := fun _ hx => (sub hx).1
  have eq : EqOn A B V := by
    intro x hx
    have z : ψ x = 1 := (sub hx).2
    simp only [B,z,one_smul]
  obtain ⟨χ,sc,cc,tc,near⟩ := system_cutoff_exists (op.mem_nhds ctr)
  have tu := tc.trans vu
  let v := cutVector χ w
  let r := cutTestSource A χ w q
  have sv (j) : tsupport (v j) ⊆ tsupport χ :=
    tsupport_mul_subset_left (f:=χ) (g:=w j)
  have sr (j) : tsupport (r j) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    apply hx
    simp only [r,cutTestSource,image_eq_zero_of_notMem_tsupport hn,
      matrixTest_off A w j hn,zero_mul,sub_zero]
  refine ⟨B,v,r,V,ctr,vu,eq,⟨op,h.positive,sb,cb,?_,?_,h.estimate.restrict_congr vu eq,
    (h.cut_weak sc cc tu).coeff_congr eq (fun j => (sv j).trans tc)⟩,?_⟩
  · exact fun j => ⟨(h.cut_L2 sc cc tu j).1,
      cc.isCompact.of_isClosed_subset (isClosed_tsupport _) (sv j),(sv j).trans tc⟩
  · exact fun j => ⟨(h.cut_L2 sc cc tu j).2.2,
      cc.isCompact.of_isClosed_subset (isClosed_tsupport _) (sr j),(sr j).trans tc⟩
  · have eg : χ =ᶠ[𝓝 p] fun _ => (1:ℝ) := near
    filter_upwards [near,eg.eventuallyEq_nhds] with x hx hg
    constructor
    · intro j
      simp [v,cutVector,hx]
    · intro j
      simp [r,cutTestSource,hx,matrixTest,jetAction,pureJet,hg.fderiv_eq]

theorem weak_solution_localized (M : IndependentMarking) {p : Tip → Period} {s : Tip → Bool}
    (h : M.Realizes p s) (hp : ‖p‖ ≤ 1/8) (g : GaugeMetric)
    (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {f : Resolved → ℝ} (hf : ScalarSmoothOnK3 f) {u : Resolved → Period} (hu : SmoothRows u) :
    ∃ a : RealCovector,
      M.WeakAugmented g a f u (M.scalarCoeff f) (harmonicCoeff p u) ∧
      M.ChartSystem g a f u (M.scalarCoeff f) (harmonicCoeff p u) ∧
      ∀ y, let F := M.atlas.frame y
           letI : Nonempty F.index.domain := ⟨F.parameter⟩
           ∃ (H : GaugeFrame) (B : C2 → SystemMatrix) (w q : ChartVector) (V : Set C2) (K : ℝ),
             F.parameter.val ∈ V ∧ V ⊆ M.chartPatch F.index ∧
             EqOn (M.firstOrderMatrix g H F.index) B V ∧ CompactMatrixSystem B w q V K ∧
             ∀ᶠ x in 𝓝 F.parameter.val,
               (∀ j, w j x = chartComponents a F.index j x) ∧
               (∀ j, q j x = M.chartTestSource f u (M.scalarCoeff f) (harmonicCoeff p u) F.index j x) := by
  obtain ⟨a,wa,cs⟩ := M.weak_augmented_charts h hp g gap hf hu
  refine ⟨a,wa,cs,?_⟩
  intro y F
  obtain ⟨H,U,K,ctr,sub,data⟩ := M.marked_local_system h g hf hu cs y
  obtain ⟨B,w,q,V,hv,inc,eq,loc,near⟩ := data.localize ctr
  exact ⟨H,B,w,q,V,K,hv,inc.trans sub,eq,loc,near⟩

end Ricci5.Kummer.Forms.IndependentMarking
