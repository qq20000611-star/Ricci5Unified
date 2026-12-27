import Ricci5.KummerAdjointCompact

variable [flatShapeData : Ricci5.Kummer.FlatShape]
/-! A finite, global set of scalar probes controlling a prescribed smooth flux.
The cyclic term has the same coefficient in all charts. -/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

abbrev FluxTriple := Fin 3 → RealFlux
abbrev ProbePoint := C2 × RowJet

def probeFlux (V : FluxTriple) (I : ChartIndex) (z : ProbePoint) : ℝ :=
  ∑ i, ∑ k, fluxChart (V i) I k z.1 * z.2 i (tangentBasis k)

def probeCycle (M : IndependentMarking) (I : ChartIndex) (z : ProbePoint) : ℝ :=
  let B := M.blockForm I z.1
  cyclicPair (B 0) (B 1) (B 2) (z.2 0) (z.2 1) (z.2 2) /
    (2 * Complex.normSq I.areaCoefficient)

def probePair (M : IndependentMarking) (I : ChartIndex) (g : Probe) (z : ProbePoint) : ℝ :=
  ∑ i, wedgeBracket (M.blockForm I z.1 i) (z.2 i) (covChart (scalarDifferential M.atlas g.val) I z.1) /
    (2 * Complex.normSq I.areaCoefficient)

theorem jet_bracket_cont {Z : Type*} [TopologicalSpace Z] {z : Z} {A : Z → Two}
    {u v : Z → ChartDual} (ha : ContinuousAt A z) (hu : ContinuousAt u z)
    (hv : ContinuousAt v z) :
    ContinuousAt (fun w => wedgeBracket (A w) (u w) (v w)) z := by
  have c (i j : Fin 4) : ContinuousAt (fun w => A w ![oriented i,oriented j]) z :=
    (ContinuousAlternatingMap.apply ℝ C2 ℝ ![oriented i,oriented j]).continuous.continuousAt.comp ha
  have d (i j : Fin 4) : ContinuousAt
      (fun w => simpleTwo (u w) (v w) ![oriented i,oriented j]) z := by
    simp only [simpleTwo_eval]
    exact ((hu.clm_apply continuousAt_const).mul (hv.clm_apply continuousAt_const)).sub
      ((hu.clm_apply continuousAt_const).mul (hv.clm_apply continuousAt_const))
  have f {B : Z → Two} (e : ∀ i j, ContinuousAt (fun w => B w ![oriented i,oriented j]) z) :
      ContinuousAt (fun w => formPf (B w)) z :=
    (((e 0 1).mul (e 2 3)).sub ((e 0 2).mul (e 1 3))).add ((e 0 3).mul (e 1 2))
  exact ((f (B:=fun w => simpleTwo (u w) (v w) + A w)
    (fun i j => (d i j).add (c i j))).sub (f d)).sub (f c)

theorem probe_controls_near (M : IndependentMarking) {V : FluxTriple}
    (hv : ∀ i, SmoothFlux (V i)) {t : ℝ}
    (sg : ∀ y x, M.adjointEquation y x →
      0 ≤ t * M.cyclicDensity y x ∧ (t * M.cyclicDensity y x = 0 → ∀ i, x i = 0))
    (y : Resolved) :
    let F := M.atlas.frame y
    ∃ b, ∀ᶠ q in 𝓝 F.parameter.val, ∀ x : RowJet, ‖x‖ = 1 →
      ProbeEstimate b ((probeFlux V F.index (q,x))^2) (t * M.probeCycle F.index (q,x))
        (fun j => M.probePair F.index j (q,x)) := by
  intro F
  have cx (x : RowJet) (i : Fin 3) : ContinuousAt (fun z : ProbePoint => z.2 i)
      (F.parameter.val,x) := ((continuous_apply i).comp continuous_snd).continuousAt
  have ca (x : RowJet) (i : Fin 3) : ContinuousAt
      (fun z : ProbePoint => M.blockForm F.index z.1 i) (F.parameter.val,x) :=
    ((M.marked_regular (e:=component i) rfl).smooth F).continuousAt.comp (f:=Prod.fst) (x:=(F.parameter.val,x)) continuousAt_fst
  apply local_probes (fun z => (probeFlux V F.index z)^2) (fun z => t * M.probeCycle F.index z)
    (M.probePair F.index) F.parameter.val (fun _ => sq_nonneg _)
  · intro x
    apply ContinuousAt.pow
    unfold probeFlux
    apply probe_sum_cont
    intro i
    apply probe_sum_cont
    intro k
    exact (((hv i F k).continuousAt).comp (f:=Prod.fst) (x:=(F.parameter.val,x)) continuousAt_fst).mul
      ((cx x i).clm_apply continuousAt_const)
  · intro x
    exact continuousAt_const.mul ((((jet_bracket_cont (ca x 0) (cx x 1) (cx x 2)).add
      (jet_bracket_cont (ca x 1) (cx x 2) (cx x 0))).add
      (jet_bracket_cont (ca x 2) (cx x 0) (cx x 1))).div_const _)
  · intro j x
    unfold probePair
    apply probe_sum_cont
    intro i
    have cg : ContinuousAt (fun z : ProbePoint =>
        covChart (scalarDifferential M.atlas j.val) F.index z.1) (F.parameter.val,x) :=
      ((scalarDifferential_smooth M.atlas j.property F).continuousAt).comp (f:=Prod.fst) (x:=(F.parameter.val,x)) continuousAt_fst
    exact (jet_bracket_cont (ca x i) (cx x i) cg).div_const _
  · intro x nx van
    have h : M.adjointEquation y x := by
      intro w
      obtain ⟨g,hg,e⟩ := test_gradient F w
      have k := van ⟨g,hg⟩
      simp only [probePair,Fin.sum_univ_three,scalarDifferential_eval M.atlas hg F,e,←add_div] at k
      exact (div_eq_zero_iff.mp k).resolve_right (area_nonzero F.index)
    exact lt_of_le_of_ne (sg y x h).1 fun eq => nx (funext ((sg y x h).2 eq.symm))

def ProbeControl (b : ProbeBound) (W D : ℝ) (P : Probe → ℝ) : Prop :=
  W ≤ probeWeight b * (D + probeWeight b * ∑ j ∈ b.2, (P j)^2)

theorem ProbeControl.mono {a b : ProbeBound} {W D : ℝ} {P : Probe → ℝ}
    (he : ProbeControl a W D P) (hw : 0 ≤ W) (h : a ≤ b) : ProbeControl b W D P := by
  have hn : probeWeight a ≤ probeWeight b := add_le_add (Nat.cast_le.mpr h.1) le_rfl
  have hs : (∑ j ∈ a.2, (P j)^2) ≤ ∑ j ∈ b.2, (P j)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg h.2 (fun _ _ _ => sq_nonneg _)
  have nn := nonneg_of_mul_nonneg_right (hw.trans he) (probeWeight_pos a)
  exact he.trans (mul_le_mul hn (add_le_add le_rfl (mul_le_mul hn hs
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (probeWeight_pos b).le)) nn (probeWeight_pos b).le)

theorem probe_rescale (M : IndependentMarking) (V : FluxTriple) (t : ℝ) (I : ChartIndex)
    (q : C2) (b : ProbeBound)
    (h : ∀ x : RowJet, ‖x‖ = 1 →
      ProbeEstimate b ((probeFlux V I (q,x))^2) (t * M.probeCycle I (q,x))
        (fun j => M.probePair I j (q,x))) (x : RowJet) :
    ProbeControl b ((probeFlux V I (q,x))^2) (t * M.probeCycle I (q,x))
      (fun j => M.probePair I j (q,x)) := by
  by_cases hx : x = 0
  · subst x
    simp [ProbeControl,probeFlux,probeCycle,cyclicPair,probePair]
  let r := ‖x‖⁻¹
  have nr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hx)
  have unit : ‖r • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos nr,show r = ‖x‖⁻¹ from rfl,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have wf : probeFlux V I (q,r • x) = r * probeFlux V I (q,x) := by
    simp only [probeFlux,Pi.smul_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have wp (j) : M.probePair I j (q,r • x) = r * M.probePair I j (q,x) := by
    simp only [probePair,Pi.smul_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have wc : M.probeCycle I (q,r • x) = r^2 * M.probeCycle I (q,x) := by
    simp only [probeCycle,cyclicPair,Pi.smul_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  have e := (div_lt_iff₀ (probeWeight_pos b)).mp (h _ unit)
  simp only [wf,wc,wp,mul_pow,←Finset.mul_sum] at e
  unfold ProbeControl
  apply le_of_mul_le_mul_left _ (pow_pos nr 2)
  exact e.le.trans_eq (by ring)


def sourceFlux (P : BackgroundScale) (V : FluxTriple) (f : RowFunctions) (y : Resolved) : ℝ :=
  ∑ i, fluxTest P (f i) (V i) y

def frameJet {y : Resolved} (F : SurfaceFrame y) (f : RowFunctions) : RowJet :=
  fun i => fderiv ℝ (inCoordinates F (f i)) F.parameter.val

theorem probeFlux_frame (P : BackgroundScale) (V : FluxTriple) {f : RowFunctions}
    (hf : ∀ i, ScalarSmoothOnK3 (f i)) {y : Resolved} (F : SurfaceFrame y) :
    probeFlux V F.index (F.parameter.val,frameJet F f) = sourceFlux P V f y := by
  apply Finset.sum_congr rfl
  intro i _
  rw [fluxTest_frame P (hf i) _ F]
  have h := congrArg (frameJet F f i) (tangentBasis.sum_repr (realFrame F (V i y)))
  simp only [map_sum,map_smul,smul_eq_mul] at h
  simp only [flux_eval]
  exact h

theorem jacobian_in_frame (M : IndependentMarking) {f g : Resolved → ℝ}
    (hf : ScalarSmoothOnK3 f) (hg : ScalarSmoothOnK3 g) (k : Fin 3)
    {y : Resolved} (F : SurfaceFrame y) (active : y ∈ F.index.active M.atlas.S) :
    M.jacobianRow f g k y =
      wedgeBracket (M.blockForm F.index F.parameter.val k)
        (fderiv ℝ (inCoordinates F f) F.parameter.val)
        (fderiv ℝ (inCoordinates F g) F.parameter.val) / (2 * Complex.normSq F.index.areaCoefficient) := by
  let a := scalarDifferential M.atlas g
  have ha : SmoothCovector a := scalarDifferential_smooth M.atlas hg
  change M.wedgeMoment (cutCov f a) (component k) y = _
  rw [M.wedgeMoment_frame (cutCov_smooth hf ha) rfl F active]
  unfold wedgeCoordinate testCoordinate
  rw [dOne_cut _ ha hf F,scalarDifferential_closed M.atlas hg F,smul_zero,zero_add,
    scalarDifferential_eval M.atlas hg F]
  rfl

theorem probePair_frame (M : IndependentMarking) {f : RowFunctions}
    (hf : ∀ i, ScalarSmoothOnK3 (f i)) {y : Resolved} (F : SurfaceFrame y)
    (active : y ∈ F.index.active M.atlas.S) (g : Probe) :
    M.probePair F.index g (F.parameter.val,frameJet F f) = M.rowTest f g.val y := by
  unfold probePair rowTest
  apply Finset.sum_congr rfl
  intro i _
  rw [M.jacobian_in_frame (hf i) g.property i F active,scalarDifferential_eval M.atlas g.property F]
  rfl

theorem probeCycle_frame (M : IndependentMarking) {f : RowFunctions}
    (hf : ∀ i, ScalarSmoothOnK3 (f i)) {y : Resolved} (F : SurfaceFrame y)
    (active : y ∈ F.index.active M.atlas.S) :
    M.probeCycle F.index (F.parameter.val,frameJet F f) = M.cyclicIntegralDensity f y := by
  have eq : M.cyclicIntegralDensity f y =
      M.jacobianRow (f 1) (f 2) 0 y + M.jacobianRow (f 2) (f 0) 1 y +
      M.jacobianRow (f 0) (f 1) 2 y := by
    rw [M.jacobian_formula (hf _) (hf _),M.jacobian_formula (hf _) (hf _),
      M.jacobian_formula (hf _) (hf _),←add_div,←add_div]
    rfl
  rw [eq,M.jacobian_in_frame (hf _) (hf _) _ F active,
    M.jacobian_in_frame (hf _) (hf _) _ F active,M.jacobian_in_frame (hf _) (hf _) _ F active,
    ←add_div,←add_div]
  rfl

theorem global_probes (M : IndependentMarking) (gap : ∀ y, adjointGap (M.wedgeDensity y))
    {V : FluxTriple} (hv : ∀ i, SmoothFlux (V i)) :
    ∃ (t : ℝ) (b : ProbeBound), ∀ y (f : RowFunctions), (∀ i, ScalarSmoothOnK3 (f i)) →
      ProbeControl b ((sourceFlux M.atlas V f y)^2) (t * M.cyclicIntegralDensity f y)
        (fun j => M.rowTest f j.val y) := by
  obtain ⟨t,sg⟩ := M.adjoint_coercive gap
  let S (b : ProbeBound) := {y | ∀ f : RowFunctions, (∀ i, ScalarSmoothOnK3 (f i)) →
    ProbeControl b ((sourceFlux M.atlas V f y)^2) (t * M.cyclicIntegralDensity f y)
      (fun j => M.rowTest f j.val y)}
  have mon : Monotone S := fun _ _ hab _ hy f hf => (hy f hf).mono (sq_nonneg _) hab
  have loc : ∀ y ∈ (univ : Set Resolved), ∃ b, S b ∈ 𝓝 y := by
    intro y _
    let F := M.atlas.frame y
    let : Nonempty F.index.domain := ⟨F.parameter⟩
    obtain ⟨b,hb⟩ := M.probe_controls_near hv sg y
    have ct : Tendsto F.chart (𝓝 y) (𝓝 F.parameter.val) := by
      rw [←F.value]
      exact F.chart.continuousAt F.in_source
    refine ⟨b,?_⟩
    filter_upwards [F.chart.open_source.mem_nhds F.in_source,
      (F.index.active_open _).mem_nhds (M.atlas.frame_active y),ct.eventually hb] with z hz ht bound
    obtain ⟨p,hp⟩ := F.index.source_rep hz
    let G : SurfaceFrame z := ⟨F.index,p,hp⟩
    intro f hf
    have h := M.probe_rescale V t F.index (F.chart z) b bound (frameJet G f)
    rw [show F.chart z = G.parameter.val from G.value] at h
    change ProbeControl b ((probeFlux V G.index (G.parameter.val,frameJet G f))^2)
      (t * M.probeCycle G.index (G.parameter.val,frameJet G f))
      (fun j => M.probePair G.index j (G.parameter.val,frameJet G f)) at h
    simpa only [probeFlux_frame M.atlas V hf G,M.probeCycle_frame hf G ht,
      M.probePair_frame hf G ht] using h
  obtain ⟨b,all⟩ := probe_cover isCompact_univ S mon loc
  exact ⟨t,b,fun y => (show y ∈ S b from interior_subset (all (mem_univ y)))⟩

end Ricci5.Kummer.Forms.IndependentMarking
