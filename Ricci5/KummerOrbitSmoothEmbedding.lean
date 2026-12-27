import Ricci5.KummerOrbitNinthInterior

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

theorem smooth_unit_shift {U : Set C2} (_hu : IsOpen U) (sub : closedBall (0:C2) 1 ⊆ U)
    {B : C2 → Two} (h : (∀ x ∈ U, ContDiffAt ℝ ∞ B x)) {m : ℕ} {E : ℝ} (bd : UnitJets B (m+1) E)
    (v : C2) : UnitJets (directionalTwo v B) m ((1+‖v‖)^2 * E) := by
  let d := 1+‖v‖
  have dp : 0 < d := by unfold d;positivity
  let w := d⁻¹ • v
  have hw : ‖w‖ ≤ 1 := by
    rw [show w = d⁻¹ • v by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp),
      inv_mul_le_iff₀ dp,mul_one]
    exact le_add_of_nonneg_left zero_le_one
  have e : directionalTwo v B = (d • ContinuousLinearMap.id ℝ Two) ∘ directionalTwo w B := by
    funext x
    change fderiv ℝ B x v = d • fderiv ℝ B x (d⁻¹ • v)
    rw [map_smul,smul_inv_smul₀ dp.ne']
  intro l hs len
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (bd (w::l) (hs.cons hw) (by simpa using len)) (sq_nonneg d))
  rw [e,ballEnergy,ballEnergy,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x hx
  dsimp only
  rw [jet_linear (B:=directionalTwo w B) l (d • ContinuousLinearMap.id ℝ Two) (jet_smooth [w] (h x (sub hx)))]
  change ‖d • jetList l (directionalTwo w B) x‖^2 = d^2 * ‖jetList l (directionalTwo w B) x‖^2
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem smooth_jet_cut_bound (l : List C2) {χ : C2 → ℝ}
    (hc : ContDiff ℝ ∞ χ) (sup : tsupport χ ⊆ closedBall (0:C2) (1/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set C2), IsOpen U → closedBall (0:C2) 1 ⊆ U →
      ∀ (B : C2 → Two), (∀ x ∈ U, ContDiffAt ℝ ∞ B x) → ∀ E : ℝ, 0 ≤ E → UnitJets B l.length E →
      ∀ a : ℝ, 0 ≤ a →
        2*a * (∫ x, ‖mixedTwo l (χ • B) x‖ ∂windowHaar) ≤ C * (a^2 + E) := by
  have lt : (1:ℝ)/2 < 1 := by norm_num
  induction l generalizing χ with
  | nil =>
    obtain ⟨C,cp,est⟩ := cut_base_bound lt hc sup
    refine ⟨C,cp,?_⟩
    intro U hu sub B h E ep en a ap
    exact (est B (fun x hx => (h x (sub hx))) a ap).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (en [] (by simp [Short]) le_rfl)) cp.le)
  | cons v l ih =>
    let ψ := fun x => fderiv ℝ χ x v
    have dc : ContDiff ℝ ∞ ψ := (hc.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
    have ds : tsupport ψ ⊆ closedBall (0:C2) (1/2) :=
      (tsupport_fderiv_apply_subset ℝ (f:=χ) v).trans sup
    obtain ⟨C,cp,first⟩ := ih hc sup
    obtain ⟨D,dp,second⟩ := ih dc ds
    let H := (1+‖v‖)^2
    have hp : 0 < H := by unfold H;positivity
    refine ⟨C*(1+H)+D,by positivity,?_⟩
    intro U hu sub B h E ep en a ap
    have prev (x) (hx : x ∈ U) : ContDiffAt ℝ ∞ (directionalTwo v B) x := jet_smooth [v] (h x hx)
    have rx := (closedBall_subset_closedBall lt.le).trans sub
    have sb := fun x hx => (h x (rx hx))
    have sd := fun x hx => (prev x (rx hx))
    have aux (l : List C2) := mixed_cut_regular l hc sup sd
    have aux' (l : List C2) := mixed_cut_regular l dc ds sb
    let F := mixedTwo l (χ • directionalTwo v B)
    let Z := mixedTwo l (ψ • B)
    have fi : Integrable F windowHaar := (aux l).1.continuous.integrable_of_hasCompactSupport (aux l).2
    have zi : Integrable Z windowHaar := (aux' l).1.continuous.integrable_of_hasCompactSupport (aux' l).2
    have le : (∫ x, ‖(F+Z) x‖ ∂windowHaar) ≤
        (∫ x, ‖F x‖ ∂windowHaar) + ∫ x, ‖Z x‖ ∂windowHaar := by
      rw [←integral_add fi.norm zi.norm]
      exact integral_mono (fi.add zi).norm (fi.norm.add zi.norm) fun x => norm_add_le _ _
    rw [mixedTwo,directional_cut hc sup sb,mixed_add l (B:=χ • directionalTwo v B) (F:=ψ • B) (aux []).1 (aux' []).1]
    refine (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 2*a)).trans ?_
    rw [mul_add,add_mul]
    apply add_le_add _ (second U hu sub B h E ep (fun l hs hl =>
      en l hs (hl.trans (by simp))) a ap)
    refine (first U hu sub _ prev (H*E) (mul_nonneg hp.le ep)
      (smooth_unit_shift hu sub h en v) a ap).trans ?_
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ cp.le
    nlinarith only [ep,mul_nonneg hp.le (sq_nonneg a)]

theorem smooth_unit_point :
    ∃ H : ℝ, 0 < H ∧ ∀ (U : Set C2), IsOpen U → closedBall (0:C2) 1 ⊆ U →
      ∀ (B : C2 → Two), (∀ x ∈ U, ContDiffAt ℝ ∞ B x) → ∀ E, 0 ≤ E → UnitJets B 4 E →
      ‖B 0‖^2 ≤ H * E := by
  obtain ⟨l,D,len,dp,test⟩ := slice_four
  let χ : ContDiffBump (0:C2) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have hc : ContDiff ℝ ∞ (χ : C2 → ℝ) := χ.contDiff
  have sup : tsupport (χ : C2 → ℝ) ⊆ closedBall (0:C2) (1/2) := χ.tsupport_eq.subset
  have lt : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨C,cp,bd⟩ := smooth_jet_cut_bound l hc sup
  refine ⟨(D*C)^2,by positivity,?_⟩
  intro U hu sub B h E ep en
  have hb := mixed_cut_regular [] hc sup (B:=B) (fun x hx =>
    (h x (sub (closedBall_subset_closedBall lt.le hx))))
  let F := (χ : C2 → ℝ) • B
  let I := ∫ x, ‖mixedTwo l F x‖ ∂windowHaar
  have e : F 0 = B 0 := by
    change χ 0 • B 0 = _
    rw [χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le),one_smul]
  have le : ‖B 0‖ ≤ D*I := by
    have z := test F hb.1 hb.2
    rw [e] at z
    exact z
  let a := ‖B 0‖/(D*C)
  have ap : 0 ≤ a := by unfold a;positivity
  have up : 2*a*I ≤ C*(a^2+E) := bd U hu sub B h E ep (len.symm ▸ en) a ap
  have id : a*(D*C) = ‖B 0‖ := div_mul_cancel₀ _ (by positivity)
  have lb : a*C ≤ I := by
    apply le_of_mul_le_mul_left _ dp
    rw [←mul_assoc,mul_comm D a,mul_assoc,id]
    exact le
  have aa : a^2 ≤ E := by
    apply le_of_mul_le_mul_left _ cp
    linarith only [up,mul_le_mul_of_nonneg_left lb ap]
  rw [←id,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left aa (sq_nonneg _)


theorem smooth_direction_list {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : C2 → E} {U : Set C2} (op : IsOpen U) (sm : ContDiffOn ℝ ∞ f U)
    {n : ℕ} (v : Fin n → C2) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ l : List C2, Short l ∧ l.length = n ∧
      ∀ x ∈ U, iteratedFDeriv ℝ n f x v = jetList l f x := by
  induction n with
  | zero => exact ⟨[],by simp [Short],rfl,fun x _ => iteratedFDeriv_zero_apply v⟩
  | succ n ih =>
    obtain ⟨l,hs,hl,eq⟩ := ih (Fin.tail v) (fun i => hv i.succ)
    refine ⟨l ++ [v 0],?_,by simp [hl],?_⟩
    · intro w hw
      rcases List.mem_append.mp hw with a|a
      · exact hs _ a
      rw [List.mem_singleton.mp a]
      exact hv 0
    intro x hx
    have e : (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) =ᶠ[𝓝 x] jetList l f :=
      Filter.Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ U from op.mem_nhds hx) fun y hy => eq y hy
    have d := (sm.contDiffAt (op.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m:=n) (by exact_mod_cast (WithTop.coe_lt_top n))
    rw [d.iteratedFDeriv_succ_apply_left',e.fderiv_eq,jet_append]
    rfl

theorem scaled_row_energy {x : C2} {c R : ℝ} (cp : 0 < c) (cl : c ≤ 1)
    (sub : MapsTo (zoom x c c) (closedBall (0:C2) 1) (closedBall (0:C2) R))
    {B : C2 → Two} (sm : ∀ z ∈ closedBall (0:C2) R, ContDiffAt ℝ ∞ B z) (l : List C2) :
    ballEnergy 1 (jetList l (B ∘ zoom x c c)) ≤ ((c*c)^2)⁻¹ * ballEnergy R (jetList l B) := by
  let S := closedBall (0:C2) R
  have hs : IsCompact S := isCompact_closedBall _ _
  let K := closedBall (0:C2) 1
  let g := zoom x c c
  let f := fun z => ‖jetList l B z‖^2
  let d := fun z => ‖jetList l (B ∘ g) z‖^2
  have hk : IsCompact K := isCompact_closedBall _ _
  have gc : ContDiff ℝ ∞ g := zoom_smooth _ _ _
  have fi : Integrable (S.indicator f) windowHaar :=
    (integrable_indicator_iff hs.measurableSet).mpr
      ((show ContinuousOn f S from fun z hz =>
        ((jet_smooth l (sm z hz)).continuousAt.norm.pow 2).continuousWithinAt).integrableOn_compact hs)
  have di : Integrable (K.indicator d) windowHaar :=
    (integrable_indicator_iff hk.measurableSet).mpr
      ((show ContinuousOn d K from fun z hz =>
        ((jet_smooth l ((sm _ (sub hz)).comp z gc.contDiffAt)).continuousAt.norm.pow 2).continuousWithinAt).integrableOn_compact hk)
  have eq : windowHaar.map g = ENNReal.ofReal ((c*c)^2)⁻¹ • windowHaar := by
    exact zoom_measure x cp cp
  have fm : Integrable (S.indicator f) (windowHaar.map g) := by
    rw [eq]; exact fi.smul_measure (by finiteness)
  have gm := gc.continuous.measurable.aemeasurable (μ:=windowHaar)
  have le : (∫ z, K.indicator d z ∂windowHaar) ≤ ∫ z, S.indicator f (g z) ∂windowHaar := by
    apply integral_mono di ((integrable_map_measure fm.aestronglyMeasurable gm).mp fm)
    intro z
    by_cases hz : z ∈ K
    · rw [Function.comp_apply,indicator_of_mem hz,indicator_of_mem (sub hz)]
      unfold d f g
      rw [jet_zoom_at l x z _ (sm _ (sub hz)),norm_smul,Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ cp.le cl)) 2
    rw [indicator_of_notMem hz]
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [integral_indicator hk.measurableSet,← integral_map gm fm.aestronglyMeasurable,eq,
    integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_indicator hs.measurableSet] at le
  exact le
set_option synthInstance.maxHeartbeats 500000
local instance instSmoothEmbeddingTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι : Type} {B : ι → C2 → ChartTriple} {n : ℕ}

theorem UniformMass.embed (m : UniformMass B (n+4))
    (sm : ∀ i, ContDiffOn ℝ ∞ (B i) modeBall) : UniformJetSup B n := by
  intro r hr
  obtain ⟨R,lt,hh⟩ := exists_between hr.2
  have sub : closedBall (0:C2) R ⊆ modeBall := closedBall_subset_ball hh
  obtain ⟨D,dp,bd⟩ := m R ⟨hr.1.trans lt,hh⟩
  obtain ⟨H,hp,point⟩ := smooth_unit_point
  let c := R-r
  have cp : 0 < c := sub_pos.mpr lt
  have cl : c ≤ 1 := by unfold c; linarith [hr.1]
  have hk := isCompact_closedBall (0:C2) R
  refine ⟨H*(((c*c)^2)⁻¹ * D),by positivity,?_⟩
  intro i l hl len x hx
  have g : MapsTo (zoom x c c) (closedBall (0:C2) 1) (closedBall (0:C2) R) := by
    intro y hy
    apply mem_closedBall_zero_iff.mpr
    change ‖x + c • y‖ ≤ R
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos cp]
    have u := mul_le_of_le_one_right cp.le (mem_closedBall_zero_iff.mp hy)
    unfold c at u
    linarith [mem_closedBall_zero_iff.mp hx]
  have a (z) (hz : z ∈ modeBall) := (sm i).contDiffAt (isOpen_ball.mem_nhds hz)
  have xb : x ∈ modeBall := closedBall_subset_ball hr.2 hx
  apply pi_sq_le
  intro j
  rw [←row_jet l (a x xb) j]
  let F := jetList l (rowField (B i) j)
  have f (z) (hz : z ∈ modeBall) : ContDiffAt ℝ ∞ F z :=
    jet_smooth l (contDiffAt_pi.mp (a z hz) j)
  have en : UnitJets (F ∘ zoom x c c) 4 (((c*c)^2)⁻¹ * D) := by
    intro u hu un
    refine (scaled_row_energy cp cl g (B:=F) (fun z hz => f z (sub hz)) u).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have sh : Short (l++u) := fun v hv => (List.mem_append.mp hv).elim (hl v) (hu v)
    refine le_trans ?_ (bd i (l++u) sh (by rw [List.length_append];omega))
    unfold F
    rw [←jet_append]
    have t := mass_compare hk (χ:=1) continuous_const
      (B:=jetList (l++u) (rowField (B i) j)) (Z:=jetList (l++u) (B i))
      (fun z hz => jet_smooth _ (contDiffAt_pi.mp (a z (sub hz)) j))
      (fun z hz => jet_smooth _ (a z (sub hz))) (D:=1) (by
        intro z hz
        rw [one_mul,row_jet _ (a z (sub hz)) j]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ _) _)
    simpa only [massOf,ballEnergy,Pi.one_apply,one_pow,one_mul] using t
  have gc : ContDiff ℝ ∞ (zoom x c c) := zoom_smooth _ _ _
  have t := point ((zoom x c c) ⁻¹' modeBall) (isOpen_ball.preimage gc.continuous)
    (fun _ hz => sub (g hz)) _ (fun z hz => (f _ hz).comp z gc.contDiffAt) _
    (by positivity) en
  have e : zoom x c c 0 = x := by change x + c • (0:C2) = x; simp
  simpa only [Function.comp_apply,e,F] using t


theorem UniformJetSup.compact (h : UniformJetSup B n)
    (sm : ∀ i, ContDiffOn ℝ ∞ (B i) modeBall) : CompactJets B n := by
  intro v x hx z hz
  have lt : dist x 0 < 1/2 := mem_ball.mp hx
  obtain ⟨r,m,l⟩ := exists_between lt
  obtain ⟨D,dp,bd⟩ := h r ⟨dist_nonneg.trans_lt m,l⟩
  let _ := two_finite
  apply cluster_of_bounds (f:=B ∘ v) (D:=Real.sqrt D) (k:=n) (z:=z)
  · filter_upwards [hz.eventually (isOpen_ball.mem_nhds hx)] with j hj
    exact ((sm (v j)).contDiffAt (isOpen_ball.mem_nhds hj)).of_le (by simp)
  · filter_upwards [hz.eventually (isOpen_ball.mem_nhds (mem_ball.mpr m))] with j hj
    intro i hi
    apply multi_norm_of_unit_ball
    intro d hd
    obtain ⟨u,hu,le,e⟩ := smooth_direction_list isOpen_ball (sm (v j)) d hd
    have y := ball_subset_closedBall hj
    rw [Function.comp_apply,e _ (closedBall_subset_ball l y)]
    exact Real.le_sqrt_of_sq_le (bd (v j) u hu (le.trans_le hi) _ y)

theorem UniformMass.compact (m : UniformMass B (n+4))
    (sm : ∀ i, ContDiffOn ℝ ∞ (B i) modeBall) : CompactJets B n :=
  (m.embed sm).compact sm

end Ricci5.Kummer.Forms.IndependentMarking
