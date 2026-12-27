import Ricci5.KummerTerminalHeat
import Lean.Util.CollectAxioms

/- Applications independent of the proofs in the library. -/
noncomputable section
namespace TerminalApplications
open Set Filter Topology MeasureTheory Ricci5.Kummer.Terminal

def sample : Params :=
  ⟨0,1,1,2,1/2,1/2,1/8,1/2,by norm_num,by norm_num,by decide,
    ⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩,
    ⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩⟩

theorem midpoint : Real.pi/2 ∈ Ioo (0:ℝ) Real.pi := by
  constructor <;> linarith [Real.pi_pos]

def mirror : Pattern := .pair (Real.pi/2) midpoint

theorem fits : Fits sample := by norm_num [Fits,sample]

theorem two_solvers : SingleEvent sample ∧ MirrorEvents sample midpoint :=
  ⟨a5 _,a4 _ _ rfl⟩

/-- Nonzero shared test. The homogeneous coefficient is negative and the
    forward solution, its PDE and the weighted unit-chart bound all agree. -/
theorem power (b : Pattern) :
    let f := PowerTest.force sample b
    let u := J sample b f
    initialMap sample b f 0 = -(1/4:ℝ) ∧
    (∀ v ∈ sample.strip, u.raw .v v = -((1-v.1)^4 / 4) ∧
      u.raw .t v - u.raw .zz v = (1-v.1)^3) ∧
    SolutionBoxes sample b u.raw (‖J sample b‖ * ‖f‖) := by
  dsimp only
  refine ⟨?_,?_,(forward_theory sample b).scaled fits _⟩
  · rw [PowerTest.initial]
    norm_num [PowerTest.constant,PowerTest.primitive,sample]
  intro v m
  constructor
  · rw [PowerTest.explicit b m]
    norm_num [sample]
  have e := ((J_solves (PowerTest.force sample b)).pde m).trans (PowerTest.read b m)
  simpa [heat,sample] using e

/-- The same correction kills a genuinely mixed moment of top weight
    1 + 2·2 = 5 at both reflected points, including all four endpoint slots. -/
theorem mixed_pair (v : Y sample mirror) :
    ∀ c, c = Real.pi/2 ∨ c = -(Real.pi/2) →
      mixedAt sample c 1 2 (expansion sample c (momentMap sample mirror c v) 0) +
        mixedAt sample c 1 2 (fourier sample mirror (terminalMap sample mirror v) 0) = 0 ∧
      ∀ i, (J sample mirror v).raw i (1,c) = 0 := by
  intro c h
  have hc : mirror.atEvent c := h
  exact ⟨two_solvers.2.mixed _ hc v 1 2 (by decide),fun i => (J sample mirror v).at_event hc i⟩

/-- On one event the last sine mode occurs, while there is no parity condition. -/
theorem asymmetric_trace :
    (fun x => Real.sin (3*x)) ∈ modes sample .one ∧
      (rootsH 1 4).card = 4 := by
  refine ⟨?_,two_solvers.1.roots⟩
  rw [modes_eq]
  exact Submodule.subset_span (show _ ∈ cosines sample.m ∪ sines (sample.m+1) from
    Or.inr ⟨3,by decide,by decide,by norm_num⟩)

/-- A jump in the forcing at time 1/2. Local growth is zero but the input
    is nonzero on the earlier part of the strip. -/
def pulse : Fn := {v : Point | v.1 ≤ 1/2}.indicator (fun _ => 1)

theorem pulse_input : CircleL1 sample (1/2) pulse 0 := by
  have h : IsCompact (cell sample) := isCompact_Icc.prod isCompact_Icc
  refine ⟨(integrableOn_const h.measure_lt_top.ne).indicator
    (measurableSet_le measurable_fst measurable_const),le_rfl,?_⟩
  filter_upwards with v
  intro l d
  have n : v ∉ {v : Point | v.1 ≤ 1/2} := by
    have y := (Real.sqrt_le_iff.mp d).2
    change (v.2-0)^2+(1-v.1) ≤ (1/2:ℝ)^2 at y
    change ¬ v.1 ≤ 1/2
    nlinarith [sq_nonneg (v.2-0)]
  rw [pulse,indicator_of_notMem n,abs_zero,zero_mul]

theorem pulse_derivative :
    pulse (0,0) = 1 ∧ ∃ η : ℝ, 0 < η ∧ ∀ v ∈ sample.strip, sample.ρ 0 v < η →
      HasDerivAt (fun x => periodJet sample pulse (v.1,x) 0 + circleCorrection sample pulse 0 (v.1,x))
        (periodJet sample pulse v 1 + circleCorrection sample pulse 1 v) v.2 := by
  obtain ⟨_,η,_,l,g⟩ := two_solvers.1.weak (1/2) (by norm_num)
  exact ⟨by norm_num [pulse],η,l,fun _ m d => (g pulse_input).deriv_adjusted m d⟩

/-- Independently integrate the image kernel over a full turn. The Gaussian
    mass on the line fixes the normalization of the constant Fourier mode. -/
theorem kernel_mass (p : Params) {h : ℝ} (d : 0 < h) (x : ℝ) :
    (∫ y in Ico (-Real.pi) Real.pi, periodicKernel p h (x-y)) = 1 := by
  have s := mul_pos p.speed d
  have z : (∫ y, gaussian p.a h y) = 1 := by
    have e (y : ℝ) : -(y^2)/(4*(p.a*h)) = -(4*(p.a*h))⁻¹ * y^2 := by ring
    simp_rw [gaussian,e,integral_div,integral_gaussian,div_inv_eq_mul]
    rw [show Real.pi*(4*(p.a*h)) = 4*Real.pi*(p.a*h) by ring,div_self (by positivity)]
  let g : Fn := fun v => gaussian p.a h (x-v.2)
  let I := Icc (0:ℝ) 1
  have a : IntegrableOn g (I ×ˢ univ) := by
    rw [IntegrableOn,Measure.volume_eq_prod ℝ ℝ,←Measure.prod_restrict,Measure.restrict_univ]
    exact ((Integrable.of_integral_ne_zero (z.trans_ne one_ne_zero)).comp_sub_left x).comp_snd
      (volume.restrict (Icc 0 1))
  have r : Ricci5.Kummer.Terminal.fold g = fun v => periodicKernel p h (x-v.2) := by
    ext v
    rw [Ricci5.Kummer.Terminal.fold,periodicKernel_apply]
    simp only [g,offset,Prod.snd_add,←sub_sub]
  have w := (folded_integral (show MeasurableSet I from measurableSet_Icc) a).2
  rw [r,turn,Measure.volume_eq_prod ℝ ℝ,←Measure.prod_restrict,←Measure.prod_restrict,
    Measure.restrict_univ,integral_fun_snd (fun y => gaussian p.a h (x-y)),
    integral_fun_snd (fun y => periodicKernel p h (x-y)),integral_sub_left_eq_self,z,
    measureReal_restrict_apply_univ,Real.volume_real_Icc] at w
  simpa only [sub_zero,max_eq_left zero_le_one,one_smul] using w.symm

/-- No positive-order derivative contributes to a spatially constant input. -/
theorem kernel_mean (p : Params) {h : ℝ} (d : 0 < h) (x : ℝ) (j : ℕ) :
    (∫ y in Ico (-Real.pi) Real.pi, iteratedDeriv j (periodicKernel p h) (x-y)) =
      if j = 0 then (1:ℝ) else 0 := by
  cases j with
  | zero => simpa using kernel_mass p d x
  | succ j =>
    rw [kernel_derivatives p d,integral_Ico_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
      intervalIntegral.integral_comp_sub_left]
    have c : Continuous (kernelJet p h (j+1)) :=
      continuous_iff_continuousAt.mpr fun y => (kernel_diff p d (j+1) y).continuousAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => kernel_diff p d j y)
      (c.intervalIntegrable _ _),
      show x - -Real.pi = x-Real.pi+period by unfold period; ring,
      kernel_periodic p h j _,sub_self,ite_eq_right (Nat.succ_ne_zero j)]

theorem pulse_integral {u : Point} {j : ℕ} (v : 1/2 < u.1)
    (l : IntegrableOn (periodSource sample pulse u j) (turn (prior sample u))) :
    periodJet sample pulse u j = if j = 0 then (1/2:ℝ) else 0 := by
  rw [IntegrableOn,turn,Measure.volume_eq_prod ℝ ℝ,←Measure.prod_restrict] at l
  rw [periodJet,turn,Measure.volume_eq_prod ℝ ℝ,←Measure.prod_restrict,integral_prod _ l]
  let f : ℝ → ℝ := fun _ => if j = 0 then 1 else 0
  let g := (Iic (1/2:ℝ)).indicator f
  have y : EqOn (fun t => ∫ x in Ico (-Real.pi) Real.pi, periodSource sample pulse u j (t,x))
      g (prior sample u) := by
    intro t i
    have k (x : ℝ) : pulse (t,x) = (Iic (1/2:ℝ)).indicator (fun _ => (1:ℝ)) t := rfl
    simp only [periodSource,k,integral_mul_const,kernel_mean sample (sub_pos.mpr i.2)]
    by_cases e : t ∈ Iic (1/2:ℝ)
    · simp only [g,f,indicator_of_mem e,mul_one]
    simp only [g,indicator_of_notMem e,mul_zero]
  have o : prior sample u ∩ Iic (1/2:ℝ) = Icc 0 (1/2:ℝ) := by
    ext t
    change ((0 ≤ t ∧ t < u.1) ∧ t ≤ 1/2) ↔ 0 ≤ t ∧ t ≤ 1/2
    exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.trans_lt v⟩,a.2⟩⟩
  rw [setIntegral_congr_fun (show MeasurableSet (prior sample u) from measurableSet_Ico) y]
  unfold g f
  rw [setIntegral_indicator measurableSet_Iic,o,setIntegral_const,Real.volume_real_Icc]
  split <;> norm_num

theorem pulse_adjustment : circleAdjustment sample pulse = PowerTest.constant sample (-(1/2)) := by
  obtain ⟨_,_,_,_,a⟩ := two_solvers.1.weak (1/2) (by norm_num)
  apply (table_bijective sample Pattern.one.atCenter).1
  rw [circleAdjustment,solveTable_apply]
  ext j
  have h : 1/2 < (event sample 0).1 := by change (1:ℝ)/2 < 1; norm_num
  rw [Pi.neg_apply,circleMoments,pulse_integral h ((a pulse_input).integrable j (by omega)),
    table_apply,PowerTest.constant_jet]
  split <;> norm_num

theorem pulse_tail :
    ∃ η : ℝ, 0 < η ∧ ∀ v ∈ sample.strip, sample.ρ 0 v < η →
      ∀ j ≤ 1, periodJet sample pulse v j + circleCorrection sample pulse j v = 0 := by
  obtain ⟨_,η,_,i,a⟩ := two_solvers.1.weak (1/2) (by norm_num)
  refine ⟨min η (1/2),lt_min i (by norm_num),?_⟩
  intro v l d j b
  have r : 1/2 < v.1 := by
    have y := (Real.sqrt_le_iff.mp (d.le.trans (min_le_right _ _))).2
    change (v.2-0)^2+(1-v.1) ≤ (1/2:ℝ)^2 at y
    nlinarith [sq_nonneg (v.2-0)]
  rw [pulse_integral r ((a pulse_input).near v l (d.trans_le (min_le_left _ _)) j b).1,
    circleCorrection,pulse_adjustment,PowerTest.constant_jet]
  split <;> norm_num

/-- A concrete matrix coupling with all four entries nonzero. -/
def react (p : Params) (r : ℝ) : Coefficients (Fin 2) :=
  ⟨fun _ => p.a,0,fun _ _ _ => r⟩

theorem reaction_bound (p : Params) (b : Pattern) {r : ℝ} (nr : 0 ≤ r) :
    (react p r).Controlled p b r r := by
  have z : (react p r).defect p = 0 := funext fun _ => sub_self _
  have s {D : Set Point} {v : ℝ} (l : 0 < v) : (react p r).Size p D v r := by
    refine ⟨z.symm ▸ (Source.zero _ _ 2 _).mono l nr,(Source.zero _ _ 1 _).mono l nr,?_⟩
    intro i j
    constructor
    · intro u _
      simp [react,abs_of_nonneg nr]
    intro u _ w _ h m _
    simp only [react,sub_self,abs_zero]
    positivity
  refine ⟨⟨fun _ _ => p.speed,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ _ => rfl,
    fun _ _ _ => rfl,?_,fun _ _ _ _ _ => rfl⟩,nr,nr,s zero_lt_one,fun _ _ _ c => s c.pos⟩
  intro _ u _
  simp [react]

theorem coupled (p : Params) (b : Pattern) :
    ∃ r : ℝ, 0 < r ∧ ∀ F : Forcing p b (Fin 2),
      ∃! e : Errors p b, Correct (seed p b 1) (react p r) (values F) e := by
  let C := threshold p b (Fin 2)
  have w : 0 < C := threshold_pos p b (Fin 2)
  let r := 1/(4*C)
  have v : 0 < r := by unfold r; positivity
  have k : C*(r+p.R^2*r) < 1 := by
    have j : p.R^2*r ≤ r := mul_le_of_le_one_left v.le (pow_le_one₀ p.radius.1.le p.radius.2)
    apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl j) w.le).trans_lt
    unfold r
    field_simp
    linarith
  exact ⟨r,v,fun F => ((heat_theory p b).robust 1).fixed _ _ _ (reaction_bound p b v.le) F k⟩

/-- The first component has eight simple zeros on the circle. There are no
    coincidences with a second-component zero, even for non-PDE errors. -/
theorem eight :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ e : Errors sample mirror, ‖e‖ ≤ ε →
      ∃ S : Finset ℝ, S.card = 8 ∧ (∀ x ∈ Icc (-Real.pi) Real.pi,
        corrected 1 e 0 .v (t,x) = 0 ↔ x ∈ S) ∧
        (∀ x, corrected 1 e 0 .v (t,x) = 0 →
          corrected 1 e 0 .z (t,x) ≠ 0 ∧ corrected 1 e 1 .v (t,x) ≠ 0) := by
  obtain ⟨d,a⟩ := two_solvers.2.uniform
  obtain ⟨_,_,_,_,l⟩ := a.late
  refine ⟨d.ε,d.pos,l.mono ?_⟩
  intro t i e v
  have u := i.2 1 zero_lt_one e (by rwa [mul_one])
  exact ⟨_,u.census.count,u.census.arc_iff,u.simple⟩

theorem signs {x : ℝ} (h : H 1 4 x = 0) :
    slopeAt sample mirror (Real.pi/2) x = slopeAt sample mirror (-(Real.pi/2)) x ∧
    heightAt sample mirror (Real.pi/2) x = -heightAt sample mirror (-(Real.pi/2)) x ∧
    heightAt sample mirror (Real.pi/2) x ≠ 0 := by
  have a := a4_signed (p:=sample) rfl (Pattern.atCenter (.pair _ midpoint)) (x:=x) h
  have b := a4_signed (p:=sample) rfl (Pattern.atNegative (.pair _ midpoint)) (x:=x) h
  simp only [Pattern.center] at a b
  unfold mirror
  refine ⟨?_,?_,a.2.2.2⟩
  · rw [a.1,b.1]
    norm_num [sample]
  rw [a.2.1,b.2.1]
  norm_num [sample]

/-- Explicit nonstationary terminal anchor. The initial drift is 1 at π/2. -/
def sine : Fn := fun u => Real.sin u.2
def cosine : Fn := fun u => Real.cos u.2

theorem drift_sine (p : Params) : ∃ M : ℝ, Anchor.Drift p sine cosine M := by
  have s : Anchor.Holder p cosine := by
    refine Anchor.Holder.from_lip zero_le_one zero_le_one (fun u _ => Real.abs_cos_le_one u.2) ?_
    intro u _ v _ h _ _ j
    rw [one_mul]
    exact (Real.abs_cos_sub_cos_le _ _).trans j.space
  obtain ⟨K,k,q⟩ := s
  refine ⟨1+K,?_,fun t _ x => Real.sin_add_two_pi x,by positivity,
    fun u _ => (Real.abs_sin_le_one u.2).trans (le_add_of_nonneg_right k),
    fun _ _ x => Real.hasDerivAt_sin x,Source.mono q zero_lt_one (by linarith)⟩
  intro u _
  simp [sine,Ricci5.Kummer.Terminal.flip]

theorem moving_anchor :
    ∃ b χ M, Anchor.Path sample sine (Real.pi/2) b ∧
      HasDerivWithinAt b (-1) sample.I 1 ∧
      ∀ h : ℝ, 0 < h → ∃ q, Anchor.Short sample q ∧ q.R < h ∧ q.T-q.t₀ < h ∧
        Anchor.LocalChange q (fun _ => 1) sine cosine M 1 ⟨Real.pi/2,b,χ⟩ midpoint := by
  obtain ⟨M,d⟩ := drift_sine sample
  have y : Anchor.Flat sample (fun _ => 1) (Real.pi/2) :=
    ⟨1,zero_lt_one,fun _ _ _ _ => rfl⟩
  obtain ⟨b,χ,v,_,_,g⟩ := two_solvers.2.anchor _ _ _ _ d y 1 zero_lt_one
  refine ⟨b,χ,M,v,(v.deriv sample.T sample.last).congr_deriv ?_,g⟩
  simp only [sine,v.terminal,Real.sin_pi_div_two]

/-- A single choice of amplitude works everywhere on the late strip. -/
theorem small_scale :
    ∃ r A : ℝ, 0 < r ∧ 0 < A ∧ ∀ᶠ t in 𝓝[<] sample.T, ∀ x,
      let W := corrected A (0 : Errors sample mirror)
      0 < halfScale W (t,x) ∧ halfScale W (t,x) ≤ Mirror.scale sample (Real.pi/2) r (t,x) ∧
      ∀ i : Fin 2, Full (Qbox 1)
        (rescaled (t,x) (Mirror.scale sample (Real.pi/2) r (t,x)) (W i))
        sample.α 0 1 (3*mag W (t,x)) := by
  obtain ⟨d,m⟩ := two_solvers.2.uniform
  obtain ⟨r,i,j⟩ := m.scales
  have a := j r i le_rfl
  obtain ⟨A,l,k⟩ := a.small
  have e : ‖(0 : Errors sample mirror)‖ ≤ d.ε*A :=
    by rw [norm_zero]; exact (mul_pos d.pos l).le
  refine ⟨r,A,i,l,d.safe.mono ?_⟩
  intro t h x
  have b := a.cylinders t h A l _ e x
  exact ⟨b.positive,k t h.toReady A l le_rfl _ e x,fun y => (b.corrected_unit y).2⟩

/-- A correction-dependent forcing. Smallness is tested at the centre of the
    ball and the Lipschitz estimate uses the actual operator norm. -/
def feedback {p : Params} {b : Pattern} (v : Forcing p b (Fin 2)) (e : Errors p b) :
    Forcing p b (Fin 2) := (1+‖e‖) • v

theorem feedback_fixed {p : Params} {b : Pattern} (v : Forcing p b (Fin 2))
    (l : ‖J p b‖ * ‖v‖ ≤ 1/2) :
    ∃! e : Errors p b, ‖e‖ ≤ 1 ∧
      Correct (seed p b 1) (react p 0) (values (feedback v e)) e := by
  have g : BracketOn (seed p b 1) (fun _ => react p 0)
      (fun e => values (feedback v e)) (feedback v) (Metric.closedBall 0 1) ‖v‖ := by
    refine ⟨?_,norm_nonneg _,?_,by linarith⟩
    · intro e _ i u _
      simp [Coefficients.perturb_apply,react,values]
    intro e _ f _
    rw [dist_eq_norm,feedback,feedback,←sub_smul,norm_smul,Real.norm_eq_abs,
      add_sub_add_left_eq_sub,mul_comm,dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le e f) (norm_nonneg v)
  refine g.center_test (seed_background _ _ _) zero_le_one ?_
  have t : feedback v 0 = v := by simp [feedback]
  rw [t]
  apply ((Jvec p b (Fin 2)).le_of_opNorm_le (Jvec_norm p b (Fin 2)) v).trans
  linarith

/-- In particular nonzero data for the preceding test exist for every pattern. -/
theorem feedback_example (p : Params) (b : Pattern) :
    ∃ v : Forcing p b (Fin 2), v ≠ 0 ∧
      ∃! e : Errors p b, ‖e‖ ≤ 1 ∧
        Correct (seed p b 1) (react p 0) (values (feedback v e)) e := by
  let F : Forcing p b (Fin 2) := fun _ => PowerTest.force p b
  have n : F ≠ 0 := by
    intro h
    have y := PowerTest.read b (show (p.t₀,0) ∈ p.strip from p.first)
    change (F 0).src (p.t₀,0) = (p.T-p.t₀)^(p.m+1) at y
    rw [h] at y
    exact (pow_pos (sub_pos.mpr p.span) (p.m+1)).ne y
  let k := ‖J p b‖ * ‖F‖
  have i : 0 < k := mul_pos (J_norm_pos _ _) (norm_pos_iff.mpr n)
  let s := (2*k)⁻¹
  have y : 0 < s := by unfold s; positivity
  refine ⟨s • F,smul_ne_zero y.ne' n,feedback_fixed _ ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos y,mul_left_comm]
  change (2*k)⁻¹ * k ≤ 1/2
  apply le_of_eq
  field_simp

/-- A genuinely non-even right hand side for the single event, at any positive
    speed. The parity of the resulting solution cannot be even either. -/
theorem asymmetric_solution (p : Params) :
    ∃ v : Y p .one, (∀ u ∈ p.strip, v.src u = (p.T-u.1)^(p.m+1)*Real.sin u.2) ∧
      ¬ evenOn p ((J p .one v).raw .v) := by
  have y : Anchor.Holder p sine := by
    refine Anchor.Holder.from_lip zero_le_one zero_le_one (fun u _ => Real.abs_sin_le_one u.2) ?_
    intro u _ v _ h _ _ j
    rw [one_mul]
    exact (Real.abs_sin_sub_sin_le _ _).trans j.space
  obtain ⟨M,n,z⟩ := y
  have d := PowerTest.datum p .one
  obtain ⟨G,g,w⟩ := d.global
  obtain ⟨L,l,l'⟩ := d.localF
  have m : Datum p .one (PowerTest.source p * sine) := by
    refine ⟨?_,fun e => (e rfl).elim,⟨2*G*M,by positivity,?_⟩,2*L*M,by positivity,?_⟩
    · intro t b x
      simp only [Pi.mul_apply,PowerTest.source_eval,sine,Real.sin_add_two_pi]
    · simpa only [GlobalF,zero_add] using Source.mul w z zero_lt_one g n
    intro c a u h
    simpa only [add_zero] using (l' c a h).mul (z.unweighted n c h) h.pos l n
  refine ⟨m.pack,fun _ h => (m.read h).symm,?_⟩
  intro e
  let u : Point := (p.t₀,Real.pi/2)
  have i : u ∈ p.strip := p.first
  have j := (J_solves m.pack).pde
  have v : (PowerTest.source p * sine) (Ricci5.Kummer.Terminal.flip u) =
      (PowerTest.source p * sine) u := by
    have h := (J p .one m.pack).deriv
    rw [m.read i,m.read (flip_mem.mpr i),←j i,←j (flip_mem.mpr i)]
    simp only [heat,h.parity e _ i,sign,one_mul]
  rw [Pi.mul_apply,Pi.mul_apply,PowerTest.source_eval,PowerTest.source_eval] at v
  simp only [u,Ricci5.Kummer.Terminal.flip,sine,Real.sin_neg,Real.sin_pi_div_two] at v
  linarith [pow_pos (sub_pos.mpr p.span) (p.m+1)]

/-- A single late interval works simultaneously for the actual unique PDE
    solutions. Only the coefficient and centre-of-ball tests involve the input. -/
theorem mirror_system (p : Params) (unit : p.a = 1) {z : ℝ} (hz : z ∈ Ioo 0 Real.pi) :
    let b := Pattern.pair z hz
    ∃ d : Mirror.Data p hz, ∃ C N : ℝ, 0 < C ∧ 0 < N ∧
      ∃ I ∈ 𝓝[<] p.T, ∀ A : ℝ, 0 < A → ∀ (P : Coefficients (Fin 2)) (G L : ℝ)
        (h : P.Controlled p b G L) (F : Forcing p b (Fin 2)),
        threshold p b (Fin 2) * (G+p.R^2*L) < 1 →
        ‖Jvec p b (Fin 2) (h.bracket (seed_background p b A) F 0)‖ ≤
          (1-‖J p b‖*perturbCost p (Fin 2) G L)*(d.ε*A) →
        ∃ e : Errors p b, Correct (seed p b A) P (values F) e ∧
          (∀ u : Errors p b, Correct (seed p b A) P (values F) u → u = e) ∧
          ‖e‖ ≤ d.ε*A ∧ ∀ t ∈ I, Mirror.LateProfile d C N A t e := by
  intro b
  obtain ⟨d,v⟩ := (a4 p hz unit).uniform
  obtain ⟨C,N,c,n,l⟩ := v.late
  let I := {t | ∀ A : ℝ, 0 < A → ∀ e : Errors p b, ‖e‖ ≤ d.ε*A →
    Mirror.LateProfile d C N A t e}
  refine ⟨d,C,N,c,n,I,l.mono (fun _ a => a.2),?_⟩
  intro A a P G L h F k j
  let q := seed_background p b A
  have y := h.whole q F k
  obtain ⟨e,r,_,w⟩ := h.iterate q F k
  have u : ‖e‖ ≤ d.ε*A := by
    apply w.trans
    rw [div_le_iff₀ (sub_pos.mpr y.small),mul_comm (d.ε*A)]
    exact j
  exact ⟨e,r,fun _ v => (h.fixed q F k).unique v r,u,fun _ i => i A a e u⟩

end TerminalApplications

#print axioms TerminalApplications.midpoint
#print axioms TerminalApplications.fits
#print axioms TerminalApplications.two_solvers
#print axioms TerminalApplications.power
#print axioms TerminalApplications.mixed_pair
#print axioms TerminalApplications.asymmetric_trace
#print axioms TerminalApplications.pulse_input
#print axioms TerminalApplications.pulse_derivative
#print axioms TerminalApplications.kernel_mass
#print axioms TerminalApplications.kernel_mean
#print axioms TerminalApplications.pulse_integral
#print axioms TerminalApplications.pulse_adjustment
#print axioms TerminalApplications.pulse_tail
#print axioms TerminalApplications.reaction_bound
#print axioms TerminalApplications.coupled
#print axioms TerminalApplications.eight
#print axioms TerminalApplications.signs
#print axioms TerminalApplications.drift_sine
#print axioms TerminalApplications.moving_anchor
#print axioms TerminalApplications.small_scale
#print axioms TerminalApplications.feedback_fixed
#print axioms TerminalApplications.feedback_example
#print axioms TerminalApplications.asymmetric_solution
#print axioms TerminalApplications.mirror_system
#print axioms Ricci5.Kummer.Terminal.a4
#print axioms Ricci5.Kummer.Terminal.a4_signed
#print axioms Ricci5.Kummer.Terminal.a4_crossing
#print axioms Ricci5.Kummer.Terminal.a5
#print axioms Ricci5.Kummer.Terminal.a5_weak
#print axioms Ricci5.Kummer.Terminal.a5_crossing
#print axioms Ricci5.Kummer.Terminal.forward_theory
#print axioms Ricci5.Kummer.Terminal.heat_theory
#print axioms Ricci5.Kummer.Terminal.fixed_theory
#print axioms Ricci5.Kummer.Terminal.J_moment
#print axioms Ricci5.Kummer.Terminal.J_mixed
#print axioms Ricci5.Kummer.Terminal.table_bijective
#print axioms Ricci5.Kummer.Terminal.kernel_derivatives
#print axioms Ricci5.Kummer.Terminal.Anchor.anchored_system
#print axioms Ricci5.Kummer.Terminal.Anchor.Motion.transform
#print axioms Ricci5.Kummer.Terminal.Mirror.Data.laws
#print axioms Ricci5.Kummer.Terminal.Mirror.Normalized.corrected_unit
#print axioms Ricci5.Kummer.Terminal.CrossingLaw.displacement
#print axioms Ricci5.Kummer.Terminal.Coefficients.Controlled.fixed
#print axioms Ricci5.Kummer.Terminal.Coefficients.Controlled.iterate
#print axioms Ricci5.Kummer.Terminal.BracketOn.center_test
#print axioms Ricci5.Kummer.Terminal.single_min
#print axioms Ricci5.Kummer.Terminal.PowerTest.explicit

/- Audit the chapter and all imported project modules, including private proofs. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let sectionFile := fun (stem : String) =>
    stem.startsWith "KummerA4" || stem.startsWith "KummerA5" || stem == "KummerTerminalHeat"
  for term in [`TerminalApplications.sample,
      `TerminalApplications.midpoint,
      `TerminalApplications.mirror,
      `TerminalApplications.fits,
      `TerminalApplications.two_solvers,
      `TerminalApplications.power,
      `TerminalApplications.mixed_pair,
      `TerminalApplications.asymmetric_trace,
      `TerminalApplications.pulse,
      `TerminalApplications.pulse_input,
      `TerminalApplications.pulse_derivative,
      `TerminalApplications.kernel_mass,
      `TerminalApplications.kernel_mean,
      `TerminalApplications.pulse_integral,
      `TerminalApplications.pulse_adjustment,
      `TerminalApplications.pulse_tail,
      `TerminalApplications.react,
      `TerminalApplications.reaction_bound,
      `TerminalApplications.coupled,
      `TerminalApplications.eight,
      `TerminalApplications.signs,
      `TerminalApplications.sine,
      `TerminalApplications.cosine,
      `TerminalApplications.drift_sine,
      `TerminalApplications.moving_anchor,
      `TerminalApplications.small_scale,
      `TerminalApplications.feedback,
      `TerminalApplications.feedback_fixed,
      `TerminalApplications.feedback_example,
      `TerminalApplications.asymmetric_solution,
      `TerminalApplications.mirror_system] do
    unless env.contains term do throwError "Missing client proof {term}"
    for ax in ← collectAxioms term do
      unless allowed.contains ax do throwError "{term} depends on {ax}"
  let mut seen : NameSet := {}
  let mut checked : NameSet := {}
  let mut chapter : NameSet := {}
  let mut thms : Nat := 0
  let mut decls : Nat := 0
  let mut mods : Nat := 0
  let mut localThms : Nat := 0
  let mut localDecls : Nat := 0
  let mut localMods : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Ricci5).isPrefixOf mod then
      let here := sectionFile mod.getString!
      if here then localMods := localMods + 1
      mods := mods + 1
      for ci in data.constants do
        if checked.contains ci.name then continue
        if let .axiomInfo _ := ci then throwError "Local axiom {ci.name}"
        if let .thmInfo _ := ci then
          thms := thms + 1
          if here then localThms := localThms + 1
        unless env.contains ci.name do throwError "Missing declaration {ci.name}"
        checked := checked.insert ci.name
        decls := decls + 1
        if here then
          chapter := chapter.insert ci.name
          localDecls := localDecls + 1
        for ax in ← collectAxioms ci.name do
          unless allowed.contains ax do throwError "{ci.name} depends on {ax}"
          seen := seen.insert ax
  let mut files : Nat := 0
  for f in ← System.FilePath.readDir "Ricci5" do
    if f.path.extension == some "lean" then
      let some stem := f.path.fileStem | throwError "Invalid file {f.path}"
      if sectionFile stem then
        unless env.header.moduleNames.contains (Name.str `Ricci5 stem) do
          throwError "Unimported A4 or A5 module {stem}"
        files := files + 1
  unless files = localMods ∧ localMods > 0 do throwError "Module count mismatch"
  let mut listed : NameSet := {}
  let mut cnt : Nat := 0
  for line in (← IO.FS.readFile "AuditNames.txt").splitOn "\n" do
    let name := line.trimAscii.toString.toName
    if chapter.contains name then
      if listed.contains name then throwError "Duplicate entry {name}"
      listed := listed.insert name
      cnt := cnt + 1
  unless localMods ≥ 197 ∧ cnt ≥ 1885 do throwError "Incomplete terminal heat audit"
  let required : List Name := [
    `Ricci5.Kummer.Terminal.a4,
    `Ricci5.Kummer.Terminal.a4_signed,
    `Ricci5.Kummer.Terminal.a4_crossing,
    `Ricci5.Kummer.Terminal.MirrorEvents,
    `Ricci5.Kummer.Terminal.Mirror.MirrorLaws,
    `Ricci5.Kummer.Terminal.Mirror.Data.laws,
    `Ricci5.Kummer.Terminal.Mirror.LateProfile,
    `Ricci5.Kummer.Terminal.Mirror.Census,
    `Ricci5.Kummer.Terminal.Mirror.Data.census,
    `Ricci5.Kummer.Terminal.Mirror.Data.simple,
    `Ricci5.Kummer.Terminal.Mirror.Minima,
    `Ricci5.Kummer.Terminal.Mirror.Data.minima,
    `Ricci5.Kummer.Terminal.Mirror.Data.bounds,
    `Ricci5.Kummer.Terminal.Mirror.Bounds.growth,
    `Ricci5.Kummer.Terminal.Mirror.ScaleLaw,
    `Ricci5.Kummer.Terminal.Mirror.Data.length_scale,
    `Ricci5.Kummer.Terminal.Mirror.scale_exterior,
    `Ricci5.Kummer.Terminal.Mirror.Aperture.normalized,
    `Ricci5.Kummer.Terminal.Mirror.Normalized.corrected_unit,
    `Ricci5.Kummer.Terminal.Mirror.Bounds.small_amplitude,
    `Ricci5.Kummer.Terminal.Anchor.anchoring,
    `Ricci5.Kummer.Terminal.Anchor.anchored_system,
    `Ricci5.Kummer.Terminal.Anchor.Motion.transform,
    `Ricci5.Kummer.Terminal.Anchor.Motion.diffeo,
    `Ricci5.Kummer.Terminal.Anchor.Path.unique,
    `Ricci5.Kummer.Terminal.Anchor.Path.localF,
    `Ricci5.Kummer.Terminal.Anchor.Aligned.local_drift,
    `Ricci5.Kummer.Terminal.Anchor.Aligned.local_top,
    `Ricci5.Kummer.Terminal.Anchor.Aligned.controlled,
    `Ricci5.Kummer.Terminal.a5,
    `Ricci5.Kummer.Terminal.a5_weak,
    `Ricci5.Kummer.Terminal.a5_crossing,
    `Ricci5.Kummer.Terminal.SingleEvent,
    `Ricci5.Kummer.Terminal.CircleL1,
    `Ricci5.Kummer.Terminal.WeakTaylor,
    `Ricci5.Kummer.Terminal.WeakTaylor.deriv_adjusted,
    `Ricci5.Kummer.Terminal.CircleL1.representative,
    `Ricci5.Kummer.Terminal.Params,
    `Ricci5.Kummer.Terminal.X,
    `Ricci5.Kummer.Terminal.Y,
    `Ricci5.Kummer.Terminal.Classical,
    `Ricci5.Kummer.Terminal.Full,
    `Ricci5.Kummer.Terminal.Tick,
    `Ricci5.Kummer.Terminal.Source,
    `Ricci5.Kummer.Terminal.X.norm_iff,
    `Ricci5.Kummer.Terminal.Y.norm_iff,
    `Ricci5.Kummer.Terminal.Coefficients.local_iff,
    `Ricci5.Kummer.Terminal.SolutionBoxes,
    `Ricci5.Kummer.Terminal.forward_theory,
    `Ricci5.Kummer.Terminal.heat_theory,
    `Ricci5.Kummer.Terminal.fixed_theory,
    `Ricci5.Kummer.Terminal.SeedTheory,
    `Ricci5.Kummer.Terminal.seed_unique_finite,
    `Ricci5.Kummer.Terminal.J,
    `Ricci5.Kummer.Terminal.J_iff,
    `Ricci5.Kummer.Terminal.J_solves,
    `Ricci5.Kummer.Terminal.J_injective,
    `Ricci5.Kummer.Terminal.J_bound,
    `Ricci5.Kummer.Terminal.Jvec_norm_eq,
    `Ricci5.Kummer.Terminal.Jvec_iff,
    `Ricci5.Kummer.Terminal.J_pointwise,
    `Ricci5.Kummer.Terminal.X.at_event,
    `Ricci5.Kummer.Terminal.momentMap,
    `Ricci5.Kummer.Terminal.terminalMap,
    `Ricci5.Kummer.Terminal.initialMap,
    `Ricci5.Kummer.Terminal.J_periodic_integral,
    `Ricci5.Kummer.Terminal.J_gaussian,
    `Ricci5.Kummer.Terminal.J_moment,
    `Ricci5.Kummer.Terminal.J_mixed,
    `Ricci5.Kummer.Terminal.periodicKernel,
    `Ricci5.Kummer.Terminal.kernel_derivatives,
    `Ricci5.Kummer.Terminal.kernel_periodic,
    `Ricci5.Kummer.Terminal.periodicKernel_pos,
    `Ricci5.Kummer.Terminal.AbsoluteJet.period_integral,
    `Ricci5.Kummer.Terminal.AbsoluteJet.iterated,
    `Ricci5.Kummer.Terminal.Q_series,
    `Ricci5.Kummer.Terminal.Initial,
    `Ricci5.Kummer.Terminal.modes_eq,
    `Ricci5.Kummer.Terminal.Pattern.diagonal,
    `Ricci5.Kummer.Terminal.table_bijective,
    `Ricci5.Kummer.Terminal.solveTable,
    `Ricci5.Kummer.Terminal.terminal_unique,
    `Ricci5.Kummer.Terminal.mirror_cancel,
    `Ricci5.Kummer.Terminal.Coefficients.Controlled.D_bound,
    `Ricci5.Kummer.Terminal.Coefficients.Controlled.iterate,
    `Ricci5.Kummer.Terminal.Coefficients.Controlled.fixed,
    `Ricci5.Kummer.Terminal.Coefficients.Controlled.fixed_iff,
    `Ricci5.Kummer.Terminal.Coefficients.Controlled.residual,
    `Ricci5.Kummer.Terminal.BracketOn.ball,
    `Ricci5.Kummer.Terminal.BracketOn.center_test,
    `Ricci5.Kummer.Terminal.Coefficients.smooth_single,
    `Ricci5.Kummer.Terminal.interlace,
    `Ricci5.Kummer.Terminal.simple_H,
    `Ricci5.Kummer.Terminal.real_root_count,
    `Ricci5.Kummer.Terminal.lower_phase,
    `Ricci5.Kummer.Terminal.single_positive,
    `Ricci5.Kummer.Terminal.single_min,
    `Ricci5.Kummer.Terminal.crossing_unique,
    `Ricci5.Kummer.Terminal.crossing_law,
    `Ricci5.Kummer.Terminal.crossing_uniform,
    `Ricci5.Kummer.Terminal.continuous_branches,
    `Ricci5.Kummer.Terminal.shifts,
    `Ricci5.Kummer.Terminal.crossing_limit,
    `Ricci5.Kummer.Terminal.correction_derivative,
    `Ricci5.Kummer.Terminal.signed_formula,
    `Ricci5.Kummer.Terminal.single_coefficients,
    `Ricci5.Kummer.Terminal.PowerTest.terminal,
    `Ricci5.Kummer.Terminal.PowerTest.initial,
    `Ricci5.Kummer.Terminal.PowerTest.explicit]
  for name in required do
    unless listed.contains name do throwError "Missing audited declaration {name}"
  logInfo m!"A4 and A5 passed. {localMods} modules, {localDecls} declarations, {localThms} theorems, {cnt} named checks including {required.length} key declarations."
  logInfo m!"Import closure passed. {mods} modules, {decls} declarations, {thms} theorems. Transitive axioms {seen.toList}."
