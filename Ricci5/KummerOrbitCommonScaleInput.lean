import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitScaleProvenance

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

set_option synthInstance.maxHeartbeats 500000
local instance instCommonScaleInputTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

theorem uniform_iterate_critical (C K : ℝ) {k D : ℝ} (hk : 0 < k) (hd : 1 ≤ D) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ R ∈ Ioc (0:ℝ) 1, ∀ (p u : Labels) (s : Tip → Bool)
      (M : IndependentMarking), M.Realizes (relativePeriod (R^8) p u) s →
      (∀ b, magnitude (p b+u b) ≤ C) → M.densityClose → M.ShiftRegion k (D*R^8) R →
      ∀ (A : Mat), A * intersection (relativePeriod (R^8) p u) * Aᵀ = 1 →
      ∀ (g : GaugeMetric) (T : SmoothPotentialTriple → SmoothPotentialTriple),
      (∀ α, M.SolvesBalanceStep g A α (T α)) →
      (∀ n : ℕ, M.WeightedEnergyBall (R^8) K (T^[n] originTriple)) →
      ∀ n : ℕ, M.criticalEnergy (R^8) (T^[n] originTriple) ≤ U*(errorSize (R^8))^2 := by
  obtain ⟨B,bp,pos⟩ := uniform_first_critical C
  obtain ⟨L,lp,base⟩ := uniform_first_energy C
  have jp := shiftBudget_nonneg hd hk bp lp
  let U := 2*(B+shiftBudget D k B L)+8*K^4
  have up : 0 ≤ U := by unfold U; positivity
  refine ⟨U,up,?_⟩
  intro R hr p u s M h hm det reg A hn g T sol stay
  have ap := pow_pos hr.1 8
  have a := pos R hr p u s M h hm det A hn g _ (sol originTriple)
  have b := base R hr p u s M h hm det A hn g _ (sol originTriple)
  have c := (round_absorption h hr.1 hk hd reg b a (M.actual_angular h _)).2
  have step (α β) (wa : M.WeightedEnergyBall (R^8) K α) (wb : M.WeightedEnergyBall (R^8) K β) :=
    (sol α).energy_contraction (sol β) h hn det (wa.uniform h ap) (wb.uniform h ap)
  intro n
  cases n with
    | zero => exact (M.critical_origin_le h ap).trans (mul_nonneg up (sq_nonneg _))
    | succ n =>
      rw [iterate_succ_apply']
      apply (critical_total_transfer h hr.1 step (stay n)).trans
      rw [M.critical_split h ap]
      have t := Real.rpow_le_one hr.1.le hr.2 (show (0:ℝ) ≤ 13/2 by norm_num)
      have z := mul_le_mul_of_nonneg_right t
        (show 0 ≤ 8*K^4*(errorSize (R^8))^2 by positivity)
      unfold U
      linarith only [a,c,z]


theorem common_cap_rows (G : ℝ) :
    ∃ (L : Set WedgeRows) (W : ℝ), IsCompact L ∧ (∀ z ∈ L, negativeKernel z) ∧ 0 ≤ W ∧
    ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool},
    M.Realizes p s → M.densityClose → ∀ {a θ : ℝ}, a ∈ Ioc (0:ℝ) coreRadius →
      θ ∈ Ioc (0:ℝ) (1/64) → M.CapFrameBound a G θ →
    ∀ b u (q : affineDomain), ‖q.val.1‖ ≤ 1 → radiusSq q.val < (3*coreRadius/4)^2 →
    let P := M.scaledRows (.cap b u) q.val θ (θ*radiusAt a (chartParam b u q)^2)
    ∀ x ∈ closedBall (0:C2) 2, P x ∈ L ∧
      ∀ l : List C2, Short l → l ≠ [] → l.length ≤ 8 → ‖jetList l P x‖^2 ≤ W := by
  let L := capSymbol '' capFrameSet G
  have compact : IsCompact L := (cap_frame_compact G).image capSymbol.continuous
  have kn : ∀ z ∈ L, negativeKernel z := by
    rintro _ ⟨B,hb,rfl⟩
    exact cap_symbol_kernel hb
  obtain ⟨W,wp,op⟩ := bounded_clm_sq (E:=ChartTriple) (F:=WedgeRows) capSymbol G
  refine ⟨L,W,compact,kn,wp,?_⟩
  intro M p s h det a θ ha ht frame b u q hp hs
  let : Nonempty (ChartIndex.cap b u).domain := ⟨q⟩
  let i := ChartIndex.cap b u
  let t := θ * radiusAt a (chartParam b u q)^2
  have tp : 0 < t := mul_pos ht.1 (pow_pos (ha.1.trans_le (radius_lower ha.1 _)) _)
  intro _ x hx
  have mem := (M.cap_zoom_active ha b u q hs hp ht).1 hx
  have bd := frame b u q hp hs x hx
  have zero : ‖M.scaledFrame i q.val θ t x‖ ≤ G := bd [] (by simp [Short]) (by simp)
  have e : M.scaledRows i q.val θ t = capSymbol ∘ M.scaledFrame i q.val θ t :=
    M.cap_scaled_symbol b u q.val ht.1 tp
  refine ⟨⟨_,M.cap_frame_member h det b u q.val ht.1 tp mem zero,congrFun e.symm x⟩,?_⟩
  intro l ls _ len
  change ‖jetList l (M.scaledRows i q.val θ t) x‖^2 ≤ _
  rw [e,jet_linear (E:=ChartTriple) (F:=WedgeRows) l capSymbol (M.scaledFrame_smooth i q.val θ t x)]
  exact op _ (bd l ls len)


theorem CapSources.fixed_geometry {M : IndependentMarking} {A : Mat} {a W V θ : ℝ}
    {L : Set WedgeRows} (src : M.CapSources A a V) (ha : a ∈ Ioc (0:ℝ) coreRadius)
    (ht : θ ∈ Ioc (0:ℝ) (1/64)) (b : Tip) (s : Bool) [Nonempty (ChartIndex.cap b s).domain]
    (q : affineDomain) (hp : ‖q.val.1‖ ≤ 1) (hs : radiusSq q.val < (3*coreRadius/4)^2)
    (bd : let P := M.scaledRows (.cap b s) q.val θ (θ*radiusAt a (chartParam b s q)^2)
          ∀ x ∈ closedBall (0:C2) 2, P x ∈ L ∧
            ∀ l : List C2, Short l → l ≠ [] → l.length ≤ 8 → ‖jetList l P x‖^2 ≤ W) :
    M.RegularPatch A (rowEnvelope L (max W V)) (max W V)
      (max W V * localError a (chartParam b s q)) (.cap b s) q.val θ
      (θ*radiusAt a (chartParam b s q)^2) := by
  refine ⟨(M.cap_zoom_active ha b s q hs hp ht).1,
    strong_of_bounds (M.scaledRows_smooth _ _ _ _) ?_,?_⟩
  · exact fun x hx => ⟨(bd x hx).1,fun l ls ne len =>
      ((bd x hx).2 l ls ne len).trans (le_max_left _ _)⟩
  intro j x hx
  obtain ⟨sm,jet⟩ := src b s q hs hp θ ht j x hx
  exact ⟨sm,fun l ls ne len => (jet l ls ne len).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (localError_size ha.1 _).1)⟩

theorem common_cap_orbit (Z V k J : ℝ) (jp : 0 ≤ J) {θ : ℝ} (th : θ ∈ Ioc (0:ℝ) (1/64)) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ a ∈ Ioo (0:ℝ) d,
    ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool}, M.Realizes p s →
    M.densityClose → ∀ {A : Mat}, A * intersection p * Aᵀ = 1 →
    ∀ {g : GaugeMetric} {T : SmoothPotentialTriple → SmoothPotentialTriple},
    (∀ b, M.SolvesBalanceStep g A b (T b)) →
    (∀ n, M.WeightedEnergyBall a k (T^[n] originTriple)) →
    (∀ n, M.criticalEnergy a (T^[n] originTriple) ≤ J*(errorSize a)^2) →
    M.CapFrameBound a Z θ → M.CapSources A a V →
    ∀ b side [Nonempty (ChartIndex.cap b side).domain] (q : affineDomain),
      ‖q.val.1‖ ≤ 1 → radiusSq q.val < (3*coreRadius/4)^2 →
      let y := chartParam b side q
      ∀ n, SmoothWindow (chartTriple (.cap b side) q.val θ (θ*radiusAt a y^2)
        (T^[n] originTriple)) (C * localError a y) := by
  obtain ⟨L,W,compact,ell,wp,rows⟩ := common_cap_rows Z
  let F := max W V
  have fp : 0 ≤ F := le_max_of_le_left wp
  have kn : ∀ z ∈ rowEnvelope L F, negativeKernel z.1 := fun z hz => ell _ hz.1
  obtain ⟨H,hp,est⟩ := patch_prefix (envelope_compact compact F) kn fp
  obtain ⟨d,dp,bd⟩ := est k
  let U := 8*J/θ^4
  have up : 0 ≤ U := by unfold U; positivity
  refine ⟨H*(F+U),min d coreRadius,by positivity,lt_min dp (by core_bound),?_⟩
  intro a ha M p s h det A hn g T sol stay mass frame src
  obtain ⟨ad,ac⟩ := lt_min_iff.mp ha.2
  have small : a ∈ Ioc (0:ℝ) coreRadius := ⟨ha.1,ac.le⟩
  intro b side inst q hq hs y n
  have reg := src.fixed_geometry small th b side q hq hs (rows M h det small th frame b side q hq hs)
  have rp : 0 < radiusAt a y := ha.1.trans_le (radius_lower ha.1 y)
  obtain ⟨dn,du,_⟩ := localError_size ha.1 y
  have step := bd a ⟨ha.1,ad⟩ M h det hn sol n (fun j _ => stay j) (.cap b side) q.val
    th.1 (mul_pos th.1 (pow_pos rp _)) (mul_nonneg fp dn)
    (mul_le_mul_of_nonneg_left du fp) (mul_nonneg up dn) reg
    (fun j _ => M.cap_mass_input h small b side q hs hq th (mass j))
  rw [← add_mul,← mul_assoc] at step
  exact step


theorem natural_cap_sources {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ V r : ℝ, 0 ≤ V ∧ 0 < r ∧ ∀ R ∈ Ioo (0:ℝ) r,
    ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) → ∀ u : Labels, ‖u‖ ≤ c/4 →
    ∀ (M : IndependentMarking) {s : Tip → Bool}, M.Realizes (relativePeriod (R^8) p u) s →
      M.densityClose → ∀ {A : Mat}, A * intersection (relativePeriod (R^8) p u) * Aᵀ = 1 →
        M.CapSources A (R^8) V := by
  have hp : 0 < shiftFactor c C := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨V,vp,src⟩ := shell_source hp
  refine ⟨V,min coreRadius (coreFactor c),vp,lt_min (by core_bound) (coreFactor_pos hc),?_⟩
  intro R hr p band u hu M s h det A hn b side inst q
  have rp := hr.1
  obtain ⟨rc,rf⟩ := lt_min_iff.mp hr.2
  have ru : R ≤ 1 := rc.le.trans core_le_one
  have ra : R^8 ≤ R := pow_le_of_le_one rp.le ru (by decide)
  have ha : R^8 ∈ Ioc (0:ℝ) coreRadius := ⟨by positivity,ra.trans rc.le⟩
  obtain ⟨le,lo⟩ := scale_strip hc rp band hu h b
  have sh : (R^8)^2 ≤ (M.tip b).scale.S := by
    apply le_of_sq_le_sq _ (M.tip b).scale.hS.le
    rw [←pow_mul,←pow_mul]
    refine le_trans ?_ lo
    have z : R^(8*2*2) = R^(8*2*2-4) * R^4 := by rw [←pow_add]
    rw [z]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one rp.le ru (by decide : (8*2*2-4:ℕ) ≠ 0)).trans rf.le) (by positivity)
  exact src M h det hn ha b side q le sh


end Ricci5.Kummer.Forms.IndependentMarking
