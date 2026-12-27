import Ricci5.KummerOrbitCommonScaleReady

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
local instance instCommonFrameCapsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def CommonFrameCaps (M : Labels → IndependentMarking) (A : Labels → Mat)
    (T : CorrectionMap) (S : Set Labels) (b : ModeSite) (δ : ℝ) (G E : ℕ → ℕ → ℝ) : Prop :=
  ∀ u ∈ S, ∀ k n : ℕ, ∀ l, ShortLabels l → l.length ≤ k →
    ∀ x ∈ closedBall (0:C2) (1/4),
      JetCap n (fun y => relativeJet l (b.background M A) (u,y)) x (G k n) ∧
      JetCap n (relativeField T l u b) x (E k n * δ)

theorem common_frame_caps {c C θ : ℝ} (hc : 0 < c) (hC : 0 < C) (tp : 0 < θ)
    (e : ScaleParameters) :
    ∃ r : ℝ, ∃ G E : ℕ → ℕ → ℝ, 0 < r ∧ (∀ i j, 0 ≤ G i j) ∧ (∀ i j, 0 ≤ E i j) ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
      ∀ {P s M T}, NaturalScaleData e R p P s M T → ScaleSites c C R θ P →
      ∀ z : ScaleChart (relativeFloor c) (shiftFactor c C), z.a = R^8 → z.M.atlas = P → z.width θ →
        z.small ∧ CommonFrameCaps M (scaleNormalizer R p) T (e.domain c) z.site z.weight G E := by
  let d := e.d
  let K := e.K
  let L := e.L
  have hd : 0 < d := e.dp
  have hl : 0 ≤ L := e.lp
  obtain ⟨B,δ,bp,dp,low⟩ := common_scale_low hc tp C K e.Z hl
  let m := relativeFloor c
  let V := shiftFactor c C
  have mp := relativeFloor_pos hc
  have hv : 1 ≤ V := le_max_left _ _
  have vp := zero_lt_one.trans_le hv
  have kp := coreFactor_pos hc
  obtain ⟨ε,ep,lin⟩ := linear_patch_orders mp vp B
  obtain ⟨η,ηp,base⟩ := scale_patch_orders mp vp B
  obtain ⟨ρ,pp,small⟩ := gain_small B 1 (lt_min ep ηp)
  obtain ⟨sg,sgp,gg⟩ := scale_gram_mixed (d:=m) (by positivity : 0<c/4) vp (2*(C+c/4))
  choose gr grp gbd using gg
  obtain ⟨se,sep,gm⟩ := relative_gram_all_mass hc hC kp hv
  choose Q qp qbd using gm
  obtain ⟨sb,sbp,bg⟩ := background_mixed_orders hd mp C V
  choose J₀ j₀ jbd using bg
  obtain ⟨N₀,n₀,mass⟩ := natural_correction_mass (2*(C+c/4)) K L hl kp hv
  obtain ⟨τ,τp,region⟩ := relative_critical_region hc C K
  let cfg : JetConstants := ⟨m,V,d/4,coreFactor c,B,min ε η,θ,mp,by positivity,
    hv,kp,tp,N₀,n₀,J₀,gr,Q,j₀,grp,qp,by
      intro t ht n
      obtain ⟨A,ap,bd⟩ := base t ht n
      exact ⟨A,ap,fun z => bd ⟨z.b,z.seq,z.sol,z.small,z.size.trans (min_le_right _ _),z.reg,z.low⟩⟩,
    fun z => lin (fun i => ⟨(z i).b,(z i).seq,(z i).sol,(z i).small,
      (z i).size.trans (min_le_left _ _),(z i).reg,(z i).low⟩)⟩
  have qr : (1/4:ℝ) ∈ Ioo (0:ℝ) (1/2) := by constructor <;> norm_num
  choose E ep' bd using fun k n => (mixed_orders cfg k).2 _ qr n
  have kl : 0 < coreRadius := coreRadius_pos
  refine ⟨min sg (min se (min sb (min δ (min τ (min ρ (min coreRadius m)))))),
    J₀,E,by positivity,j₀,ep',?_⟩
  intro R hr p band P s M T f sites z za hm wide
  obtain ⟨rg,re,rb,rl,rt,rs,rc,rm⟩ :
      R < sg ∧ R < se ∧ R < sb ∧ R < δ ∧ R < τ ∧ R < ρ ∧ R < coreRadius ∧ R < m := by
    simpa only [lt_min_iff] using hr.2
  have rp := hr.1
  have ra : R^8 ≤ R := pow_le_of_le_one rp.le (rc.le.trans core_le_one) (by decide)
  have sc := And.intro (ra.trans rc.le) (ra.trans rm.le)
  refine ⟨by unfold ScaleChart.small; rw [za]; exact sc,?_⟩
  intro u hu
  obtain ⟨ud,uc⟩ : ‖u‖ < d/8 ∧ ‖u‖ < c/4 := lt_min_iff.mp (mem_ball_zero_iff.mp hu)
  have uh : u ∈ ball (0:Labels) d := mem_ball_zero_iff.mpr (by linarith)
  have mid : u ∈ ball (0:Labels) (d/4/2) := mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨_,_,_,_,_,_,_,_,nat⟩ := f.sol u uh
  have keep := nat
  obtain ⟨_,h,_,_,_,_,_,_,_,point,_⟩ := keep
  have real (w) (hw : w ∈ ball (0:Labels) d) :
      (M w).Realizes (relativePeriod (R^8) p w) s := by
    obtain ⟨_,_,_,_,_,_,_,_,a⟩ := f.sol w hw
    exact a.2.1
  have info : ∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s ∧
      ∀ b, magnitude ((p+w) b) ∈ Icc (c/4) (2*(C+c/4)) := by
    filter_upwards [isOpen_ball.mem_nhds hu] with w hw
    obtain ⟨a,b⟩ : ‖w‖ < d/8 ∧ ‖w‖ < c/4 := lt_min_iff.mp (mem_ball_zero_iff.mp hw)
    exact ⟨real w (mem_ball_zero_iff.mpr (by linarith)),relative_magnitude_strip band b.le⟩
  let A := scaleNormalizer R p
  have model : JointModel M A u := f.model u (mem_ball_zero_iff.mpr (by change ‖u‖ < d/2;linarith))
  have atlas := f.atlas
  have ready := f.ready hc band hu rp cfg rfl rfl sc (small R ⟨rp,rs⟩).1.le bp
    (fun b => low R ⟨rp,rl⟩ p band u uc.le b)
  obtain ⟨cover'⟩ := scale_selection (M:=M) (S:=closedBall 0 (d/4)) (JetReady cfg M A T u R)
    (by
      intro y
      obtain ⟨z,za,hp,ey,w⟩ := sites y
      obtain ⟨b,hb,_,e',_⟩ := ready z za hp w
      exact ⟨b,e'.trans ey,hb,b.common hb.em atlas _⟩)
  obtain ⟨sm,tiny,shift⟩ := region R ⟨rp,rt⟩
  have sh := shift p band u uc.le (M u) s h
  obtain ⟨intg,_,bound⟩ := mass R ⟨rp,rc.le.trans core_le_one⟩ p u s
    (M u) P (T u) nat (fun b => (relative_magnitude_strip band uc.le b).2) sh
  have normp : ‖p‖ ≤ C := (pi_norm_le_iff_of_nonneg hC.le).mpr
    (fun b => (mag_sup _).1.trans (band b).2)
  have models : ∀ᶠ w in 𝓝 u, JointModel M A w := by
    filter_upwards [isOpen_ball.mem_nhds (show u ∈ ball (0:Labels) (d/2) from
      mem_ball_zero_iff.mpr (by linarith))] with w hw
    exact f.model w hw
  let a : JetFamily cfg := ⟨M,A,T,P,u,mid,R,rp,K,_,_,_,atlas,f.data,f.smooth,
    f.law,point,sh,sm,tiny,cover',
    ⟨intg,bound⟩,fun l hs ne => qbd l.length R ⟨rp,re⟩ M P s p u atlas band uc
      (info.mono fun _ hw => hw.1) l hs ne rfl,by
      intro b hb i n v hs hl x hx
      have reg : ContDiffAt ℝ ∞ (b.site.background M A) (u,x) :=
        (model b.i b.o b.r b.t x).2
      exact ⟨(relativeJet_smooth v reg).comp (f:=fun y => (u,y)) x
        (contDiffAt_const.prodMk contDiffAt_id),jbd i n R ⟨rp,rb⟩ M s p u normp
        (mem_ball_zero_iff.mpr (by linarith)) (fun w hw => real w hw)
        models b hb.em hb.er v hs hl x hx⟩,by
      intro b hb n l hs ne j x hx
      have bd := gbd l.length n R ⟨rp,rg⟩ M P s p u atlas info l hs rfl ne b hb.em hb.er
        hb.small j x (ball_subset_closedBall (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 2) hx))
      exact ⟨(bd [] (by simp [Short]) (Nat.zero_le _)).1,fun t ht len => (bd t ht len).2⟩⟩
  obtain ⟨b,hb,eq,_,ew⟩ := ready z za hm wide
  intro k n l hs len x hx
  rw [← eq,← ew]
  exact ⟨a.bg b hb k n l hs len x (closedBall_subset_ball qr.2 hx),bd k n a b hb l hs len x hx⟩

end Ricci5.Kummer.Forms.IndependentMarking
