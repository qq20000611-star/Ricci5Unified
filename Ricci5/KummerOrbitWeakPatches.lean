import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitWeakFamily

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
local instance : AddCommGroup Two := (inferInstance : NormedAddCommGroup Two).toAddCommGroup
open Metric


/-- The same scaled chart works for all iterates at a given point. -/
def OrbitPatches (M : IndependentMarking) (u : ℕ → SmoothPotentialTriple) : Prop :=
  ∀ y, ∃ (i : ChartIndex) (_ : Nonempty i.domain) (o : C2) (r t D : ℝ),
    i.chart.symm o = y ∧ 0 < r ∧ 0 < t ∧
    closedBall (0:C2) 2 ⊆ M.zoomDomain i o r t ∧
    ∀ n, SmoothWindow (chartTriple i o r t (u (n+1))) D

def CapOrbitJets (M : IndependentMarking) (u : ℕ → SmoothPotentialTriple) (a θ C : ℝ) : Prop :=
  ∀ y ∈ capZone, ∃ (b : Tip) (s : Bool) (p : affineDomain) (_ : Nonempty (ChartIndex.cap b s).domain),
    chartParam b s p = y ∧ ‖p.val.1‖ ≤ 1 ∧ radiusSq p.val < (3*coreRadius/4)^2 ∧
    let t := θ * radiusAt a y^2
    closedBall (0:C2) 2 ⊆ M.zoomDomain (.cap b s) p.val θ t ∧
    ∀ n, SmoothWindow (chartTriple (.cap b s) p.val θ t (u n)) (C * localError a y)

theorem cap_orbit_jets (Z V k J : ℝ) (jp : 0 ≤ J) {θ : ℝ} (th : θ ∈ Ioc (0:ℝ) (1/64)) :
    ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧ ∀ a ∈ Ioo (0:ℝ) d,
    ∀ (M : IndependentMarking) {p : Labels} {s : Tip → Bool}, M.Realizes p s →
    M.densityClose → ∀ {A : Mat}, A * intersection p * Aᵀ = 1 →
    ∀ {g : GaugeMetric} {T : SmoothPotentialTriple → SmoothPotentialTriple},
    (∀ b, M.SolvesBalanceStep g A b (T b)) →
    (∀ n, M.WeightedEnergyBall a k (T^[n] originTriple)) →
    (∀ n, M.criticalEnergy a (T^[n] originTriple) ≤ J*(errorSize a)^2) →
    M.CapFrameBound a Z θ → M.CapSources A a V →
    M.CapOrbitJets (fun n => T^[n] originTriple) a θ C := by
  obtain ⟨L,W,compact,ell,wp,rows⟩ := frame_to_rows Z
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
  have geom := src.geometry small th (rows M h det small th frame)
  intro y hy
  obtain ⟨b,side,q,inst,eq,hq,hs,reg⟩ := geom y hy
  subst y
  let y := chartParam b side q
  refine ⟨b,side,q,inst,rfl,hq,hs,reg.1,?_⟩
  intro n
  have rp : 0 < radiusAt a y := ha.1.trans_le (radius_lower ha.1 y)
  obtain ⟨dn,du,_⟩ := localError_size ha.1 y
  have step := bd a ⟨ha.1,ad⟩ M h det hn sol n (fun j _ => stay j) (.cap b side) q.val
    th.1 (mul_pos th.1 (pow_pos rp _)) (mul_nonneg fp dn)
    (mul_le_mul_of_nonneg_left du fp) (mul_nonneg up dn) reg
    (fun j _ => M.cap_mass_input h small b side q hs hq th (mass j))
  rw [← add_mul,← mul_assoc] at step
  exact step

theorem CapOrbitJets.patches {M : IndependentMarking} {u : ℕ → SmoothPotentialTriple}
    {R θ τ C D : ℝ} (hr : 0 < R) (ht : 0 < θ) (hp : 0 < τ)
    (cap : M.CapOrbitJets u (R^8) τ C)
    (far : ∀ y, y ∉ capZone → M.OuterWindow R θ y)
    (win : ∀ n, M.WindowBounds (u (n+1)) D) : M.OrbitPatches u := by
  intro y
  have ap := pow_pos hr 8
  have rp := ap.trans_le (radius_lower ap y)
  by_cases hy : y ∈ capZone
  · obtain ⟨b,s,p,inst,eq,_,_,dom,reg⟩ := cap y hy
    exact ⟨.cap b s,inst,p.val,τ,τ*radiusAt (R^8) y^2,C*localError (R^8) y,
      ((ChartIndex.cap b s).chart_symm_param p).trans eq,hp,mul_pos hp (pow_pos rp _),
      dom,fun n => reg (n+1)⟩
  obtain ⟨_,w,inst,o,eq,dom⟩ := far y hy
  let r := θ*radiusAt (R^8) y
  have rpos : 0 < r := mul_pos ht rp
  exact ⟨.window w,inst,o,r,r,D/r^4,eq,rpos,rpos,dom,fun n => win n w o rpos dom⟩

/-- Every point admits a fixed chart with uniform order-eight integral bounds. -/
theorem prescribed_weak_patches {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d r K L H : ℝ, 0 ≤ H ∧ 0 < d ∧ 0 < r ∧ 0 < K ∧ 0 ≤ L ∧
    ∀ R ∈ Ioo (0:ℝ) r, ∀ p : Labels, (∀ b, magnitude (p b) ∈ Icc c C) →
    ∃ (s : Tip → Bool) (M : Labels → IndependentMarking) (P : BackgroundScale),
      (∀ u, (M u).atlas = P) ∧
      ∀ u ∈ ball (0:Labels) d,
        let a := R^8
        let v := preimageShift a p u
        let A := normalizer a (p+v)
        let q := 4*(K*gain a)^2
        (M u).Realizes (relativePeriod a p v) s ∧
        A * intersection (relativePeriod a p v) * Aᵀ = 1 ∧
        (∀ b side i, (∫ z : ℂ, (M u).axisDensity (A i) b side z) = relativePeriod a p u b i) ∧
        q < 1/16 ∧
        ∃ (T : SmoothPotentialTriple → SmoothPotentialTriple) (X : Resolved → Fin 3 → Two),
          (∀ α γ, T α = γ ↔ (M u).SolvesBalanceStep (RealGeometry.smoothMetric P) A α γ) ∧
          (∀ n : ℕ, (M u).WeightedEnergyBall a K (T^[n] originTriple)) ∧
          (M u).OrbitPatches (fun n => T^[n] originTriple) ∧
          (M u).CapOrbitJets (fun n => T^[n] originTriple) a (1/64) H ∧
          (M u).EnergySolution A a K q (4*(L*R^60)) (fun n => T^[n] originTriple) X := by
  obtain ⟨Z,_,_,_,_,J,θ,V,_,_,tp,_,_,_,_,δ,hδ,get⟩ := prescribed_weak_iteration hc hC
  obtain ⟨_,K,d,B,L,hk,hd,hb,hl,fam⟩ := get δ ⟨hδ,le_rfl⟩
  obtain ⟨r,rp,all⟩ := fam K le_rfl
  let U := 2*(B+shiftBudget (shiftFactor c C) (coreFactor c) B L)+1
  have up : 0 ≤ U := by
    have sb := shiftBudget_nonneg (D:=shiftFactor c C) (le_max_left _ _) (coreFactor_pos hc) hb hl
    unfold U
    positivity
  have tau : (1/64:ℝ) ∈ Ioc (0:ℝ) (1/64) := ⟨by norm_num,le_rfl⟩
  obtain ⟨H,ε,hp,ep,jets⟩ := cap_orbit_jets Z V K U up tau
  refine ⟨d/2,min r (min ε 1),K,L,H,hp,by positivity,lt_min rp (lt_min ep zero_lt_one),hk,hl,?_⟩
  intro R hR p band
  obtain ⟨rr,rc⟩ := lt_min_iff.mp hR.2
  have he := (pow_le_of_le_one hR.1.le (lt_min_iff.mp rc).2.le
    (by decide : (8:ℕ) ≠ 0)).trans_lt (lt_min_iff.mp rc).1
  obtain ⟨s,M,P,atlas,info⟩ := all R ⟨hR.1,rr⟩ p band
  refine ⟨s,M,P,atlas,?_⟩
  intro u hu
  obtain ⟨h,hn,periods,_,det,q,src,frame,solve⟩ := info u hu
  have dd : (M u).densityClose := fun y => (det y).trans (by norm_num)
  obtain ⟨T,eq,_,_,_,_,_,_,_,_,far,win,ctrl,stay,_,X,limit⟩ := solve (RealGeometry.smoothMetric P)
  have ap := pow_pos hR.1 8
  have mass (n : ℕ) : (M u).criticalEnergy (R^8) (T^[n] originTriple) ≤ U*(errorSize (R^8))^2 := by
    cases n with
    | zero => exact ((M u).critical_origin_le h ap).trans (mul_nonneg up (sq_nonneg _))
    | succ n => exact (ctrl n).1
  have cap := jets _ ⟨ap,he⟩ (M u) h dd hn (g:=RealGeometry.smoothMetric P) (T:=T)
    (fun b => (eq b _).mp rfl) (fun n => (stay n).1) mass (frame _ tau) src
  have patches := cap.patches hR.1 tp tau.1 far (D:=J*(4*L)*R^60) (fun n => (win n).1)
  exact ⟨h,hn,periods,q,T,X,eq,fun n => (stay n).1,patches,cap,limit⟩

end Ricci5.Kummer.Forms.IndependentMarking
