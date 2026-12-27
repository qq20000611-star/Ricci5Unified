import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitLinkBranches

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


theorem link_param_rate {d η : ℝ} (hd : 0 < d) (hp : 0 < η) (C D : ℝ) (n : ℕ) (side : Bool) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {R : ℝ}, 0 < R → ∀ (M : Labels → IndependentMarking)
      (s : Tip → Bool) (p u v : Labels), p+u ∈ frameInterior C d s → ‖v‖ ≤ 1 →
      (∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s) →
      ∀ (b : Tip) (o : C2) {r θ : ℝ}, 0 < r → θ ∈ Ioc (0:ℝ) (1/64) →
      ((M u).tip b).scale.a/r ≤ D →
      ∀ x, ‖zoom o θ θ x‖ ≤ 2 → η ≤ ‖(zoom o θ θ x).2‖ →
      ∀ (j : Fin 3) (a t : C2), ‖a‖ ≤ 1 → ‖t‖ ≤ 1 → ∀ l, Short l → l.length ≤ n →
      ‖jetList l (paramRate (capReading M b side r o θ j a t) u v) x‖ ≤ G := by
  let cp := fun i : Fin 3 => linkSet_compact (linkCut η i) η (linkBound (linkCut η i) D)
  have aux (i : Fin 3 × Bool × Bool) := frame_model_rate hd C (cp i.1)
    (linkUpdate i.2.1 i.2.2) (linkUpdate_smooth _ _) (cp i.1) (linkValue side)
    (linkValue_smooth side (linkCut_size hp _).1 hp) n
  obtain ⟨G,gp,bd⟩ := finite_uniform_rate aux
  refine ⟨G,gp,?_⟩
  intro R rp M s p u v mem hv real b o r θ hr ht hi x hx sep j a t ha ht' l hs hl
  let z := zoom o θ θ x
  obtain ⟨i,e,f,eq⟩ := linkUpdate_germ rp hr hp real b j z.2 a t
  obtain ⟨_,le,est⟩ := bd (i,e,f)
  let δ := linkCut η i
  have dp : 0 < δ := (linkCut_size hp i).1
  have rad : 2*δ^2 < radiusSq z := by
    apply (linkCut_size hp i).2.trans_le
    exact sep.trans (le_mul_of_one_le_right (norm_nonneg _)
      (le_add_of_nonneg_right (Complex.normSq_nonneg _)))
  have nz : z.2 ≠ 0 := norm_pos_iff.mp (hp.trans_le sep)
  let U := linkData ((M u).tip b) r δ z.2 j a t
  have hm := linkSet_mem ((M u).tip b) dp hr hi (z:=z) hx sep j ha ht'
  apply le_trans _ le
  refine est s b j p u v mem hv U o ht x hm ?_ _ ?_ l hs hl
  · have e0 : linkUpdate e f (frameChange s b j (p+u) (p+u),U) = U := eq.self_of_nhds
    change (linkUpdate e f (frameChange s b j (p+u) (p+u),U),z) ∈ _
    rwa [e0]
  · have g := (zoom_smooth o θ θ).continuous.continuousAt (x:=x)
    filter_upwards [g.eventually (link_value_uniform b side hr dp nz rad j a t)] with y hy
    filter_upwards [eq] with w hw
    unfold U δ
    rw [hw]
    exact hy (M w)


def spatialReading (M : Labels → IndependentMarking) (i : ChartIndex) (o : C2)
    (r t : ℝ) (j : Fin 3) (a b : C2) (w : Labels) (x : C2) :=
  frameRead j a b ((M w).scaledFrame i o r t x)

theorem frame_reading_rate {d m : ℝ} (hd : 0 < d) (hm : 0 < m) (C D : ℝ) (n : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {R : ℝ}, 0 < R → ∀ (M : Labels → IndependentMarking)
      (s : Tip → Bool) (p u v : Labels), p+u ∈ frameInterior C d s → ‖v‖ ≤ 1 →
      (∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s) →
      ∀ b : ScaleChart m D, b.M = M u → b.a = R^8 →
      ∀ x ∈ modeBall, ∀ (j : Fin 3) (a t : C2), ‖a‖ ≤ 1 → ‖t‖ ≤ 1 → ∀ l, Short l → l.length ≤ n →
      ‖jetList l (paramRate (spatialReading M b.i b.o b.r b.t j a t) u v) x‖ ≤ G := by
  obtain ⟨A,ap,inner⟩ := finite_uniform_rate (bolt_param_rate hd C (max (8/m) D) n)
  obtain ⟨B,_,outer⟩ := finite_uniform_rate (link_param_rate hd (boltWidth_pos hm) C D n)
  refine ⟨max A B,le_max_of_le_left ap,?_⟩
  intro R rp M s p u v mem hv real
  rintro ⟨N,q,σ,F,h,det,hn,c,cp,strip,y,i,inst,o,r,t,eq,hr,ht,dom,geom⟩ em ec x hx j a w ha hw l hs hl
  change N = M u at em
  change c = R^8 at ec
  change ‖jetList l (paramRate (spatialReading M i o r t j a w) u v) x‖ ≤ _
  cases i with
  | window k =>
    obtain ⟨_,tr⟩ := geom
    subst t
    have e : paramRate (spatialReading M (.window k) o r r j a w) u v = 0 := by
      funext z
      have f : (fun q => spatialReading M (.window k) o r r j a w q z) =
          fun _ => frameRead j a w (N.scaledFrame (.window k) o r r z) := by
        funext q
        unfold spatialReading
        congr 1
      simp [paramRate,f]
    rw [e,jet_zero,Pi.zero_apply,norm_zero]
    exact le_max_of_le_left ap
  | cap b side =>
    obtain ⟨_,ho,hsq,rr,tt⟩ := geom
    let z : affineDomain := ⟨o,hsq.trans core_three_quarters⟩
    have yz : chartParam b side z = y :=
      ((ChartIndex.cap b side).chart_symm_param z).symm.trans eq
    let ρ := radiusAt c y
    let f := frameCenter o ρ
    have ar : c ≤ ρ := radius_lower cp _
    have pos := cp.trans_le ar
    have th : (1/64:ℝ) ∈ Ioc (0:ℝ) (1/64) := ⟨by norm_num,le_rfl⟩
    have hx' := closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 2) (ball_subset_closedBall hx)
    have hz := frameRegion_mem cp b side z ho th hx'
    rw [yz] at hz
    have zn := mem_closedBall_zero_iff.mp hz.1.2
    have st := strip b
    rw [em] at st
    have er : spatialReading M (.cap b side) o r t j a w =
        capReading M b side ρ f (1/64) j a w := by
      funext q x
      rw [tt,rr,spatialReading,scaledFrame_unit _ _ _ th.1 pos]
      rfl
    rw [er]
    rcases lt_or_ge ‖(zoom f (1/64) (1/64) x).2‖ (boltWidth m) with sm|far
    · obtain ⟨lo,hi,ins⟩ := bolt_region cp ar hm st.1 st.2 hz sm
      obtain ⟨_,le,bd⟩ := inner side
      exact (bd rp M s p u v mem hv real b f pos th lo hi x zn ins j a w ha hw l hs hl).trans
        (le.trans (le_max_left _ _))
    obtain ⟨_,le,bd⟩ := outer side
    have dp := pos_of_mul_pos_left (((M u).tip b).scale.ha.trans_le st.2) cp.le
    have hi := (div_le_iff₀ pos).mpr (st.2.trans (mul_le_mul_of_nonneg_left ar dp.le))
    exact (bd rp M s p u v mem hv real b f pos th hi x zn far j a w ha hw l hs hl).trans
      (le.trans (le_max_right _ _))

end Ricci5.Kummer.Forms.IndependentMarking
