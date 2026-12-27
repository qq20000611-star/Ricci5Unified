import Ricci5.KummerCoreArithmetic
import Ricci5.KummerOrbitGramMixed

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
open CapScale


theorem compact_rate_model_mixed {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : Set Labels} (cq : IsCompact Q) {K : Set (E × C2)} (cp : IsCompact K)
    (F : Labels × E × C2 → H) (sm : ∀ x ∈ Q ×ˢ K, ContDiffAt ℝ ∞ F x)
    {U : Set H} (cu : IsCompact U) (B : H → ℝ) (sb : ∀ x ∈ U, ContDiffAt ℝ ∞ B x)
    (k n : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (p u : Labels) (v : List Labels), p+u ∈ Q → ShortLabels v → v.length = k →
      ∀ (e : E) (o : C2) {θ : ℝ}, θ ∈ Ioc (0:ℝ) (1/64) →
      ∀ x, (e,zoom o θ θ x) ∈ K → F (p+u,e,zoom o θ θ x) ∈ U →
      ∀ X : Labels → C2 → ℝ,
      (∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 u, X w y = B (F (p+w,e,zoom o θ θ y))) →
      ∀ l, Short l → l.length ≤ n → ‖jetList l (fieldLabel X u v) x‖ ≤ G := by
  have cf : ContinuousOn F (Q ×ˢ K) := fun x hx => (sm x hx).continuousAt.continuousWithinAt
  have cs := cf.preimage_isClosed_of_isClosed (cq.prod cp).isClosed cu.isClosed
  have hk : IsCompact ((Q ×ˢ K) ∩ F ⁻¹' U) :=
    (cq.prod cp).of_isClosed_subset cs inter_subset_left
  obtain ⟨G,gp,est⟩ := compact_label_rate hk (F:=B ∘ F)
    (fun x hx => (sb _ hx.2).comp x (sm _ hx.1)) k n
  refine ⟨G,gp,?_⟩
  intro p u v hq hv vk e o θ ht x hx hm X eq
  let A := (0 : C2 →L[ℝ] E).prod (stretchMap θ θ)
  have small (w : C2) (hw : ‖w‖ ≤ 1) : ‖A w‖ ≤ 1 := by
    have t : |θ| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.trans (by norm_num)
    change ‖((0:E),stretchMap θ θ w)‖ ≤ 1
    simpa [Prod.norm_def] using stretch_bound t t hw
  have add (y) : (e,o) + A y = (e,zoom o θ θ y) := by simp [A,zoom]
  refine (est p u v (e,o) A hv vk small x ?mem X ?eq).2
  case eq => simpa only [Function.comp_apply,add] using eq
  case mem =>
    rw [add]
    exact ⟨⟨hq,hx⟩,hm⟩


theorem frame_model_rate_mixed {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {d : ℝ} (hd : 0 < d) (C : ℝ) {K : Set (E × C2)} (cp : IsCompact K)
    (F : ChangeData × E → H) (sm : ContDiff ℝ ∞ F)
    {U : Set (H × C2)} (cu : IsCompact U) (B : H × C2 → ℝ) (sb : ∀ x ∈ U, ContDiffAt ℝ ∞ B x)
    (k n : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (s : Tip → Bool) (b : Tip) (j : Fin 3) (p u : Labels) (v : List Labels),
      p+u ∈ frameInterior C d s → ShortLabels v → v.length = k →
      ∀ (e : E) (o : C2) {θ : ℝ}, θ ∈ Ioc (0:ℝ) (1/64) →
      ∀ x, (e,zoom o θ θ x) ∈ K →
      (F (frameChange s b j (p+u) (p+u),e),zoom o θ θ x) ∈ U →
      ∀ X : Labels → C2 → ℝ,
      (∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 u,
        X w y = B (F (frameChange s b j (p+w) (p+u),e),zoom o θ θ y)) →
      ∀ l, Short l → l.length ≤ n → ‖jetList l (fieldLabel X u v) x‖ ≤ G := by
  let K' (i : RateIndex) := {x : (Labels × E) × C2 | x.1.1 ∈ frameInterior C d i.1 ∧ (x.1.2,x.2) ∈ K}
  have cp' (i) : IsCompact (K' i) := by
    let g := fun x : Labels × E × C2 => ((x.1,x.2.1),x.2.2)
    have e : K' i = g '' (frameInterior C d i.1 ×ˢ K) := by
      ext ⟨⟨q,e⟩,x⟩
      exact ⟨fun h => ⟨(q,e,x),h,rfl⟩,by rintro ⟨z,h,eq⟩;rw [←eq];exact h⟩
    rw [e]
    exact ((frameInterior_compact C d i.1).prod cp).image (by unfold g; fun_prop)
  let A (i : RateIndex) := fun x : Labels × (Labels × E) × C2 =>
    (F (frameChange i.1 i.2.1 i.2.2 x.1 x.2.1.1,x.2.1.2),x.2.2)
  have h (i : RateIndex) (x) (hx : x ∈ frameInterior C d i.1 ×ˢ K' i) :
      ContDiffAt ℝ ∞ (A i) x := by
    have z := frameChange_regular (x:=x) (f:=Prod.fst) (g:=fun t => t.2.1.1) contDiffAt_fst
      contDiffAt_snd.fst.fst (frameInterior_admissible hd hx.1)
      (frameInterior_admissible hd hx.2.1) i.2.1 i.2.2
    exact (sm.contDiffAt.comp x (z.prodMk contDiffAt_snd.fst.snd)).prodMk contDiffAt_snd.snd
  have aux (i : RateIndex) := compact_rate_model_mixed (E:=Labels × E) (H:=H × C2)
    (frameInterior_compact C d i.1) (cp' i) (A i) (h i) cu B sb k n
  obtain ⟨G,gp,bd⟩ := finite_uniform_rate aux
  refine ⟨G,gp,?_⟩
  intro s b j p u v hq hv vk e o θ ht x hx hm X eq l hs hl
  obtain ⟨_,le,est⟩ := bd (s,b,j)
  exact (est p u v hq hv vk (p+u,e) o ht x ⟨hq,hx⟩ hm X eq l hs hl).trans le


theorem bolt_param_rate_mixed {d : ℝ} (hd : 0 < d) (C D : ℝ) (k n : ℕ) (side : Bool) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {R : ℝ}, 0 < R → ∀ (M : Labels → IndependentMarking)
      (s : Tip → Bool) (p u : Labels) (v : List Labels), p+u ∈ frameInterior C d s → ShortLabels v → v.length = k →
      (∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s) →
      ∀ (b : Tip) (o : C2) {r θ : ℝ}, 0 < r → θ ∈ Ioc (0:ℝ) (1/64) →
      r/((M u).tip b).scale.a ≤ D → ((M u).tip b).scale.a/r ≤ D →
      ∀ x, ‖zoom o θ θ x‖ ≤ 2 → radiusSq (dilate r (zoom o θ θ x)) < ((M u).tip b).scale.a^2 →
      ∀ (j : Fin 3) (a t : C2), ‖a‖ ≤ 1 → ‖t‖ ≤ 1 → ∀ l, Short l → l.length ≤ n →
      ‖jetList l (fieldLabel (capReading M b side r o θ j a t) u v) x‖ ≤ G := by
  let K := closedBall (0:BoltData) (max D (max (D^2) 1)) ×ˢ closedBall (0:C2) 2
  have cp : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let K' := closedBall (0:ℝ × BoltData) (max D (max (D^2) 1)) ×ˢ closedBall (0:C2) 2
  have cp' : IsCompact K' := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨G,gp,bd⟩ := frame_model_rate_mixed hd C cp' (boltUpdate side) (boltUpdate_smooth side)
    cp boltValue (fun _ _ => boltValue_smooth.contDiffAt) k n
  refine ⟨G,gp,?_⟩
  intro R rp M s p u v mem hv vk real b o r θ hr ht lo hi x hx inner j a t ha ht'
  let N := (M u).tip b
  let e := (N.scale.a/r,boltData N side r j a t)
  have en := boltData_bound N side hr lo hi j ha ht'
  have h0 := real.self_of_nhds
  refine bd s b j p u v mem hv vk e o ht x ?_ ?_ _ ?_
  · refine ⟨mem_closedBall_zero_iff.mpr ?_,mem_closedBall_zero_iff.mpr hx⟩
    rw [Prod.norm_def,max_le_iff]
    exact ⟨by rw [Real.norm_of_nonneg (div_pos N.scale.ha hr).le]; exact hi.trans (le_max_left _ _),en⟩
  · dsimp only [e,N]
    rw [boltUpdate_eq rp hr h0 h0]
    exact ⟨mem_closedBall_zero_iff.mpr en,mem_closedBall_zero_iff.mpr hx⟩
  · have co : Continuous (fun y => radiusSq (dilate r (zoom o θ θ y))) :=
      radiusSq_continuous.comp ((dilate_continuous r).comp (zoom_smooth _ _ _).continuous)
    filter_upwards [co.continuousAt.eventually (gt_mem_nhds inner)] with y hy
    have ct := (frame_param_cont rp real b).1.pow 2
    filter_upwards [real,ct.eventually (lt_mem_nhds hy)] with w hw hw'
    dsimp only [e,N,capReading]
    rw [boltUpdate_eq rp hr h0 hw]
    exact bolt_value (M w) b side hr hw' j a t


theorem link_param_rate_mixed {d η : ℝ} (hd : 0 < d) (hp : 0 < η) (C D : ℝ) (k n : ℕ) (side : Bool) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {R : ℝ}, 0 < R → ∀ (M : Labels → IndependentMarking)
      (s : Tip → Bool) (p u : Labels) (v : List Labels), p+u ∈ frameInterior C d s → ShortLabels v → v.length = k →
      (∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s) →
      ∀ (b : Tip) (o : C2) {r θ : ℝ}, 0 < r → θ ∈ Ioc (0:ℝ) (1/64) →
      ((M u).tip b).scale.a/r ≤ D →
      ∀ x, ‖zoom o θ θ x‖ ≤ 2 → η ≤ ‖(zoom o θ θ x).2‖ →
      ∀ (j : Fin 3) (a t : C2), ‖a‖ ≤ 1 → ‖t‖ ≤ 1 → ∀ l, Short l → l.length ≤ n →
      ‖jetList l (fieldLabel (capReading M b side r o θ j a t) u v) x‖ ≤ G := by
  let cp := fun i : Fin 3 => linkSet_compact (linkCut η i) η (linkBound (linkCut η i) D)
  have aux (i : Fin 3 × Bool × Bool) := frame_model_rate_mixed hd C (cp i.1)
    (linkUpdate i.2.1 i.2.2) (linkUpdate_smooth _ _) (cp i.1) (linkValue side)
    (linkValue_smooth side (linkCut_size hp _).1 hp) k n
  obtain ⟨G,gp,bd⟩ := finite_uniform_rate aux
  refine ⟨G,gp,?_⟩
  intro R rp M s p u v mem hv vk real b o r θ hr ht hi x hx sep j a t ha ht' l hs hl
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
  refine est s b j p u v mem hv vk U o ht x hm ?_ _ ?_ l hs hl
  · have e0 : linkUpdate e f (frameChange s b j (p+u) (p+u),U) = U := eq.self_of_nhds
    change (linkUpdate e f (frameChange s b j (p+u) (p+u),U),z) ∈ _
    rwa [e0]
  · have g := (zoom_smooth o θ θ).continuous.continuousAt (x:=x)
    filter_upwards [g.eventually (link_value_uniform b side hr dp nz rad j a t)] with y hy
    filter_upwards [eq] with w hw
    unfold U δ
    rw [hw]
    exact hy (M w)



theorem frame_reading_rate_mixed {d m : ℝ} (hd : 0 < d) (hm : 0 < m) (C D : ℝ) (k n : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {R : ℝ}, 0 < R → ∀ (M : Labels → IndependentMarking)
      (s : Tip → Bool) (p u : Labels) (v : List Labels), p+u ∈ frameInterior C d s → ShortLabels v → v.length = k → v ≠ [] →
      (∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s) →
      ∀ b : ScaleChart m D, b.M = M u → b.a = R^8 →
      ∀ x ∈ modeBall, ∀ (j : Fin 3) (a t : C2), ‖a‖ ≤ 1 → ‖t‖ ≤ 1 → ∀ l, Short l → l.length ≤ n →
      ‖jetList l (fieldLabel (spatialReading M b.i b.o b.r b.t j a t) u v) x‖ ≤ G := by
  obtain ⟨A,ap,inner⟩ := finite_uniform_rate (bolt_param_rate_mixed hd C (max (8/m) D) k n)
  obtain ⟨B,_,outer⟩ := finite_uniform_rate (link_param_rate_mixed hd (boltWidth_pos hm) C D k n)
  refine ⟨max A B,le_max_of_le_left ap,?_⟩
  intro R rp M s p u v mem hv vk vn real
  rintro ⟨N,q,σ,F,h,det,hn,c,cp,strip,y,i,inst,o,r,t,eq,hr,ht,dom,geom⟩ em ec x hx j a w ha hw l hs hl
  change N = M u at em
  change c = R^8 at ec
  change ‖jetList l (fieldLabel (spatialReading M i o r t j a w) u v) x‖ ≤ _
  cases i with
  | window k =>
    obtain ⟨_,tr⟩ := geom
    subst t
    have e : fieldLabel (spatialReading M (.window k) o r r j a w) u v = 0 := by
      funext z
      have f : (fun q => spatialReading M (.window k) o r r j a w q z) =
          fun _ => frameRead j a w (N.scaledFrame (.window k) o r r z) := by
        funext q
        unfold spatialReading
        congr 1
      rw [fieldLabel,f,labelJet_constant vn];rfl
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
      exact (bd rp M s p u v mem hv vk real b f pos th lo hi x zn ins j a w ha hw l hs hl).trans
        (le.trans (le_max_left _ _))
    obtain ⟨_,le,bd⟩ := outer side
    have dp := pos_of_mul_pos_left (((M u).tip b).scale.ha.trans_le st.2) cp.le
    have hi := (div_le_iff₀ pos).mpr (st.2.trans (mul_le_mul_of_nonneg_left ar dp.le))
    exact (bd rp M s p u v mem hv vk real b f pos th hi x zn far j a w ha hw l hs hl).trans
      (le.trans (le_max_right _ _))


end Ricci5.Kummer.Forms.IndependentMarking
