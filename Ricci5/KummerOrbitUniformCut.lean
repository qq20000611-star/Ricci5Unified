import Ricci5.KummerOrbitRoughSlice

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


set_option synthInstance.maxHeartbeats 160000
local instance instUniformCutTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

def applyTriple (P : C2 → CoupledRows) (Z : C2 → ChartTriple) := fun x => P x (Z x)

theorem applyTriple_reg {P : C2 → CoupledRows} {Z : C2 → ChartTriple} {x : C2}
    (hp : ContDiffAt ℝ ∞ P x) (hz : ContDiffAt ℝ ∞ Z x) :
    ContDiffAt ℝ ∞ (applyTriple P Z) x := hp.clm_apply hz

theorem applyTriple_split {P : C2 → CoupledRows} {Z : C2 → ChartTriple} {x : C2}
    (hp : ContDiffAt ℝ ∞ P x) (hz : ContDiffAt ℝ ∞ Z x) (v : C2) (l : List C2) :
    jetList (v::l) (applyTriple P Z) x =
      jetList l (applyTriple P (along v Z)) x + jetList l (applyTriple (along v P) Z) x := by
  have g : along v (applyTriple P Z) =ᶠ[𝓝 x]
      applyTriple P (along v Z) + applyTriple (along v P) Z := by
    filter_upwards [(hp.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      (hz.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y h k
    have d := (h.differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (d.clm_apply (k.differentiableAt (by simp)).hasFDerivAt).fderiv v
  exact (jet_germ l g).self_of_nhds.trans
    (jet_add l (applyTriple_reg hp (jet_smooth [v] hz)) (applyTriple_reg (jet_smooth [v] hp) hz))

theorem applyTriple_mass {K : Set C2} (hk : IsCompact K)
    {χ : C2 → ℝ} (hc : Continuous χ) {B : C2 → CoupledRows} {Z : C2 → ChartTriple}
    (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) (hz : ∀ x ∈ K, ContDiffAt ℝ ∞ Z x)
    {l : List C2} (hl : Short l) {D : ℝ}
    (bound : ∀ a b : List C2, Short a → Short b → a.length + b.length = l.length →
      massOf K χ (applyTriple (jetList a B) (jetList b Z)) ≤ D) :
    massOf K χ (jetList l (applyTriple B Z)) ≤ 4^l.length * D := by
  induction l generalizing B Z with
  | nil => simpa only [List.length_nil,pow_zero,one_mul,jetList] using
      bound [] [] (by simp [Short]) (by simp [Short]) rfl
  | cons v l ih =>
    obtain ⟨hv,hs⟩ : ‖v‖ ≤ 1 ∧ Short l := by simpa [Short] using hl
    have dB := fun x hx => jet_smooth [v] (hb x hx)
    have dZ := fun x hx => jet_smooth [v] (hz x hx)
    have p := ih hb dZ hs (by
      intro a b ha hb' eq
      exact bound a (v::b) ha (hb'.cons hv) (by simp only [List.length_cons];omega))
    have q := ih dB hz hs (by
      intro a b ha hb' eq
      exact bound (v::a) b (ha.cons hv) hb' (by simp [eq,Nat.succ_add]))
    refine (mass_add_le hk hc (fun x hx => jet_smooth l (applyTriple_reg (hb x hx) (dZ x hx)))
      (fun x hx => jet_smooth l (applyTriple_reg (dB x hx) (hz x hx)))
      (fun x hx => jet_smooth (v::l) (applyTriple_reg (hb x hx) (hz x hx)))
      (fun x hx => applyTriple_split (hb x hx) (hz x hx) v l)).trans ?_
    rw [List.length_cons,pow_succ]
    linarith only [p,q]
theorem triple_commute_mass {K : Set C2} (hk : IsCompact K) {χ : C2 → ℝ}
    (hc : Continuous χ) {P : C2 → CoupledRows} {Z : C2 → ChartTriple}
    (hp : ∀ x ∈ K, ContDiffAt ℝ ∞ P x) (hz : ∀ x ∈ K, ContDiffAt ℝ ∞ Z x)
    {l : List C2} (hl : Short l) {w : C2} (hw : ‖w‖ ≤ 1) {D : ℝ} (dp : 0 ≤ D)
    (bound : ∀ a b : List C2, Short a → Short b → a ≠ [] →
      a.length + b.length = l.length + 1 →
      massOf K χ (applyTriple (jetList a P) (jetList b Z)) ≤ D) :
    massOf K χ (along w (applyTriple P (jetList l Z))) ≤
      4^l.length * (massOf K χ (jetList (l ++ [w]) (applyTriple P Z)) + 4^l.length * D) := by
  induction l generalizing Z with
  | nil =>
    simp only [List.length_nil,pow_zero,one_mul,List.nil_append,jetList]
    exact le_add_of_nonneg_right dp
  | cons v l ih =>
    obtain ⟨hv,hs⟩ : ‖v‖ ≤ 1 ∧ Short l := by simpa [Short] using hl
    have dP := fun x hx => jet_smooth [v] (hp x hx)
    have dZ := fun x hx => jet_smooth [v] (hz x hx)
    have recu := ih dZ hs (by
      intro a b ha hb ne len
      exact bound a (v::b) ha (hb.cons hv) ne (by simp only [List.length_cons];omega))
    refine recu.trans ?_
    have sh : Short (l++[w]) := by
      intro a ha
      rcases List.mem_append.mp ha with h|h
      · exact hs a h
      · rwa [List.mem_singleton.mp h]
    have err := applyTriple_mass hk hc dP hz sh (D:=D) (by
      intro a b ha hb len
      exact bound (v::a) b (ha.cons hv) hb (by simp) (by simp at len ⊢;omega))
    have cmp := mass_sub_le hk hc
      (fun x hx => jet_smooth (v::(l++[w])) (applyTriple_reg (hp x hx) (hz x hx)))
      (fun x hx => jet_smooth (l++[w]) (applyTriple_reg (dP x hx) (hz x hx)))
      (fun x hx => jet_smooth (l++[w]) (applyTriple_reg (hp x hx) (dZ x hx))) (by
        intro x hx
        rw [Pi.sub_apply]
        exact eq_sub_of_add_eq (applyTriple_split (hp x hx) (hz x hx) v (l++[w])).symm)
    rw [List.length_append,List.length_singleton,pow_succ] at err
    rw [List.cons_append,List.length_cons,pow_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [cmp,err,massOf_nonneg K χ (jetList (v::(l++[w])) (applyTriple P Z)),
      mul_nonneg (by positivity : (0:ℝ) ≤ 4^l.length) dp]


def ballEnergyAt (o : C2) (r : ℝ) (B : C2 → Two) :=
  ∫ x in closedBall o r, ‖B x‖^2 ∂windowHaar

theorem local_coupled_cut {L : Set TripleJetData} (hl : IsCompact L)
    (kn : ∀ z ∈ L, coupledNegative z.1) (o : C2) {r R : ℝ} (hr : 0 < r) (lt : r < R) :
    ∃ H : ℝ, 0 < H ∧ ∀ (P : C2 → CoupledRows), MapsTo (tripleJet P) (closedBall o R) L →
      (∀ x ∈ closedBall o R, ContDiffAt ℝ ∞ P x) →
      ∀ (B : C2 → ChartTriple), (∀ x ∈ closedBall o R, ContDiffAt ℝ ∞ B x) →
      (∀ x ∈ closedBall o R, ∀ i, extDeriv (fun z => B z i) x = 0) →
      ∀ v : C2, ‖v‖ ≤ 1 → ∀ j : Fin 3,
      ballEnergyAt o r (rowField (along v B) j) ≤ H *
        (massOf (closedBall o R) 1 (along v (applyTriple P B)) + massOf (closedBall o R) 1 B) := by
  let χ : ContDiffBump o := ⟨(r+R)/2,R,by linarith,by linarith⟩
  have hc : ContDiff ℝ ∞ (χ : C2 → ℝ) := χ.contDiff
  have sup : tsupport (χ : C2 → ℝ) ⊆ closedBall o R := χ.tsupport_eq.subset
  have hk := isCompact_closedBall o R
  obtain ⟨ε,C,ep,cp,bd⟩ := compact_triple_symbol hl kn hk hc
  refine ⟨C/ε,div_pos cp ep,?_⟩
  intro P maps hp B hb cl v hv j
  have one (x) (hx : x ∈ closedBall o r) : (χ : C2 → ℝ) =ᶠ[𝓝 x] 1 :=
    χ.eventuallyEq_one_of_mem_ball (closedBall_subset_ball (by change r < (r+R)/2;linarith) hx)
  have sm (i : Fin 3) := cut_smooth hc sup (B:=fun z => B z i)
    (fun x hx => contDiffAt_pi.mp (hb x hx) i) v
  let A := tripleCut χ v B
  have ca : Continuous A := continuous_pi fun i =>
    continuous_iff_continuousAt.mpr fun _ => (dOne_smoothAt (sm i).1.contDiffAt).continuousAt
  have ia : IntegrableOn (fun x => ‖A x‖^2) (closedBall o R) windowHaar :=
    (ca.norm.pow 2).continuousOn.integrableOn_compact hk
  have ip : IntegrableOn (fun x => totalPf (A x)) (closedBall o R) windowHaar :=
    (totalPf_cont.comp ca).continuousOn.integrableOn_compact hk
  have zero : (∫ x in closedBall o R, totalPf (A x) ∂windowHaar) = 0 := by
    unfold totalPf
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ => cut_pf_zero _ hk (sm i).1 (sm i).2
    · exact fun i _ => (pf_continuous.comp ((continuous_apply i).comp ca)).continuousOn.integrableOn_compact hk
  have a := inner_cut_le windowHaar hk measurableSet_closedBall (closedBall_subset_closedBall lt.le)
    hc sup one (B:=fun z => B z j) (fun x hx => contDiffAt_pi.mp (hb x hx) j)
      (fun x hx => cl x hx j) v
  have row : (∫ x in closedBall o R, ‖A x j‖^2 ∂windowHaar) ≤
      ∫ x in closedBall o R, ‖A x‖^2 ∂windowHaar :=
    setIntegral_mono_on ((((continuous_apply j).comp ca).norm.pow 2).continuousOn.integrableOn_compact hk)
      ia hk.measurableSet fun x _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ j) 2
  let f := tripleCost P B v
  have di : IntegrableOn (fun x => ‖along v (applyTriple P B) x‖^2) (closedBall o R) windowHaar :=
    ContinuousOn.integrableOn_compact hk fun x hx =>
      ((jet_smooth [v] (applyTriple_reg (hp x hx) (hb x hx))).continuousAt.norm.pow 2).continuousWithinAt
  have bi : IntegrableOn (fun x => ‖B x‖^2) (closedBall o R) windowHaar :=
    ContinuousOn.integrableOn_compact hk fun x hx => ((hb x hx).continuousAt.norm.pow 2).continuousWithinAt
  have fi : IntegrableOn f (closedBall o R) windowHaar := di.add bi
  have inner : ballEnergyAt o r (rowField (along v B) j) ≤
      ∫ x in closedBall o R, ‖A x‖^2 ∂windowHaar := by
    apply le_trans _ (a.trans row)
    apply le_of_eq
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    exact congrArg (fun z : Two => ‖z‖^2)
      (row_jet [v] (hb x (closedBall_subset_closedBall lt.le hx)) j).symm
  have le (x) (hx : x ∈ closedBall o R) : ε * ‖A x‖^2 + totalPf (A x) ≤ C * f x := by
    refine (bd P maps v hv x hx (A x) (B x)).trans (mul_le_mul_of_nonneg_left ?_ cp.le)
    unfold coupledCost A f tripleCost
    rw [triple_cartan ((hp x hx).differentiableAt (by simp)) (hc.differentiable (by simp) x)
      ((hb x hx).differentiableAt (by simp)) (cl x hx),norm_smul,mul_pow,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (by rw [abs_of_nonneg χ.nonneg];exact χ.le_one))) le_rfl
  have h := setIntegral_mono_on ((ia.const_mul ε).add ip) (fi.const_mul C) hk.measurableSet le
  simp only [Pi.add_apply] at h
  rw [integral_add (ia.const_mul ε) ip,integral_const_mul,integral_const_mul,zero,add_zero] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ ep,mul_comm]
  apply (mul_le_mul_of_nonneg_left inner ep.le).trans
  apply h.trans
  apply le_of_eq
  congr 1
  simp only [massOf,Pi.one_apply,one_pow,one_mul]
  exact integral_add di bi

end Ricci5.Kummer.Forms.IndependentMarking
