import Ricci5.KummerOrbitTangentInterior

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

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def chainField (P : C2 → (E →L[ℝ] F)) (Z : C2 → E) := fun x => P x (Z x)

theorem chainField_reg {P : C2 → (E →L[ℝ] F)} {Z : C2 → E} {x : C2}
    (hp : ContDiffAt ℝ ∞ P x) (hz : ContDiffAt ℝ ∞ Z x) :
    ContDiffAt ℝ ∞ (chainField P Z) x := hp.clm_apply hz

theorem chainField_split {P : C2 → (E →L[ℝ] F)} {Z : C2 → E} {x : C2}
    (hp : ContDiffAt ℝ ∞ P x) (hz : ContDiffAt ℝ ∞ Z x) (v : C2) (l : List C2) :
    jetList (v::l) (chainField P Z) x =
      jetList l (chainField P (along v Z)) x + jetList l (chainField (along v P) Z) x := by
  have g : along v (chainField P Z) =ᶠ[𝓝 x]
      chainField P (along v Z) + chainField (along v P) Z := by
    filter_upwards [(hp.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      (hz.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y h k
    have d := (h.differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (d.clm_apply (k.differentiableAt (by simp)).hasFDerivAt).fderiv v
  exact (jet_germ l g).self_of_nhds.trans
    (jet_add l (chainField_reg hp (jet_smooth [v] hz)) (chainField_reg (jet_smooth [v] hp) hz))

theorem chainField_mass {K : Set C2} (hk : IsCompact K)
    {χ : C2 → ℝ} (hc : Continuous χ) {B : C2 → (E →L[ℝ] F)} {Z : C2 → E}
    (hb : ∀ x ∈ K, ContDiffAt ℝ ∞ B x) (hz : ∀ x ∈ K, ContDiffAt ℝ ∞ Z x)
    {l : List C2} (hl : Short l) {D : ℝ}
    (bound : ∀ a b : List C2, Short a → Short b → a.length + b.length = l.length →
      massOf K χ (chainField (jetList a B) (jetList b Z)) ≤ D) :
    massOf K χ (jetList l (chainField B Z)) ≤ 4^l.length * D := by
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
    refine (mass_add_le hk hc (fun x hx => jet_smooth l (chainField_reg (hb x hx) (dZ x hx)))
      (fun x hx => jet_smooth l (chainField_reg (dB x hx) (hz x hx)))
      (fun x hx => jet_smooth (v::l) (chainField_reg (hb x hx) (hz x hx)))
      (fun x hx => chainField_split (hb x hx) (hz x hx) v l)).trans ?_
    rw [List.length_cons,pow_succ]
    linarith only [p,q]

variable {ι : Type} {n : ℕ}

theorem UniformMass.chain {P : ι → C2 → E →L[ℝ] F} {Y : ι → C2 → E} {Z : ι → C2 → F}
    (h : UniformMass Y n) (p : UniformJetSup P n)
    (sp : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (P i) x)
    (sy : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (Y i) x)
    (eq : ∀ i, EqOn (Z i) (chainField (P i) (Y i)) modeBall) : UniformMass Z n := by
  intro r hr
  obtain ⟨A,ap,low⟩ := h r hr
  obtain ⟨D,dp,coef⟩ := p r hr
  have sub : closedBall (0:C2) r ⊆ modeBall := closedBall_subset_ball hr.2
  have hk := isCompact_closedBall (0:C2) r
  refine ⟨4^n*(D*A),by positivity,?_⟩
  intro i l hs hl
  have e : massOf (closedBall 0 r) 1 (jetList l (Z i)) =
      massOf (closedBall 0 r) 1 (jetList l (chainField (P i) (Y i))) := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    have g := jet_germ l ((eq i).eventuallyEq_of_mem (isOpen_ball.mem_nhds (sub hx)))
    simp only [g.self_of_nhds]
  rw [e]
  have a := fun x hx => sp i x (sub hx)
  have b := fun x hx => sy i x (sub hx)
  refine le_trans (chainField_mass hk (χ:=1) continuous_const a b hs (D:=D*A) ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity))
  intro u v hu hv len
  have au := fun x hx => jet_smooth u (a x hx)
  have bv := fun x hx => jet_smooth v (b x hx)
  refine le_trans (mass_compare hk (χ:=1) continuous_const
    (fun x hx => chainField_reg (au x hx) (bv x hx)) bv (D:=D) ?_)
    (mul_le_mul_of_nonneg_left (low i v hv (by omega)) dp)
  intro x hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (coef i u hu (by omega) x hx) (sq_nonneg _))
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) _

theorem UniformMass.sum_eq {P Y Z : ι → C2 → E} (p : UniformMass P n) (h : UniformMass Y n)
    (sp : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (P i) x)
    (sy : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (Y i) x)
    (eq : ∀ i, EqOn (Z i) (P i + Y i) modeBall) : UniformMass Z n := by
  intro r hr
  obtain ⟨A,ap,low⟩ := h r hr
  obtain ⟨D,dp,coef⟩ := p r hr
  have sub : closedBall (0:C2) r ⊆ modeBall := closedBall_subset_ball hr.2
  refine ⟨2*D+2*A,by positivity,?_⟩
  intro i l hs hl
  have g (x) (hx : x ∈ closedBall (0:C2) r) :=
    (eq i).eventuallyEq_of_mem (isOpen_ball.mem_nhds (sub hx))
  have a := fun x hx => sp i x (sub hx)
  have b := fun x hx => sy i x (sub hx)
  refine le_trans (mass_add_le (isCompact_closedBall _ _) (χ:=1) continuous_const
    (fun x hx => jet_smooth l (a x hx)) (fun x hx => jet_smooth l (b x hx))
    (fun x hx => jet_smooth l (((a x hx).add (b x hx)).congr_of_eventuallyEq (g x hx)))
    (fun x hx => (jet_germ l (g x hx)).self_of_nhds.trans (jet_add l (a x hx) (b x hx)))) ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (coef i l hs hl) (by norm_num))
    (mul_le_mul_of_nonneg_left (low i l hs hl) (by norm_num))


variable {a : ℝ} {B H : Labels × C2 → E}

structure InteriorFour (B : Labels × C2 → E) (a : ℝ) : Prop where
  smooth : ∀ i : JointDirections a, SmoothSlice B i.1.val
  jets : SliceJets (fun i : JointDirections a => fun x => B (i.1.val,x))
  tangent : UniformMass (fun i : JointDirections a => familyTangent B i) 3

theorem InteriorFour.four (h : InteriorFour B a) :
    UniformMass (fun i : closedBall (0:Labels) a => fun x => B (i.val,x)) 4 := by
  let j : closedBall (0:Labels) a → JointDirections a := fun i => (i,⟨0,by simp⟩)
  have sm (i : JointDirections a) := (h.smooth i).smooth
  have bd := (h.jets.sup sm).mass (fun i _ hx => (sm i).contDiffAt (isOpen_ball.mem_nhds hx))
  refine UniformMass.from_tangent (fun u hu => (h.smooth (j ⟨u,hu⟩)).diff) ?_ h.tangent
  intro r hr
  obtain ⟨D,dp,low⟩ := bd r hr
  exact ⟨D,dp,fun i => low (j i)⟩

theorem InteriorFour.add (h : InteriorFour B a) (k : InteriorFour H a) :
    InteriorFour (B+H) a := by
  refine ⟨fun i => (h.smooth i).add (k.smooth i),?_,?_⟩
  · intro i x hx v hv z hz
    have sm : ContDiff ℝ ∞ (fun p : E × E => p.1 + p.2) := contDiff_fst.add contDiff_snd
    exact ((h.jets i x hx v hv z hz).prod (k.jets i x hx v hv z hz)).post sm.contDiffAt
  · refine h.tangent.sum_eq k.tangent
      (fun i _ hx => ((h.smooth i).first i.2.val).contDiffAt (isOpen_ball.mem_nhds hx))
      (fun i _ hx => ((k.smooth i).first i.2.val).contDiffAt (isOpen_ball.mem_nhds hx)) ?_
    intro i x hx
    unfold familyTangent
    rw [fderiv_add ((h.smooth i).diff x hx) ((k.smooth i).diff x hx)]
    rfl


theorem InteriorFour.post (h : InteriorFour B a) {g : E → F} {Z : Labels × C2 → F}
    (sm : ∀ i : JointDirections a, ∀ x ∈ modeBall, ContDiffAt ℝ ∞ g (B (i.1.val,x)))
    (eq : ∀ i : JointDirections a, ∀ x ∈ modeBall, Z =ᶠ[𝓝 (i.1.val,x)] g ∘ B) :
    InteriorFour Z a := by
  have c (i : JointDirections a) (x) (hx : x ∈ modeBall) :
      (fun y => Z (i.1.val,y)) =ᶠ[𝓝 x] (fun y => g (B (i.1.val,y))) :=
    (eq i x hx).comp_tendsto (continuousAt_const.prodMk_nhds continuousAt_id)
  refine ⟨fun i => ((h.smooth i).post (sm i)).congr (eq i),?_,?_⟩
  · intro i x hx v hv z hz
    apply ((h.jets i x hx v hv z hz).post (sm i x hx)).congr
    · filter_upwards [hz.eventually (isOpen_ball.mem_nhds hx)] with n hn using c (v n) _ hn
    · exact c i _ hx
  · let P := fun i : JointDirections a => fun x : C2 => fderiv ℝ g (B (i.1.val,x))
    have reg (i : JointDirections a) (x) (hx : x ∈ modeBall) : ContDiffAt ℝ ∞ (P i) x :=
      ((sm i x hx).fderiv_right (m:=∞) (by simp)).comp x
        ((h.smooth i).smooth.contDiffAt (isOpen_ball.mem_nhds hx))
    have j : SliceJets P := fun i x hx v hv z hz =>
      (h.jets i x hx v hv z hz).post ((sm i x hx).fderiv_right (m:=∞) (by simp))
    refine h.tangent.chain (j.sup (fun i x hx => (reg i x hx).contDiffWithinAt)) reg
      (fun i _ hx => ((h.smooth i).first i.2.val).contDiffAt (isOpen_ball.mem_nhds hx)) ?_
    intro i x hx
    unfold familyTangent
    rw [(eq i x hx).fderiv_eq,fderiv_comp _ ((sm i x hx).differentiableAt (by simp))
      ((h.smooth i).diff x hx)]
    rfl

end Ricci5.Kummer.Forms.IndependentMarking
