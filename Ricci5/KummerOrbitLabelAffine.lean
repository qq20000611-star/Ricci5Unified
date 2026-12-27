import Ricci5.KummerOrbitLabelJet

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


def ShortLabels (l : List Labels) : Prop := ∀ v ∈ l, ‖v‖ ≤ 1

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem labelJet_affine (l : List Labels) (hs : ShortLabels l)
    (A : Labels →L[ℝ] D) (ha : ∀ v, ‖v‖ ≤ 1 → ‖A v‖ ≤ 1)
    {n : ℕ} (hn : l.length = n) :
    ∃ v : Fin n → D, (∀ i, ‖v i‖ ≤ 1) ∧
    ∀ (f : D → E) (o : D) (u : Labels), ContDiffAt ℝ n f (o+A u) →
      labelJet l (fun w => f (o + A w)) u = iteratedFDeriv ℝ n f (o+A u) v := by
  induction l generalizing n with
  | nil =>
    change 0 = n at hn
    subst n
    refine ⟨0,by simp,?_⟩
    intro f o u _
    rw [iteratedFDeriv_zero_apply];rfl
  | cons p l ih =>
    obtain ⟨hp,sh⟩ : ‖p‖ ≤ 1 ∧ ShortLabels l := by simpa [ShortLabels] using hs
    obtain ⟨v,hv,eq⟩ := ih sh rfl
    change l.length+1 = n at hn
    subst n
    refine ⟨Fin.cons (A p) v,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ha p hp
      | succ i => simpa using hv i
    intro f o u h
    let g := fun w => o + A w
    have dg := A.hasFDerivAt (x:=u) |>.const_add o
    have ev := (h.of_le (Nat.cast_le.mpr (Nat.le_succ l.length))).eventually (by simp)
    have e : labelJet l (fun w => f (o + A w)) =ᶠ[𝓝 u]
        fun w => iteratedFDeriv ℝ l.length f (o+A w) v := by
      filter_upwards [dg.continuousAt.eventually ev] with w hw
      exact eq f o w hw
    have d := h.differentiableAt_iteratedFDeriv (m:=l.length) (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    have t := d.continuousMultilinear_apply_const v
    rw [d.iteratedFDeriv_succ_apply_left',Fin.tail_cons,Fin.cons_zero,labelJet]
    exact DFunLike.congr_fun ((t.hasFDerivAt.comp u dg).congr_of_eventuallyEq e).fderiv p


theorem compact_mixed_jets {K : Set D} (hk : IsCompact K)
    {f : D → E} (sm : ∀ z ∈ K, ContDiffAt ℝ ∞ f z) (n m : ℕ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (o : D) (A : Labels →L[ℝ] D) (B : C2 →L[ℝ] D),
    (∀ v, ‖v‖ ≤ 1 → ‖A v‖ ≤ 1) → (∀ v, ‖v‖ ≤ 1 → ‖B v‖ ≤ 1) →
    ∀ u x, o + B x + A u ∈ K → ∀ l, ShortLabels l → l.length = n →
    let F := fun y => labelJet l (fun w => f (o+B y+A w)) u
    ContDiffAt ℝ ∞ F x ∧ ∀ t, Short t → t.length ≤ m → ‖jetList t F x‖ ≤ J := by
  have ds : ∀ z ∈ K, ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n f) z :=
    fun z hz => (sm z hz).iteratedFDeriv_right (by simp)
  obtain ⟨J,jp,bd⟩ := compact_affine_jets hk m ds
  refine ⟨J,jp,?_⟩
  intro o A B ha hb u x hx l hs hn F
  obtain ⟨v,hv,eq⟩ := labelJet_affine (E:=E) l hs A ha hn
  let g := fun y => o + A u + B y
  have mx : g x ∈ K := by unfold g;rw [add_right_comm];exact hx
  have sg : ContDiff ℝ ∞ g := contDiff_const.add B.contDiff
  let T : (D [×n]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ _ v
  have e : F =ᶠ[𝓝 x] T ∘ (iteratedFDeriv ℝ n f ∘ g) := by
    have ev := ((sm _ mx).of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [sg.continuous.continuousAt.eventually ev] with y hy
    change ContDiffAt ℝ n f (o+A u+B y) at hy
    change labelJet l (fun w => f (o+B y+A w)) u = iteratedFDeriv ℝ n f (o+A u+B y) v
    rw [add_right_comm o (A u)] at hy ⊢
    exact eq f _ u hy
  have sd := (ds _ mx).comp x sg.contDiffAt
  refine ⟨(T.contDiff.contDiffAt.comp x sd).congr_of_eventuallyEq e,?_⟩
  intro t ht len
  rw [(jet_germ t e).self_of_nhds,jet_linear t T sd]
  exact ((jetList t (iteratedFDeriv ℝ n f ∘ g) x).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hv i))).trans
        (bd _ B hb x mx t ht len))


theorem labelJet_add (l : List Labels) {f g : Labels → E} {u : Labels}
    (a : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ f w) (b : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ g w) :
    labelJet l (f+g) =ᶠ[𝓝 u] labelJet l f + labelJet l g := by
  induction l with
  | nil => exact EventuallyEq.rfl
  | cons p l ih =>
    filter_upwards [a,b,eventually_eventually_nhds.mpr ih] with w hw hp eq
    have d := ((labelJet_smooth l hw).differentiableAt (by simp)).hasFDerivAt.add
      ((labelJet_smooth l hp).differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun (d.congr_of_eventuallyEq eq).fderiv p

theorem labelJet_constant {l : List Labels} (ne : l ≠ []) (v : E) :
    labelJet l (fun _ => v) = 0 := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    by_cases h : l = []
    · subst l
      simp [labelJet]
      rfl
    rw [labelJet,ih h]
    funext w
    simp

theorem labelJet_model {f g h : Labels → E} {u : Labels} {l : List Labels}
    (ne : l ≠ []) {a b : ℝ} {v : E}
    (model : ∀ᶠ w in 𝓝 u, h w = v + a • f w + b • g w)
    (sf : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ f w)
    (sg : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ g w) :
    labelJet l h u = a • labelJet l f u + b • labelJet l g u := by
  let P := a • ContinuousLinearMap.id ℝ E
  let Q := b • ContinuousLinearMap.id ℝ E
  let k := fun _ : Labels => v
  have sp : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ (P ∘ f) w :=
    sf.mono fun _ hw => hw.const_smul a
  have sq : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ (Q ∘ g) w :=
    sg.mono fun _ hw => hw.const_smul b
  have e : h =ᶠ[𝓝 u] k + P ∘ f + Q ∘ g := model
  rw [(labelJet_germ l e).self_of_nhds,
    (labelJet_add (f:=k + P ∘ f) l (sp.mono fun _ hw => (contDiffAt_const (c:=v)).add hw) sq).self_of_nhds,
    Pi.add_apply,(labelJet_add (f:=k) l (Eventually.of_forall fun _ => contDiffAt_const (c:=v)) sp).self_of_nhds,
    Pi.add_apply,show labelJet l k = 0 from labelJet_constant ne v,(labelJet_linear l P sf).self_of_nhds,
    (labelJet_linear l Q sg).self_of_nhds,Pi.zero_apply,zero_add]
  rfl

end Ricci5.Kummer.Forms.IndependentMarking
