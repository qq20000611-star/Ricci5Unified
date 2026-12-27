import Ricci5.KummerOrbitScalePatch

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
local instance instScaleCompositionTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def PointJets (n : ℕ) (f g : C2 → E) (x : C2) (G D : ℝ) : Prop :=
  ∀ l : List C2, Short l → l.length ≤ n →
    ‖jetList l f x‖ ≤ G ∧ ‖jetList l g x‖ ≤ G ∧
    ‖jetList l g x - jetList l f x‖ ≤ D

theorem PointJets.tangent {f g : C2 → E} {x : C2} {G D : ℝ} {n : ℕ}
    (h : PointJets (n+1) f g x G D) (sf : ContDiffAt ℝ ∞ f x)
    (sg : ContDiffAt ℝ ∞ g x) {v : C2} (hv : ‖v‖ ≤ 1) :
    PointJets n (tangentLift v f) (tangentLift v g) x G D := by
  intro l hs hl
  have e {u : C2 → E} (su : ContDiffAt ℝ ∞ u x) :
      jetList l (tangentLift v u) x = (jetList l u x,jetList (v::l) u x) :=
    jet_prod_finite (su.of_le (by simp)) ((jet_smooth [v] su).of_le (by simp)) l hl
  rw [e sf,e sg,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  obtain ⟨a,b,c⟩ := h l hs (by omega)
  obtain ⟨p,q,r⟩ := h _ (hs.cons hv) (by simp [hl])
  exact ⟨max_le a p,max_le b q,max_le c r⟩

theorem jet_action (l : List C2) (v : C2) {Φ : E → F} {f : C2 → E} {x : C2}
    (sf : ContDiffAt ℝ ∞ f x) (sm : ContDiffAt ℝ ∞ Φ (f x)) :
    jetList (v::l) (Φ ∘ f) x = jetList l (tangentAction Φ ∘ tangentLift v f) x := by
  apply (jet_germ l (B:=along v (Φ ∘ f)) _).self_of_nhds
  have df := (sf.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have dp := (sm.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  filter_upwards [df,sf.continuousAt.eventually dp] with y a b
  rw [along,fderiv_comp y (b.differentiableAt (by simp)) (a.differentiableAt (by simp))]
  rfl

theorem compact_jet_difference [FiniteDimensional ℝ E] (n : ℕ) {K : Set E}
    (hk : IsCompact K) {Φ : E → F} (sm : ∀ x ∈ K, ContDiffAt ℝ ∞ Φ x) (G : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (f g : C2 → E) (x : C2), f x ∈ K → g x ∈ K →
      ContDiffAt ℝ ∞ f x → ContDiffAt ℝ ∞ g x → ∀ D, 0 ≤ D → PointJets n f g x G D →
      ∀ l, Short l → l.length ≤ n → ‖jetList l (Φ ∘ g) x - jetList l (Φ ∘ f) x‖ ≤ L * D := by
  induction n generalizing E with
  | zero =>
    have lip : LocallyLipschitzOn K Φ := by
      intro x hx
      obtain ⟨k,s,hs,h⟩ := ((sm x hx).of_le
        (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
      exact ⟨k,s,mem_nhdsWithin_of_mem_nhds hs,h⟩
    obtain ⟨L,b⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk lip
    refine ⟨L,L.coe_nonneg,?_⟩
    intro f g x hf hg _ _ D _ jets l hs hl
    obtain rfl := List.eq_nil_of_length_eq_zero (by omega : l.length = 0)
    have e := b.dist_le_mul _ hg _ hf
    rw [dist_eq_norm,dist_eq_norm] at e
    exact e.trans (mul_le_mul_of_nonneg_left (jets [] hs hl).2.2 L.coe_nonneg)
  | succ n ih =>
    obtain ⟨C,cp,base⟩ := ih hk sm
    have t (z) (hz : z ∈ K ×ˢ closedBall (0:E) G) :
        ContDiffAt ℝ ∞ (tangentAction Φ) z := action_smooth (sm _ hz.1)
    obtain ⟨L,_,step⟩ := ih (hk.prod (isCompact_closedBall _ _)) t
    refine ⟨max C L,le_max_of_le_left cp,?_⟩
    intro f g x hf hg sf sg D dp jets l hs hl
    cases l with
    | nil =>
      exact (base f g x hf hg sf sg D dp (fun l h k => jets l h (by omega)) [] hs
        (Nat.zero_le _)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dp)
    | cons v l =>
      have hv := hs v (by simp)
      obtain ⟨a,b,_⟩ := jets [v] (by simpa [Short] using hv) (by simp)
      rw [jet_action l v sg (sm _ hg),jet_action l v sf (sm _ hf)]
      exact (step (tangentLift v f) (tangentLift v g) x
        ⟨hf,mem_closedBall_zero_iff.mpr a⟩ ⟨hg,mem_closedBall_zero_iff.mpr b⟩
        (sf.prodMk (jet_smooth [v] sf)) (sg.prodMk (jet_smooth [v] sg)) D dp
        (jets.tangent sf sg hv) l (fun w hw => hs w (by simp [hw])) (by simpa using hl)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) dp)

end Ricci5.Kummer.Forms.IndependentMarking
