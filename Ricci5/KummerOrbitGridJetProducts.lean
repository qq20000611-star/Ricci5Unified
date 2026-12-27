import Ricci5.KummerOrbitModeContraction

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
local instance instGridJetProductsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : ι → Set Labels} {n k : ℕ} {u : ι → Labels} {l : ι → List ModeIncrement}
    {F : ι → Labels → C2 → E}

theorem CompactJets.plus {X Y : ι → C2 → E} (a : CompactJets X k) (b : CompactJets Y k) :
    CompactJets (fun i => X i + Y i) k :=
  (a.prod b).post (contDiff_fst.add contDiff_snd)

theorem CompactJets.minus {X : ι → C2 → E} (a : CompactJets X k) :
    CompactJets (fun i => -X i) k := a.post contDiff_id.neg

theorem CompactJets.constant (c : E) :
    CompactJets (fun _ : ι => fun _ => c) k := by
  intro v x hx z hz
  exact ⟨id,strictMono_id,JetCluster.fixed contDiffAt_const hz⟩

def GridJets (S : ι → Set Labels) (F : ι → Labels → C2 → E) (n : ℕ) : Prop :=
  ∀ j ≤ n, ∀ (l : ι → List ModeIncrement) (u : ι → Labels),
    (∀ i, (l i).length = j) → (∀ i, ModeGrid (S i) (l i) (u i)) →
    ∀ k, CompactJets (fun i => modeDelta (l i) (F i) (u i)) k

theorem GridJets.lower (h : GridJets S F n) {j} (le : j ≤ n) : GridJets S F j :=
  fun a ha => h a (ha.trans le)

theorem GridJets.domain (h : GridJets S F n) (w : ι → ModeIncrement) :
    GridJets (fun i => (w i).domain (S i)) F n :=
  fun j hj t v len grid => h j hj t v len fun i => (grid i).mono inter_subset_left

theorem GridJets.diff (h : GridJets S F (n+1)) (w : ι → ModeIncrement) :
    GridJets (fun i => (w i).domain (S i)) (fun i => (w i).diff (F i)) n := by
  intro j hj t v len grid
  exact h (j+1) (Nat.succ_le_succ hj) (fun i => w i :: t i) v
    (fun i => by simp [len]) grid

theorem GridJets.move (h : GridJets S F n) (w : ι → ModeIncrement) :
    GridJets (fun i => (w i).domain (S i)) (fun i => F i ∘ (w i).move) n := by
  intro j hj t v len grid k
  simp only [modeDelta_move,Function.comp_apply]
  exact h j hj t (fun i => (w i).move (v i)) len (fun i => (grid i).move (w i)) k

theorem grid_head_family (len : ∀ i, (l i).length = n+1) :
    ∃ w : ι → ModeIncrement, ∃ t : ι → List ModeIncrement,
      l = (fun i => w i :: t i) ∧ ∀ i, (t i).length = n := by
  have a (i) : ∃ w t, l i = w :: t ∧ t.length = n := by
    have h := len i
    cases e : l i with
    | nil => simp [e] at h
    | cons w t => exact ⟨w,t,rfl,by simpa [e] using h⟩
  choose w t eq h using a
  exact ⟨w,t,funext eq,h⟩

theorem ModeIncrement.pair_diff (w : ModeIncrement)
    (B : Labels → C2 → ChartTriple) (V : Labels → C2 → Two) :
    w.diff (fun v => modePairField (B v) (V v)) =
      (fun v => modePairField (B v) (w.diff V v)) +
        (fun v => modePairField (w.diff B v) (V (w.move v))) := by
  funext v x j k
  simp only [ModeIncrement.diff,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,
    modePairField,coreProduct_eval,map_smul,map_sub,_root_.smul_apply,_root_.sub_apply,smul_eq_mul]
  ring

variable {B : ι → Labels → C2 → ChartTriple} {V : ι → Labels → C2 → Two}

theorem grid_pair_jets (b : GridJets S B n) (v : GridJets S V n)
    (len : ∀ i, (l i).length = n) (grid : ∀ i, ModeGrid (S i) (l i) (u i)) (k : ℕ) :
    CompactJets (fun i => modeDelta (l i) (fun a => modePairField (B i a) (V i a)) (u i)) k := by
  induction n generalizing S B V l with
  | zero =>
    have h : l = fun _ => [] := funext fun i => List.length_eq_zero_iff.mp (len i)
    subst l
    exact ((b 0 le_rfl _ _ len grid k).prod (v 0 le_rfl _ _ len grid k)).post coreProduct_smooth
  | succ n ih =>
    obtain ⟨w,t,e,len'⟩ := grid_head_family len
    subst l
    have g (i) : ModeGrid ((w i).domain (S i)) (t i) (u i) := grid i
    have a := ih ((b.lower (Nat.le_succ n)).domain w) (v.diff w) len' g
    have c := ih (b.diff w) ((v.lower (Nat.le_succ n)).move w) len' g
    simp only [modeDelta,ModeIncrement.pair_diff,modeDelta_add,Pi.add_apply]
    exact a.plus c


/-- Removing the term with all differences on V leaves only lower orders of V. -/
theorem grid_pair_remainder (b : GridJets S B n) (v : ∀ j < n, GridJets S V j)
    (len : ∀ i, (l i).length = n) (grid : ∀ i, ModeGrid (S i) (l i) (u i)) (k : ℕ) :
    CompactJets (fun i => modeDelta (l i) (fun a => modePairField (B i a) (V i a)) (u i) -
      modePairField (B i (u i)) (modeDelta (l i) (V i) (u i))) k := by
  induction n generalizing S B V l with
  | zero =>
    have h : l = fun _ => [] := funext fun i => List.length_eq_zero_iff.mp (len i)
    subst l
    simp only [modeDelta,sub_self]
    exact CompactJets.constant 0
  | succ n ih =>
    obtain ⟨w,t,e,len'⟩ := grid_head_family len
    subst l
    have g (i) : ModeGrid ((w i).domain (S i)) (t i) (u i) := grid i
    have a := ih (V:=fun i => (w i).diff (V i)) ((b.lower (Nat.le_succ n)).domain w)
      (fun j hj => (v (j+1) (Nat.succ_lt_succ hj)).diff w) len' g
    have c := grid_pair_jets (b.diff w) ((v n (Nat.lt_succ_self n)).move w) len' g k
    simp only [modeDelta,ModeIncrement.pair_diff,modeDelta_add,Pi.add_apply,add_sub_right_comm]
    exact a.plus c

theorem modeDelta_at_point {A : Type} (f : Labels → A → E) (t : List ModeIncrement)
    (a : Labels) (x : A) :
    modeDelta t f a x = modeDelta t (fun y => f y x) a :=
  by
    let L : (A → E) →ₗ[ℝ] E := LinearMap.proj x
    exact (congrFun (modeDelta_linear L t f) a).symm

theorem grid_pair_source (b : GridJets S B n) (v : ∀ j < n, GridJets S V j)
    (normal : ∀ i a, a ∈ S i → ∀ x ∈ modeBall, WedgeNormal (B i a x) (V i a x))
    (len : ∀ i, (l i).length = n) (grid : ∀ i, ModeGrid (S i) (l i) (u i)) (k : ℕ) :
    CompactJets (fun i => modePairField (B i (u i)) (modeDelta (l i) (V i) (u i))) k := by
  apply (grid_pair_remainder b v len grid k).minus.congr
  intro i x hx
  have e : modeDelta (l i) (fun a => modePairField (B i a) (V i a)) (u i) x = 0 := by
    rw [modeDelta_at_point]
    have eq : EqOn (fun a => modePairField (B i a) (V i a) x) (fun _ => 0) (S i) :=
      fun a ha => normal_symbol_zero (normal i a ha x hx)
    rw [(grid i).congr eq]
    exact (Submodule.mem_bot ℝ).mp (modeDelta_mem ⊥ _ _ fun _ => Submodule.zero_mem _)
  rw [Pi.neg_apply,Pi.sub_apply,e,zero_sub,neg_neg]

end Ricci5.Kummer.Forms.IndependentMarking
