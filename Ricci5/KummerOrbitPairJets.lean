import Ricci5.KummerOrbitHigherMass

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
local instance instPairJetsTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {x : C2} {B C : ℝ} {f g : C2 → E}

def JetCap (n : ℕ) (f : C2 → E) (x : C2) (B : ℝ) : Prop :=
  ContDiffAt ℝ ∞ f x ∧ ∀ l, Short l → l.length ≤ n → ‖jetList l f x‖ ≤ B

theorem JetCap.mono (a : JetCap n f x B) (h : B ≤ C) : JetCap n f x C :=
  ⟨a.1,fun l hs hl => (a.2 l hs hl).trans h⟩

theorem JetCap.germ (a : JetCap n f x B) (h : g =ᶠ[𝓝 x] f) : JetCap n g x B :=
  ⟨a.1.congr_of_eventuallyEq h,fun l hs hl => by
    rw [(jet_germ l h).self_of_nhds];exact a.2 l hs hl⟩

theorem JetCap.add (a : JetCap n f x B) (b : JetCap n g x C) : JetCap n (f+g) x (B+C) := by
  refine ⟨a.1.add b.1,?_⟩
  intro l hs hl
  rw [jet_add l a.1 b.1]
  exact (norm_add_le _ _).trans (add_le_add (a.2 l hs hl) (b.2 l hs hl))

theorem JetCap.smul (a : JetCap n f x B) {t : ℝ} (ht : ‖t‖ ≤ 1) :
    JetCap n (t • f) x B := by
  refine ⟨a.1.const_smul t,?_⟩
  intro l hs hl
  let L := t • ContinuousLinearMap.id ℝ E
  change ‖jetList l (L ∘ f) x‖ ≤ B
  rw [jet_linear l _ a.1]
  change ‖t • jetList l f x‖ ≤ B
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (a.2 l hs hl)

theorem JetCap.zero (n : ℕ) (x : C2) : JetCap n (0:C2 → E) x 0 := by
  refine ⟨contDiffAt_const,?_⟩
  intro l _ _
  rw [jet_zero,Pi.zero_apply,norm_zero]

theorem JetCap.lower (a : JetCap (n+1) f x B) : JetCap n f x B :=
  ⟨a.1,fun l hs hl => a.2 l hs (by omega)⟩

theorem JetCap.along_bound (a : JetCap (n+1) f x B) {v : C2} (hv : ‖v‖ ≤ 1) :
    JetCap n (along v f) x B :=
  ⟨jet_smooth [v] a.1,fun l hs hl => a.2 (v::l) (hs.cons hv) (by simpa using hl)⟩

theorem JetCap.bil {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : E →L[ℝ] E →L[ℝ] F) (bp : 0 ≤ B) (_cp : 0 ≤ C)
    (a : JetCap n f x B) (b : JetCap n g x C) :
    JetCap n (bilField W f g) x (2^n * bilinearSize W * B * C) := by
  refine ⟨bil_reg W a.1 b.1,?_⟩
  intro l hs hl
  induction l generalizing f g n with
  | nil =>
    have le : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    exact (bilinearSize_bound W _ _).trans (mul_le_mul (mul_le_mul
      (le_mul_of_one_le_left (bilinearSize_nonneg _) le)
      (a.2 [] hs hl) (norm_nonneg _) (mul_nonneg (by positivity) (bilinearSize_nonneg _)))
      (b.2 [] hs hl) (norm_nonneg _) (by have := bilinearSize_nonneg W;positivity))
  | cons v l ih =>
    cases n with
    | zero => simp at hl
    | succ n =>
      obtain ⟨hv,sh⟩ : ‖v‖ ≤ 1 ∧ Short l := by simpa [Short] using hs
      have len : l.length ≤ n := by simpa using hl
      rw [bil_split W a.1 b.1,pow_succ]
      apply (norm_add_le _ _).trans
      exact (add_le_add (ih a.lower (b.along_bound hv) sh len)
        (ih (a.along_bound hv) b.lower sh len)).trans_eq (by ring)

theorem pairSum_cap (W : ChartTriple →L[ℝ] ChartTriple →L[ℝ] Period)
    (X Y : TripleInput) (u : Labels) (t : LabelPairs) (bp : 0 ≤ B) (cp : 0 ≤ C)
    (a : ∀ i ∈ t, JetCap n (fun y => relativeJet i.1 X (u,y)) x B)
    (b : ∀ i ∈ t, JetCap n (fun y => relativeJet i.2 Y (u,y)) x C) :
    JetCap n (fun y => pairSum W X Y t (u,y)) x (t.length * (2^n * bilinearSize W * B * C)) := by
  induction t with
  | nil =>
    rw [List.length_nil,Nat.cast_zero,zero_mul]
    exact JetCap.zero n x
  | cons i t ih =>
    rcases i with ⟨l,r⟩
    have h := ih (fun i hi => a i (List.mem_cons_of_mem _ hi))
      (fun i hi => b i (List.mem_cons_of_mem _ hi))
    have d := JetCap.bil W bp cp (a (l,r) List.mem_cons_self) (b (l,r) List.mem_cons_self)
    exact (d.add h).mono (by rw [List.length_cons,Nat.cast_add,Nat.cast_one];ring_nf;exact le_rfl)


def productCap (W : PairAction) (k n : ℕ) (B C : ℝ) := (2:ℝ)^k * (2^n * pairSize W * B * C)

theorem productCap_nonneg (W : PairAction) (k n : ℕ) (bp : 0 ≤ B) (cp : 0 ≤ C) :
    0 ≤ productCap W k n B C := by
  have := pairSize_nonneg W
  unfold productCap
  positivity

theorem lowerPairs_cap (W : PairAction) (j : Fin 3)
    (X Y : TripleInput) (u : Labels) (base : Bool) (l : List Labels) (hs : ShortLabels l)
    {δ : ℝ} (dp : 0 < δ) (bp : 0 ≤ B) (cp : 0 ≤ C)
    (a : ∀ t, ShortLabels t → t.length < l.length →
      JetCap n (fun y => relativeJet t X (u,y)) x (B*δ))
    (b : ∀ t, ShortLabels t → t.length ≤ l.length → (base = false → t.length < l.length) →
      JetCap n (fun y => relativeJet t Y (u,y)) x C) :
    JetCap n (fun y => pairSum (W j) X Y (lowerPairs base l) (u,y)) x
      (productCap W l.length n B C * δ) := by
  refine (pairSum_cap (W j) X Y u _ (mul_nonneg bp dp.le) cp ?_ ?_).mono ?_
  rotate_left 2
  · have h : bilinearSize (W j) ≤ pairSize W := Finset.single_le_sum
      (f:=fun i => bilinearSize (W i)) (fun _ _ => bilinearSize_nonneg _) (Finset.mem_univ j)
    have le : ((lowerPairs base l).length:ℝ) ≤ 2^l.length := by
      exact_mod_cast (lowerPairs_length base l).le
    have := bilinearSize_nonneg (W j)
    unfold productCap
    rw [show (2:ℝ)^l.length * (2^n * pairSize W * B * C) * δ =
      2^l.length * (2^n * pairSize W * (B*δ) * C) by ring]
    gcongr
  · intro i hi
    obtain ⟨_,h,_,sub,_⟩ := lowerPairs_orders base l i hi
    exact a i.1 (hs.sub sub) h
  · intro i hi
    obtain ⟨_,_,h,_,sub⟩ := lowerPairs_orders base l i hi
    exact b i.2 (hs.sub sub) sub.length_le h


variable {M : Labels → IndependentMarking} {A : Labels → Mat} {T : CorrectionMap}
  {P : BackgroundScale} {u : Labels} {d δ H : ℝ}

theorem VariationData.source_cap (data : VariationData M A T P (closedBall 0 d))
    (hd : 0 < d) (joint : JointSmoothFamily M A T d)
    (b : ModeSite) (hb : CommonSite M (closedBall 0 d) b) (hu : u ∈ ball (0:Labels) (d/2))
    (hx : x ∈ modeBall) (j : Fin 3) (l : List Labels) (hs : ShortLabels l) (ne : l ≠ [])
    (dp : 0 < δ) (du : δ ≤ 1) (bp : 0 ≤ B) (cp : 0 ≤ C)
    (a : ∀ t, ShortLabels t → t.length < l.length →
      JetCap n (relativeField T t u b) x (B*δ))
    (bg : ∀ t, ShortLabels t → t.length ≤ l.length →
      JetCap n (fun y => relativeJet t (b.background M A) (u,y)) x C)
    (gram : JetCap n (fun y => gramLabelJet M A l u (b.point y) j) x (H*δ)) :
    JetCap n (fun y => relativeSource M A T l u b y j) x
      ((productCap crossRow l.length n B C + productCap symRow l.length n B B + H)*δ) := by
  let X := chartView (solutionField T) b
  have p := lowerPairs_cap crossRow j X (b.background M A) u true l hs dp bp cp a
    (fun t ht len _ => bg t ht len)
  have q := lowerPairs_cap symRow j X X u false l hs dp bp bp a
    (fun t ht _ lt => (a t ht (lt rfl)).mono (mul_le_of_le_one_right bp du))
  have z := gram.smul (t:=Complex.normSq b.i.areaCoefficient) (by
    rw [Real.norm_eq_abs,abs_of_nonneg (Complex.normSq_nonneg _)];exact b.area_bounds.2)
  have f := ((p.add q).add z).smul (t:=(-1:ℝ)) (by simp)
  rw [add_mul,add_mul]
  apply f.germ
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  have e := data.relative_split hd joint b hb j l ne (u,y) ⟨hu,hy⟩
  rw [lowerSource,data.gram_label hd b hb j l hu hy] at e
  rw [Pi.smul_apply,neg_one_smul]
  exact e

end Ricci5.Kummer.Forms.IndependentMarking
