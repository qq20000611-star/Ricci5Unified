import Ricci5.KummerOrbitFrameMixed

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
local instance instLabelProductTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem labelJet_append_one (l : List Labels) (p : Labels) (f : Labels → E) :
    labelJet (l ++ [p]) f = labelJet l (labelJet [p] f) := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [List.cons_append,labelJet,ih];rfl

theorem labelJet_eval_step {f : Labels → E →L[ℝ] F} {g : Labels → E} {u : Labels}
    (sf : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ f w) (sg : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ g w)
    (l : List Labels) (p : Labels) :
    labelJet (l ++ [p]) (fun w => f w (g w)) u =
      labelJet l (fun w => f w (labelJet [p] g w)) u +
      labelJet l (fun w => labelJet [p] f w (g w)) u := by
  let a := fun w => f w (labelJet [p] g w)
  let b := fun w => labelJet [p] f w (g w)
  have e : labelJet [p] (fun w => f w (g w)) =ᶠ[𝓝 u] a+b := by
    filter_upwards [sf,sg] with w hf hg
    exact DFunLike.congr_fun ((hf.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hg.differentiableAt (by simp)).hasFDerivAt).fderiv p
  have sa : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ a w :=
    (sf.and sg).mono fun _ h => h.1.clm_apply (labelJet_smooth [p] h.2)
  have sb : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ b w :=
    (sf.and sg).mono fun _ h => (labelJet_smooth [p] h.1).clm_apply h.2
  rw [labelJet_append_one,(labelJet_germ l e).self_of_nhds,(labelJet_add l sa sb).self_of_nhds]
  rfl

theorem labelJet_action_bound {u : Labels} {K H : ℝ} (kp : 0 ≤ K)
    (l : List Labels) (hs : ShortLabels l) (f : Labels → E →L[ℝ] F) (g : Labels → C2 → E)
    (sf : ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ f w)
    (sg : ∀ y, ∀ᶠ w in 𝓝 u, ContDiffAt ℝ ∞ (fun z => g z y) w)
    (bf : ∀ t, ShortLabels t → t.length ≤ l.length → ‖labelJet t f u‖ ≤ K)
    (x : C2) (s : List C2)
    (bg : ∀ t, ShortLabels t → t.length ≤ l.length →
      ContDiffAt ℝ ∞ (fieldLabel g u t) x ∧ ‖jetList s (fieldLabel g u t) x‖ ≤ H) :
    let Y := fieldLabel (fun w y => f w (g w y)) u l
    ContDiffAt ℝ ∞ Y x ∧ ‖jetList s Y x‖ ≤ 2^l.length * K * H := by
  induction l using List.reverseRecOn generalizing f g with
  | nil =>
    obtain ⟨sm,bd⟩ := bg [] (by simp [ShortLabels]) le_rfl
    have h := bf [] (by simp [ShortLabels]) le_rfl
    intro Y
    change ContDiffAt ℝ ∞ (f u ∘ fieldLabel g u []) x ∧
      ‖jetList s (f u ∘ fieldLabel g u []) x‖ ≤ _
    refine ⟨(f u).contDiff.contDiffAt.comp x sm,?_⟩
    rw [jet_linear s _ sm,List.length_nil,pow_zero,one_mul]
    exact ((f u).le_opNorm _).trans (mul_le_mul h bd (norm_nonneg _) kp)
  | append_singleton l p ih =>
    have sh : ShortLabels l := fun v hv => hs v (List.mem_append_left _ hv)
    have vp := hs p (by simp)
    have add (t) (ht : ShortLabels t) : ShortLabels (t ++ [p]) := by
      intro v hv
      rcases List.mem_append.mp hv with h|h
      · exact ht v h
      rwa [List.mem_singleton.mp h]
    have a := ih sh f (fun w y => labelJet [p] (fun z => g z y) w) sf
      (fun y => (sg y).mono fun _ hw => labelJet_smooth [p] hw)
      (fun t ht len => bf t ht (by simp;omega)) (by
        intro t ht len
        have eq : fieldLabel (fun w y => labelJet [p] (fun z => g z y) w) u t =
            fieldLabel g u (t ++ [p]) := by
          funext y
          exact congrFun (labelJet_append_one t p _).symm u
        rw [eq]
        exact bg _ (add t ht) (by simp [len]))
    have b := ih sh (labelJet [p] f) g (sf.mono fun _ hw => labelJet_smooth [p] hw) sg
      (by
        intro t ht len
        rw [←labelJet_append_one]
        exact bf _ (add t ht) (by simp [len]))
      (fun t ht len => bg t ht (by simp;omega))
    intro Y
    have eq : Y = fieldLabel (fun w y => f w (labelJet [p] (fun z => g z y) w)) u l +
        fieldLabel (fun w y => labelJet [p] f w (g w y)) u l := by
      funext y
      exact labelJet_eval_step sf (sg y) l p
    rw [eq]
    refine ⟨a.1.add b.1,?_⟩
    rw [jet_add s a.1 b.1,List.length_append,List.length_singleton,pow_succ]
    exact (norm_add_le _ _).trans ((add_le_add a.2 b.2).trans_eq (by ring))

theorem finite_order_bound {P : ℕ → ℝ → Prop} (n : ℕ) (h : ∀ i, ∃ B, 0 ≤ B ∧ P i B) :
    ∃ B, 0 ≤ B ∧ ∀ i ≤ n, ∃ b ≤ B, P i b := by
  obtain ⟨B,bp,bd⟩ := finite_uniform_rate (fun i : Fin (n+1) => h i)
  exact ⟨B,bp,fun i hi => bd ⟨i,by omega⟩⟩

open scoped Matrix.Norms.Operator

theorem uniform_axis_orders (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ R ∈ Ioo (0:ℝ) ε,
      ∀ p u : Labels, ‖p+u‖ ≤ C →
      ContDiffAt ℝ ∞ (axisAction R p) u ∧ ∀ l, ShortLabels l → l.length = k →
        ‖labelJet l (axisAction R p) u‖ ≤ B := by
  obtain ⟨r,rp,reg⟩ := uniform_neighborhood C
  let K := Icc (-r) r ×ˢ closedBall (0:Labels) C
  let Φ := fun x : ℝ × Labels => matrixActionMap (PeriodChart.frame (argument x))
  have cp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have sm (x : ℝ × Labels) (hx : x ∈ K) : ContDiffAt ℝ ∞ Φ x := by
    have a := reg _ (abs_le.mpr hx.1) _ (mem_closedBall_zero_iff.mp hx.2)
    have m : ContDiff ℝ ∞ matrixActionMap :=
      ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=Mat) (F:=ChartTriple →L[ℝ] ChartTriple) matrixActionMap
    exact m.contDiffAt.comp x ((a.2.2.2.2.2.comp x argument_smooth.contDiffAt).of_le (by simp))
  refine ⟨min r 1,lt_min rp one_pos,?_⟩
  intro k
  have ds : ContinuousOn (iteratedFDeriv ℝ k Φ) K := fun x hx =>
    ((sm x hx).iteratedFDeriv_right (m:=∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨B,bd⟩ := cp.exists_bound_of_continuousOn ds
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro R hr p u hu
  let x := (-((R^8)^4),p+u)
  have rt : |-((R^8)^4)| ≤ r := by
    rw [abs_neg,abs_of_nonneg (pow_nonneg (pow_nonneg hr.1.le 8) 4),←pow_mul]
    exact (pow_le_of_le_one hr.1.le (lt_min_iff.mp hr.2).2.le (by decide)).trans
      (lt_min_iff.mp hr.2).1.le
  have hx : x ∈ K := ⟨abs_le.mp rt,mem_closedBall_zero_iff.mpr hu⟩
  let A := (0 : Labels →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Labels)
  let o := (-((R^8)^4),p)
  have short (v) (hv : ‖v‖ ≤ 1) : ‖A v‖ ≤ 1 := by simp [A,Prod.norm_def,hv]
  have eq (v) : o + A v = (-((R^8)^4),p+v) := by simp [o,A]
  have m : o + A u ∈ K := by rw [eq];exact hx
  have e : axisAction R p = fun v => Φ (o+A v) := by funext v;rw [eq];rfl
  rw [e]
  refine ⟨(sm _ m).comp (f:=fun v => o+A v) u (contDiffAt_const.add A.contDiff.contDiffAt),?_⟩
  intro l hs hl
  obtain ⟨v,hv,t⟩ := labelJet_affine (E:=ChartTriple →L[ℝ] ChartTriple) l hs A short hl
  rw [t Φ _ u ((sm _ m).of_le (by simp))]
  exact ((iteratedFDeriv ℝ k Φ _).le_opNorm v).trans
    ((mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hv i))).trans
        ((bd _ m).trans (le_max_left _ _)))

end Ricci5.Kummer.Forms.IndependentMarking
