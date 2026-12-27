import Ricci5.KummerOrbitGramHigher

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


open PoleFrame


def fieldLabel {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (X : Labels → C2 → H) (u : Labels) (v : List Labels) (y : C2) :=
  labelJet v (fun w => X w y) u

theorem compact_label_rate {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set (Labels × E)} (cp : IsCompact K) {F : Labels × E → H}
    (sm : ∀ z ∈ K, ContDiffAt ℝ ∞ F z) (m n : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (p u : Labels) (v : List Labels) (o : E) (A : C2 →L[ℝ] E),
      ShortLabels v → v.length = m → (∀ w, ‖w‖ ≤ 1 → ‖A w‖ ≤ 1) →
      ∀ x, (p+u,o+A x) ∈ K → ∀ (X : Labels → C2 → H),
      (∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 u, X w y = F (p+w,o+A y)) →
      ContDiffAt ℝ ∞ (fieldLabel X u v) x ∧
      ∀ l, Short l → l.length ≤ n → ‖jetList l (fieldLabel X u v) x‖ ≤ G := by
  obtain ⟨G,gp,est⟩ := compact_mixed_jets cp sm m n
  refine ⟨G,gp,?_⟩
  intro p u v o A hv vm ha x hx X eq
  let D := (ContinuousLinearMap.id ℝ Labels).prod (0 : Labels →L[ℝ] E)
  let B := (0 : C2 →L[ℝ] Labels).prod A
  have d (w) (hw : ‖w‖ ≤ 1) : ‖D w‖ ≤ 1 := by simp [D,Prod.norm_def,hw]
  have b (w) (hw : ‖w‖ ≤ 1) : ‖B w‖ ≤ 1 := by simp [B,Prod.norm_def,ha w hw]
  have ge (y w) : (p,o) + B y + D w = (p+w,o+A y) := by simp [B,D]
  obtain ⟨a,h⟩ := est (p,o) D B d b u x (by rw [ge];exact hx) v hv vm
  have e : fieldLabel X u v =ᶠ[𝓝 x] fun y => labelJet v (fun w => F ((p,o)+B y+D w)) u := by
    filter_upwards [eq] with y hy
    exact (labelJet_germ v (show (fun w => X w y) =ᶠ[𝓝 u] fun w => F ((p,o)+B y+D w) by
      filter_upwards [hy] with w hw;rw [ge];exact hw)).self_of_nhds
  refine ⟨a.congr_of_eventuallyEq e,?_⟩
  intro l ls len
  rw [(jet_germ l e).self_of_nhds]
  exact h l ls len

theorem shellGramRow_mixed {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ m n : ℕ, ∃ G : ℝ, 0 ≤ G ∧ ∀ b i,
      ∀ (p u : Labels) (v : List Labels) (o : (ℝ × ℝ) × C2) (A : C2 →L[ℝ] (ℝ × ℝ) × C2),
      ShortLabels v → v.length = m → (∀ w, ‖w‖ ≤ 1 → ‖A w‖ ≤ 1) →
      ∀ x, (p+u,o+A x) ∈ shellGramSet b c C r → ∀ (X : Labels → C2 → Period),
      (∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 u, X w y = shellGramRow b i (p+w,o+A y)) →
      ContDiffAt ℝ ∞ (fieldLabel X u v) x ∧ ∀ l, Short l → l.length ≤ n → ‖jetList l (fieldLabel X u v) x‖ ≤ G := by
  obtain ⟨r,rp,reg⟩ := uniform_neighborhood C
  refine ⟨r,rp,?_⟩
  intro m n
  have h (j : Tip × Fin 3) := compact_label_rate (shellGramSet_compact j.1 c C r)
    (F:=shellGramRow j.1 j.2) (fun x hx => shellGramRow_smooth _ _ _
      (reg _ (abs_le.mpr hx.2.1.1) _ (mem_closedBall_zero_iff.mp hx.1.1))
      (hc.trans_le (show magnitude (x.1 j.1) ∈ Icc c C from hx.1.2).1)) m n
  obtain ⟨G,gp,est⟩ := finite_uniform_rate h
  refine ⟨G,gp,?_⟩
  intro b i p u v o A hv vm ha x hx X eq
  obtain ⟨B,ble,bd⟩ := est (b,i)
  obtain ⟨sm,z⟩ := bd p u v o A hv vm ha x hx X eq
  exact ⟨sm,fun l hs hl => (z l hs hl).trans ble⟩

theorem innerLabel_off {R : ℝ} (rp : 0 < R) {p u : Labels} {b : Tip}
    (hp : 0 < magnitude ((p+u) b)) (i : Fin 3) (o : C2) (θ t : ℝ)
    {x : C2} (off : 2*(R^2*shellRatio ((p+u) b)) < radiusSq (zoom o θ t x))
    (v : List Labels) :
    fieldLabel (innerField R p b i o θ t) u v =ᶠ[𝓝 x] fun _ => 0 := by
  have ct : Continuous (fun w : Labels => magnitude ((p+w) b)) :=
    mag_cont.comp ((continuous_apply b).comp (continuous_const.add continuous_id))
  have sh : Continuous (fun w : Labels => 2*shellRatio ((p+w) b)) :=
    continuous_const.mul (ct.div_const Real.pi).sqrt.sqrt.sqrt
  have lt : 2*shellRatio ((p+u) b) < radiusSq (zoom o θ t x) / R^2 := by
    rw [lt_div_iff₀ (by positivity : 0 < R^2)]
    linarith only [off]
  have z := (radiusSq_continuous.comp (zoom_smooth o θ t).continuous).div_const (R^2)
  filter_upwards [z.continuousAt.eventually (lt_mem_nhds lt)] with y hy
  have e : (fun w => innerField R p b i o θ t w y) =ᶠ[𝓝 u] fun _ => (0:Period) := by
    filter_upwards [ct.continuousAt.eventually (lt_mem_nhds hp),
      sh.continuousAt.eventually (gt_mem_nhds hy)] with w hw h
    simp [innerField,gramPath,gramInner,shellMatrix_off (w:=p b + w b)
      (z:=radiusSq (zoom o θ t y) / R^2) hw (Or.inr h)]
    rfl
  rw [fieldLabel,(labelJet_germ v e).self_of_nhds]
  by_cases ne : v = []
  · subst v;rfl
  rw [labelJet_constant ne];rfl


theorem innerLabel_uniform {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ m n : ℕ, ∃ J : ℝ, 0 ≤ J ∧
    ∀ {R : ℝ}, 0 < R → |-((R^8)^4)| ≤ r →
    ∀ (p u : Labels) (v : List Labels) (b : Tip) (i : Fin 3),
    ‖p+u‖ ≤ C → magnitude ((p+u) b) ∈ Icc c C → ShortLabels v → v.length = m →
    ∀ (P : BackgroundScale), P.S = R^2 * shellRatio ((p+u) b) →
    ∀ (o : C2) {θ t : ℝ}, |θ| ≤ 1 → |P.S⁻¹*t| ≤ 1 →
    ∀ x, zoom (shellCenter P o) θ (P.S⁻¹*t) x ∈ closedBall (0:C2) 2 →
    let F := fieldLabel (innerField R p b i o θ t) u v
    ContDiffAt ℝ ∞ F x ∧ ∀ l, Short l → l.length ≤ n →
      R^28 * ‖jetList l F x‖ ≤ 2*(P.S^14*J) := by
  obtain ⟨r,rp,bd⟩ := shellGramRow_mixed hc C
  refine ⟨r,rp,?_⟩
  intro m n
  obtain ⟨G,gp,est⟩ := bd m n
  have sp := shellCeiling_pos hc
  refine ⟨G / shellCeiling c ^ 14,by positivity,?_⟩
  intro R hr rt p u v b i hq h hv vm P eq o θ t ht hs x hx F
  let e := (-((R^8)^4),shellRatio ((p+u) b))
  let A := (0 : C2 →L[ℝ] ℝ × ℝ).prod (stretchMap θ (P.S⁻¹*t))
  have small (w : C2) (hw : ‖w‖ ≤ 1) : ‖A w‖ ≤ 1 := by
    change ‖((0:ℝ × ℝ),stretchMap θ (P.S⁻¹*t) w)‖ ≤ 1
    simpa [Prod.norm_def] using stretch_bound ht hs hw
  have add (y) : (e,shellCenter P o) + A y =
      (e,zoom (shellCenter P o) θ (P.S⁻¹*t) y) := by simp [A,zoom]
  have pos := (ratio_pos (hc.trans_le h.1)).2
  have mem : (p+u,(e,shellCenter P o)+A x) ∈ shellGramSet b c C r := by
    rw [add]
    exact ⟨⟨mem_closedBall_zero_iff.mpr hq,h⟩,⟨abs_le.mp rt,pos.le,shellCeiling_mono h.2⟩,hx⟩
  have ident (y : C2) (w : Labels) :
      innerField R p b i o θ t w y = shellGramRow b i (p+w,(e,shellCenter P o)+A y) := by
    have z : radiusSq (zoom o θ t y) / R^2 =
        shellRatio ((p+u) b) * (P.S⁻¹ * radiusSq (zoom o θ t y)) := by
      rw [eq];field_simp
    rw [add,shellGramRow,shell_zoom,shell_radius,innerField,z]
    rfl
  obtain ⟨sm,gb⟩ := est b i p u v _ A hv vm small x mem (innerField R p b i o θ t)
    (Eventually.of_forall fun y => Eventually.of_forall (ident y))
  refine ⟨sm,?_⟩
  intro l ls len
  apply (mul_le_mul_of_nonneg_left (gb l ls len) (pow_nonneg hr.le 28)).trans
  have low : shellCeiling c ≤ shellRatio ((p+u) b) := shellCeiling_mono h.1
  rw [eq,mul_pow,←pow_mul,←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le low 14)
    (show 0 ≤ R^28*G by positivity)
  change R^28 * G * shellCeiling c ^ 14 ≤ 2 * (R^28 * shellRatio ((p+u) b)^14 * G)
  nlinarith only [k,show 0 ≤ R^28*G*shellRatio ((p+u) b)^14 by positivity]

theorem innerLabel_weighted {c D : ℝ} (hc : 0 < c) (hd : 0 < D) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ m n : ℕ, ∃ J : ℝ, 0 ≤ J ∧
    ∀ {R : ℝ}, 0 < R → |-((R^8)^4)| ≤ r →
    ∀ (p u : Labels) (v : List Labels) (b : Tip) (i : Fin 3),
    ‖p+u‖ ≤ C → magnitude ((p+u) b) ∈ Icc c C → ShortLabels v → v.length = m →
    ∀ (P : BackgroundScale), P.S = R^2 * shellRatio ((p+u) b) →
    P.S^4 = P.a → P.a ≤ D * R^8 → (R^8)^2 ≤ P.S →
    ∀ (o : C2) (y : Resolved), ‖o.1‖ ≤ 1 →
    radiusAt (R^8) y ^ 2 ≤ (R^8)^2 + radiusSq o →
    ∀ θ ∈ Ioc (0:ℝ) (1/64), ∀ x ∈ closedBall (0:C2) 2,
    let F := fieldLabel (innerField R p b i o θ (θ*radiusAt (R^8) y ^ 2)) u v
    ContDiffAt ℝ ∞ F x ∧ ∀ l, Short l → l.length ≤ n →
      R^28 * ‖jetList l F x‖ ≤ J * (errorSize (R^8) / physicalWeight (R^8) y) := by
  obtain ⟨r,rp,bd⟩ := innerLabel_uniform hc C
  refine ⟨r,rp,?_⟩
  intro m n
  obtain ⟨G,gp,est⟩ := bd m n
  refine ⟨Real.sqrt (shellCost D G),by positivity,?_⟩
  intro R hr rt p u v b i hq h hv vm P eq pw up low o y ho hy θ ht x hx F
  let t := θ*radiusAt (R^8) y ^ 2
  have ha : 0 < R^8 := by positivity
  have wp : 0 < errorSize (R^8) / physicalWeight (R^8) y :=
    div_pos (Real.rpow_pos_of_pos ha _) (physicalWeight_pos ha _)
  by_cases loc : radiusSq (zoom o θ t x) ≤ 2*P.S
  · obtain ⟨rr,td,xm⟩ := shell_chart_location P o low ho hy ht hx loc
    have ht1 : |θ| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.trans (by norm_num)
    obtain ⟨sm,gb⟩ := est hr rt p u v b i hq h hv vm P eq o ht1 td x xm
    refine ⟨sm,?_⟩
    intro l ls len
    refine (gb l ls len).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (Real.sqrt _),Real.sq_sqrt (x:=shellCost D G) (by unfold shellCost;positivity),div_pow]
    exact shell_power ha hd P pw up y rr
  · rw [eq] at loc
    have zero : F =ᶠ[𝓝 x] (0:C2 → Period) :=
      innerLabel_off hr (hc.trans_le h.1) i o θ t (lt_of_not_ge loc) v
    refine ⟨contDiffAt_const.congr_of_eventuallyEq zero,?_⟩
    intro l _ _
    rw [(jet_germ l zero).self_of_nhds,jet_zero]
    simp only [Pi.zero_apply,norm_zero,mul_zero]
    positivity


end Ricci5.Kummer.Forms.IndependentMarking
