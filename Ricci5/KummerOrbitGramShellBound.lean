import Ricci5.KummerOrbitGramShellJet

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

theorem innerField_weighted {c D : ℝ} (hc : 0 < c) (hd : 0 < D) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, ∃ J : ℝ, 0 ≤ J ∧
    ∀ {R : ℝ}, 0 < R → |-((R^8)^4)| ≤ r →
    ∀ (p u v : Labels) (b : Tip) (i : Fin 3),
    ‖p+u‖ ≤ C → magnitude ((p+u) b) ∈ Icc c C → ‖v‖ ≤ 1 →
    ∀ (P : BackgroundScale), P.S = R^2 * shellRatio ((p+u) b) →
    P.S^4 = P.a → P.a ≤ D * R^8 → (R^8)^2 ≤ P.S →
    ∀ (o : C2) (y : Resolved), ‖o.1‖ ≤ 1 →
    radiusAt (R^8) y ^ 2 ≤ (R^8)^2 + radiusSq o →
    ∀ θ ∈ Ioc (0:ℝ) (1/64), ∀ x ∈ closedBall (0:C2) 2,
    let F := paramRate (innerField R p b i o θ (θ*radiusAt (R^8) y ^ 2)) u v
    ContDiffAt ℝ ∞ F x ∧ ∀ l, Short l → l.length ≤ n →
      R^28 * ‖jetList l F x‖ ≤ J * (errorSize (R^8) / physicalWeight (R^8) y) := by
  obtain ⟨r,rp,bd⟩ := innerField_uniform hc C
  refine ⟨r,rp,?_⟩
  intro n
  obtain ⟨G,gp,est⟩ := bd n
  refine ⟨Real.sqrt (shellCost D G),by positivity,?_⟩
  intro R hr rt p u v b i hq h hv P eq pw up low o y ho hy θ ht x hx F
  let t := θ*radiusAt (R^8) y ^ 2
  have ha : 0 < R^8 := by positivity
  have wp : 0 < errorSize (R^8) / physicalWeight (R^8) y :=
    div_pos (Real.rpow_pos_of_pos ha _) (physicalWeight_pos ha _)
  by_cases loc : radiusSq (zoom o θ t x) ≤ 2*P.S
  · obtain ⟨rr,td,xm⟩ := shell_chart_location P o low ho hy ht hx loc
    have ht1 : |θ| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.trans (by norm_num)
    obtain ⟨sm,gb⟩ := est hr rt p u v b i hq h hv P eq o ht1 td x xm
    refine ⟨sm,?_⟩
    intro l ls len
    refine (gb l ls len).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (Real.sqrt _),Real.sq_sqrt (x:=shellCost D G) (by unfold shellCost;positivity),div_pow]
    exact shell_power ha hd P pw up y rr
  · rw [eq] at loc
    have zero : F =ᶠ[𝓝 x] (0:C2 → Period) :=
      innerField_off hr (hc.trans_le h.1) i o θ t (lt_of_not_ge loc) v
    refine ⟨contDiffAt_const.congr_of_eventuallyEq zero,?_⟩
    intro l _ _
    rw [(jet_germ l zero).self_of_nhds,jet_zero]
    simp only [Pi.zero_apply,norm_zero,mul_zero]
    positivity

theorem gram_outer_power :
    ∃ H : ℝ, 0 < H ∧ ∀ R ∈ Ioc (0:ℝ) 1, ∀ y,
      R^32 ≤ H * (errorSize (R^8) / physicalWeight (R^8) y) := by
  obtain ⟨D,dp,bd⟩ := RealGeometry.GaugeWeight.radius_upper
  refine ⟨D^(5/4:ℝ),by positivity,?_⟩
  intro R hr y
  have ha := pow_pos hr.1 8
  have le := pow_le_one₀ hr.1.le hr.2 (n:=8)
  have w := Real.rpow_le_rpow (ha.trans_le (radius_lower ha y)).le (bd ha le y)
    (by norm_num : (0:ℝ) ≤ 5/4)
  rw [←mul_div_assoc,le_div_iff₀ (physicalWeight_pos ha _),mul_comm]
  apply mul_le_mul w _ (by positivity) (by positivity)
  change R^(8*4) ≤ _
  rw [pow_mul,←Real.rpow_natCast,errorSize]
  exact Real.rpow_le_rpow_of_exponent_ge ha le (by norm_num)


theorem gramRate_jet_model {c C R H J δ : ℝ} (hc : 0 < c) (rp : 0 < R)
    {p u v : Labels} {s : Tip → Bool}
    {M : Labels → IndependentMarking} (b : Tip) (i : Fin 3)
    (info : ∀ᶠ w in 𝓝 u, (M w).Realizes (relativePeriod (R^8) p w) s ∧
      magnitude ((p+w) b) ∈ Icc c C ∧ Regular (-((R^8)^4),p+w))
    (Y : C2 → Resolved) (z : C2 → ℝ) {x : C2}
    (model : ∀ᶠ y in 𝓝 x, ∀ᶠ w in 𝓝 u, (M w).wedgeDensity (Y y) =
      (1:Mat) + R^28 • shellMatrix ((p+w) b) (z y))
    (g : Labels → Period) (eg : ∀ w, g w = gramOuter (gramPath R p b 0 w) i)
    (dg : DifferentiableAt ℝ g u) (bg : R^32 * ‖fderiv ℝ g u v‖ ≤ H*δ)
    (l : List C2)
    (F : C2 → Period)
    (ef : F = paramRate (fun w y => gramInner (gramPath R p b (z y) w) i) u v)
    (sm : ContDiffAt ℝ ∞ F x) (bf : R^28 * ‖jetList l F x‖ ≤ J*δ) :
    let G := fun y => gramRate M (fun w => normalizer (R^8) (p+w)) v u (Y y) i
    ContDiffAt ℝ ∞ G x ∧ ‖jetList l G x‖ ≤ (H+J)*δ := by
  intro G
  let V : C2 → Period := fun _ => R^32 • fderiv ℝ g u v
  let L := R^28 • ContinuousLinearMap.id ℝ Period
  have e : G =ᶠ[𝓝 x] V + L ∘ F := by
    filter_upwards [model] with y hy
    let f := fun w => gramInner (gramPath R p b (z y) w) i
    have eq : (fun w => (M w).axisGram (normalizer (R^8) (p+w)) (Y y) i) =ᶠ[𝓝 u]
        fun w => (1:Mat) i + R^32 • g w + R^28 • f w := by
      filter_upwards [hy,info] with w hw h
      rw [eg]
      exact gram_profiles_eq h.1 hw h.2.2 i
    obtain ⟨_,h,reg⟩ := info.self_of_nhds
    have a := (gram_profiles_smooth (x:=gramPath R p b (z y) u) reg (hc.trans_le h.1)).2
    have df : DifferentiableAt ℝ f u :=
      ((contDiffAt_pi.mp a i).differentiableAt (by simp)).comp u (gramPath_deriv R p u b (z y)).1
    have dr := (((dg.hasFDerivAt.const_smul (R^32)).const_add ((1:Mat) i)).add
      (df.hasFDerivAt.const_smul (R^28))).congr_of_eventuallyEq eq
    rw [ef]
    exact DFunLike.congr_fun dr.fderiv v
  have a : ContDiffAt ℝ ∞ V x := contDiffAt_const
  have t := L.contDiff.contDiffAt.comp x sm (n:=∞)
  refine ⟨(a.add t).congr_of_eventuallyEq e,?_⟩
  rw [(jet_germ l e).self_of_nhds,jet_add l a t,jet_linear l L sm,add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · by_cases ne : l = []
    · subst l
      simp only [jetList,V,norm_smul,Real.norm_of_nonneg (pow_nonneg rp.le 32)]
      exact bg
    rw [show V = (fun _ => R^32 • fderiv ℝ g u v) from rfl,constant_jet ne]
    exact (show ‖(0:C2 → Period) x‖ ≤ R^32 * ‖fderiv ℝ g u v‖ by simp;positivity).trans bg
  · simpa only [L,_root_.smul_apply,ContinuousLinearMap.id_apply,norm_smul,
      Real.norm_of_nonneg (pow_nonneg rp.le 28)] using bf

end Ricci5.Kummer.Forms.IndependentMarking
