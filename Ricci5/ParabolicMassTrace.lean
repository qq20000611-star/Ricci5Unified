import Ricci5.ParabolicTerminalTests
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDual

/-! Recover the mass derivative and the actual initial trace from the
terminal-test variational formulation. Both are Bochner identities. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal
namespace Ricci5.Parabolic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {T : ℝ}

theorem mass_trace_of_terminal_tests (ht : 0<T) (p q : ℝ → V →L[ℝ] ℝ) (p₀ : V →L[ℝ] ℝ)
    (hp : MemLp p 2 (timeMeasure T)) (hq : MemLp q 2 (timeMeasure T))
    (weak : ∀ v : terminalTests V T,
      (∫ t, p t (deriv v.val t) ∂timeMeasure T)+(∫ t, q t (v.val t) ∂timeMeasure T) = -p₀ (v.val 0)) :
    ∃ w : timeH1 (V →L[ℝ] ℝ) T, p =ᵐ[timeMeasure T] w.toFun ∧ w.deriv =ᵐ[timeMeasure T] q ∧ w.initial=p₀ := by
  have dis (x : V) (φ : ℝ → ℝ) (hs : ContDiff ℝ (⊤:ℕ∞) φ) (_ : HasCompactSupport φ)
      (support : tsupport φ⊆Ioo (0:ℝ) T) :
      (∫ t in Ioo 0 T, deriv φ t*p t x) = -∫ t in Ioo 0 T, φ t*q t x := by
    have vanish₀ : φ 0=0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl 0 (support h).1)
    have vanishT : φ T=0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl T (support h).2)
    let v : terminalTests V T := ⟨fun t => φ t • x,(hs.of_le
      (WithTop.coe_le_coe.mpr (le_top : (1:ℕ∞)≤⊤))).smul contDiff_const,by simp [vanishT]⟩
    have d (t : ℝ) : deriv v.val t=deriv φ t • x :=
      ((hs.differentiable (by simp) t).hasDerivAt.smul_const x).deriv
    have w := weak v
    change _+(∫ t, q t (φ t • x) ∂timeMeasure T) = -p₀ (φ 0 • x) at w
    simp only [d,map_smul,smul_eq_mul,vanish₀,zero_mul,neg_zero] at w
    rw [setIntegral_congr_set Ioo_ae_eq_Icc,setIntegral_congr_set Ioo_ae_eq_Icc]
    change (∫ t, deriv φ t*p t x ∂timeMeasure T) = -∫ t, φ t*q t x ∂timeMeasure T
    linarith only [w]
  obtain ⟨w,wp,wq⟩ := exists_timeH1_dual_of_weak_deriv ht hp hq dis
  refine ⟨w,wp,wq,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  let v : terminalTests V T := ⟨fun t => (1-t/T) • x,
    (contDiff_const.sub (contDiff_id.div_const T)).smul contDiff_const,by simp [ht.ne']⟩
  have v₀ : v.val 0=x := by simp [v]
  let Vh := timeH1.ofContDiffOn ht.le v.val v.property.1.contDiffOn
  have valH : EqOn Vh.toFun v.val (Icc 0 T) := timeH1.toFun_ofContDiffOn ht.le _ _
  have derH : Vh.deriv =ᵐ[timeMeasure T] deriv v.val := timeH1.deriv_ofContDiffOn ht.le _ _
  have left : (∫ t, w.toFun t (Vh.deriv t) ∂timeMeasure T)=∫ t, p t (deriv v.val t) ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [wp,derH] with t a b
    rw [←a,b]
  have right : (∫ t, w.deriv t (Vh.toFun t) ∂timeMeasure T)=∫ t, q t (v.val t) ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [wq,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=T))] with t a b
    rw [a,valH b]
  have ip := timeH1.integral_dual_deriv_add_deriv_dual ht.le w Vh
  rw [left,right,weak,valH ⟨ht.le,le_rfl⟩,v.property.2,map_zero,zero_sub,valH ⟨le_rfl,ht.le⟩,v₀,timeH1.toFun_zero] at ip
  exact neg_injective ip.symm

end Ricci5.Parabolic
