import Ricci5.KummerLimitInverse
import Ricci5.KummerUniformLimit
import Ricci5.KummerUnitSolver

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! The full weighted Schauder estimate with no loss of exponent for
all right-hand sides measured directly in the physical tests. -/
noncomputable section
open Filter Topology Metric
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical
open Concentration.Physical.CutMetric
open Schauder.SecondOrder

variable {P : BackgroundScale} {ν α β δ C D δ' C' D' F : ℝ} {u f : OneForm}

private theorem unit_value (h : UnitLimit P ν β u f) : atWeight (geometry P) ν u 1 := by
  obtain ⟨A,w,z,_,_,sup,_,lim,_⟩ := h.approx
  apply (weight_test_iff P ν u zero_le_one).mpr
  intro y X
  exact le_of_tendsto (lim y X).norm (Eventually.of_forall fun n =>
    (weight_test_iff P ν _ zero_le_one).mp (sup n) y X)

variable {lo : 0 < ν} {ha : 0 < α} {hb : α < 1} {ha' : 0 < β} {hb' : β < 1}

theorem SchauderInverse.endpoint (G : SchauderInverse P lo ha' hb' δ' C' D')
    (L : SchauderInverse P lo ha hb δ C D) (hab : α < β) (hc : 0 < C)
    (hd' : 0 < δ') (hc' : 0 < C') (hD' : 0 < D') (cov : TestCover P)
    (good : ∀ y u f, UnitLimit P ν β u f → (G.patch y).estimate P ν β δ' δ'⁻¹ u)
    (h : TestBound P ν β F f) :
    ∃ u : OneForm, BallSolution P G.patch ν β δ' ((1+3*C)*F) (((1+3*C)*δ'⁻¹)*F) u f ∧
      ∀ v, ChartSolution P G.patch ν δ' v f ↔ v = u := by
  obtain ⟨K,hk,ap⟩ := cov.bounded_approximation lo ha' hb'
  obtain ⟨v,b⟩ := G.approximation hd' hc' hD' (ap h)
  have cl := b.classical
  refine ⟨v,?_,fun w => ⟨fun hw => hw.unique cl hd',fun e => e.symm ▸ cl⟩⟩
  rcases h.nonneg.eq_or_lt with hz | pos
  · subst F
    simpa only [mul_zero] using b
  let R := (1+3*C)*F
  have hr : 0 < R := by unfold R; positivity
  have t := G.unit_limit L hab hc hd' hc' hD' cov pos h cl
  have eq : R • R⁻¹ • v = v := by rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have sup := weight_smul R zero_le_one (unit_value t)
  change atWeight (geometry P) ν (R • R⁻¹ • v) (|R| * 1) at sup
  rw [eq,abs_of_pos hr,mul_one] at sup
  refine ⟨sup,b.valid,?_,b.equation⟩
  intro y r hlt
  have est := good y _ _ t
  unfold SchauderPatch.estimate at est ⊢
  have a := est.smul R
  rw [← SchauderPatch.read_smul,eq,abs_of_pos hr] at a
  rw [mul_right_comm (1+3*C) δ'⁻¹]
  exact a.mono (closedBall_subset_closedBall hlt.le) le_rfl

/-- One atlas works simultaneously for arbitrary data in the direct
test space. Constants are chosen before the background and right-hand side. -/
theorem cut_uniform_test_inverse (lo : 0 < ν) (hi : ν < 2) (ha : 0 < β) (hb : β < 1) :
    ∃ ε δ C D : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧ 0 < D ∧
      ∀ Q : BackgroundScale, SmallScale Q ε →
      ∃ p : Resolved → SchauderPatch, ∀ {f : OneForm} {F : ℝ}, TestBound Q ν β F f →
        ∃ u : OneForm, BallSolution Q p ν β δ (C*F) (D*F) u f ∧
          ∀ v, ChartSolution Q p ν δ v f ↔ v = u := by
  obtain ⟨ε,d,c,k,he,hd,h1,hc,hk,H⟩ := cut_unit_inverse lo hi ha hb (unit_limit_cover lo ha hb)
  have h := half_lt_self ha
  obtain ⟨s,t,m,n,hs,_,_,hm,_,J⟩ := cut_schauder_inverse lo hi (half_pos ha) (h.trans hb)
  obtain ⟨r,hr,A⟩ := small_test_cover
  refine ⟨min ε (min s r),d,1+3*m,(1+3*m)*d⁻¹,lt_min he (lt_min hs hr),hd,h1,
    by positivity,by positivity,?_⟩
  intro Q small
  obtain ⟨G,good⟩ := H Q ⟨(lt_min_iff.mp small.1).1,(lt_min_iff.mp small.2.1).1,
    (lt_min_iff.mp small.2.2).1⟩
  have rest : SmallScale Q (min s r) := ⟨(lt_min_iff.mp small.1).2,
    (lt_min_iff.mp small.2.1).2,(lt_min_iff.mp small.2.2).2⟩
  obtain ⟨L⟩ := J Q ⟨(lt_min_iff.mp rest.1).1,(lt_min_iff.mp rest.2.1).1,
    (lt_min_iff.mp rest.2.2).1⟩
  have cov := A Q ⟨(lt_min_iff.mp rest.1).2,(lt_min_iff.mp rest.2.1).2,
    (lt_min_iff.mp rest.2.2).2⟩
  exact ⟨G.patch,fun b => G.endpoint L h hm hd hc hk cov good b⟩

end Ricci5.Kummer.RealGeometry
