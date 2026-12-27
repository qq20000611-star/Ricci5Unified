import Ricci5.KummerLimitSmoothing
import Ricci5.KummerUnitLimit
import Ricci5.KummerWholeSequence

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! At the higher exponent the source bound of the smooth sequence
may depend on the background. The lower exponent controls the weighted
supremum of the very same solutions uniformly. -/
noncomputable section
open Filter Topology
namespace Ricci5.Kummer.RealGeometry
open FibreWeight Concentration Concentration.Physical Concentration.Physical.CutMetric

variable {P : BackgroundScale} {ν α β F M R : ℝ} {f u : OneForm}

/-- The common bound R is used for the limit and for the supremum of
each solution. The additional normalization only enters the smooth tests. -/
private theorem unit_limit_of_sequence {w z : ℕ → OneForm}
    (hr : 0 < R) (src : SourceCharts P ν β f R)
    (prob : ∀ j, Problem (geometry P) ν β (w j) (z j) M)
    (bound : ∀ j, atWeight (geometry P) ν (w j) R)
    (sol : ∀ y : Resolved, ∀ X : SurfaceTangent y,
      Tendsto (fun j => w j y X) atTop (𝓝 (u y X)))
    (rhs : ∀ y : Resolved, ∀ X : SurfaceTangent y,
      Tendsto (fun j => z j y X) atTop (𝓝 (f y X))) :
    UnitLimit P ν β (R⁻¹ • u) (R⁻¹ • f) := by
  have t := (inv_pos.mpr hr).le
  let A := max 1 (R⁻¹ * M)
  have p : 0 < A := one_pos.trans_le (le_max_left _ _)
  have unit (j : ℕ) : atWeight (geometry P) ν (R⁻¹ • w j) 1 := by
    simpa only [inv_mul_cancel₀ hr.ne'] using! (prob j).equation.scale_bound t (bound j)
  refine ⟨?_,A,fun j => R⁻¹ • w j,fun j => R⁻¹ • z j,p,
    fun j => (prob j).equation.smul _,unit,?_,
    fun y X => (sol y X).const_smul R⁻¹,fun y X => (rhs y X).const_smul R⁻¹⟩
  · simpa only [inv_mul_cancel₀ hr.ne'] using! src.smul t
  intro j
  have big := ((prob j).smul t).enlarge (le_max_right 1 (R⁻¹ * M))
  have val : atWeight (geometry P) ν (R⁻¹ • w j) A :=
    fun y => (unit j y).trans (le_max_left _ _)
  have a := (inv_pos.mpr p).le
  constructor
  · simpa only [A,inv_mul_cancel₀ p.ne'] using! big.smul a
  · simpa only [inv_mul_cancel₀ p.ne'] using! big.equation.scale_bound a val

variable {δ C D δ' C' D' : ℝ} {lo : 0 < ν} {ha : 0 < α} {hb : α < 1}
    {ha' : 0 < β} {hb' : β < 1}

theorem SchauderInverse.unit_limit (Ghigh : SchauderInverse P lo ha' hb' δ' C' D')
    (Glo : SchauderInverse P lo ha hb δ C D) (hab : α < β) (hc : 0 < C)
    (hd' : 0 < δ') (hc' : 0 < C') (hD' : 0 < D') (cov : TestCover P)
    (hF : 0 < F) (h : TestBound P ν β F f) (hu : ChartSolution P Ghigh.patch ν δ' u f) :
    UnitLimit P ν β (((1+3*C)*F)⁻¹ • u) (((1+3*C)*F)⁻¹ • f) := by
  obtain ⟨g,M,hM,low,high,lim⟩ := cov.limit_smoothing lo ha hab hb' h
  have same (j : ℕ) : Ghigh.solve (g j) = Glo.solve (g j) :=
    (Glo.toCutInverse.unique _ _).mp (Ghigh.right _)
  have prob (j : ℕ) : Problem (geometry P) ν β (readForm (Ghigh.solve (g j))) (readForm (g j)) M := by
    have src := (sourceSize_tests lo ha' hb' (g j)).mp (high j)
    have sm := read_smooth (Ghigh.solve (g j))
    exact ⟨(Ghigh.toCutInverse.local_equations (g j)).physical,sm,
      weight_finite P ν sm.continuous,src.1,src.2.1,src.2.2⟩
  refine unit_limit_of_sequence (by positivity) (ForcingBound.mono h.charts ?_) prob ?_
    (Ghigh.tendsto_solution hd' hc' hD' high lim hu) lim
  · exact le_mul_of_one_le_left hF.le (le_add_of_nonneg_right (by positivity))
  intro j
  rw [same]
  intro y
  have b := sup_bound (weight_finite P ν (read_smooth (Glo.solve (g j))).continuous) y
  exact b.trans ((Glo.estimate (g j)).trans
    ((mul_le_mul_of_nonneg_left (low j) hc.le).trans (by nlinarith)))

end Ricci5.Kummer.RealGeometry
