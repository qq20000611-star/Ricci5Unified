import Ricci5.KummerMainModel

/-! # One constant for finitely many analytic profiles and all drift amplitudes -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Drift
variable {p : Params} {b : Pattern} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi}
  {c q r t M N : ℝ} {U V : Jet} {u v : Point}

structure ModelBound (p : Params) (hz : z ∈ Ioo 0 Real.pi) (U V : Jet) (M : ℝ) : Prop where
  seed : Readings p (.pair z hz) p.n U M
  caloric : heat p U = 0
  lift : Readings p (.pair z hz) p.k V M
  top : GlobalF p (heat p V) M
  order : ∀ c, (Pattern.pair z hz).atEvent c →
    LocalF p c (U .z - orient z c • heat p V) p.n M

theorem Readings.heat (h : Readings p b q V M) :
    GlobalF p (Terminal.heat p V) (M+|p.a| * M) :=
  Source.sub ((Full.time h.global).unit 0) (((Full.second h.global).unit 0).smul p.a)

theorem Model.bounds (h : Model p hz U V) : ∃ M : ℝ, 0 < M ∧ ModelBound p hz U V M := by
  obtain ⟨A,ap,a⟩ := Readings.some h.regular
  obtain ⟨B,bp,b⟩ := Readings.some h.lift
  obtain ⟨C,cp,d⟩ := h.order _ (Pattern.pair z hz).atCenter
  obtain ⟨D,dp,f⟩ := h.order _ (Pattern.pair z hz).atNegative
  let M := A+B+(B+|p.a| * B)+C+D
  refine ⟨M,by unfold M; positivity,a.mono ?_,h.caloric,b.mono ?_,Source.mono b.heat zero_lt_one ?_,?_⟩
  · unfold M; linarith [mul_nonneg (abs_nonneg p.a) bp.le]
  · unfold M; linarith [mul_nonneg (abs_nonneg p.a) bp.le]
  · unfold M; linarith
  rintro c (rfl|rfl) u j
  · exact (d j).mono j.pos (by unfold M; linarith [mul_nonneg (abs_nonneg p.a) bp.le])
  exact (f j).mono j.pos (by unfold M; linarith [mul_nonneg (abs_nonneg p.a) bp.le])

theorem ModelBound.mono (h : ModelBound p hz U V M) (k : M ≤ N) : ModelBound p hz U V N :=
  ⟨h.seed.mono k,h.caloric,h.lift.mono k,Source.mono h.top zero_lt_one k,
   fun c e _ i => (h.order c e i).mono i.pos k⟩

theorem uniform (p : Params) (hz : z ∈ Ioo 0 Real.pi) : ∃ M : ℝ, 0 < M ∧
    ∀ i : Fin 3, ModelBound p hz (background p (.pair z hz) i) (leadingJet p hz i) M := by
  choose K _ g using fun i => (models p hz i).bounds
  obtain ⟨A,d,t⟩ := collect_cost K
  exact ⟨A,d,fun i => (g i).mono (t i)⟩

theorem heat_per (h : Readings p b q V M) : periodic p (heat p V) := by
  intro t x s
  simp only [heat,h.deriv.period h.circ _ t x s]

theorem heat_even (h : Readings p b q V M) : b.Sym p (heat p V) := by
  intro k v d
  simp only [heat,h.deriv.parity (h.sym k) _ d,sign,one_mul]

end Drift

end Ricci5.Kummer.Main
