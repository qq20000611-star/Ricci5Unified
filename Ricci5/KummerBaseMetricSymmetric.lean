import Ricci5.KummerBaseMetricRegular

/-! # Full group symmetry of the moving background without a global frame -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.BaseMetric

open ProductAtlas Kummer Kummer.AxisHeat Kummer.CanonicalForm Kummer.CapMetric
open Kummer.Residual (Form Space)
open HeatGauge (eu)
open ALE (Spin)
open AtlasHeat Parametrix
variable {M : Mark.Tensor} {v w : Spin} {x y : E} 
  {S T α t : ℝ} {z : Y}

variable [FlatShape] {p q : FiveManifold} {a b : Site}

open Collar (Fits)
open ProductAtlas.Site

variable {f : Path} {U : Tensor}

omit [FlatShape] in
theorem unturn (g : G) (m : Mark.Symm M) :
    sign g (stack M) = stack M := by
  have l (x : E) : turn g x = flat (lateral x,angle g (height x)) :=
    (congrArg (turn g) (split x).symm).trans (turn_flat _ _ _)
  funext c
  change value (stack M) (turn g (e c.val.1)) (turn g (e c.val.2)) = _
  refine Eq.trans ?_ ((value_e (stack M) c.val.1 c.val.2).trans (congrArg _ (key_of c)))
  rw [value_stack m,value_stack m,l,l]
  by_cases h : g.toAdd.2 = 0 <;> simp [height,lateral,angle,h]

theorem shifted (g : G) (S : ℝ) (v : Spin) (a : Site) (p : C2) :
    localBase S v (a.moved g) p = localBase S v a p := by
  unfold localBase
  change stack (Collar.vertical S v (a.index.shifted _) p) = _
  cases a.index <;> rfl

theorem symmetric (s : Fits S) (h : AdmissiblePeriod T α f) :
    ProductAtlas.Symmetric (reference s f) := by
  intro g
  funext y
  obtain ⟨t,p⟩ := y
  obtain ⟨a,m⟩ := exists_good s p
  have e : f t (travel g p).2 = f t p.2 := by
    by_cases n : g.toAdd.2 = 0 <;> simp [travel,mirror,n,h.even]
  apply (a.pick p).injective
  rw [act_at g m.1]
  change sign g ((a.moved g).pick _ (frozen s (f t (travel g p).2) _)) =
    a.pick p (frozen s (f t p.2) _)
  rw [e,read_frozen s (h.band _ _) (m.travel g),read_frozen s (h.band _ _) m,
    shifted]
  have l := (match_plane g ((a.source _).mp m.1).1).2
  change sign g (localBase S (f t p.2) a ((a.moved g).plane (resolvedShift _ _))) = _
  rw [l]
  exact unturn g (Collar.vertical_sym _ _ _ _)

end Ricci5.BaseMetric
