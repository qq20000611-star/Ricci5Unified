import Ricci5.KummerCollarAtlas

/-! # All active coordinates describe a single geometric background -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Collar

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

open Mark
variable {n : Spin} {S : ℝ}

variable [FlatShape]

structure Fits (S : ℝ) : Prop where
  pos : 0 < S
  fit : 2*S < (coreRadius/2)^2

theorem descent (s : Fits S) (h : Band v) (i j : ChartIndex)
    [Nonempty i.domain] [Nonempty j.domain] (p : i.domain) (q : j.domain)
    (e : i.param p = j.param q) (m : i.param p ∈ i.active S) (n : j.param q ∈ j.active S) :
    Across S v i j p q (fderiv ℂ (j.chart ∘ i.chart.symm) p.val) := by
  by_cases l : i.param p ∈ exterior S
  · obtain ⟨a,b⟩ := on_exterior s.pos s.fit v i p l
    obtain ⟨c,d⟩ := on_exterior s.pos s.fit v j q (e ▸ l)
    have k := exterior_regular s.pos l
    rw [i.blowdown_param] at k
    have w := (regular_tensors_change i j p q e k).2
    constructor
    · intro x y
      rw [(vertical_sym _ _ j _).polar,(vertical_sym _ _ i _).polar,←map_add]
      simp only [c,w,a]
    intro u
    rw [b,d]
    simp
  · cases i with
    | window => exact (l m).elim
    | cap b r =>
      cases j with
      | window => exact (l (e.symm ▸ n)).elim
      | cap c t => exact patch S h b c r t p q e

theorem descent_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {f : E → Spin} {A : E → C2} (s : Fits S) (h : Band (f p))
    (a : ContDiffAt ℝ ∞ f p) (d : ContDiffAt ℝ ∞ A p) (i : ChartIndex) :
    ContDiffAt ℝ ∞ (fun z => vertical S (f z) i (A z)) p ∧
    ContDiffAt ℝ ∞ (fun z => horizontalMap S (f z) i (A z)) p := by
  cases i
  · exact ⟨contDiffAt_const,contDiffAt_const⟩
  · exact cap_smooth h s.pos a d _

end Ricci5.Collar
