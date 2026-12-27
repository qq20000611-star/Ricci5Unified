import Ricci5.EguchiHansonPhysicalProjection

/-! Compatibility of the actual three-mode correction and the rigidity
argument for a limit of the same sequence of geometric tests. -/
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open scoped Quaternion RealInnerProductSpace
namespace Ricci5.EguchiHanson.Link
open LocalMetric PeriodForm AngularForms AngularForms.FrameJet
open Ricci5.PeriodMoments.QuaternionFrame
variable {a : ℝ}
open Ricci5.Kummer.CapHeat
variable {ha : 0<a} {T c t : ℝ}
open scoped ENNReal
open Ricci5.CapMoments

variable {h1 : (0:ℝ)<1} {p : PhysicalTests h1}
  {z : ℝ} {v : Profile OpenChart Columns}
  {Q : Fin 3 → Coeff} {U B : Fin 3 → Family}

theorem PhysicalLimit.rigidity (h : PhysicalLimit p (v 0 z))
    (hc : 0<c) (heat : PowerAncient h1 c 0 v)
    (bound : ∀ x, ∃ M, ∀ t≤0, ∀ z, ‖v t z x‖≤M) (con : Continuous (v 0 z))
    (rep : v 0 z=assemble Q) (cp : ∀ i, CompactPair 1 (Q i) (U i) (B i))
    (slice : HeatSlice h1 c (v 0 z) (heat.t₁.W.W.val 0 z) (heat.z₂.W.W.val 0 z))
    {value : ℝ × Angle → ℝ} (cont : ContinuousOn value strip)
    (agrees : ∀ x : OpenChart, value x.val=‖v 0 z x‖) :
    v 0 z=0 ∧ ∀ x∈strip, ModelValue (value x) := by
  let obs : PowerObservation h1 c v z :=
    ⟨heat,bound,con,Q,U,B,rep,cp,slice,h.material,value,cont,agrees⟩
  exact ⟨obs.vanishes hc,fun _ m => obs.model hc m⟩

open Ricci5.PeriodMoments
open scoped Matrix.Norms.Operator

/-- If every degenerating sequence of material points admits a subsequence
with the stated physical test bounds and limits, a single constant works
simultaneously at all those points. -/
theorem uniform_physical_inverse {P : Type*} (scale : P → ℝ) (G : P → PeriodMatrix)
    (compact : ∀ r : ℕ → P, Tendsto (fun n => scale (r n)) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q : PhysicalTests (by norm_num),
        ∀ n, G (r (φ n))=q.gram n) :
    ∃ δ : ℝ, 0<δ ∧ ∀ p, |scale p|<δ → (G p).det≠0 ∧ ‖(G p)⁻¹‖≤2/shellMass := by
  classical
  by_contra e
  have bad (n : ℕ) : ∃ p, |scale p|<1/((n:ℝ)+1) ∧
      ¬ ((G p).det≠0 ∧ ‖(G p)⁻¹‖≤2/shellMass) := by
    by_contra no
    apply e
    refine ⟨1/((n:ℝ)+1),by positivity,fun p hp => ?_⟩
    by_contra fail
    exact no ⟨p,hp,fail⟩
  choose r b f using bad
  have h : Tendsto (fun n => scale (r n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun n => norm_nonneg _) (fun n => (b n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,_,q,m⟩ := compact r h
  obtain ⟨n,g⟩ := q.gram_inverse.exists
  exact f (φ n) (by rw [m]; exact g)

end Ricci5.EguchiHanson.Link
