import Ricci5.KummerOrbitScaleDirections

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 300000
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
local instance instScaleEquationTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {ι : Type} {n k : ℕ}

def scaledSymbol (W B : ι → C2 → ChartTriple) (L : ι → ChartTriple →L[ℝ] ChartTriple)
    (i : ι) (x : C2) := coupledSymbol (W i x) (L i (B i x))

structure ScaleEquation (W B : ι → C2 → ChartTriple) (L : ι → ChartTriple →L[ℝ] ChartTriple)
    (Q : BallDirections ι → C2 → CoupledRows) (R : BallDirections ι → C2 → Fin 3 → Period) : Prop where
  sys : InteriorSystem (scaledSymbol W B L) B
  low : UniformJetSup B 4
  bounded : ∃ K, ∀ i, ‖L i‖ ≤ K
  sw : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (W i) x
  sq : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (Q i) x
  sr : ∀ i x, x ∈ modeBall → ContDiffAt ℝ ∞ (R i) x
  w : ∀ n, UniformJetSup W n
  q : ∀ n, UniformJetSup Q n
  src : ∀ n, UniformMass R n
  eq : ∀ i : BallDirections ι, ∀ x ∈ modeBall,
    scaledSymbol W B L i.1 x (dirField B i x) = R i x + Q i x (B i.1 x)

variable {W B : ι → C2 → ChartTriple} {L : ι → ChartTriple →L[ℝ] ChartTriple}
    {Q : BallDirections ι → C2 → CoupledRows} {R : BallDirections ι → C2 → Fin 3 → Period}

theorem ScaleEquation.coefficients (h : ScaleEquation W B L Q R) (m : UniformMass B n)
    (s : UniformJetSup B k) :
    UniformMass (scaledSymbol W B L) n ∧ UniformJetSup (scaledSymbol W B L) k := by
  obtain ⟨K,bd⟩ := h.bounded
  have sb (i) := (h.sys.closed i).reg
  have sl (i : ι) (x) (hx : x ∈ modeBall) := (L i).contDiff.contDiffAt.comp x (sb i x hx)
  have ml := m.bounded_linear sb L bd
  have ps := ((h.w n).mass h.sw).pair ml h.sw sl
  constructor
  · have u := ps.linear_map (F:=CoupledRows) (fun i x hx => (h.sw i x hx).prodMk (sl i x hx)) symbolMap
    have eq : scaledSymbol W B L = fun i => symbolMap ∘ fun x => (W i x,(L i ∘ B i) x) := by
      funext i x
      rfl
    rw [eq]
    exact u
  have ls : UniformJetSup (fun i => L i ∘ B i) k := by
    intro r hr
    obtain ⟨D,dp,d⟩ := s r hr
    refine ⟨K^2*D,by positivity,?_⟩
    intro i l hs hl x hx
    rw [jet_linear l (L i) (sb i x (closedBall_subset_ball hr.2 hx))]
    apply le_trans _ (mul_le_mul_of_nonneg_left (d i l hs hl x hx) (sq_nonneg K))
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((L i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (bd i) (norm_nonneg _))) _
  have cw := (h.w k).compact (fun i x hx => (h.sw i x hx).contDiffWithinAt)
  have cl := ls.compact (fun i x hx => (sl i x hx).contDiffWithinAt)
  have c : CompactJets (scaledSymbol W B L) k := (cw.prod cl).post coupledSymbol_smooth
  exact c.sup (fun i x hx => (h.sys.reg i x hx).contDiffWithinAt)

theorem ScaleEquation.increment (h : ScaleEquation W B L Q R) (m : UniformMass B (n+1))
    (s : UniformJetSup B (k+1)) (split : n ≤ k+1+k) : UniformMass B (n+2) := by
  have sb (i : BallDirections ι) := (h.sys.closed i.1).reg
  have prev := m.directions
  have sys := h.sys.directions
  obtain ⟨pm,ps⟩ := h.coefficients m s
  have prod := sys.products prev (pm.reindex Prod.fst) (ps.reindex Prod.fst) s.directions split
  apply m.of_directions
  refine sys.raise prev ?_ prod
  have rhs : UniformMass (fun i : BallDirections ι => chainField (Q i) (B i.1)) (n+1) :=
    (m.reindex Prod.fst).chain (h.q _) h.sq sb (fun _ _ _ => rfl)
  exact (h.src _).sum_eq rhs h.sr (fun i x hx => chainField_reg (h.sq i x hx) (sb i x hx))
    (fun i x hx => h.eq i x hx)


theorem ScaleEquation.all_mass (h : ScaleEquation W B L Q R) (n : ℕ) : UniformMass B n := by
  have sm (i) := (h.sys.closed i).reg
  have low (j : ℕ) (hj : j ≤ 4) : UniformMass B j := by
    intro r hr
    obtain ⟨D,dp,bd⟩ := h.low.mass sm r hr
    exact ⟨D,dp,fun i l hs hl => bd i l hs (hl.trans hj)⟩
  induction n with
  | zero => exact low 0 (by decide)
  | succ n ih =>
    by_cases hn : n < 4
    · exact low _ hn
    have prev : UniformMass B (n-1+1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [show n+1 = n-1+2 by omega]
    by_cases small : n ≤ 8
    · exact h.increment (k:=3) prev h.low (by omega)
    have m : UniformMass B (n-5+1+4) := by rwa [show n-5+1+4 = n by omega]
    exact h.increment prev (m.embed (fun i x hx => (sm i x hx).contDiffWithinAt)) (by omega)

theorem ScaleEquation.all_sup (h : ScaleEquation W B L Q R) (n : ℕ) : UniformJetSup B n :=
  (h.all_mass (n+4)).embed (fun i x hx => ((h.sys.closed i).reg x hx).contDiffWithinAt)

end Ricci5.Kummer.Forms.IndependentMarking
