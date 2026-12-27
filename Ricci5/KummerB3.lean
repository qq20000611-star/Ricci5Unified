import Ricci5.KummerB3Patch
import Ricci5.KummerB3Stokes
import Ricci5.KummerB3Directional
import Ricci5.KummerB3Elimination

/-!
# B3. Baseline exact TT period projection

The conditional statement is expressed in material jets and fixed L²
markings. A residual derivative is a HasDerivAt statement along its
metric germ. The exponents are expanded in Scales.rhs_eq. The integral
formula costAt is independent of the residual path (Fibre.independent).
The optional chart bounds are only needed in the Hölder result.
-/
noncomputable section
open Set MeasureTheory Matrix
namespace Ricci5.Kummer
open Projection Projection.Tensor
variable {Ω X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [CompactSpace X] [OpensMeasurableSpace X]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {a : Central Ω X} {i : ι} {β : κ → ℝ} {p : Axial → Matrix ι κ ℝ}
  {z : Ω → Axial} {c d : Ω → ℝ} {u : Ω → X → Point} {Z : Ω → X → Test}
  {b : Strip a H p z i β c d u Z}

/-- (1) and (2). Use Ω for the entire strip or for a lift of it. -/
theorem b3 [PreconnectedSpace X] (data : Strip a H p z i β c d u Z)
    (e : a.z = .diagonal Ω)
    (low : SmallData a.domain (fun y => u y.1 y.2)) :
    (∀ n, Du (a.μ n) (u n) (Z n) (fun x => .of (u n x).residual) =
      scalarOp (scalar i β p) (z n) (c n) (d n) - costAt a p z i β c u Z n) ∧
    (∀ n, ∀ r : PeriodPath (data.atPoint n).m,
      (∀ x, r.U 0 x = pull ((data.atPoint n).test.E x) (.of (u n x).residual)) →
      HasDerivAt (r.coord i β)
        (scalarOp (scalar i β p) (z n) (c n) (d n) - costAt a p z i β c u Z n) 0) ∧
    ∃ K ≥ 1, ∀ n, |costAt a p z i β c u Z n| ≤ K * (a.w n).rhs :=
  data.baseline e low

/-- In transported charts the argument of Du can be read literally as
the restriction of ∂tG + 2 Ric(G) − L_W G in the project coordinate
definitions. All observations use the same bound. -/
theorem b3_flow [PreconnectedSpace X] (data : Strip a H p z i β c d u Z)
    (e : a.z = .diagonal Ω)
    (low : SmallData a.domain (fun y => u y.1 y.2))
    (chart : ∀ n x, Coordinate.Realizes (u n x)) :
    (∀ n, Du (a.μ n) (u n) (Z n) (fun x => (chart n x).horizontal) =
      scalarOp (scalar i β p) (z n) (c n) (d n) - costAt a p z i β c u Z n) ∧
    (∀ n, ∀ r : PeriodPath (data.atPoint n).m,
      (∀ x, r.U 0 x = pull ((data.atPoint n).test.E x) (chart n x).horizontal) →
      HasDerivAt (r.coord i β)
        (scalarOp (scalar i β p) (z n) (c n) (d n) - costAt a p z i β c u Z n) 0) ∧
    ∃ K ≥ 1, ∀ n, |costAt a p z i β c u Z n| ≤ K * (a.w n).rhs := by
  simp only [Coordinate.Realizes.horizontal_eq]
  exact b3 data e low

/-- A single constant for any finite list of period coordinates,
including repetitions and non-basis negative vectors. -/
theorem b3_finite [PreconnectedSpace X] {J : Type*} [Finite J]
    (indices : J → ι) (vectors : J → κ → ℝ) (tests : J → Ω → X → Test)
    (data : ∀ j, Strip a H p z (indices j) (vectors j) c d u (tests j))
    (e : a.z = .diagonal Ω)
    (low : SmallData a.domain (fun y => u y.1 y.2)) :
    ∃ K ≥ 1, ∀ j n,
      let F := costAt a p z (indices j) (vectors j) c u (tests j) n
      Du (a.μ n) (u n) (tests j n) (fun x => .of (u n x).residual) =
        scalarOp (scalar (indices j) (vectors j) p) (z n) (c n) (d n) - F ∧
      |F| ≤ K * (a.w n).rhs := by
  let f j := costAt a p z (indices j) (vectors j) c u (tests j)
  have h (j) : Big a.z a.rhs (f j) :=
    (data j).estimate low ((data j).graph_diag e) ((data j).velocity_diag e)
  obtain ⟨K,k,r⟩ := Big.uniform h
  exact ⟨K,k,fun j n => ⟨(data j).projection n,(r j).value n⟩⟩

variable {g l : Axial → ℝ} {r : Axial → ℝ → ℝ}
  {w : Axial → Scales} {α R T : ℝ} {S : Set Axial}

/-- Scaled (2) on all the comparison cylinders with one constant. -/
theorem b3_holder (q : Records b g l r)
    (cover : Covers a z S w R α)
    (hp : MatBig a.z 1 (fun n => p (z n)))
    (low : SmallData a.domain (fun y => u y.1 y.2))
    (hv : MatBig a.z a.rate (fun n => velocity p (z n))) :
    (∀ n, costAt a p z i β c u Z n = defect p i β g l r (z n)) ∧
    ∃ K ≥ 1,
      ∀ x ∈ S, ParBound (back x (R*(w x).a)) (R*(w x).a) α
        (defect p i β g l r) (K*(w x).rhs) :=
  ⟨q.consistent,q.local_bounds cover hp low hv⟩

/-- (3). The sufficient explicit choice of m, α is feasible by admissible.
The global extension is Records.global. -/
theorem b3_terminal (q : Records b g l r) (t : Terminal)
    (cover : Covers a z S w R t.α) (hR : 0 < R)
    (hp : MatBig a.z 1 (fun n => p (z n)))
    (low : SmallData a.domain (fun y => u y.1 y.2))
    (hv : MatBig a.z a.rate (fun n => velocity p (z n))) :
    ∃ K ≥ 0,
      ∀ x : Axial, x.2 < T → ∀ a₀ ≤ (1/2:ℝ),
        (∀ y ∈ back x (a₀*radius T x), y ∈ S ∧ t.At (w y) (radius T y)) →
        ParBound (back (0,0) a₀) 1 t.α (defect p i β g l r ∘ zoom x (radius T x))
          (K*(radius T x)^(2*t.m-1+t.β)) :=
  q.terminal t cover hR hp low hv

/-- Change time and translate the projected scalar equation.
The shift has terminal value zero and is the unique solution by
Drift.terminal, Drift.solves and Drift.unique. See Drift.cylinder for
the O(ρ) bound on the new coefficient. -/
theorem b3_translate (τ : Clock) {M : ℝ} (D : Drift (τ.τ τ.U) (τ.τ τ.T) α M (τ.divided l))
    (q : Records b (fun y => τ.c y.2) l r)
    (x : Axial) (hx : x.2 ∈ Ioo (τ.τ τ.U) (τ.τ τ.T))
    (n : Ω) (hn : z n = τ.translated l D x)
    (hu : DifferentiableAt ℝ (scalar i β p) (z n)) :
    deriv (r (z n)) 0 / τ.c (τ.inverse x.2) =
      scalarOp (scalar i β p ∘ τ.translated l D) x 1 (D.anchored x) -
        costAt a p z i β c u Z n / τ.c (τ.inverse x.2) := by
  have e := (q.identity n).deriv
  rw [hn] at e hu ⊢
  exact τ.change l D _ x hx hu _ _ e

/-- Translation using only differentiability of the metric density
operator in the original two parameters. -/
theorem b3_translate_family (τ : Clock) {M : ℝ}
    (D : Drift (τ.τ τ.U) (τ.τ τ.T) α M (τ.divided l))
    (q : Records b (fun y => τ.c y.2) l r)
    (x : Axial) (hx : x.2 ∈ Ioo (τ.τ τ.U) (τ.τ τ.T))
    (n : Ω) (hn : z n = τ.translated l D x)
    (family : Family (b.atPoint n).m p (z n)) :
    deriv (r (z n)) 0 / τ.c (τ.inverse x.2) =
      scalarOp (scalar i β p ∘ τ.translated l D) x 1 (D.anchored x) -
        costAt a p z i β c u Z n / τ.c (τ.inverse x.2) :=
  b3_translate τ D q x hx n hn (family.frechet i β).differentiableAt

end Ricci5.Kummer
