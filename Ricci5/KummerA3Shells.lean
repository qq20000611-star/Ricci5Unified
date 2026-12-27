import Ricci5.CapHolderSum

/-! # Integration in material shells at the centre of an axial box -/
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.MovingCap

open Ricci5.CapMoments MeasureTheory
open scoped RealInnerProductSpace
variable {P U E : Type*} [PseudoMetricSpace P] [MeasurableSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {α K Q W b : ℝ} {S : Set P}

/-- A summand of a row of the material equation. The volume is
measured at the centre of the box. The dual density bound is Q/b⁴
and the bound for the section is W. -/
structure Product (S : Set P) (α K b Q W : ℝ) (μ : Measure U) (R : Set U)
    (q w : P → U → E) : Prop where
  scale : 0 < b
  finite : μ R ≠ ⊤
  volume : μ.real R ≤ K * b^4
  test : ∀ᵐ v ∂μ.restrict R, BoxBound S α (fun x => q x v) (K * Q / b^4)
  section_bound : ∀ᵐ v ∂μ.restrict R, BoxBound S α (fun x => w x v) (K * W)
  dual : ∀ x ∈ S, AEStronglyMeasurable (q x) (μ.restrict R)
  field : ∀ x ∈ S, AEStronglyMeasurable (w x) (μ.restrict R)

def Piece (S : Set P) (α K Q W : ℝ) (f : P → ℝ) :=
  ∃ (b : ℝ) (R : Set U) (μ : Measure U) (q w : P → U → E),
    Product S α K b Q W μ R q w ∧
    ∀ x ∈ S, f x = ∫ v in R, ⟪q x v,w x v⟫ ∂μ

theorem Piece.bound {f : P → ℝ} (p : Piece (U:=U) (E:=E) S α K Q W f)
    (hk : 0 ≤ K) (hq : 0 ≤ Q) (hw : 0 ≤ W) :
    BoxBound S α f (2*K^3*(Q*W)) := by
  obtain ⟨r,R,μ,q,w,g,e⟩ := p
  have pos := g.scale
  have z := BoxBound.shell_pairing g.finite
    (show 0 ≤ K*Q/r^4 by positivity) (show 0 ≤ K*W by positivity)
    g.dual g.field g.test g.section_bound
  have m := z.mono (show 2*(K*Q/r^4)*(K*W)*μ.real R ≤ 2*K^3*(Q*W) from
    (mul_le_mul_of_nonneg_left g.volume (by positivity : 0 ≤ 2*(K*Q/r^4)*(K*W))).trans_eq
      (by field_simp))
  constructor
  · intro x hx
    rw [e x hx]
    exact m.size x hx
  intro x hx y hy
  rw [e x hx,e y hy]
  exact m.diff x hx y hy

/-- A general dyadic series, also allowing finitely many nonzero entries. -/
structure Expansion (U E : Type*) [MeasurableSpace U] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (S : Set P) (α K : ℝ)
    (A B : ℕ → ℝ) (f : P → ℝ) where
  term : ℕ → P → ℝ
  piece : ∀ j, Piece (U:=U) (E:=E) S α K (A j) (B j) (term j)
  eqn : ∀ x ∈ S, f x = ∑' j, term j x

theorem Expansion.bound {f : P → ℝ} {A B : ℕ → ℝ} {D : ℝ}
    (e : Expansion U E S α K A B f)
    (hk : 0 ≤ K) (ha : ∀ j, 0 ≤ A j) (hb : ∀ j, 0 ≤ B j)
    (r : HasSum (fun j => A j*B j) D) :
    BoxBound S α f (2*K^3*D) := by
  have m := BoxBound.sum (r.mul_left (2*K^3))
    (fun j => (e.piece j).bound hk (ha j) (hb j))
  constructor
  · intro x hx
    rw [e.eqn x hx]
    exact m.size x hx
  intro x hx y hy
  rw [e.eqn x hx,e.eqn y hy]
  exact m.diff x hx y hy
end Ricci5.Kummer.MovingCap
