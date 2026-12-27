import Ricci5.KummerOrbitGridJet

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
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
local instance instGridProductTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {S : Set Labels} {u : Labels} {l : List ModeIncrement}
  {f : Labels → E} {A : Labels → E →ₗ[ℝ] (Resolved → Period)} {K H : ℝ}

/-- An integrable majorant of the squared rows suffices for coercivity. -/
def ModeRowMass (q : Resolved → Period) (K : ℝ) : Prop :=
  ∃ d : Resolved → ℝ, Integrable d flatMeasure ∧ (∫ y, d y ∂flatMeasure) ≤ K ∧
    ∀ᵐ y ∂flatMeasure, rowSquare (q y) ≤ d y

theorem ModeRowMass.zero (kp : 0 ≤ K) : ModeRowMass 0 K := by
  refine ⟨0,integrable_zero _ _ _,by simpa using kp,?_⟩
  exact Eventually.of_forall fun y => by simp [rowSquare]

theorem ModeRowMass.mono {q : Resolved → Period} (h : ModeRowMass q K) (le : K ≤ H) :
    ModeRowMass q H := by
  obtain ⟨d,i,k,g⟩ := h
  exact ⟨d,i,k.trans le,g⟩

theorem ModeRowMass.add {q r : Resolved → Period} (h : ModeRowMass q K) (k : ModeRowMass r K) :
    ModeRowMass (q+r) (4*K) := by
  obtain ⟨d,i,a,g⟩ := h
  obtain ⟨e,j,b,f⟩ := k
  refine ⟨_,(i.add j).const_mul 2,?_,?_⟩
  · rw [integral_const_mul,integral_add' i j]
    linarith
  · filter_upwards [g,f] with y hy ky
    apply (rowSquare_add _ _).trans
    rw [Pi.add_apply]
    linarith

theorem ModeRowMass.sub {q r : Resolved → Period} (h : ModeRowMass q K) (k : ModeRowMass r H) :
    ModeRowMass (q-r) (2*(K+H)) := by
  obtain ⟨d,i,a,g⟩ := h
  obtain ⟨e,j,b,f⟩ := k
  refine ⟨_,(i.add j).const_mul 2,?_,?_⟩
  · rw [integral_const_mul,integral_add' i j]
    linarith
  · filter_upwards [g,f] with y hy ky
    apply (rowSquare_sub _ _).trans
    rw [Pi.add_apply]
    linarith

theorem modeDelta_product_step (w : ModeIncrement) (l : List ModeIncrement)
    (A : Labels → E →ₗ[ℝ] (Resolved → Period)) (f : Labels → E) :
    modeDelta (w::l) (fun x => A x (f x)) =
      modeDelta l (fun x => A x (w.diff f x)) +
      modeDelta l (fun x => w.diff A x ((f ∘ w.move) x)) := by
  rw [modeDelta,←modeDelta_add]
  congr 1
  funext x
  simp only [ModeIncrement.diff,Pi.add_apply,Function.comp_apply,map_smul,map_sub,
    LinearMap.smul_apply,LinearMap.sub_apply,←smul_add]
  congr 1
  abel

theorem modeDelta_product (grid : ModeGrid S l u)
    (bd : ∀ p q : List ModeIncrement, p.length + q.length = l.length → ∀ x y,
      ModeGrid S p x → ModeGrid S q y → ModeRowMass (modeDelta p A x (modeDelta q f y)) K) :
    ModeRowMass (modeDelta l (fun x => A x (f x)) u) (4^l.length*K) := by
  induction l generalizing S A f with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul]
    exact bd [] [] rfl u u grid grid
  | cons w l ih =>
    rw [modeDelta_product_step,Pi.add_apply,List.length_cons,pow_succ',mul_assoc]
    apply ModeRowMass.add
    · apply ih (S:=w.domain S) grid
      intro p q e x y hx hy
      exact bd p (w::q) (by simp only [List.length_cons]; omega) x y
        (hx.mono inter_subset_left) hy
    · apply ih (S:=w.domain S) grid
      intro p q e x y hx hy
      rw [modeDelta_move]
      exact bd (w::p) q (by simp only [List.length_cons]; omega) x (w.move y) hx (hy.move w)


/-- The commutator contains at most n-1 differences of the unknown.
The two grids may be based at different points. -/
theorem modeDelta_remainder (grid : ModeGrid S l u) (kp : 0 ≤ K)
    (bd : ∀ p q : List ModeIncrement, p ≠ [] → p.length + q.length = l.length → ∀ x y,
      ModeGrid S p x → ModeGrid S q y → ModeRowMass (modeDelta p A x (modeDelta q f y)) K) :
    ModeRowMass (modeDelta l (fun x => A x (f x)) u - A u (modeDelta l f u)) (4^l.length*K) := by
  induction l generalizing S A f with
  | nil =>
    rw [List.length_nil,pow_zero,one_mul,modeDelta,modeDelta,sub_self]
    exact ModeRowMass.zero kp
  | cons w l ih =>
    rw [modeDelta_product_step,Pi.add_apply,add_sub_right_comm,List.length_cons,pow_succ',mul_assoc]
    apply ModeRowMass.add
    · apply ih (S:=w.domain S) (f:=w.diff f) grid
      intro p q ne e x y hx hy
      exact bd p (w::q) ne (by simp only [List.length_cons]; omega) x y
        (hx.mono inter_subset_left) hy
    · apply modeDelta_product (S:=w.domain S) grid
      intro p q e x y hx hy
      rw [modeDelta_move]
      exact bd (w::p) q (by simp) (by simp only [List.length_cons]; omega) x (w.move y) hx (hy.move w)

end Ricci5.Kummer.Forms.IndependentMarking
