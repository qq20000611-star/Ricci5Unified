import Ricci5.KummerA2Component

/-! # Descent of even scalars and the heat operator to the flat orbifold -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Ricci5.Kummer.AxisHeat

/-- Generators of the quotient, acting only on the five spatial coordinates. -/
def Cover.moves (L : Cover) (x y : E) :=
  (∃ v ∈ L.Λ, y = x + v) ∨ y = reflect x

abbrev Cover.orbifold (L : Cover) := Quot L.moves
def Cover.project (L : Cover) (x : E) : L.orbifold := Quot.mk _ x

variable {L : Cover} {T : ℝ} {c : Parity} {F : Field} {V : Tower}

theorem descends (h : ∀ v ∈ L.Λ, Transforms (translate v) 1 F)
    (j : Transforms inversion 1 F) :
    ∃ g : ℝ → L.orbifold → ℝ, ∀ z : Y, F z = g z.1 (L.project z.2) := by
  have e (t : ℝ) (x y : E) (l : L.moves x y) : F (t,x) = F (t,y) := by
    rcases l with ⟨v,p,rfl⟩|rfl
    · simpa only [translate_apply,one_mul] using (h v p (t,x)).symm
    simpa only [invert_apply,one_mul] using (j (t,x)).symm
  exact ⟨fun t => Quot.lift (fun x => F (t,x)) (e t),fun _ => rfl⟩

theorem Component.descends (h : Component L .even V) :
    ∃ f g : ℝ → L.orbifold → ℝ, ∀ z : Y,
      V [] z = f z.1 (L.project z.2) ∧ P V z = g z.1 (L.project z.2) := by
  obtain ⟨f,j⟩ := AxisHeat.descends (L:=L) (F:=V [])
    (fun v p => by simpa only [Motion.char,mul_one] using h.period v p [])
    (by simpa only [Motion.char,mul_one,Parity.val] using h.parity [])
  obtain ⟨g,k⟩ := AxisHeat.descends (L:=L) (F:=P V)
    (fun v p => (h.period v p).operator) h.parity.operator
  exact ⟨f,g,fun z => ⟨j z,k z⟩⟩

namespace Lift
variable (h : Lift L T c F) {B : ℝ} (d : 0 < B)
include h d
theorem heat (f : Data (extend T F)) :
    Component L c (roughJet B (extend T F)) :=
  ⟨fun v p => (h.periodic v p).rough f d,h.inverted.rough f d⟩

theorem reconstruction (f : Data (extend T F)) :
    Component L c (whitney L.radius B (extend T F)) :=
  ⟨fun v p => (h.periodic v p).rebuild f (L.preserves_translation p) d,
    h.inverted.rebuild f L.preserves_inversion d⟩

theorem regular {a M : ℝ} {G : Ix → Field} (f : Regular T a M F G) :
    Component L c (regularJet B (extend T F) (fun i => extend T (G i))) :=
  ⟨fun v p => (h.periodic v p).regular f.refined d,h.inverted.regular f.refined d⟩
end Lift

end Ricci5.Kummer.AxisHeat
