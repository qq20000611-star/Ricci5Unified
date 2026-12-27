import Ricci5.KummerChannelTransfer

/-! # Invertible coordinate changes intertwine the heat operators in both directions -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Channel

open Kummer.AxisHeat Parametrix Upgrade Compensate HeatJet Bochner Bootstrap HeatChange
open AtlasHeat hiding Square
open scoped RealInnerProductSpace ContDiff
variable {T α M N K C B ε δ t s : ℝ} {z y : Y} {U V W : Tower} {F G H : Field}
  {x : E} {D : Set Y}

variable {J : Type*} {q : Coeff J}

variable {i j : Ix}

variable {φ ψ : Ix → Field} {R : Set Y}

open Matrix
variable {a b c : Law} {θ : Ix → Field}

theorem forward (r : Sheet T α φ ψ D R) (p : z ∈ D) (h : carries T a b φ z) :
    Morph T α a b φ z := by
  have l : ∀ F, prior T α F (moveTo φ z) → prior T α (F ∘ moveTo φ) z :=
    fun _ v => back (reverse r) p v
  refine ⟨r.move p,r.basis z p,h.1,l,fun F v => ?_⟩
  exact (pushed r p h (l _ v)).symm.trans
    (act_congr b (r.target.slabSet (r.forward p)) (r.push _ (r.forward p)))

theorem backward (r : Sheet T α φ ψ D R) (u : y ∈ R) (h : carries T a b φ (moveTo ψ y)) :
    Morph T α b a ψ y := by
  refine ⟨r.back u,(reverse r).basis _ u,?_,fun _ l => back r u l,fun F l => ?_⟩
  · have d := h.1
    have e : diff ψ (moveTo φ (moveTo ψ y)) * diff φ (moveTo ψ y) = 1 :=
      inverse_matrix r (r.backward u)
    rw [r.right u] at d e
    rw [d,←Matrix.mul_assoc,←Matrix.mul_assoc,e,one_mul,Matrix.mul_assoc,←transpose_mul,e,
      transpose_one,mul_one]
  · have w := pushed r (r.backward u) h l
    rwa [r.right u] at w

def thenMap (φ θ : Ix → Field) : Ix → Field := fun i => θ i ∘ moveTo φ

theorem then_to (φ θ : Ix → Field) (z : Y) :
    moveTo (thenMap φ θ) z = moveTo θ (moveTo φ z) := rfl

theorem Morph.space (p : Morph T α a b φ z) (i : Ix) : SpatialAt (φ i) z := by
  have h := p.localMap.c.differentiableAt one_ne_zero
  have d : DifferentiableAt ℝ (fun x => (z.1,x)) z.2 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  exact differentiableAt_euclidean.mp (h.snd.comp z.2 d) i

theorem Morph.chain (p : Morph T α a b φ z) (v : Morph T α b c θ (moveTo φ z)) :
    Morph T α a c (thenMap φ θ) z := by
  have e : diff (thenMap φ θ) z = diff θ (moveTo φ z) * diff φ z := by
    ext i j
    exact ds_chain p.space (v.space i) j
  refine ⟨⟨v.localMap.c.comp _ p.localMap.c,Eventually.of_forall (fun _ => rfl)⟩,
    e.symm ▸ v.frame.mul p.frame,?_,fun _ d => p.transfer _ (v.transfer _ d),fun F d => ?_⟩
  · rw [then_to,v.push,p.push,e,transpose_mul]
    simp only [Matrix.mul_assoc]
  · exact (p.equation _ (v.transfer F d)).trans (v.equation F d)

end Ricci5.Channel
