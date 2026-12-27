import Ricci5.KummerA6Dense
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Weak divergence-form systems with first and zeroth order terms -/
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.A6

namespace Divergence
open Young
open scoped RealInnerProductSpace
variable {H J Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {a b t γ C D η M N : ℝ} {ι : J →L[ℝ] H} {G : J →L[ℝ] Z} {u v : ℝ → J}

def pair : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ

theorem energy (i : Function.Injective ι) : Energy pair ι := by
  constructor
  · ext x y
    exact real_inner_comm _ _
  · intro w e
    exact real_inner_self_pos.mpr fun r => e (i (r.trans (map_zero _).symm))

structure System (J H Z : Type*) [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] where
  inc : J →L[ℝ] H
  inj : Function.Injective inc
  grad : J →L[ℝ] Z
  principal : ℝ → Z →L[ℝ] Z
  drift : ℝ → Z →L[ℝ] H
  potential : ℝ → H →L[ℝ] H
  source : ℝ → J →L[ℝ] ℝ

def dual (ι : J →L[ℝ] H) : H →L[ℝ] J →L[ℝ] ℝ :=
  (pair.flip.comp ι).flip

variable (L : System J H Z)

/-- A first derivative in the divergence part only acts on the test. -/
def System.op (t : ℝ) : J →L[ℝ] J →L[ℝ] ℝ :=
  (dual L.inc).comp ((L.potential t).comp L.inc) +
  (dual L.inc).comp ((L.drift t).comp L.grad) -
  (dual L.grad).comp ((L.principal t).comp L.grad)

theorem System.form (t : ℝ) (u v : J) : L.op t u v =
    ⟪L.potential t (L.inc u), L.inc v⟫ + ⟪L.drift t (L.grad u), L.inc v⟫ -
      ⟪L.principal t (L.grad u), L.grad v⟫ := rfl

def System.rhs (u : ℝ → J) (t : ℝ) := L.op t (u t) + L.source t

structure Regular (a b : ℝ) : Prop where
  principal : ContinuousOn L.principal (Icc a b)
  drift : ContinuousOn L.drift (Icc a b)
  potential : ContinuousOn L.potential (Icc a b)
  source : ContinuousOn L.source (Icc a b)

variable {L}
theorem term {A : ℝ → Z →L[ℝ] H} (I : J →L[ℝ] H) (D : J →L[ℝ] Z)
    (k : ContinuousOn A (Icc a b)) :
    ContinuousOn (fun t => (dual I).comp ((A t).comp D)) (Icc a b) :=
  continuousOn_const.clm_comp (k.clm_comp continuousOn_const)

theorem Regular.rhs (k : Regular L a b) (c : ContinuousOn u (Icc a b)) :
    ContinuousOn (L.rhs u) (Icc a b) :=
  ((((term L.inc L.inc k.potential).clm_apply c).add
    ((term L.inc L.grad k.drift).clm_apply c)).sub
    ((term L.grad L.grad k.principal).clm_apply c)).add k.source

end Divergence

end Ricci5.A6
