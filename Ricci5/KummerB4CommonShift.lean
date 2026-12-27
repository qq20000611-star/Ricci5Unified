import Ricci5.KummerB4CoefficientBounds
import Ricci5.KummerB4SliceData
import Ricci5.KummerB4Count

/-! # Generate all normalized shifts from a single controlled coefficient -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

namespace Weak
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {ι : Type*} [Fintype ι]
variable [FiniteDimensional ℝ P] {I : Type*} {d d₁ : Grid I}
variable {B : Points I → Coefficient X P} {u : Points I → Low P} {w : I → ℝ}
def common (z : SliceData I X) (B : Points I → Coefficient X P)
    (u : Points I → Low P) (l : I → ℝ) : SliceData I X :=
  { z with
    b := fun i => (B i).shift (u i) 0
    c := fun i => (B i).c (u i)
    dc := fun i => ((B i).dc (u i) 0).comp (stretch (l i.1))
    F := fun i => l i.1 • (B i).mixed (u i) }

variable {z : SliceData I X} {l : I → ℝ}

omit [FiniteDimensional ℝ P] in
theorem stretched_bound {A : Points I → Lin (Space X) X}
    (t : H d w A) (s : Small l) :
    H d w (fun i => (A i).comp (stretch (l i.1))) := by
  have p : H d 1 (fun i => stretch (X:=X) (l i.1)) :=
    (s.fixed d).smooth (P:=stretch) (by
      apply contDiff_clm_apply_iff.mpr; intro x; simp only [stretch_apply]; fun_prop)
  have h := t.normalize_pair (P:=fun a b => a.comp b) p (by fun_prop) (by
    intro a b f g
    apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.comp_apply,smul_apply,map_smul,smul_smul,mul_comm b a])
  rwa [mul_one] at h

theorem common_bound (h : H d w B) (k : H d 1 u) (m : ∀ i, w i ≤ 1)
    (s : Small l) (p : H d 1 z.k) (q : H d 1 z.r)
    (e : Nearby d w z.g (fun i => (z.g i).leaf.product (z.k i)))
    (t : H d w z.dt) :
    (common z B u l).Bounds d w := by
  have a := contents h k m
  exact ⟨m,p,q,e,a.fst,t,a.snd.fst.shrink s.nonneg s.le,a.snd.snd.fst,
    stretched_bound a.snd.snd.snd s⟩
end Weak

end Ricci5.Kummer.Residual
