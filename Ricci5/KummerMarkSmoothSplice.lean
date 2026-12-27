import Ricci5.KummerMarkSplice

/-! # The full background and its one-form in fixed spatial labels -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Mark

open Kummer Kummer.CanonicalForm Kummer.CapMetric Kummer.PeriodFrame Kummer.Forms
open ALE (Spin)
open scoped Quaternion ContDiff ComplexConjugate
variable {v w u : Spin} {x y z p j : C2} {a r b t : ℝ} {q : ℍ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {f g : E → Spin} {A B : E → C2} {c : E → ℝ}
  {n : WithTop ℕ∞}

variable [FlatShape]

open Kummer.EHBolt

theorem background_smooth (h : Band (f p₀)) (k : 0 < flatNorm (A p₀))
    (a : ContDiffAt ℝ ∞ f p₀) (d : ContDiffAt ℝ ∞ A p₀) (S : ℝ) :
    ContDiffAt ℝ ∞ (fun z => verticalMetric S (f z) (A z)) p₀ ∧
    ContDiffAt ℝ ∞ (fun z => connection S (f z) (A z)) p₀ := by
  have l : ContDiffAt ℝ ∞ (fun z => fraction S (A z)) p₀ :=
    Radial.cutoff_smooth.contDiffAt.comp _ (f:=fun z => flatNorm (A z)/S)
      (by unfold flatNorm; fun_prop)
  have g : ContDiffAt ℝ ∞ (fun z => outer (f z) (A z)) p₀ := by
    apply linear_smooth
    intro w
    exact generator_smooth h a d (contDiffAt_const (c:=w))
  refine ⟨?_,l.smul g⟩
  exact (((contDiffAt_const (c:=(1:ℝ))).sub l).smul (contDiffAt_const (c:=euclid))).add
    (l.smul (marked_smooth h k a d))

theorem bolt_smooth (h : Band (f p₀)) (a : ContDiffAt ℝ ∞ f p₀)
    (d : ContDiffAt ℝ ∞ A p₀) (i : Bool) :
    ContDiffAt ℝ ∞ (fun z => affine (f z) (A z)) p₀ ∧
    ContDiffAt ℝ ∞ (fun z => innerMap' i (f z) (A z)) p₀ := by
  refine ⟨affine_smooth h a d,linear_smooth ?_⟩
  intro w
  exact innerField_smooth h a d (contDiffAt_const (c:=w)) i

end Ricci5.Mark
