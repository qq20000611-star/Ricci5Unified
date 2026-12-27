import Ricci5.KummerB4Flux

/-! # Vanishing of the true transverse pairing for an exact null mode -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {κ : Type*} [Fintype κ] {g : Jet V} {b : Sharp V}

namespace Green
variable {U : Type*}

namespace Leaf
variable {s : Leaf U V κ} {h z : U → Jet V}
open MeasureTheory
variable [MeasurableSpace U] {μ : Measure U} {C1 : (U → V → ℝ) → Prop}
variable (A : Frame V ι)
def tested (s : Leaf U V κ) (h z : U → Jet V) (x : U) :=
  contract (s.e x) (lich A (s.g x) (s.b x) (h x)) (components (z x).val)

structure Null (s : Leaf U V κ) (μ : Measure U) (z : U → Jet V)
    (C1 : (U → V → ℝ) → Prop) : Prop where
  closed : s.Closed μ C1
  smooth : s.Smooth z
  vacuum : ∀ x p q, ricci A (s.g x) (s.b x) p q = 0
  kernel : ∀ x p q, lich A (s.g x) (s.b x) (z x) p q = 0

variable {A}
theorem Null.paired (e : Null A s μ z C1) (p : s.Smooth h)
    (f : C1 (s.flux h z)) : ∫ x, s.tested A h z x ∂μ = 0 := by
  have d : s.tested A h z = s.div (s.flux h z) := by
    funext x
    simp only [div,rate_flux p e.smooth]
    exact (Green.kernel A (s.metric x) (s.ortho x) (e.vacuum x)
      (p.sym x) (e.smooth.sym x) (e.kernel x)).symm
  rw [d,e.closed.stokes _ f]
end Leaf
end Green

end Ricci5.Kummer.Residual
