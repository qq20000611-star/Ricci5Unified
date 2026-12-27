import Ricci5.KummerB4SourceBounds
import Ricci5.KummerB4TailScale

/-! # The weighted regular tail after restoring the physical derivatives -/
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]
variable {I : Type*} {d : Grid I} {ε t : I → ℝ}

variable (a : Frame V ι) (x y : V) (f : Form V) (b : Sharp V)
    {h v : Points I → Jet V} {k : Points I → ℝ} {r s : Points I → Sharp V}
variable {ρ : I → ℝ}

/-- On tubes t = ρ^(1+α+β'), and it is one on fixed charts.
    The input therefore has weight ε ρ^(3+α+β'). -/
theorem regular_tail_weight (he : Small ε) (hr : Small ρ) (ht : Small t)
    (hs : ∀ i, 0 < ρ i)
    (p : H d 1 k) (q : H d ε (fun i => k i-1)) (c : H d ε h)
    (z : H d (ρ^2*(ε*t)) (fun i => ((v i)-(h i)).dilate (ρ i.1)))
    (u : H d 1 r) (l : H d 1 s)
    (m : ∀ i, DualAt (f+(h i).val) (r i)) (n : ∀ i, DualAt (f+(v i).val) (s i)) :
    H d (ε^2*t) (fun i => regularQ a f b (v i) (k i) (s i) x y -
      regularQ a f b (h i) (k i) (r i) x y) := by
  have p₁ := H.scaled_jet hr hs z
  have p₂ : H d ε v := ((p₁.mono (u:=ε) (fun i =>
    mul_le_of_le_one_right (he.nonneg _) (ht.le i))).add c).congr fun i => sub_add_cancel _ _
  rw [sq,mul_assoc]
  exact regular_tail a x y f b he p q c p₂ u l m n p₁

end Ricci5.Kummer.Residual
