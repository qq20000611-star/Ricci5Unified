import Ricci5.KummerB4CommonShift
import Ricci5.KummerB4TaperCoefficient
import Ricci5.KummerB4LeafJet
import Ricci5.KummerB4TwoLengths

/-! # Construct the family estimates on each parameter box from the common normalized fields -/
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

variable {z : SliceData I X} {p : I → Scale} {B : Points I → Coefficient X P}
    {u : Points I → Low P} {κ : Points I → Cutoff (Space X)} {η : Points I → Form X}

def cropped (p : I → Scale) (z : SliceData I X) (κ : Points I → Cutoff (Space X))
    (B : Points I → Coefficient X P) (u : Points I → Low P) :=
  common z (fun i => tapered (κ i) (B i)) u (Scale.l ∘ p)

/-- The normalized coefficient represents V/s, with derivative scales s, L, L².
    The three bounded path entries are L p_q, L² p_qq, L² p_t. -/
theorem parameter_box (tube : ∀ i, (p i).Tube) (c : H d 1 κ)
    (shift : H d (Scale.m ∘ p) B) (path : H d 1 u)
    (lapse : H d 1 z.k) (inv : H d 1 z.r)
    (orth : ∀ i, (z.g i).Orthogonal (z.k i))
    (close : Nearby d (Scale.D ∘ p) z.g (fun i => Jet.const (block (z.k i) (η i))))
    (time : H d (Scale.m ∘ p) z.dt) :
    (cropped p z κ B u).Bounds d (Scale.m ∘ p) :=
  common_bound (tapered_bound c shift (fun i => (p i).decay)) path (fun i => (p i).decay)
    ⟨fun i => (p i).l_pos.le,fun i => (p i).tube_ratio (tube i)⟩ lapse inv
    (SliceData.product_near tube orth close) time

variable (z : SliceData I X) (p : I → Scale)

omit [FiniteDimensional ℝ P] in
theorem scaled_common (B : Points I → Coefficient X P) (u : Points I → Low P)
    (i : Points I) :
    let l := Scale.l ∘ p
    let s := (p i.1).s
    let w := common z
      (fun j => (B j).scaled (p j.1).s (p j.1).L) (fun j => (u j).scale (p j.1).L) l
    w.shifted l i = ((B i).shift (u i) 0).dilate s ∧
    w.twist l i = s^2 • (B i).mixed (u i) ∧
    w.motion l i = s • (B i).c (u i) ∧
    w.motionD l i = s^2 • (B i).dc (u i) 0 := by
  have x := (p i.1).s0
  have y := (p i.1).length
  exact ⟨(B i).scaled_shift (u i) x y,(B i).mixed_dilate (u i) x y,
    (B i).motion_dilate (u i) x y,(B i).dc_dilate (u i) x y⟩
end Weak

end Ricci5.Kummer.Residual
