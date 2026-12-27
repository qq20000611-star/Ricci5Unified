import Ricci5.KummerB4Weingarten

/-! # Gauss, Codazzi and the two-normal curvature -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology
namespace Ricci5.Kummer.Residual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable {ι : Type*} [Fintype ι]
namespace Jet
variable {G : Jet (Space X)} {g : Jet X} {k : ℝ} {b : Sharp X}
namespace Orthogonal
variable (h : G.Orthogonal k) (m : G.leaf.Metric b) (hp : 0 < k)
include h m hp
local notation "Γ" => christ (sharpBlock k b) G.d
local notation "Γf" => christ b G.leaf.d
local notation "R₀" => riem G (sharpBlock k b)
local notation "A" => b.comp G.S

theorem gauss (x y z u : X) :
    G.val (R₀ (up y) (up z) (up x)) (up u) =
    G.leaf.val (riem G.leaf b y z x) u +
      k⁻¹ * (-G.S x u * G.S y z + G.S y u * G.S x z) / 4 := by
  simp only [(h.metric m hp).lowerR,leaf_dd,h.contraction m hp,m.lowerR]
  ring

theorem radial (y z : X) :
    G.val (R₀ (up y) (up z) axis) axis =
    -G.Q y z / 2 + G.S y (b (G.S z)) / 4 := by
  rw [(h.metric m hp).lowerR,h.axial m hp,h.mixed m hp,h.reverse m hp]
  simp only [h.fixed₂,h.fixed₂',Q_apply,leaf_val,map_zero,zero_apply,map_smul,smul_apply,
    smul_eq_mul,m.right]
  ring

theorem radial' (x u : X) :
    G.val (R₀ axis axis (up x)) (up u) =
    -G.Q u x / 2 + G.S u (b (G.S x)) / 4 := by
  rw [(h.metric m hp).pair,h.radial m hp]

theorem codazzi (x z u : X) :
    G.val (R₀ axis (up z) (up x)) (up u) =
      (G.DS u x z - G.S (Γf u x) z - G.S x (Γf u z) -
        (G.DS z x u - G.S (Γf z x) u - G.S x (Γf z u))) / 2 := by
  rw [(h.metric m hp).lowerR,h.mixed m hp,h.mixed m hp,h.vert,h.tangential m hp,
    h.base (up _),h.vert,h.tangential m hp,h.commute axis (up z),h.commute axis (up u)]
  simp only [h.fixed₂,DS_apply,map_smul,smul_eq_mul]
  rw [m.base _ (b _),m.base _ (b _),m.right,m.right]
  simp only [m.symmetry,h.toSym.s_symm]
  ring

end Orthogonal
end Jet

end Ricci5.Kummer.Residual
