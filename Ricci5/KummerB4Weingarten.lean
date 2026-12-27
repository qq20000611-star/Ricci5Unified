import Ricci5.KummerB4BlockMetric

/-! # The Levi-Civita connection in the normal chart -/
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
theorem axial : Γ axis axis = 0 := by
  apply (h.metric m hp).ext
  intro z
  simp [(h.metric m hp).lower,h.fixed]

theorem mixed (y : X) : Γ axis (up y) = up ((2:ℝ)⁻¹ • b (G.S y)) := by
  apply space_ext
  · apply mul_left_cancel₀ hp.ne'
    rw [←h.pairing,(h.metric m hp).lower]
    simp [h.fixed,h.fixed']
  · apply m.ext
    intro z
    rw [←h.vert,(h.metric m hp).lower]
    simp [S_apply,h.fixed,m.right]
    ring

theorem reverse (y : X) : Γ (up y) axis = up ((2:ℝ)⁻¹ • b (G.S y)) := by
  rw [(h.metric m hp).symmetry,h.mixed m hp]

theorem tangential (x y : X) : v (Γ (up x) (up y)) = Γf x y := by
  apply m.ext
  intro z
  rw [←h.vert,(h.metric m hp).lower,m.lower,leaf_d,leaf_d,leaf_d]

theorem normal (x y : X) : k * q (Γ (up x) (up y)) = -(G.S x y / 2) := by
  rw [←h.pairing,(h.metric m hp).lower,h.fixed',h.fixed',S_apply]; ring

theorem contraction (x y z u : X) :
    G.val (Γ (up x) (up y)) (Γ (up z) (up u)) =
      k⁻¹ * (G.S x y * G.S z u / 4) + G.leaf.val (Γf x y) (Γf z u) := by
  have e := congrArg (fun r => k⁻¹ * r) (h.normal m hp z u)
  rw [inv_mul_cancel_left₀ hp.ne'] at e
  rw [h.full,h.tangential m hp,h.tangential m hp,h.normal m hp,e]
  ring

end Orthogonal
end Jet

end Ricci5.Kummer.Residual
