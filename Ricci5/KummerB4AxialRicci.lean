import Ricci5.KummerB4Gauss
import Ricci5.KummerB4Transverse
import Ricci5.KummerB4Parallel

/-! # The mixed component vanishes and the normal component has a minus sign -/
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
variable {a : Frame X ι} (t : G.TT b a)
include t
omit h hp in
theorem transverse (z : X) :
    ∑ i, G.covS b z (a.e i) (b (a.l i)) = 0 := by
  have p : a.trace b (G.DS z) + a.trace (derivInv b (G.leaf.d z)) G.S = 0 :=
    t.preserve (up z)
  rw [m.trace_parallel] at p
  simp only [covS,bundle3_apply,Finset.sum_sub_distrib]
  unfold Frame.trace at p
  exact (by linear_combination p)

theorem mixed_zero (z : X) : ricci a.axial G (sharpBlock k b) axis (up z) = 0 := by
  rw [h.ricci_split m hp]
  have z0 : R₀ axis (up z) axis = 0 := by simp [riem,curve_apply]
  rw [z0,map_zero,zero_apply,mul_zero,zero_add]
  have e (x u : X) : G.val (R₀ axis (up z) (up x)) (up u) =
      (G.covS b u x z - G.covS b z x u) / 2 := h.codazzi m hp x z u
  simp only [e,←Finset.sum_div,Finset.sum_sub_distrib,t.div,transverse m t,sub_zero,zero_div]

theorem normal_ricci :
    ricci a.axial G (sharpBlock k b) axis axis = -a.trace b (G.square b) / 4 := by
  rw [h.ricci_split m hp]
  have z0 : R₀ axis axis axis = 0 := by simp [riem,curve_apply]
  rw [z0,map_zero,zero_apply,mul_zero,zero_add]
  have e (x u : X) : G.val (R₀ axis axis (up x)) (up u) =
      -G.Q u x / 2 + G.square b u x / 4 := h.radial' m hp x u
  simp only [e,Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_neg_distrib,
    a.flip_trace m,t.normal_trace]
  ring

end Orthogonal
end Jet

end Ricci5.Kummer.Residual
