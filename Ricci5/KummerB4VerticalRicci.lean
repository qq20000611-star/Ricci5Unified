import Ricci5.KummerB4AxialRicci

/-! # The exact tangential Ricci component for a transverse traceless deformation -/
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

omit hp m in
theorem cross_trace (a : Frame X ι) (b : Sharp X) (y z : X) :
    ∑ i, G.S y (b (a.l i)) * G.S (a.e i) z = G.S y (b (G.S z)) := by
  conv => rhs; rw [←expand_dual a (G.S z)]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_comm,h.toSym.s_symm z]

theorem contraction_gauss {a : Frame X ι} (t : G.TT b a) (y z : X) :
    ∑ i, G.val (R₀ (up y) (up z) (up (a.e i))) (up (b (a.l i))) =
      ricci a G.leaf b y z + k⁻¹ * G.S y (b (G.S z)) / 4 := by
  have e : ∑ i, G.S (a.e i) (b (a.l i)) = 0 := t.trace
  simp only [h.gauss m hp,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,
    ←Finset.sum_mul,Finset.sum_neg_distrib,e,h.cross_trace a b,neg_zero,zero_mul,
    zero_add,ricci,Frame.tr,m.tr_term]

theorem tangential_ricci {a : Frame X ι} (t : G.TT b a) (y z : X) :
    2 * k * ricci a.axial G (sharpBlock k b) (up y) (up z) =
    2 * k * ricci a G.leaf b y z - G.Q y z + G.square b y z := by
  rw [h.ricci_split m hp,h.radial m hp,h.contraction_gauss m hp t]
  simp only [square,bundle2_apply]
  field_simp
  ring

end Orthogonal
end Jet

end Ricci5.Kummer.Residual
