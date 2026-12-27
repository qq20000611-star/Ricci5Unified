import Ricci5.KummerRenderInvert

/-! # The coordinate inverse is a consequence of metric duality -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
namespace Ricci5.Render

open Kummer.Residual Kummer.AxisHeat Balance
open HeatJet (code symbol Square)
open AtlasHeat (ds Coeff Second)
open Upgrade (slide)
variable {V X W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T α : ℝ} {z : Y} {i j k : Ix} {I J : Type*} [Fintype I] {Q : Coeff J}

variable {a : Frame V Ix} {u : Y → Data V W} {F : Field} {b : Sharp V}

omit [FiniteDimensional ℝ V] in
theorem multiply {g : Jet V} (f : IsBasis a) (m : g.Metric b) (i j : Ix) :
    (∑ k, co a b i k * g.val (a.e k) (a.e j)) = entry i j := by
  simp_rw [co_row m a i]
  exact (sample a (g.val.flip (a.e j)) (b (a.l i))).trans
    (show g.val (b (a.l i)) (a.e j) = entry i j by rw [m.right]; exact f i j)

omit [FiniteDimensional ℝ V] in
theorem of_duality {g : Jet V} {G : Y → Data V (Form V)} {M : Ix → Ix → Field}
    {B : Y → Sharp V} (f : IsBasis a)
    (h : ∀ᶠ y in 𝓝 z, Material a G y)
    (r : z.1 ∈ Ioo 0 T) (s : ∀ i j, Second T α (element a G i j) z)
    (n : ∀ i j, Second T α (M i j) z) (m : g.Metric b) (c : symbol Q z = co a b)
    (e : ∀ᶠ y in 𝓝 z, (spatial (G y)).Metric (B y) ∧ ∀ i j, M i j y = co a (B y) i j) :
    Matrix.of (HeatJet.matrix T Q z M) *
      Matrix.of (chart a (symbol Q z) (spatial (G z)) (G z).t b) = 1 := by
  apply inverse h r s n m c
  filter_upwards [e] with y v i j
  simp_rw [v.2]
  exact multiply f v.1 i j

end Ricci5.Render
