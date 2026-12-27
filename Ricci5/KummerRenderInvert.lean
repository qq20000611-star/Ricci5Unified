import Ricci5.KummerRenderConst

/-! # An ordinary pointwise inverse yields the full differentiated identity -/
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

def element (a : Frame V Ix) (G : Y → Data V (Form V)) (i j : Ix) : Field :=
  fun y => (G y).x (a.e i) (a.e j)

def spatial (u : Data V (Form V)) : Jet V := (u.x,u.d,u.dd)

omit [FiniteDimensional ℝ V] in
theorem slots {g : Jet V} {G : Y → Data V (Form V)}
    (h : ∀ᶠ y in 𝓝 z, Material a G y)
    (r : z.1 ∈ Ioo 0 T) (s : Second T α (element a G i j) z)
    (m : g.Metric b) (c : symbol Q z = co a b) :
    chart a (symbol Q z) (spatial (G z)) (G z).t b i j = code T Q z (element a G i j) :=
  Material.code_eq h (Data.project (Data.project Data.test (a.e j)) (a.e i))
    (Eventually.of_forall fun _ => rfl) r s m c

omit [FiniteDimensional ℝ V] in
theorem inverse {g : Jet V} {G : Y → Data V (Form V)} {M : Ix → Ix → Field}
    (h : ∀ᶠ y in 𝓝 z, Material a G y)
    (r : z.1 ∈ Ioo 0 T) (s : ∀ i j, Second T α (element a G i j) z)
    (n : ∀ i j, Second T α (M i j) z) (m : g.Metric b) (c : symbol Q z = co a b)
    (e : ∀ᶠ y in 𝓝 z, ∀ i j, ∑ k, M i k y * element a G k j y = entry i j) :
    Matrix.of (HeatJet.matrix T Q z M) *
      Matrix.of (chart a (symbol Q z) (spatial (G z)) (G z).t b) = 1 := by
  have l : z ∈ slab T := Ioo_subset_Icc_self r
  ext i j : 1
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.one_apply,HeatJet.matrix,
    slots h r (s _ _) m c]
  rw [constant_product Q (r.1.trans r.2) l
    (f:=M i) (g:=fun k => element a G k j)
    (fun k => (n i k).smooth.self_of_nhdsWithin l)
    (fun k => (s k j).smooth.self_of_nhdsWithin l) (entry i j) (e.mono fun _ v => v i j)]
  unfold entry
  split <;> rfl

end Ricci5.Render
