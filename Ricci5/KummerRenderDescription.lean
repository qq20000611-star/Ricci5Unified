import Ricci5.KummerRenderEquation
import Ricci5.KummerRenderPositive

/-! # Local ellipticity and first regularity for the actual inverse coefficients -/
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

variable {a : Frame (Space X) Ix} {ξ : I → Field} {R : I → Y → Data (Space X) X}
  {P : Y → Pulse X I} {Z : I → Ix → Field} {b d : Sharp (Space X)}
  {F G : Y → Data (Space X) (Form (Space X))}
  {u : Y → Space X} {w : Ix → Field} {m : Ix → Ix → Field}

variable {B D : Inverse X} {L : Y → Lin (Space X) (Space X)}

open AtlasHeat (First)

theorem moving_first (x : ∀ i, Second T α (ξ i) z) (j : ∀ i l, Second T α (Z i l) z) (k l : Ix) :
    First T α (HeatJet.moving Z ξ k l) z :=
  (First.const _).add (First.total (f:=fun i => fun y => Z i l y * ds k (ξ i) y)
    (fun i => (j i l).value.mul ((x i).space k)))

theorem original_first (x : ∀ i, Second T α (ξ i) z) (j : ∀ i l, Second T α (Z i l) z)
    (v : ∀ i l, Second T α (m i l) z) (k l : Ix) :
    First T α (HeatJet.original m Z ξ k l) z := by
  unfold HeatJet.original HeatJet.evaluate
  exact First.total fun i => First.total fun r =>
    ((v i r).value.mul (moving_first x j i k)).mul (moving_first x j r l)

theorem description (k : Axial a) (t : z ∈ slab T) (e : Axes ξ)
    (r : ∀ᶠ y in 𝓝 z, (spatial (G y)).Metric (B y))
    (s : ∀ i x y, (R i z).dd x y = (R i z).dd y x)
    (x : ∀ i, Second T α (ξ i) z)
    (j : ∀ i l, Second T α (vector a R i l) z)
    (v : ∀ i l, Second T α (entries a B i l) z)
    (d : ∀ i, First T α (w i) z) :
    Bochner.Description T α (law a B R ξ) w (vector a R) ξ (entries a B) z := by
  have h : Physical (pulse T R ξ) G B z := physical r.self_of_nhds s
  refine ⟨t,⟨⟨elliptic k.basis h (symbol_law e k T _ _ _),original_first x j v⟩,x,d,j⟩,v,
    fun i l => ?_,fun _ _ => EventuallyEq.rfl⟩
  filter_upwards [r] with y n using co_symm n a i l

end Ricci5.Render
