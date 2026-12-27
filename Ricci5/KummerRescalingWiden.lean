import Ricci5.KummerRescalingShell

/-! # Weight transfer from the central mass to transverse lines -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Rescaling

open Kummer.AxisHeat ProductAtlas AtlasHeat Parametrix Cylinder Upgrade Optics
variable {I : Type*} {l : Filter I} {T α : ℝ} {x : E} {z : Y} {b : Bool}
variable {P V W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : I → E → V} {G : I → E → W} {v : V} {w : W} {d : I → V} {k : V → W}

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric
open Reading Panel CapLens
open BaseMetric (height lateral)
open Microscope (atTime angle)
open CapScale (dilate)
variable [FlatShape] {L : Setup} {c : ℝ} {n : ℕ} {j : J} {p : Ultrafilter ℕ} {e : 0 ≤ c+1}
    {σ δ g₀ θ R : ℕ → ℝ} {a u r s t κ : ℝ} {q q' : C2} {H : ℕ → E → C2}
    {i₀ : Tip} {d₀ : Bool}

variable {W₀ : GroupData (L:=L) e p n}
variable (m : Anchor W₀ T σ δ θ g₀ z r)

variable {C : ∀ i, Core (W₀.index i)} {n₀ : ℕ} {y : Y}
    {Φ : ℕ → E → E} {A : Stage L} {U : Tensor}

open Outside (Above ρ component)
open Kummer.EHBolt Kummer.Forms

open Microscope (Focus)
open Kummer.Terminal Terminal.Mirror

variable {X : ℕ → E} {q₀ : ℕ → C2}

variable (b₀ : Shell W₀ σ δ θ R z)
include m b₀

theorem Anchor.widen (h : Tendsto q₀ p (𝓝 q)) (d : flatNorm q = 1) (i₀ : Tip) :
    Exterior W₀ σ δ (rent W₀ σ δ θ g₀ R z)
      (centerAt i₀ R θ δ (fun i _ => q₀ i) z) (z.1,0) := by
  let X := centerAt i₀ R θ δ (fun i _ => q₀ i) z
  have l (i : ℕ) : (X i) 0 = angle (θ i) (δ i) z := axis _ _ _ _
  have v (i : ℕ) : shiftAt (X i) (δ i) (z.1,0) = X i := by simp [shiftAt]
  have j := b₀.distance h d i₀
  obtain ⟨M,u⟩ := m.cost
  have e₀ : 0 ≤ r+1 := by linarith [m.positive]
  refine ⟨?_,⟨r+1,?_⟩,⟨(2*M)*(1+4:ℝ)^(c+1),?_⟩⟩
  · filter_upwards [j,m.timed.center,b₀.large] with i b t s
    rw [v]
    refine ⟨(Rescaling.positive W₀ _ _ _ _ i).trans_le (s.trans b.1),t,?_⟩
    change Mark.scale ((W₀.index i).path _ (Circle.exp ((X i) 0))) ≤ _
    rw [l]
    exact s.trans b.1
  · filter_upwards [j,m.scale.eventually (ge_mem_nhds (lt_add_one _)),b₀.large] with i b f s
    rw [v]
    exact ((div_le_iff₀ (Rescaling.positive W₀ _ _ _ _ i)).mp f).trans
      (mul_le_mul_of_nonneg_left (s.trans b.1) e₀)
  filter_upwards [j,b₀.short,u,b₀.pos] with i b k g t
  rw [v,Reading.weight,Reading.reach,Reading.base,l]
  exact outside_weight e (half_pos t) ((half_le_self t.le).trans k) b.1 b.2 (by norm_num)
    ((rent_eq W₀ t _).trans_le (mul_le_mul_of_nonneg_left g (by norm_num)))

end Ricci5.Rescaling
