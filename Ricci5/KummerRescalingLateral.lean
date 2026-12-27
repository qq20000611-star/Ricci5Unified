import Ricci5.KummerRescalingCost

/-! # Exterior estimate for any normalized profile outside the unit cap -/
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

omit [FlatShape] in
theorem reset {D : ℕ → ℝ} (k : Timed p T D σ δ z) :
    Timed p T D σ δ (z.1,0) := by
  refine ⟨k.pos,k.member,?_⟩
  have f : Tendsto (fun y : Y => (y.1,z.2)) (𝓝[slab T] (z.1,(0:E))) (𝓝[slab T] z) :=
    (show ContinuousAt (fun y : Y => (y.1,z.2)) (z.1,(0:E)) by fun_prop).continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => h)
  exact (joint_fst.prodMk (f.comp joint_snd)).eventually k.maps

include m
theorem Anchor.outer (h : Profile p z.2 H q) (d : 1 < flatNorm q) (i₀ : Tip) :
    Exterior W₀ σ δ g₀ (centerAt i₀ (mass W₀ σ δ θ z) θ δ H z) (z.1,0) := by
  let R := mass W₀ σ δ θ z
  let X := centerAt i₀ R θ δ H z
  have l (i : ℕ) : (X i) 0 = angle (θ i) (δ i) z := axis _ _ _ _
  have v (i : ℕ) : shiftAt (X i) (δ i) (z.1,0) = X i := by simp [shiftAt]
  obtain ⟨A,a,j⟩ := distance h d i₀ (collapse W₀ σ δ θ z)
    (Eventually.of_forall fun i => Rescaling.positive W₀ _ _ _ _ i) θ δ
  obtain ⟨M,u⟩ := m.cost
  have e₀ : 0 ≤ r+1 := by linarith [m.positive]
  refine ⟨?_,⟨r+1,?_⟩,⟨M*(1+A)^(c+1),?_⟩⟩
  · filter_upwards [j,m.timed.center] with i b t
    rw [v]
    refine ⟨(Rescaling.positive W₀ _ _ _ _ i).trans_le b.1,t,?_⟩
    change Mark.scale ((W₀.index i).path _ (Circle.exp ((X i) 0))) ≤ _
    rw [l]
    exact b.1
  · filter_upwards [j,m.scale.eventually (ge_mem_nhds (lt_add_one _))] with i b f
    rw [v]
    exact ((div_le_iff₀ (Rescaling.positive W₀ _ _ _ _ i)).mp f).trans
      (mul_le_mul_of_nonneg_left b.1 e₀)
  filter_upwards [j,m.minor,u] with i b k g
  rw [v,Reading.weight,Reading.reach,Reading.base,l]
  exact outside_weight e (Rescaling.positive W₀ _ _ _ _ i) k b.1 b.2 a g

end Ricci5.Rescaling
