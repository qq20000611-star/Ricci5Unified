import Ricci5.KummerB2MixedSize

/-! # Homogeneity of the normal square and tangential quadratic term -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.AxialGauge
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "∞" => (⊤ : ℕ∞)

variable {m n k : ℕ} {Ω ι Λ : Type*} {R r : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {U : Region Ω m} {S : Set Λ} {A : Atlas Λ ι V} {ν δ : ℝ}

namespace Marking
variable {M : Marking A Ω m}
variable {a : Ω → ℝ}
variable {c : Ω → Param m → ℝ}

variable {B : M.Correction U} {w : Ω} {P : Param 2 → Param m} {u : Param 2}

open OrthogonalSlice (lieMetric)

theorem cancel_raise {H : Mx} {r : ℝ} (b : H.PosDef) (a : 0 < r) (K : Mx) :
    (r • H)⁻¹ * (r • K) = H⁻¹ * K := by
  rw [inv_rescale a b,Matrix.smul_mul,Matrix.mul_smul,inv_smul_smul₀ a.ne']

theorem cancel_square {H : Mx} {r : ℝ} (b : H.PosDef) (a : 0 < r) (K : Mx) :
    trace ((r • H)⁻¹ * ((r • K) * ((r • H)⁻¹ * (r • K)))) =
      trace (H⁻¹ * (K * (H⁻¹ * K))) := by
  rw [cancel_raise b a,Matrix.smul_mul,cancel_raise b a]

namespace Correction
variable (B : M.Correction U)
theorem path_scale (c w i) (P : Param 2 → Param m) (u z x) :
    pathTensor (B.K c w i) P u z x = M.s w i ^ 2 • pathTensor (B.T c w i) P u z x := by
  ext j k
  simp only [pathTensor,B.scale_K,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem horizontal_scale (c w i) (P : Param 2 → Param m) (u x j k)
    (h : (M.H c w (P u) i x).PosDef) :
    axialQuadratic (B.vector w i) (B.K c w i) P u x (M.fibre c w i (P u) x)⁻¹ j k =
    M.s w i ^ 2 * axialQuadratic (B.vector w i) (B.T c w i) P u x (M.H c w (P u) i x)⁻¹ j k := by
  have f l p : B.K c w i l p = fun y => M.s w i ^ 2 • B.T c w i l p y :=
    funext fun _ => B.scale_K _ _ _ _ _ _
  simp only [axialQuadratic,f,fibre,cancel_raise h (sq_pos_of_pos (M.radius w i)),
    lie_scale,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,LocalMetric.partial_scale,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Correction

namespace Solved
variable (s : Solved (a:=a) (ν:=ν) B c) [FlatShape] {C : ℝ}
local notation "O" => Observation U a C ι
include s

theorem square_eq (t : O) {x} (hx : x ∈ ball (0:X) A.R) :
    let K := pathTensor (B.T c t.w t.i) t.P t.u 0 x
    let H := (M.H c t.w t.p t.i x)⁻¹
    Axis.NN (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x =
    (-1/2) * trace (H * (K * (H * K))) := by
  have u := s.identities t hx
  have h := s.scalar.hpos (M:=M) t.w (t.P t.u) t.mem t.i x hx
  dsimp only
  rw [u.normal,u.speedSq,u.phase]
  change -trace (_ * (pathTensor (B.K c t.w t.i) t.P t.u 0 x *
    (_ * pathTensor (B.K c t.w t.i) t.P t.u 0 x))) / 2 = _
  rw [B.path_scale,fibre,cancel_square h (sq_pos_of_pos (M.radius t.w t.i))]
  unfold Observation.p
  ring

theorem horizontal_eq (t : O) {x} (hx : x ∈ ball (0:X) A.R) (j k) :
    Axis.HH (M.fibre c t.w t.i) (B.vector t.w t.i) t.P t.u x j k / (M.s t.w t.i)^2 =
    (∑ l, B.T c t.w t.i l t.p x j k * heat t.P t.u l) +
    axialQuadratic (B.vector t.w t.i) (B.T c t.w t.i) t.P t.u x
      (M.H c t.w t.p t.i x)⁻¹ j k := by
  have h := s.scalar.hpos (M:=M) t.w (t.P t.u) t.mem t.i x hx
  rw [(s.identities t hx).expanded,Axis.linear]
  change ((∑ l, B.K c t.w t.i l (t.P t.u) x j k * heat t.P t.u l) +
    axialQuadratic _ (B.K c t.w t.i) _ _ _ _ _ _) / _ = _
  rw [B.horizontal_scale _ _ _ _ _ _ _ _ h]
  simp only [B.scale_K,Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,
    ← mul_add,Observation.p,mul_div_cancel_left₀ _ (sq_pos_of_pos (M.radius t.w t.i)).ne']

end Solved
end Marking
end Ricci5.Kummer.AxialGauge
