import Ricci5.KummerFrameChain

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Permuting a trilinear tensor and differentiating the linear
pullback of a two-tensor. -/
noncomputable section
open Set Metric Filter Topology Matrix
namespace Ricci5.Kummer.Schauder.SecondOrder.Frame
open LocalMetric LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {C : Square} {x : E} {g : MetricField} {v : E → E}
abbrev Triple := I → I → I → ℝ

theorem rotate (f : I → I → I → ℝ) :
    ∑ a, ∑ b, ∑ d, f a b d = ∑ d, ∑ a, ∑ b, f a b d := by
  calc
    _ = ∑ a, ∑ d, ∑ b, f a b d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem swap₁₂ (C : Square) (T : Triple) (i j k : I) :
    three C T j i k = three C (fun a b d => T b a d) i j k := by
  unfold three
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => by ring

theorem rotate₃ (C : Square) (T : Triple) (i j k : I) :
    three C T j k i = three C (fun a b d => T b d a) i j k := by
  unfold three
  rw [rotate]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => by ring

theorem three_sub (C : Square) (T U : Triple) (i j k : I) :
    three C T i j k - three C U i j k = three C (fun a b d => T a b d-U a b d) i j k := by
  simp only [three,mul_sub,Finset.sum_sub_distrib]

theorem d_metric (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (act C x))
    (i j k : I) :
    D (fun y => metric C g y j k) i x =
      three C (fun l a b => D (fun z => g z a b) l (act C x)) i j k := by
  let W (a b : I) (y : E) := C a j * C b k * g (act C y) a b
  have d (a b : I) : DifferentiableAt ℝ (W a b) x :=
    ((hg a b).comp x (act C).differentiableAt).const_mul _
  have dd (a : I) : DifferentiableAt ℝ (fun y => ∑ b, W a b y) x :=
    DifferentiableAt.fun_sum (u:=Finset.univ) fun b _ => d a b
  have inner (a b : I) : D (W a b) i x =
      ∑ l, C a j * C b k * (C l i * D (fun z => g z a b) l (act C x)) := by
    dsimp only [W]
    rw [partial_scale,chain (hg a b),Finset.mul_sum]
  simp only [metric_at,two]
  change D (fun y => ∑ a, ∑ b, W a b y) i x = _
  rw [partial_sum_at (f:=fun a y => ∑ b, W a b y) dd]
  simp only [show ∀ a, D (fun y => ∑ b, W a b y) i x=∑ b, D (W a b) i x from
    fun a => partial_sum_at (f:=W a) (d a) i,inner]
  rw [rotate]
  unfold three
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Ricci5.Kummer.Schauder.SecondOrder.Frame
