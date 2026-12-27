import Ricci5.KummerA4Signs

/-! # Exhaustion and separation of first-component roots at each sign -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

namespace Mirror

variable {p : Params} {z : ℝ} {hz : z ∈ Ioo 0 Real.pi} {c t x y r s D m C A : ℝ} {u v : Point}

def events (z : ℝ) : Finset ℝ := {z,-z}
def indices (p : Params) (z : ℝ) := (events z) ×ˢ (rootsH p.a p.n)

theorem mem_events (hz : z ∈ Ioo 0 Real.pi) : c ∈ events z ↔ (Pattern.pair z hz).atEvent c := by
  simp [events,Pattern.atEvent,Pattern.center]

theorem index_card (p : Params) (hz : z ∈ Ioo 0 Real.pi) :
    (indices p z).card = 4 * p.m := by
  have h : z ≠ -z := by linarith [hz.1]
  rw [indices,Finset.card_product,real_root_count p.speed]
  simp [events,h,Params.n]; ring

variable {d : Data p hz} {e : Errors p (.pair z hz)}

theorem Data.to_arc (d : Data p hz) (a : (Pattern.pair z hz).atEvent c)
    (k : |x-c| ≤ d.r) : x ∈ Ioo (-Real.pi) Real.pi := by
  rw [abs_le] at k
  rcases a with a|a
  · change c = z at a
    constructor <;> linarith [k.1,k.2,d.near.edge,hz.1]
  change c = -z at a
  constructor <;> linarith [k.1,k.2,d.near.edge,hz.1]

theorem Data.same (d : Data p hz) (a : (Pattern.pair z hz).atEvent c)
    (b : (Pattern.pair z hz).atEvent y) (k : |x-c| ≤ d.r) (j : |x-y| ≤ d.r) : c = y := by
  simp only [Pattern.atEvent,Pattern.center] at a b
  rw [abs_le] at k j
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    first | rfl | linarith [k.1,k.2,j.1,j.2,d.near.sep]

structure Listed (d : Data p hz) (t A : ℝ) (e : Errors p (.pair z hz)) (c : ℝ) : Prop where
  found : ∀ x ∈ rootsH p.a p.n, |rootAt A e c x t-c| ≤ d.r ∧
    corrected A e 0 .v (t,rootAt A e c x t) = 0
  distinct : Set.InjOn (fun x => rootAt A e c x t) (rootsH p.a p.n)
  all : ∀ y, |y-c| ≤ d.D*par p t → corrected A e 0 .v (t,y) = 0 →
    ∃ x ∈ rootsH p.a p.n, y = rootAt A e c x t

theorem Data.found (d : Data p hz) (a : (Pattern.pair z hz).atEvent c)
    (l : x ∈ rootsH p.a p.n) :
    ∀ᶠ t in 𝓝[<] p.T, ∀ A : ℝ, 0 < A → ∀ e : Errors p (.pair z hz), ‖e‖ ≤ d.ε*A →
      |rootAt A e c x t-c| ≤ d.r ∧ corrected A e 0 .v (t,rootAt A e c x t) = 0 := by
  have i : 0 < |x|+1 := by positivity
  filter_upwards [late_time p,(par_lim p).eventually (track_close a l d.ε zero_lt_one),
    (par_lim p).eventually (Ioo_mem_nhdsGT (div_pos d.near.rad i))] with t h v k A j e w
  obtain ⟨b,f⟩ := v _ (relative_bound j w)
  have u := h.2.1
  have o := h.2.2.1
  constructor
  · rw [rootAt,crossing,add_sub_cancel_left,abs_mul,abs_of_pos o]
    have g := abs_sub_le (track (relative A e) c x (par p t)) x 0
    rw [sub_zero,sub_zero] at g
    exact (mul_le_mul_of_nonneg_left (by linarith) o.le).trans ((lt_div_iff₀ i).mp k.2).le
  rw [rootAt,crossing,chart_zero j _ _ _ u]
  exact f

theorem Data.listed (d : Data p hz) :
    ∀ᶠ t in 𝓝[<] p.T, ∀ c ∈ events z, ∀ A : ℝ, 0 < A →
      ∀ e : Errors p (.pair z hz), ‖e‖ ≤ d.ε*A → Listed d t A e c := by
  rw [Finset.eventually_all]
  intro c l
  have b := (mem_events hz).mp l
  filter_upwards [late_time p,(par_lim p).eventually (exhaust b p d.D d.ε),
    (par_lim p).eventually (track_distinct b p d.ε),
    (Finset.eventually_all (rootsH p.a p.n)).mpr (fun _ => d.found b)]
    with t h k i g A a e w
  have r := relative_bound a w
  have j := (par_pos h.2.1).ne'
  refine ⟨fun _ m => g _ m A a e w,?_,?_⟩
  · intro x m y n q
    simp only [rootAt,crossing,add_right_inj,mul_right_inj' j] at q
    exact i _ r m n q
  intro x q u
  have m := abs_le.mp ((inner_arg h.2.1).mp (in_segment.mpr q))
  have f : c+par p t*((x-c)/par p t) = x := by rw [mul_div_cancel₀ _ j,add_sub_cancel]
  obtain ⟨y,v,y₁⟩ := k _ m _ r ((chart_zero a e c _ h.2.1).mp (by rwa [f]))
  rw [y₁] at f
  exact ⟨y,v,f.symm⟩

end Mirror

end Ricci5.Kummer.Terminal
