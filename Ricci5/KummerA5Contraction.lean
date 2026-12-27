import Ricci5.KummerA5FixedEquation

/-! # Contraction on a complete domain, including maps defined only on the prescribed ball -/
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Ricci5.Kummer.Terminal

variable {E : Type} [NormedAddCommGroup E]
  {q K R : ℝ} {f : E → E} {D : Set E}

theorem solve_contraction (a : IsComplete D) (d : D.Nonempty) (m : MapsTo f D D)
    (n : 0 ≤ q) (l : q < 1) (h : ∀ x ∈ D, ∀ y ∈ D, dist (f x) (f y) ≤ q * dist x y) :
    ∃! x, x ∈ D ∧ x = f x := by
  let g : D → D := MapsTo.restrict f D D m
  let : CompleteSpace D := a.completeSpace_coe
  let : Nonempty D := d.to_subtype
  have w : ContractingWith ⟨q,n⟩ g :=
    ⟨l,LipschitzWith.of_dist_le_mul fun x y => h _ x.property _ y.property⟩
  let z := ContractingWith.fixedPoint g w
  refine ⟨z,⟨z.property,congrArg Subtype.val w.fixedPoint_isFixedPt.symm⟩,?_⟩
  rintro x ⟨u,e⟩
  have t : Function.IsFixedPt g ⟨x,u⟩ := Subtype.ext e.symm
  exact congrArg Subtype.val (w.fixedPoint_unique t)

theorem ball_self_map (r : 0 ≤ R) (n : 0 ≤ q)
    (h : ∀ x ∈ Metric.closedBall (0:E) R, ∀ y ∈ Metric.closedBall (0:E) R,
      dist (f x) (f y) ≤ q * dist x y)
    (v : ‖f 0‖ ≤ (1-q)*R) : MapsTo f (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
  intro x b
  apply Metric.mem_closedBall.mpr
  have k := (h x b 0 (Metric.mem_closedBall_self r)).trans
    (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp b) n)
  rw [←dist_zero_right] at v
  exact (dist_triangle _ (f 0) _).trans ((add_le_add k v).trans_eq (by ring))

variable {ι : Type} [Fintype ι] {p : Params} {b : Pattern}
  {W : Vector ι} {P : Solution p b ι → Coefficients ι}
  {F : Solution p b ι → ι → Fn} {G : Solution p b ι → Forcing p b ι}

/-- Both coefficients and forcing may depend on the correction. The agreement
and Lipschitz requirements concern only the specified domain. -/
structure BracketOn (W : Vector ι) (P : Solution p b ι → Coefficients ι)
    (F : Solution p b ι → ι → Fn) (G : Solution p b ι → Forcing p b ι)
    (D : Set (Solution p b ι)) (K : ℝ) : Prop where
  represents : ∀ e ∈ D, Represents W (P e) (F e) e (G e)
  nn : 0 ≤ K
  lip : ∀ e ∈ D, ∀ v ∈ D, dist (G e) (G v) ≤ K * dist e v
  small : ‖J p b‖ * K < 1

variable {S : Set (Solution p b ι)}

theorem BracketOn.dist_le (a : BracketOn W P F G S K) :
    ∀ e ∈ S, ∀ v ∈ S, dist (Jvec p b ι (G e)) (Jvec p b ι (G v)) ≤
      ‖J p b‖ * K * dist e v := by
  intro e m v l
  rw [mul_assoc]
  exact (inverse_dist _ _).trans (mul_le_mul_of_nonneg_left (a.lip _ m _ l) (norm_nonneg _))

theorem BracketOn.solve (a : BracketOn W P F G S K) (h : Background p b W)
    (z : IsComplete S) (d : S.Nonempty) (m : MapsTo (fun e => Jvec p b ι (G e)) S S) :
    ∃! e, e ∈ S ∧ Correct W (P e) (F e) e := by
  obtain ⟨x,⟨t,j⟩,w⟩ := solve_contraction z d m (mul_nonneg (norm_nonneg _) a.nn)
    a.small a.dist_le
  exact ⟨x,⟨t,(correct_iff h (a.represents _ t)).mpr j⟩,
    fun e k => w e ⟨k.1,(correct_iff h (a.represents _ k.1)).mp k.2⟩⟩

end Ricci5.Kummer.Terminal
