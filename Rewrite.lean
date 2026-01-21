import Mathlib.Tactic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs


/-
This file tries to be a rewrite of Filmus's proof while keeping the structure
of the /proof.md file.
-/

/-
This is a proof you cannot cover a 10x10 board with 2x1 domino tiles, such that
the number of horizontal and vertical dominoes is the same.
-/


section Definitions


abbrev Point := Fin 10 × Fin 10
abbrev Domino := Finset Point -- In practice we will always use 2x1 dominoes
def H : Finset Domino :=
  -- We would like to just write:
  -- { { (x, y), (x + 1, y) } | x < 9 ∧ y < 10 }
  -- But this doesn't work
  { d | ∃ x y, x < 9 ∧ d = { (x, y), (x + 1, y) } }
def V : Finset Domino :=
  { d | ∃ x y, y < 9 ∧ d = { (x, y), (x, y + 1) } }


end Definitions


notation a:arg "∈^2" c:arg => ∃ b, a ∈ b ∧ b ∈ c


structure Cover where
  D : Finset Domino
  subset_H_union_V : D ⊆ H ∪ V
  non_overlapping : ∀ d1 ∈ D, ∀ d2 ∈ D, d1 ≠ d2 → d1 ∩ d2 = ∅
  full : { p | p ∈^2 D } = .univ


-- This will be our contradition assumption
def Evil (c : Cover) := (c.D ∩ H).card = (c.D ∩ V).card


section Proof


variable {α} [Fintype α] [DecidableEq α]
variable {c : Cover}


-- Here we will need to prove certain things we have taken for granted in the
-- non-formalized proof.


theorem all_card_2
{f : Fin 10 -> Fin 10 -> Fin 10 × Fin 10}
{p : Fin 10 -> Fin 10 -> Prop} [DecidableRel p]
(f_x_y_neq : ∀ x y, f x y ≠ (x, y) := by decide)
-- For some reason, this does not work!
-- : ∀ d ∈ { d : Finset _ | ∃ x y, p x y ∧ d = { (x, y), f x y } }.toFinset, d.card = 2 := by
: let A : Finset (Finset _) := { d | ∃ x y, p x y ∧ d = { (x, y), f x y } }
∀ d ∈ A, d.card = 2 := by
  intro A; unfold A
  intro d d_in_A
  obtain ⟨x, y, _, h⟩ : ∃ x y, p x y ∧ d = { (x, y), f x y } := by
    rw [Finset.mem_filter] at d_in_A
    exact d_in_A.2
  subst d
  exact Finset.card_pair (f_x_y_neq x y).symm


@[simp] theorem H_all_card_2 : ∀ d ∈ H, d.card = 2 := all_card_2
@[simp] theorem V_all_card_2 : ∀ d ∈ V, d.card = 2 := all_card_2
@[simp] theorem D_all_card_2 : ∀ d ∈ c.D, d.card = 2 := by
  intro d d_in_D
  apply Finset.mem_of_subset c.subset_H_union_V at d_in_D
  apply Finset.mem_union.mp at d_in_D
  cases d_in_D with
  | inl d_in_H => exact H_all_card_2 d d_in_H
  | inr d_in_V => exact V_all_card_2 d d_in_V


theorem mem_toFinset
{α} [Fintype α] {x} {p : α -> Prop} [DecidablePred p]
: (x ∈ { x | p x }.toFinset) = p x := by
  rw [Set.mem_toFinset, Set.mem_setOf_eq]


theorem mem_sqr_insert_toFinset
{A : Finset (Finset α)}
{a : Finset α}
: { p | p ∈^2 (insert a A) }.toFinset
= { p | p ∈^2 A }.toFinset ∪ a := by
  ext p
  rw [Finset.mem_union, mem_toFinset, mem_toFinset]
  simp only [Finset.mem_insert]
  apply Iff.intro
  . rintro ⟨b, p_in_b, b_eq_a | b_in_A⟩
    . subst a; exact .inr p_in_b
    . exact .inl ⟨b, p_in_b, b_in_A⟩
  . rintro (⟨b, p_in_b, b_in_A⟩ | p_in_a)
    . exact ⟨b, p_in_b, .inr b_in_A⟩
    . exact ⟨a, p_in_a, .inl rfl⟩


lemma aux -- TODO: To rename
{α} [DecidableEq α]
{H H' : Finset α}
{a : α}
{p : α -> α -> Prop}
{a_not_in_H' : a ∉ H'}
: H = insert a H' -> H.toSet.Pairwise p -> ∀ h ∈ H', p a h := by
  intro H_eq H'_pairwise_p h h_in_H'
  apply H'_pairwise_p
  all_goals simp_all
  intro
  subst a
  contradiction


lemma heastrt
{α}
{H : Finset (Finset α)}
{H_pj}
: { x | x ∈^2 H } = H.disjiUnion id H_pj := by
  ext x
  simp
  -- tauto -- Works fast and well
  -- aesop -- Works slow, but gives you a proof you can use instead after a
  --          solution has been found
  conv => lhs; arg 1; intro; rw [And.comm]


/-
theorem card_toFinset_mem_sqr_2
{H : Finset (Finset α)}
(H_pairwise_disjoint : H.toSet.Pairwise Disjoint)
: { x | x ∈^2 H }.toFinset.card = ∑ d ∈ H, d.card := by
  induction H using Finset.induction with
  | empty =>
    simp only [Finset.not_mem_empty, and_false, exists_const, Set.setOf_false,
    Set.toFinset_empty, Finset.card_empty, Finset.sum_empty]
  | @insert a H' a_not_in_H' ih =>
    rw [Finset.coe_insert] at H_pairwise_disjoint
    have ⟨H'_pairwise_disjoint, h⟩
      := Set.pairwise_insert.mp H_pairwise_disjoint
    clear H_pairwise_disjoint
    sorry
-/


theorem card_toFinset_mem_sqr
{H : Finset (Finset α)}
(H_pairwise_disjoint : H.toSet.Pairwise Disjoint)
: { p | p ∈^2 H }.toFinset.card = ∑ d ∈ H, d.card := by
  induction H using Finset.induction with
  | empty =>
    simp only [Finset.not_mem_empty, and_false, exists_const, Set.setOf_false,
    Set.toFinset_empty, Finset.card_empty, Finset.sum_empty]
  | @insert a H' a_not_in_H' ih =>
    rw [Finset.coe_insert] at H_pairwise_disjoint
    have ⟨H'_pairwise_disjoint, h⟩
      := Set.pairwise_insert.mp H_pairwise_disjoint
    clear H_pairwise_disjoint
    specialize ih H'_pairwise_disjoint
    rw [mem_sqr_insert_toFinset, Finset.card_union, ih]
    have : { p | p ∈^2 H' }.toFinset ∩ a = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      show ∀ x, x ∈ {p | ∃ b, p ∈ b ∧ b ∈ H'}.toFinset ∩ a -> False
      intro p
      rw [Finset.mem_inter, mem_toFinset]
      rintro ⟨⟨b, p_in_b, b_in_H'⟩, p_in_a⟩
      have a_neq_b : a ≠ b := by intro a_eq_b; subst a; contradiction
      specialize h b b_in_H' a_neq_b
      have disjoint_a_b := h.1
      have not_disjoint := Finset.not_disjoint_iff.mpr ⟨p, p_in_a, p_in_b⟩
      contradiction
    rw [this, Finset.card_empty, Nat.sub_zero]
    rw [Finset.sum_insert a_not_in_H']
    rw [Nat.add_comm]


-- I had a very hard time finding this lemma that was already defined!!
/-
theorem Finset.apply_rewrite_in_sum
{α}
{A : Finset α}
{f : α -> β} [AddCommMonoid β]
{g : α -> β}
(f_eq_g : ∀ a ∈ A, f a = g a)
: ∑ a ∈ A, f a = ∑ a ∈ A, g a := by
  exact sum_congr rfl f_eq_g
-/


@[simp]
theorem card_toFinset_mem_sqr_D
{c : Cover}
: { p | p ∈^2 c.D }.toFinset.card = 100 := by
  have : { p | p ∈^2 c.D } = .univ := c.full
  replace : { p | p ∈^2 c.D }.toFinset = Set.univ.toFinset := by
    simp only [this]
  rw [this]
  trivial


theorem card_D_eq_50_if
: ∑ d ∈ c.D, d.card = 100 -> c.D.card = 50 := by
  intro this
  suffices c.D.card * 2 = 50 * 2 from
    Nat.eq_of_mul_eq_mul_right (by decide) this
  suffices c.D.card * 2 = 100 from this
  suffices ∑ d ∈ c.D, 2 = 100 by rwa [Finset.sum_const] at this
  rw [<-this]
  symm
  apply Finset.sum_congr rfl
  exact D_all_card_2


@[simp]
theorem D_pairwise_disjoint
: c.D.toSet.Pairwise Disjoint := by
  have := c.non_overlapping
  unfold Set.Pairwise
  intro a a_in_D b b_in_D a_neq_b
  unfold Disjoint
  apply Finset.disjoint_left.mpr
  intro p p_in_a p_in_b
  specialize this a a_in_D b b_in_D a_neq_b
  apply Finset.disjoint_iff_inter_eq_empty.mpr at this
  apply Finset.disjoint_iff_ne.mp at this
  specialize this p p_in_a p p_in_b
  contradiction


@[simp]
theorem card_eq_50 : c.D.card = 50 := by
  apply card_D_eq_50_if
  rw [<-card_toFinset_mem_sqr, card_toFinset_mem_sqr_D]
  exact D_pairwise_disjoint


@[simp]
theorem D_H_union_D_V_eq_D
: (c.D ∩ H) ∪ (c.D ∩ V) = c.D := by
  apply Finset.Subset.antisymm
  . show (c.D ∩ H) ∪ (c.D ∩ V) ⊆ c.D
    apply Finset.subset_iff.mpr
    intro a ha
    replace ha : a ∈ c.D ∧ a ∈ H ∨ a ∈ c.D ∧ a ∈ V := by 
      simp_all only [Finset.mem_union, Finset.mem_inter]
    cases ha <;> simp_all only
  . show c.D ⊆ (c.D ∩ H) ∪ (c.D ∩ V)
    apply Finset.subset_iff.mpr
    intro a ha
    simp_all only [Finset.mem_union, Finset.mem_inter, true_and]
    suffices a ∈ H ∪ V by simp_all only [Finset.mem_union]
    exact Finset.mem_of_subset c.subset_H_union_V ha


lemma toFinset_inter_toFinset
{p q : α -> Prop} [DecidablePred p] [DecidablePred q]
: { x | p x }.toFinset ∩ { x | q x }.toFinset = { x | p x ∧ q x }.toFinset := by
  ext x
  rw [Finset.mem_inter, mem_toFinset, mem_toFinset, mem_toFinset]


@[simp]
lemma Finset.mem_pair_iff
{α} [DecidableEq α]
{a b c : α}
: a ∈ ({ b, c } : Finset α) <-> a = b ∨ a = c := by
  rw [Finset.mem_insert, Finset.mem_singleton]


lemma Finset.mem_pair
{α} [DecidableEq α]
{a b c : α}
(a_mem_b_c : a ∈ ({ b, c } : Finset α))
: a = b ∨ a = c := mem_pair_iff.mp a_mem_b_c


def h (x y : Fin 10) : Finset (Fin 10 × Fin 10) := { (x, y), (x + 1, y) }
def v (x y : Fin 10) : Finset (Fin 10 × Fin 10) := { (x, y), (x, y + 1) }


@[simp]
theorem h_neq_v {x y x' y'}
: h x y ≠ v x' y' := by
  intro eq
  have ⟨p1_in_v, p2_in_v⟩
  : (x, y) ∈ v x' y' ∧ (x + 1, y) ∈ v x' y' := by
    apply And.intro
    all_goals
    rw [<-eq, h, Finset.mem_pair_iff]
    tauto
  clear eq
  rw [v, Finset.mem_pair_iff] at *
  simp_all
  omega


@[simp]
lemma H_inter_V_eq_empty : H ∩ V = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  -- Assume by contradiction that there is d such that d ∈ H ∩ V
  intro d d_mem_H_inter_V
  -- The contradiction comes from horizontal and vertical dominoes never equal
  unfold H V at d_mem_H_inter_V
  have ⟨⟨x, y, _, d_eq_h⟩, ⟨x', y', _, d_eq_v⟩⟩
  : (∃ x y, x < 9 ∧ d = h x y) ∧ (∃ x y, y < 9 ∧ d = v x y) := by
    simp_all only [exists_and_left, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, h, v]
  clear d_mem_H_inter_V
  subst d
  have : h ?_ ?_ = v ?_ ?_ := by assumption
  exact absurd this h_neq_v


theorem D_H_intersect_D_V_eq_empty
: (c.D ∩ H) ∩ (c.D ∩ V) = ∅ := by
  -- suffices c.D ∩ (c.D ∩ (H ∩ V)) = ∅ by
  --   -- I really thought this would work :(
  --   aesop
  --     (rule_sets := [-builtin, -default, reorder])
  --     (config := { enableSimp := false })
  conv =>
    left
    rw [Finset.inter_assoc]
    right
    conv =>
      right
      rw [Finset.inter_comm]
    rw [<-Finset.inter_assoc]
    rw [Finset.inter_comm]
  simp


lemma card_union_div_2
{α} [DecidableEq α]
{A B: Finset α} {n}
(card_union : (A ∪ B).card = n)
(inter_eq_empty : A ∩ B = ∅)
(card_eq : A.card = B.card)
: A.card = n / 2 ∧ B.card = n / 2 := by
  suffices A.card = n / 2 by exact ⟨this, card_eq ▸ this⟩
  have : (A ∪ B).card = A.card + B.card := by
    apply Finset.card_union_of_disjoint
    apply Finset.disjoint_iff_inter_eq_empty.mpr
    assumption
  have : 2 * A.card = n := by omega
  apply Nat.eq_div_of_mul_eq_right
  . decide
  . exact this


theorem card_D_inter_eq_25
(isEvil : Evil c)
: (c.D ∩ H).card = 25 ∧ (c.D ∩ V).card = 25 := by
  change Finset.card _ = 50 / 2 ∧ Finset.card _ = 50 / 2
  apply card_union_div_2
  . rw [D_H_union_D_V_eq_D, <-card_eq_50]
  . exact D_H_intersect_D_V_eq_empty
  . exact isEvil
@[simp] theorem card_D_inter_H_eq_25
(isEvil : Evil c) : (c.D ∩ H).card = 25 := card_D_inter_eq_25 isEvil |>.1
@[simp] theorem card_D_inter_V_eq_25
(isEvil : Evil c) : (c.D ∩ V).card = 25 := card_D_inter_eq_25 isEvil |>.2


@[simp]
lemma even_sum_of_mem_V
{d} (d_mem_V : d ∈ V)
: Even (∑ ⟨x, _⟩ ∈ d, (x : Nat)) := by
  have ⟨x, y, d_eq⟩ : ∃ x y, d = { (x, y), (x, y + 1) } := by
    rw [V, Finset.mem_filter] at d_mem_V
    have ⟨x, y, _, d_eq⟩
    : ∃ x, ∃ y < 9, d = { (x, y), (x, y + 1) } := by simp_all only
    exact ⟨x, y, d_eq⟩
  subst d_eq
  simp only [Finset.mem_singleton, Prod.mk.injEq, self_eq_add_right,
    one_ne_zero, and_false, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, Even.add_self]


@[simp]
lemma odd_sum_of_mem_H
{d} (d_mem_H : d ∈ H)
: Odd (∑ ⟨x, _⟩ ∈ d, (x : Nat)) := by
  have ⟨x, y, x_lt_nine, d_eq⟩
  : ∃ x y, x < 9 ∧ d = { (x, y), (x + 1, y) } := by
    rw [H, Finset.mem_filter] at d_mem_H
    simp_all only
  subst d_eq
  simp
  show Odd (x.val + (x + 1).val)
  have : (x + 1).val = x.val + 1 := Fin.val_add_one_of_lt x_lt_nine
  simp_all only [this, odd_add_self_one']


@[simp]
theorem even_sum
: Even (∑ d ∈ (c.D ∩ V), ∑ ⟨x, _⟩ ∈ d, (x : Nat)) := by
  apply Finset.even_sum
  intro d d_in_D_inter_V
  apply even_sum_of_mem_V
  simp_all only [Finset.mem_inter]


section Finset.parity_sum

-- Taken from https://github.com/leanprover-community/mathlib4/blob/b2ad23cc0643332c06c3d63a89495ff75a15013c/Mathlib/Algebra/BigOperators/Ring/Nat.lean#L28-L30

lemma Finset.even_sum_iff_even_card_odd
{s : Finset ι}
(f : ι → Nat)
: Even (∑ i ∈ s, f i) ↔ Even {x ∈ s | Odd (f x)}.card := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun x ↦ Even (f x)), Nat.even_add]
  simp only [Finset.mem_filter, and_imp, imp_self, implies_true, Finset.even_sum, true_iff]
  rw [Nat.even_iff, Finset.sum_nat_mod, Finset.sum_filter]
  simp +contextual only [Nat.not_even_iff_odd, Nat.odd_iff.mp]
  simp_rw [← Finset.sum_filter, ← Nat.even_iff, Finset.card_eq_sum_ones]

lemma Finset.odd_sum_iff_odd_card_odd {s : Finset ι} (f : ι → ℕ) : 
    Odd (∑ i ∈ s, f i) ↔ Odd {x ∈ s | Odd (f x)}.card := by
  simp only [← Nat.not_even_iff_odd, even_sum_iff_even_card_odd]

end Finset.parity_sum


@[simp]
theorem odd_sum
(isEvil : Evil c)
: Odd (∑ d ∈ (c.D ∩ H), ∑ ⟨x, _⟩ ∈ d, (x : Nat)) := by
  rw [Finset.odd_sum_iff_odd_card_odd (s:=c.D ∩ H) fun d => ∑ ⟨x, y⟩ ∈ d, (x : Nat)]

  -- simp_all only
  have : ∀ d ∈ c.D ∩ H, Odd (∑ ⟨x, _⟩ ∈ d, x.val) := by
    intro d a
    simp_all only [Finset.mem_inter, odd_sum_of_mem_H]
  rw [Finset.filter_eq_self.mpr this]
  clear this
  simp only [isEvil, card_D_inter_H_eq_25]
  decide


theorem D_biUnion
: c.D.biUnion (fun x => x) = { x | x ∈^2 c.D }.toFinset := by
  -- Generated by aesop
  simp_all only [Set.toFinset_setOf]
  ext a : 1
  simp_all only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨fst, snd⟩ := a
  apply Iff.intro
  · intro a
    obtain ⟨w, h⟩ := a
    obtain ⟨left, right⟩ := h
    apply Exists.intro
    · apply And.intro
      on_goal 2 => {exact left
      }
      · simp_all only
  · intro a
    obtain ⟨w, h⟩ := a
    obtain ⟨left, right⟩ := h
    apply Exists.intro
    · apply And.intro
      on_goal 2 => {exact left
      }
      · simp_all only


@[simp]
theorem even_total_sum
: Even (∑ d ∈ c.D, ∑ ⟨x, _⟩ ∈ d, (x : Nat)) := by
  have : Even (∑ ⟨x, y⟩ : Fin 10 × Fin 10, (x : Nat)) := by decide
  -- Need to prove this with Finset.sum_disjiUnion or Finset.sum_biUnion
  have : (∑ d ∈ c.D, ∑ ⟨x, _⟩ ∈ d, (x : Nat))
  = (∑ ⟨x, y⟩ : Fin 10 × Fin 10, (x : Nat)) := by
    clear this
    rw [<-Finset.sum_biUnion D_pairwise_disjoint]
    have : c.D.biUnion (fun x => x) = { x | x ∈^2 c.D }.toFinset := by
      exact D_biUnion
    rw [this]
    apply Finset.sum_congr
    . rw [<-Set.toFinset_univ]
      apply Set.toFinset_congr
      exact c.full
    . tauto
  simp_all only
    

theorem cont
(isEvil : Evil c)
: False := by
  let lhs := ∑ d ∈ c.D, ∑ ⟨x, _⟩ ∈ d, (x : Nat)
  let rhs1 := ∑ d ∈ c.D ∩ V, ∑ ⟨x, _⟩ ∈ d, (x : Nat)
  let rhs2 := ∑ d ∈ c.D ∩ H, ∑ ⟨x, _⟩ ∈ d, (x : Nat)
  let rhs := rhs1 + rhs2
  have eq : lhs = rhs := by
    unfold lhs rhs rhs1 rhs2
    conv => lhs; rw [<-D_H_union_D_V_eq_D]
    conv => rhs; rw [Nat.add_comm]
    -- simp_all [c.full]
    apply Finset.sum_union
    apply Finset.disjoint_iff_inter_eq_empty.mpr
    exact D_H_intersect_D_V_eq_empty
  have e : Even lhs := even_total_sum
  have o : Odd rhs := by
    change Odd (rhs1 + rhs2)
    apply Even.add_odd
    . unfold rhs1
      exact even_sum
    . unfold rhs2
      exact odd_sum isEvil
  rw [eq] at e
  exact Nat.not_even_iff_odd.mpr o e
  
-- █

end Proof
