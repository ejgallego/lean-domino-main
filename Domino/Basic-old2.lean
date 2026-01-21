import Mathlib.Tactic

variable {n m : ℕ}

@[ext]
structure Point where
  x : ℕ
  y : ℕ
deriving Repr

def point (pt : ℕ × ℕ) : Point :=
  ⟨pt.1, pt.2⟩

inductive Domino
| H (lft : Point)
| V (top : Point)
deriving Repr

def horizontal : Domino → Bool
| Domino.H _ => true
| Domino.V _ => false

def vertical : Domino → Bool
| Domino.H _ => false
| Domino.V _ => true

def cells : Domino → Finset Point
| Domino.H lft => ⟨{ ⟨lft.x, lft.y⟩, ⟨lft.x + 1, lft.y⟩ }, by simp⟩
| Domino.V top => ⟨{ ⟨top.x, top.y⟩, ⟨top.x, top.y + 1⟩ }, by simp⟩

lemma card_domino (domino : Domino) : (cells domino).card = 2 := by
  cases domino <;> trivial

def board (n m : ℕ) : Finset Point :=
  Finset.map ⟨point, by
    intro pt₁ pt₂ h
    injection h
    ext <;> assumption
  ⟩ (Finset.range n ×ˢ Finset.range m)

lemma card_board : (board n m).card = n * m := by
  unfold board
  rw [Finset.card_map]
  nth_rewrite 2 [←Finset.card_range n]
  nth_rewrite 2 [←Finset.card_range m]
  rw [←Finset.card_product]

lemma x_sum_board :
  ∑ pt ∈ board n m, pt.x = n*(n-1)/2 * m := by
  calc
    ∑ pt ∈ board n m, pt.x =
      ∑ pt ∈ Finset.range n ×ˢ Finset.range m, pt.1 := by
      apply Finset.sum_map
    _ = ∑ x ∈ Finset.range n, ∑ y ∈ Finset.range m, x := by
      apply Finset.sum_product
    _ = ∑ y ∈ Finset.range m, ∑ x ∈ Finset.range n, x := by
      apply Finset.sum_comm
    _ = ∑ y ∈ Finset.range m, n*(n-1)/2 := by
      rw [Finset.sum_range_id]
    _ = (Finset.range m).card * (n*(n-1)/2) := by
      apply Finset.sum_const_nat
      intros; trivial
    _ = (n*(n-1)/2) * m := by
      rw [Finset.card_range, mul_comm]

structure DominoTiling (n m : ℕ) where
  t : ℕ -- number of tiles (must be nm/2)
  tiles : ℕ → Domino -- change to Finset Domino?
  disjoint : (Finset.range t : Set ℕ).PairwiseDisjoint (tiles · |> cells)
  union : (Finset.range t).disjiUnion (tiles · |> cells) disjoint = board n m

lemma card_tiling (tiling : DominoTiling n m) :
  2 * tiling.t = n * m := by
  have := Finset.card_disjiUnion (Finset.range tiling.t) (tiling.tiles · |> cells) (tiling.disjoint)
  simp [tiling.union, card_board, card_domino] at this
  omega

def htiles (tiling : DominoTiling n m) : Finset ℕ :=
  Finset.filter (tiling.tiles · |> horizontal) (Finset.range tiling.t)

def vtiles (tiling : DominoTiling n m) : Finset ℕ :=
  Finset.filter (tiling.tiles · |> vertical) (Finset.range tiling.t)

-- are there generic versions of disjoint_hvtiles and union_hvtiles?

lemma disjoint_hvtiles (tiling : DominoTiling n m) :
  Disjoint (htiles tiling) (vtiles tiling) := by
  apply Finset.disjoint_iff_ne.mpr
  intro a ha b hb a_eq_b
  simp [htiles] at ha
  simp [vtiles, ←a_eq_b] at hb
  cases h : tiling.tiles a with
  | H lft => simp [h, vertical] at hb
  | V top => simp [h, horizontal] at ha

lemma union_hvtiles (tiling : DominoTiling n m) :
  Finset.disjUnion (htiles tiling) (vtiles tiling) (disjoint_hvtiles tiling) = Finset.range tiling.t := by
  ext n
  simp [Finset.mem_disjUnion, htiles, vtiles]
  constructor
  · rintro (h|h) <;> exact h.1
  intro hn
  -- can you do both cases at once using try?
  -- not clear how to solve both subgoals at the same time (suggestion: use induction)
  cases h : tiling.tiles n with
  | H lft =>
    left
    constructor
    assumption
    simp [horizontal]
  | V top =>
    right
    constructor
    assumption
    simp [vertical]

lemma card_hvtiles (tiling : DominoTiling n m) :
  (htiles tiling).card + (vtiles tiling).card = tiling.t := by
  rw [←Finset.card_disjUnion _ _ (disjoint_hvtiles tiling), union_hvtiles, Finset.card_range]

lemma x_parity_tiling (tiling : DominoTiling n m) :
  n*(n-1)/2*m ≡ (htiles tiling).card [MOD 2] := by
  calc
    n*(n-1)/2*m % 2 = (∑ pt ∈ board n m, pt.x % 2) % 2 := by
      rw [←x_sum_board, Finset.sum_nat_mod]
    _ = (∑ i ∈ Finset.range tiling.t, ∑ pt ∈ cells (tiling.tiles i), pt.x % 2) % 2 := by
      rw [←tiling.union, Finset.sum_disjiUnion]
    _ = (∑ i ∈ Finset.range tiling.t, (∑ pt ∈ cells (tiling.tiles i), pt.x % 2) % 2) % 2 := by
      rw [Finset.sum_nat_mod]
    _ = (∑ i ∈ Finset.range tiling.t, (∑ pt ∈ cells (tiling.tiles i), pt.x) % 2) % 2 := by
      congr; ext
      rw [←Finset.sum_nat_mod]
    _ = ((∑ i ∈ htiles tiling, (∑ pt ∈ cells (tiling.tiles i), pt.x) % 2) +
      (∑ i ∈ vtiles tiling, (∑ pt ∈ cells (tiling.tiles i), pt.x) % 2)) % 2 := by
      rw [←union_hvtiles tiling, Finset.sum_disjUnion (disjoint_hvtiles tiling)]
    _ = ((∑ i ∈ htiles tiling, 1) +
      (∑ i ∈ vtiles tiling, (∑ pt ∈ cells (tiling.tiles i), pt.x) % 2)) % 2 := by
      congr 2
      apply Finset.sum_congr; trivial
      intro x hx
      cases htile : tiling.tiles x with
      | H lft =>
        simp [cells]
        omega
      | V top =>
        simp [htiles, htile, horizontal] at hx
    _ = ((∑ i ∈ htiles tiling, 1) + (∑ i ∈ vtiles tiling, 0)) % 2 := by
      congr 2
      apply Finset.sum_congr; trivial
      intro x hx
      cases htile : tiling.tiles x with
      | H lft =>
        simp [vtiles, htile, vertical] at hx
      | V top =>
        simp [cells]
        omega
    _ = (∑ i ∈ htiles tiling, 1) % 2 := by
      rw [Finset.sum_const_zero, add_zero]
    _ = ((htiles tiling).card * 1) % 2 := by
      rw [Finset.sum_const_nat ?const]
      intros; trivial
    _ = (htiles tiling).card % 2 := by
      rw [mul_one]

theorem puzzle (tiling : DominoTiling 10 10) :
  (htiles tiling).card ≠ (vtiles tiling).card := by
  intro
  have := card_hvtiles tiling
  have := card_tiling tiling
  have card_htiles : (htiles tiling).card = 25 := by omega
  have := x_parity_tiling tiling
  simp [card_htiles, Nat.ModEq] at this
