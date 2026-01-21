import Mathlib.Tactic

def HDomino (tile : Finset (ℕ × ℕ)) :=
  ∃ (x y : ℕ), tile = {(x, y), (x+1, y)}

def VDomino (tile : Finset (ℕ × ℕ)) :=
  ∃ (x y : ℕ), tile = {(x, y), (x, y+1)}

def Cell (n m : ℕ) (x y : ℕ) :=
  x ≥ 0 ∧ x < n ∧ y ≥ 0 ∧ y < m

def Tiling (n m : ℕ) (tiling : Set (Finset (ℕ × ℕ))) :=
  (∀ tile ∈ tiling, HDomino tile ∨ VDomino tile) ∧
  (∀ tile ∈ tiling, ∀ pt ∈ tile, Cell n m pt.1 pt.2) ∧
  (∀ x y : ℕ, Cell n m x y → ∃! tile ∈ tiling, (x, y) ∈ tile)

-- perhaps a better definition is: union is [n] x [m],
-- any two tiles are disjoint?
--
-- make Domino computable using min (and card)?
-- make everything a list?

-- transposition of tiling

def transpose_pt (pt : ℕ × ℕ) : ℕ × ℕ := (pt.2, pt.1)

lemma transpose_pt_inj : Function.Injective transpose_pt := by
  intro x y h
  exact Prod.swap_inj.mp h

lemma transpose_pt_inv (pt : ℕ × ℕ) :
  transpose_pt (transpose_pt pt) = pt := by
  rfl

def transpose_tile (tile : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  tile.map {toFun := transpose_pt, inj' := transpose_pt_inj}

lemma transpose_tile_inv (tile : Finset (ℕ × ℕ)) :
  transpose_tile (transpose_tile tile) = tile := by
  ext pt
  constructor
  · intro hpt
    simp [transpose_tile, transpose_tile] at hpt
    rcases hpt with ⟨a, b, ⟨⟨a', b', ⟨tile', tr⟩⟩, tr'⟩⟩
    simp [transpose_pt] at tr
    simp [transpose_pt] at tr'
    convert tile'
    · rw [tr.2, ←tr']
    · rw [tr.1, ←tr']
  · intro hpt
    simp [transpose_tile, transpose_tile]
    use pt.2, pt.1
    constructor
    · use pt.1, pt.2
      constructor
      · exact hpt
      rfl
    rfl

def transpose_tiling (tiling : Set (Finset (ℕ × ℕ))) : Set (Finset (ℕ × ℕ)) :=
  { transpose_tile tile | tile ∈ tiling }

lemma transpose_tiling_inv (tiling : Set (Finset (ℕ × ℕ))) :
  transpose_tiling (transpose_tiling tiling) = tiling := sorry

lemma tiling_of_transpose {n m : ℕ} {tiling : Set (Finset (ℕ × ℕ))}
  (h : Tiling n m tiling) : Tiling m n (transpose_tiling tiling) := by
  constructor
  · intro tile htile
    simp [transpose_tiling] at htile
    rcases htile with ⟨tile', ⟨tile'_elem, tile'_trans⟩⟩
    cases h.1 tile' tile'_elem with
    | inl hdomino =>
      right
      unfold HDomino at hdomino
      rcases hdomino with ⟨x, ⟨y, htile'⟩⟩
      have : tile = {(y, x), (y, x + 1)} := by
        rw [←tile'_trans, htile']
        simp [transpose_tile, transpose_pt]
      use y, x
    | inr vdomino =>
      left
      unfold VDomino at vdomino
      rcases vdomino with ⟨x, ⟨y, htile'⟩⟩
      have : tile = {(y, x), (y + 1, x)} := by
        rw [←tile'_trans, htile']
        simp [transpose_tile, transpose_pt]
      use y, x
  constructor
  · intro tile htile
    simp [transpose_tiling] at htile
    rcases htile with ⟨tile', ⟨tile'_elem, tile'_trans⟩⟩
    have tile_inv : transpose_tile tile = tile' := by
      rw [←tile'_trans]
      apply transpose_tile_inv
    have htile' := h.2.1 tile' tile'_elem
    intro pt hpt
    let pt' := transpose_pt pt
    have pt'_elem : pt' ∈ tile' := by
      rw [←tile_inv]
      unfold pt'
      simp [transpose_tile]
      use pt.1
      use pt.2
    have := htile' pt' pt'_elem
    conv at this =>
      arg 3
      reduce
    conv at this =>
      arg 4
      reduce
    unfold Cell at this
    constructor
    exact this.2.2.1
    constructor
    exact this.2.2.2
    constructor
    exact this.1
    exact this.2.1
  · sorry

-- tiling decomposition

def HPart (tiling : Set (Finset (ℕ × ℕ))) : Set (Finset (ℕ × ℕ)) :=
  { tile ∈ tiling | HDomino tile }

def VPart (tiling : Set (Finset (ℕ × ℕ))) : Set (Finset (ℕ × ℕ)) :=
  { tile ∈ tiling | VDomino tile }

def partition_by_orientation {n m : ℕ} {tiling : Finset (Finset (ℕ × ℕ))}
  (h : Tiling n m tiling) :
  tiling = (HPart tiling) ∪ (VPart tiling) ∧
  Disjoint (HPart tiling) (VPart tiling) := sorry

-- parity argument
-- (parity of H = parity of (m choose 2) * n)
-- (deduce: parity of V = parity of (n choose 2) * m)

-- puzzle
-- if n = m = 100 then #horizontal ≠ #vertical
