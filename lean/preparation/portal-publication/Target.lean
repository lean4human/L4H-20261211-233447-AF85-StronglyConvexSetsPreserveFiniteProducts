import Mathlib

def wishpool_target_prop : Prop :=
  let hyperextend := fun (L : Type) (join : L → L → Set L) (A B : Set L) =>
    {z : L | ∃ a ∈ A, ∃ b ∈ B, z ∈ join a b}
  let joinHyperlattice := fun (L : Type) (meet : L → L → L) (join : L → L → Set L) =>
    Nonempty L ∧
    (∀ x y, (join x y).Nonempty) ∧
    (∀ x, meet x x = x) ∧
    (∀ x, x ∈ join x x) ∧
    (∀ x y z, meet (meet x y) z = meet x (meet y z)) ∧
    (∀ x y z,
      hyperextend L join (join x y) {z} = hyperextend L join {x} (join y z)) ∧
    (∀ x y, meet x y = meet y x) ∧
    (∀ x y, join x y = join y x) ∧
    (∀ x y, ∃ z ∈ join x y, meet x z = x) ∧
    (∀ x y, x ∈ join x (meet x y))
  let hyperideal := fun (L : Type) (meet : L → L → L) (join : L → L → Set L)
      (I : Set L) =>
    I.Nonempty ∧
    (∀ x ∈ I, ∀ y ∈ I, join x y ⊆ I) ∧
    (∀ x y, y ∈ I → meet x y = x → x ∈ I)
  let typeThreeFilter := fun (L : Type) (meet : L → L → L) (join : L → L → Set L)
      (F : Set L) =>
    F.Nonempty ∧
    (∀ x ∈ F, ∀ y ∈ F, meet x y ∈ F) ∧
    (∀ x ∈ F, ∀ y, join x y ⊆ F)
  let stronglyConvex := fun (L : Type) (meet : L → L → L) (join : L → L → Set L)
      (S : Set L) =>
    S.Nonempty ∧
    ∃ I F : Set L, hyperideal L meet join I ∧ typeThreeFilter L meet join F ∧ S = I ∩ F
  let inducedLE := fun (L : Type) (meet : L → L → L) (join : L → L → Set L)
      (A B : Set L) =>
    (∀ I : Set L, hyperideal L meet join I → B ⊆ I → A ⊆ I) ∧
    (∀ F : Set L, typeThreeFilter L meet join F → A ⊆ F → B ⊆ F)
  ∀ (n : ℕ) (L : Fin n → Type)
    (meet : ∀ i, L i → L i → L i) (join : ∀ i, L i → L i → Set (L i)),
    (∀ i, joinHyperlattice (L i) (meet i) (join i)) →
    let Product := ∀ i : Fin n, L i
    let productMeet := fun (x y : Product) (i : Fin n) => meet i (x i) (y i)
    let productJoin := fun (x y : Product) => {z : Product | ∀ i, z i ∈ join i (x i) (y i)}
    let factorSC := fun (i : Fin n) => stronglyConvex (L i) (meet i) (join i)
    let productSC := stronglyConvex Product productMeet productJoin
    let box := fun (A : ∀ i : Fin n, Set (L i)) => {x : Product | ∀ i, x i ∈ A i}
    let projections := fun (S : Set Product) (i : Fin n) => Set.image (fun x : Product => x i) S
    (∀ S : Set Product, productSC S →
      (∀ i, factorSC i (projections S i)) ∧ box (projections S) = S) ∧
    (∀ A : ∀ i : Fin n, Set (L i), (∀ i, factorSC i (A i)) →
      productSC (box A) ∧ projections (box A) = A) ∧
    (∀ A B : ∀ i : Fin n, Set (L i), (∀ i, factorSC i (A i)) →
      (∀ i, factorSC i (B i)) →
      (inducedLE Product productMeet productJoin (box A) (box B) ↔
        ∀ i, inducedLE (L i) (meet i) (join i) (A i) (B i)))
