import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Choose

namespace HyperlatticeProducts

def Ideal {X : Type} (m : X → X → X) (j : X → X → Set X) (I : Set X) : Prop :=
  I.Nonempty ∧ (∀ a ∈ I, ∀ b ∈ I, j a b ⊆ I) ∧
    (∀ a b, b ∈ I → m a b = a → a ∈ I)

def Filter {X : Type} (m : X → X → X) (j : X → X → Set X) (F : Set X) : Prop :=
  F.Nonempty ∧ (∀ a ∈ F, ∀ b ∈ F, m a b ∈ F) ∧
    (∀ a ∈ F, ∀ b, j a b ⊆ F)

def Strong {X : Type} (m : X → X → X) (j : X → X → Set X) (S : Set X) : Prop :=
  S.Nonempty ∧ ∃ I F : Set X, Ideal m j I ∧ Filter m j F ∧ S = I ∩ F

def Comparison {X : Type} (m : X → X → X) (j : X → X → Set X) (A B : Set X) : Prop :=
  (∀ I : Set X, Ideal m j I → B ⊆ I → A ⊆ I) ∧
  (∀ F : Set X, Filter m j F → A ⊆ F → B ⊆ F)

variable {ι : Type} {L : ι → Type}

def box (A : ∀ i, Set (L i)) : Set (∀ i, L i) :=
  {x | ∀ i, x i ∈ A i}

def projection (S : Set (∀ i, L i)) (i : ι) : Set (L i) :=
  (fun x : ∀ i, L i => x i) '' S

def meet (m : ∀ i, L i → L i → L i) (x y : ∀ i, L i) : ∀ i, L i :=
  fun i => m i (x i) (y i)

def join (j : ∀ i, L i → L i → Set (L i)) (x y : ∀ i, L i) : Set (∀ i, L i) :=
  {z | ∀ i, z i ∈ j i (x i) (y i)}

theorem box_nonempty {A : ∀ i, Set (L i)} (h : ∀ i, (A i).Nonempty) :
    (box A).Nonempty := by
  classical
  choose x hx using h
  exact ⟨x, hx⟩

theorem project_box {A : ∀ i, Set (L i)} (h : ∀ i, (A i).Nonempty) (i : ι) :
    projection (box A) i = A i := by
  classical
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx i
  · intro ha
    obtain ⟨x, hx⟩ := box_nonempty h
    refine ⟨Function.update x i a, ?_, Function.update_self i a x⟩
    intro k
    by_cases hi : k = i
    · subst k
      simpa using ha
    · rw [Function.update_of_ne hi]
      exact hx k

theorem box_project {S : Set (∀ i, L i)} (hS : S.Nonempty) [Fintype ι] [DecidableEq ι]
    (replace : ∀ x ∈ S, ∀ y ∈ S, ∀ i : ι, Function.update x i (y i) ∈ S) :
    box (projection S) = S := by
  classical
  apply Set.Subset.antisymm
  · intro a ha
    have realize (indices : Finset ι) : ∃ x ∈ S, ∀ i ∈ indices, x i = a i := by
      induction indices using Finset.induction_on with
      | empty =>
          obtain ⟨x, hx⟩ := hS
          exact ⟨x, hx, by simp⟩
      | insert i indices hi ih =>
          obtain ⟨x, hx, agrees⟩ := ih
          obtain ⟨y, hy, equal⟩ : a i ∈ projection S i := ha i
          refine ⟨Function.update x i (y i), replace x hx y hy i, ?_⟩
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · simpa using equal
          · have hki : k ≠ i := fun eq => hi (eq ▸ hk)
            rw [Function.update_of_ne hki]
            exact agrees k hk
    obtain ⟨x, hx, agrees⟩ := realize Finset.univ
    have eq : x = a := funext fun i => agrees i (Finset.mem_univ i)
    exact eq ▸ hx
  · intro x hx i
    exact ⟨x, hx, rfl⟩

variable {m : ∀ i, L i → L i → L i} {j : ∀ i, L i → L i → Set (L i)}

theorem box_ideal {I : ∀ i, Set (L i)} (hi : ∀ i, Ideal (m i) (j i) (I i)) :
    Ideal (meet m) (join j) (box I) := by
  refine ⟨box_nonempty (fun i => (hi i).1), ?_, ?_⟩
  · intro x hx y hy z hz i
    exact (hi i).2.1 (x i) (hx i) (y i) (hy i) (hz i)
  · intro x y hy eq i
    exact (hi i).2.2 (x i) (y i) (hy i) (congrFun eq i)

theorem box_filter {F : ∀ i, Set (L i)} (hf : ∀ i, Filter (m i) (j i) (F i)) :
    Filter (meet m) (join j) (box F) := by
  refine ⟨box_nonempty (fun i => (hf i).1), ?_, ?_⟩
  · intro x hx y hy i
    exact (hf i).2.1 (x i) (hx i) (y i) (hy i)
  · intro x hx y z hz i
    exact (hf i).2.2 (x i) (hx i) (y i) (hz i)

theorem project_ideal (nonemptyJoin : ∀ i a b, (j i a b).Nonempty)
    (idempotent : ∀ i a, m i a a = a) {I : Set (∀ i, L i)}
    (hi : Ideal (meet m) (join j) I) (i : ι) :
    Ideal (m i) (j i) (projection I i) := by
  classical
  obtain ⟨p, hp⟩ := hi.1
  refine ⟨⟨p i, p, hp, rfl⟩, ?_, ?_⟩
  · rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩ c hc
    choose z hz using (fun k => nonemptyJoin k (x k) (y k))
    let q := Function.update z i c
    have joinMem : q ∈ join j x y := by
      intro k
      by_cases h : k = i
      · subst k
        simpa [q] using hc
      · simpa [q, Function.update_of_ne h] using hz k
    exact ⟨q, hi.2.1 x hx y hy joinMem, by simp [q]⟩
  · rintro a b ⟨x, hx, rfl⟩ eq
    let p := Function.update x i a
    have le : meet m p x = p := by
      funext k
      by_cases h : k = i
      · subst k
        simpa [meet, p] using eq
      · simpa [meet, p, Function.update_of_ne h] using idempotent k (x k)
    exact ⟨p, hi.2.2 p x hx le, by simp [p]⟩

theorem project_filter (nonemptyJoin : ∀ i a b, (j i a b).Nonempty)
    {F : Set (∀ i, L i)} (hf : Filter (meet m) (join j) F) (i : ι) :
    Filter (m i) (j i) (projection F i) := by
  classical
  obtain ⟨p, hp⟩ := hf.1
  refine ⟨⟨p i, p, hp, rfl⟩, ?_, ?_⟩
  · rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩
    exact ⟨meet m x y, hf.2.1 x hx y hy, rfl⟩
  · rintro a ⟨x, hx, rfl⟩ b c hc
    let y := Function.update x i b
    choose z hz using (fun k => nonemptyJoin k (x k) (y k))
    let q := Function.update z i c
    have joinMem : q ∈ join j x y := by
      intro k
      by_cases h : k = i
      · subst k
        simpa [q, y] using hc
      · simpa [q, Function.update_of_ne h] using hz k
    exact ⟨q, hf.2.2 x hx y joinMem, by simp [q]⟩

theorem ideal_box_project [Fintype ι] (joinComm : ∀ i a b, j i a b = j i b a)
    (above : ∀ i a b, ∃ z ∈ j i a b, m i a z = a) {I : Set (∀ i, L i)}
    (hi : Ideal (meet m) (join j) I) : box (projection I) = I := by
  classical
  apply box_project hi.1
  intro x hx y hy i
  let p := Function.update x i (y i)
  have coordinate (k : ι) : ∃ z ∈ j k (x k) (y k), m k (p k) z = p k := by
    by_cases h : k = i
    · subst k
      obtain ⟨z, hz, he⟩ := above i (y i) (x i)
      exact ⟨z, joinComm i (y i) (x i) ▸ hz, by simpa [p] using he⟩
    · simpa [p, Function.update_of_ne h] using above k (x k) (y k)
  choose z hz he using coordinate
  exact hi.2.2 p z (hi.2.1 x hx y hy hz) (funext he)

theorem filter_box_project [Fintype ι]
    (assoc : ∀ i a b c, m i (m i a b) c = m i a (m i b c))
    (comm : ∀ i a b, m i a b = m i b a)
    (idem : ∀ i a, m i a a = a) (joinComm : ∀ i a b, j i a b = j i b a)
    (absorb : ∀ i a b, a ∈ j i a (m i a b)) {F : Set (∀ i, L i)}
    (hf : Filter (meet m) (join j) F) : box (projection F) = F := by
  classical
  apply box_project hf.1
  intro x hx y hy i
  let p := Function.update x i (y i)
  have belowLeft (k : ι) : m k (x k) (m k (x k) (y k)) = m k (x k) (y k) := by
    rw [← assoc k, idem k]
  have belowRight (k : ι) : m k (y k) (m k (x k) (y k)) = m k (x k) (y k) := by
    rw [← assoc k, comm k (y k) (x k), assoc k, idem k]
  have memJoin : p ∈ join j (meet m x y) p := by
    intro k
    have he : m k (p k) (m k (x k) (y k)) = m k (x k) (y k) := by
      by_cases h : k = i
      · subst k
        simpa [p] using belowRight i
      · simpa [p, Function.update_of_ne h] using belowLeft k
    have ha := absorb k (p k) (m k (x k) (y k))
    rw [he, joinComm k] at ha
    exact ha
  exact hf.2.2 _ (hf.2.1 x hx y hy) p memJoin

theorem box_inter (A B : ∀ i, Set (L i)) :
    box A ∩ box B = box (fun i => A i ∩ B i) := by
  ext x
  constructor
  · intro hx i
    exact ⟨hx.1 i, hx.2 i⟩
  · intro hx
    exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩

theorem cylinder_ideal (ambient : Nonempty (∀ i, L i)) {i : ι} {I : Set (L i)}
    (hi : Ideal (m i) (j i) I) :
    Ideal (meet m) (join j) {x : ∀ i, L i | x i ∈ I} := by
  classical
  obtain ⟨a, ha⟩ := hi.1
  obtain ⟨p⟩ := ambient
  refine ⟨⟨Function.update p i a, by simpa using ha⟩, ?_, ?_⟩
  · intro x hx y hy z hz
    exact hi.2.1 (x i) hx (y i) hy (hz i)
  · intro x y hy eq
    exact hi.2.2 (x i) (y i) hy (congrFun eq i)

theorem cylinder_filter (ambient : Nonempty (∀ i, L i)) {i : ι} {F : Set (L i)}
    (hf : Filter (m i) (j i) F) :
    Filter (meet m) (join j) {x : ∀ i, L i | x i ∈ F} := by
  classical
  obtain ⟨a, ha⟩ := hf.1
  obtain ⟨p⟩ := ambient
  refine ⟨⟨Function.update p i a, by simpa using ha⟩, ?_, ?_⟩
  · intro x hx y hy
    exact hf.2.1 (x i) hx (y i) hy
  · intro x hx y z hz
    exact hf.2.2 (x i) hx (y i) (hz i)

theorem product_classification [Fintype ι] (nonemptyJoin : ∀ i a b, (j i a b).Nonempty)
    (idem : ∀ i a, m i a a = a)
    (assoc : ∀ i a b c, m i (m i a b) c = m i a (m i b c))
    (comm : ∀ i a b, m i a b = m i b a) (joinComm : ∀ i a b, j i a b = j i b a)
    (above : ∀ i a b, ∃ z ∈ j i a b, m i a z = a)
    (absorb : ∀ i a b, a ∈ j i a (m i a b)) :
    (∀ S : Set (∀ i, L i), Strong (meet m) (join j) S →
      (∀ i, Strong (m i) (j i) (projection S i)) ∧ box (projection S) = S) ∧
    (∀ A : ∀ i, Set (L i), (∀ i, Strong (m i) (j i) (A i)) →
      Strong (meet m) (join j) (box A) ∧ projection (box A) = A) ∧
    (∀ A B : ∀ i, Set (L i), (∀ i, Strong (m i) (j i) (A i)) →
      (∀ i, Strong (m i) (j i) (B i)) →
      (Comparison (meet m) (join j) (box A) (box B) ↔
        ∀ i, Comparison (m i) (j i) (A i) (B i))) := by
  classical
  have rectI {I} (hi : Ideal (meet m) (join j) I) := ideal_box_project joinComm above hi
  have rectF {F} (hf : Filter (meet m) (join j) F) := filter_box_project assoc comm idem joinComm absorb hf
  refine ⟨?_, ?_, ?_⟩
  · rintro S ⟨nonempty, I, F, hi, hf, eq⟩
    let family := fun i => projection I i ∩ projection F i
    have boxEq : box family = S := by
      rw [← box_inter, rectI hi, rectF hf, eq]
    have nonemptyFamily (i : ι) : (family i).Nonempty := by
      obtain ⟨x, hx⟩ := nonempty
      rw [← boxEq] at hx
      exact ⟨x i, hx i⟩
    have factor (i : ι) : projection S i = family i := by
      rw [← boxEq, project_box nonemptyFamily]
    refine ⟨fun i => ?_, ?_⟩
    · rw [factor i]
      exact ⟨nonemptyFamily i, projection I i, projection F i,
        project_ideal nonemptyJoin idem hi i, project_filter nonemptyJoin hf i, rfl⟩
    · rw [show projection S = family from funext factor, boxEq]
  · intro A hA
    have nonemptyA (i : ι) := (hA i).1
    choose I F hi hf he using (fun i => (hA i).2)
    refine ⟨⟨box_nonempty nonemptyA, box I, box F, box_ideal hi, box_filter hf, ?_⟩, ?_⟩
    · rw [box_inter, show A = (fun i => I i ∩ F i) from funext he]
    · exact funext (project_box nonemptyA)
  · intro A B hA hB
    have nonemptyA (i : ι) := (hA i).1
    have nonemptyB (i : ι) := (hB i).1
    have ambient : Nonempty (∀ i, L i) := by
      obtain ⟨x, _⟩ := box_nonempty nonemptyA
      exact ⟨x⟩
    constructor
    · intro h i
      refine ⟨?_, ?_⟩
      · intro I hi hBI a ha
        obtain ⟨p, hp, eq⟩ : a ∈ projection (box A) i := by rwa [project_box nonemptyA]
        have contain : box B ⊆ {x : ∀ i, L i | x i ∈ I} := fun x hx => hBI (hx i)
        have res := h.1 _ (cylinder_ideal ambient hi) contain hp
        rw [← eq]
        exact res
      · intro F hf hAF b hb
        obtain ⟨p, hp, eq⟩ : b ∈ projection (box B) i := by rwa [project_box nonemptyB]
        have contain : box A ⊆ {x : ∀ i, L i | x i ∈ F} := fun x hx => hAF (hx i)
        have res := h.2 _ (cylinder_filter ambient hf) contain hp
        rw [← eq]
        exact res
    · intro h
      refine ⟨?_, ?_⟩
      · intro I hi hBI x hx
        rw [← rectI hi]
        intro i
        have contain : B i ⊆ projection I i := by
          rw [← project_box nonemptyB i]
          rintro b ⟨y, hy, rfl⟩
          exact ⟨y, hBI hy, rfl⟩
        exact (h i).1 _ (project_ideal nonemptyJoin idem hi i) contain (hx i)
      · intro F hf hAF x hx
        rw [← rectF hf]
        intro i
        have contain : A i ⊆ projection F i := by
          rw [← project_box nonemptyA i]
          rintro a ⟨y, hy, rfl⟩
          exact ⟨y, hAF hy, rfl⟩
        exact (h i).2 _ (project_filter nonemptyJoin hf i) contain (hx i)

end HyperlatticeProducts
