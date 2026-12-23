import FreeGuardCover
/-!
Finite label and seam checks. Python supplies just a list of records and
a set of protected labels. Lean checks the obligations independently.
-/
namespace BM.Table.Free.Guard
set_option autoImplicit false
namespace Finite

abbrev Record := Nat × List Nat
abbrev Book := List Record
abbrev Set := List Nat

variable {h r a b i j k s : Nat} {P Q : Table h} {f : Nat → Nat}
variable {L : Book} {K : Set}

def target (p : Record) (s : Nat) : Nat := p.2[s]?.getD 0
def mute (v : Nat) := v/2*2
def tag (a i : Nat) := if i < a then 2*i else 2*i+1
def hit (h r : Nat) (L : Book) (v : Nat) (c : Tags) : Prop :=
  ∃ p ∈ L, p.1 = v ∧ ∀ s ∈ List.range (h+1), r ≤ s → target p s = c s

instance {v : Nat} {c : Tags} : Decidable (hit h r L v c) := by
  unfold hit
  infer_instance

theorem hit.congr {c d : Tags} {v : Nat} (w : hit h r L v c)
    (e : ∀ s, r ≤ s → s ≤ h → c s = d s) : hit h r L v d := by
  obtain ⟨p,q,l,z⟩ := w
  refine ⟨p,q,l,?_⟩
  intro s g le
  rw [z _ g le]
  exact e _ le (Nat.le_of_lt_succ (List.mem_range.mp g))

def combine (L : Book) (h r a : Nat) (p q : Record) (m : Nat) (x y : Bool) : Prop :=
  (q.1 = 2*a+1 → x ≠ y) → (x ≠ y → q.1 = 2*a+1 ∨ mute q.1 = q.1) →
  hit h r L (shade mute y q.1)
    (fun s => if s < m then shade mute x (target p s) else shade mute y (target q s))

instance {p q : Record} {m : Nat} {x y : Bool} : Decidable (combine L h r a p q m x y) := by
  unfold combine
  infer_instance

def check (h r a : Nat) (L : Book) (K : Set) : Prop :=
  (∀ v ∈ K, mute v ≠ v) ∧
  ∀ p ∈ L,
    (p.1 ∈ K → p.1 ≠ 2*a+1 → target p r ∈ K) ∧
    hit h r L (mute p.1) (mute ∘ target p) ∧
    ∀ m ∈ List.range (h+1), r < m →
    ∀ q ∈ L, target p m = q.1 →
    ∀ x ∈ [false,true], ∀ y ∈ [false,true], combine L h r a p q m x y

set_option synthInstance.maxSize 2048 in
instance : Decidable (check h r a L K) := by
  unfold check
  infer_instance

def model (rh : r ≤ h) (z : check h r a L K) : Model h r where
  erase := mute
  pin := 2*a+1
  keep v := v ∈ K
  ok := hit h r L
  zero := rfl
  fixed := by intro v;unfold mute;omega
  hot := fun w => z.1 _ w
  fresh := by intro v;unfold mute;omega
  descend := by
    rintro v c ⟨p,q,e,d⟩ k b
    rw [←e] at k b
    rw [←d _ (List.mem_range.mpr (Nat.lt_succ_of_le rh)) (Nat.le_refl r)]
    exact (z.2 p q).1 k b
  read := fun w e => w.congr e
  off := by
    rintro v c ⟨p,q,e,d⟩
    rw [←e]
    apply (z.2 p q).2.1.congr
    intro s rs sh
    simp only [Function.comp_apply,d s (List.mem_range.mpr (by omega)) rs]
  join := by
    rintro w v u c m x y ⟨p,hp,_,ep⟩ ⟨q,hq,e,eq⟩ rm mh f g b
    have im := List.mem_range.mpr (Nat.lt_succ_of_le mh)
    have same : target p m = q.1 := by rw [ep m im (by omega),f,e]
    rw [←e] at g b ⊢
    have choices : ∀ v : Bool, v ∈ [false,true] := by intro v;cases v <;> simp
    have out := (z.2 p hp).2.2 _ im rm q hq same x (choices x) y (choices y) g b
    apply out.congr
    intro s rs sh
    have is := List.mem_range.mpr (Nat.lt_succ_of_le sh)
    rw [ep s is rs,eq s is rs]

def test (Q : Table h) (r a b : Nat) (L : Book) (K : Set) : Prop :=
  r ≤ h ∧ 0 < a ∧ a < Q.n ∧ tag a b ∈ K ∧
  (∀ i ∈ List.range (Q.n+1), 0 < i → hit h r L (tag a i) (tag a ∘ Q.p i)) ∧
  check h r a L K

set_option synthInstance.maxSize 2048 in
instance : Decidable (test Q r a b L K) := by
  unfold test
  infer_instance

theorem test.reach (z : test Q r a b L K) : Reach Q r a b := by
  obtain ⟨rh,ha,an,k,d,w⟩ := z
  refine ⟨model rh w,tag a,⟨?_,ha,an,?_,?_,?_⟩,k⟩
  · simp [tag,ha]
  · intro i ia
    change mute (tag a i) = tag a i
    simp only [tag,if_pos ia,mute];omega
  · intro i _
    change tag a i = 2*a+1 ↔ i = a
    unfold tag
    split <;> omega
  intro i pi hi _
  exact d _ (List.mem_range.mpr (by omega)) pi

end Finite
end BM.Table.Free.Guard

#print axioms BM.Table.Free.Guard.Finite.test.reach
