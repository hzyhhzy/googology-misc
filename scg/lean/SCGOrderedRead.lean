import SCGOrdered

namespace SCG.Graph.Pattern
noncomputable section
open scoped Classical
variable {A : Type} {s t u v : Pattern A} {k l : ℕ}

theorem Separate.add (a : t.Separate) (b : s.Separate) (ne : t.head ≠ s.head) :
    (t.add k s).Separate := by
  rintro (i|i) j (q|q) h
  · exact a i j q h
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact ne
  · exact (show False from h).elim
  exact b i j q h

theorem separate_atom (a : A) : (atom a).Separate := fun _ _ _ h => (show False from h).elim

theorem all_from_root (t : Pattern A) (P : t.Pos → Prop) (h : P t.root)
    (s : ∀ i k j, t.Child i k j → P i → P j) : ∀ x, P x := by
  induction t with
  | atom a => exact fun _ => h
  | add t k u a b =>
    rintro (x|x)
    · exact a (fun i => P (Sum.inl i)) h
        (fun i l j c => s (Sum.inl i) l (Sum.inl j) c) x
    · have v := s (Sum.inl t.root) k (Sum.inr u.root) ⟨rfl,rfl,rfl⟩ h
      exact b (fun i => P (Sum.inr i)) v
        (fun i l j c => s (Sum.inr i) l (Sum.inr j) c) x

theorem dir_ne_root {x y : t.Pos} (h : t.dir x y = some k) : y ≠ t.root := by
  rintro rfl
  rw [dir_root] at h
  contradiction

structure Guided (R : A → A → Prop) (t s : Pattern A) (p : t.Pos → s.Pos) : Prop where
  label : ∀ i, R (t.label i) (s.label (p i))
  child : ∀ i k j, t.Child i k j → s.dir (p i) (p j) = some k

theorem Ordered.guided {p : t.Pos → s.Pos} (h : Ordered t s p) : Guided Eq t s p :=
  ⟨h.label,h.child⟩

def Emb (R : A → A → Prop) (t s : Pattern A) := ∃ p, Guided R t s p

def Here (R : A → A → Prop) (t s : Pattern A) := ∃ p, Guided R t s p ∧ p t.root = s.root

variable {R : A → A → Prop}

theorem Guided.left {p : (t.add k u).Pos → s.Pos} (h : Guided R (t.add k u) s p) :
    Guided R t s (fun x => p (Sum.inl x)) :=
  ⟨fun x => h.label (Sum.inl x),fun i l j => h.child (Sum.inl i) l (Sum.inl j)⟩

theorem Guided.right {p : (t.add k u).Pos → s.Pos} (h : Guided R (t.add k u) s p) :
    Guided R u s (fun x => p (Sum.inr x)) :=
  ⟨fun x => h.label (Sum.inr x),fun i l j => h.child (Sum.inr i) l (Sum.inr j)⟩

theorem Guided.dive {p : (t.add k u).Pos → s.Pos} (h : Guided R (t.add k u) s p) :
    s.dir (p (t.add k u).root) (p (Sum.inr u.root)) = some k :=
  h.child (Sum.inl t.root) k (Sum.inr u.root) ⟨rfl,rfl,rfl⟩

theorem Guided.in_right {p : t.Pos → (s.add k v).Pos} (h : Guided R t (s.add k v) p)
    (root : ∃ i : v.Pos, p t.root = Sum.inr i) : Emb R t v := by
  have all : ∀ x, ∃ i : v.Pos, p x = Sum.inr i := by
    refine all_from_root t (fun x => ∃ i : v.Pos, p x = Sum.inr i) root ?_
    rintro x l y c ⟨i,e⟩
    have d := h.child x l y c
    rw [e] at d
    cases eq : p y with
    | inl z =>
      rw [eq] at d
      cases d
    | inr z => exact ⟨_,rfl⟩
  choose q hq using all
  refine ⟨q,fun x => ?_,fun i l j c => ?_⟩
  · have := h.label x
    rw [hq] at this
    exact this
  have d := h.child i l j c
  rw [hq,hq] at d
  exact d

theorem Guided.in_left {p : t.Pos → (s.add k v).Pos} (h : Guided R t (s.add k v) p)
    (root : ∃ i : s.Pos, p t.root = Sum.inl i ∧ i ≠ s.root) : Emb R t s := by
  have all : ∀ x, ∃ i : s.Pos, p x = Sum.inl i ∧ i ≠ s.root := by
    refine all_from_root t (fun x => ∃ i : s.Pos, p x = Sum.inl i ∧ i ≠ s.root) root ?_
    rintro x l y c ⟨i,e,ne⟩
    have d := h.child x l y c
    rw [e] at d
    cases eq : p y with
    | inl z =>
      rw [eq] at d
      exact ⟨_,rfl,dir_ne_root (t := s) (x := i) (y := z) d⟩
    | inr z =>
      rw [eq] at d
      change (if i = s.root then some k else none) = some l at d
      simp [ne] at d
  choose q hq _ using all
  refine ⟨q,fun x => ?_,fun i l j c => ?_⟩
  · have := h.label x
    rw [hq] at this
    exact this
  have d := h.child i l j c
  rw [hq,hq] at d
  exact d

theorem Emb.add_cases (h : Emb R t (s.add k v)) :
    Here R t (s.add k v) ∨ Emb R t s ∨ Emb R t v := by
  obtain ⟨p,a⟩ := h
  cases e : p t.root with
  | inl i =>
    by_cases l : i = s.root
    · subst i
      exact .inl ⟨p,a,e⟩
    exact .inr (.inl (a.in_left ⟨_,e,l⟩))
  | inr i => exact .inr (.inr (a.in_right ⟨_,e⟩))

theorem dir_used (s : Pattern A) (y : s.Pos) (h : s.dir s.root y = some l) : s.UsedAt l := by
  obtain ⟨k,m,r⟩ := s.from_root _ (dir_ne_root h)
  rw [h] at m
  cases m
  exact r

theorem Here.child (h : Here R (t.add k u) (s.add k v)) (fresh : ¬ s.UsedAt k) :
    Emb R u v := by
  obtain ⟨p,a,e⟩ := h
  have d := a.dive
  rw [e] at d
  apply a.right.in_right
  cases eq : p (Sum.inr u.root) with
  | inl x =>
    rw [eq] at d
    exact (fresh (dir_used s x d)).elim
  | inr => exact ⟨_,rfl⟩

#print axioms Here.child
abbrev fork (a : A) (x y : Pattern A) := add (add (atom a) 0 x) 1 y

theorem not_atom {a : A} : ¬ Emb R (t.add k u) (atom a) := by
  rintro ⟨_,m⟩
  have d := m.dive
  cases d

theorem Here.same_label (h : Here R t s) : R t.head s.head := by
  obtain ⟨p,a,e⟩ := h
  have g := a.label t.root
  rw [e] at g
  exact g

theorem Here.fork_left {a b : A} (h : Here R (fork a t u) (fork b s v)) : Emb R t s := by
  obtain ⟨p,m,e⟩ := h
  have d := m.left.dive
  change (fork b s v).dir (p (fork a t u).root) (p (Sum.inl (Sum.inr t.root))) = some 0 at d
  rw [e] at d
  have sub : ∃ q : ((atom b).add 0 s).Pos, p (Sum.inl (Sum.inr t.root)) = Sum.inl q ∧
      q ≠ ((atom b).add 0 s).root := by
    cases r : p (Sum.inl (Sum.inr t.root)) with
    | inr y =>
      rw [r] at d
      change (if ((atom b).add 0 s).root = ((atom b).add 0 s).root then some 1 else none) =
        some 0 at d
      simp at d
    | inl x =>
      rw [r] at d
      exact ⟨x,rfl,dir_ne_root (t := (atom b).add 0 s) (x := _) (y := x) d⟩
  obtain ⟨q,r,ne⟩ := sub
  have remain : ∀ x : t.Pos, ∃ i : s.Pos, p (Sum.inl (Sum.inr x)) = Sum.inl (Sum.inr i) := by
    refine all_from_root t (fun x => ∃ i : s.Pos, p (Sum.inl (Sum.inr x)) =
        Sum.inl (Sum.inr i)) ?_ ?_
    · cases q with
      | inl x => exact (ne rfl).elim
      | inr i => exact ⟨_,r⟩
    rintro x k y c ⟨i,f⟩
    have g := m.child (Sum.inl (Sum.inr x)) k (Sum.inl (Sum.inr y)) c
    rw [f] at g
    cases z : p (Sum.inl (Sum.inr y)) with
    | inl j =>
      cases j with
      | inl a => rw [z] at g; cases g
      | inr j => exact ⟨_,rfl⟩
    | inr j =>
      rw [z] at g
      simp [dir,root] at g
  choose y z using remain
  refine ⟨y,fun i => ?_,fun i l j h => ?_⟩
  · have eq := m.label (Sum.inl (Sum.inr i))
    rw [z] at eq
    exact eq
  have eq := m.child (Sum.inl (Sum.inr i)) l (Sum.inl (Sum.inr j)) h
  rw [z,z] at eq
  exact eq

theorem Emb.fork_iff {a b : A} (h : Emb R (fork a t u) (fork b s v)) :
    (R a b ∧ Emb R t s ∧ Emb R u v) ∨ Emb R (fork a t u) s ∨ Emb R (fork a t u) v := by
  rcases h.add_cases with r|r|r
  · exact .inl ⟨r.same_label,r.fork_left,r.child (by simp)⟩
  · rcases r.add_cases with k|k|k
    · obtain ⟨p,z,e⟩ := k
      have d := z.dive
      rw [e] at d
      have m := dir_used _ _ d
      simp at m
    · exact (not_atom k).elim
    · exact .inr (.inl k)
  exact .inr (.inr r)

#print axioms Emb.fork_iff

end
end SCG.Graph.Pattern
