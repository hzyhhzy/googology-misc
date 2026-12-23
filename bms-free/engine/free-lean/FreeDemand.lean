import FreeFloor
/-!
Row-wise ancestor requirements for a marked upper bound. Discharge a
column into its largest required target, sweeping from right to left.
-/
namespace BM.Table.Free.Demand
set_option autoImplicit false
abbrev Edges := List (Nat × Nat)
variable {n i j k h r a b : Nat} {L : Edges} {P : Table h} {f : Nat → Nat}

def Ordered (L : Edges) (n : Nat) : Prop :=
  ∀ i j, (i,j) ∈ L → 0 < j ∧ j < i ∧ i ≤ n

def parent (L : Edges) (i : Nat) : Nat :=
  lastHit (fun j => decide ((i,j) ∈ L)) (i-1)

theorem hit (p : 0 < parent L i) : (i,parent L i) ∈ L :=
  of_decide_eq_true (lastHit.hit p)

theorem greatest (o : Ordered L n) (e : (i,j) ∈ L) : j ≤ parent L i :=
  lastHit.maximal (o _ _ e).1 (Nat.le_sub_one_of_lt (o _ _ e).2.1) (decide_eq_true e)

theorem small (L : Edges) (i : Nat) : parent L i ≤ i-1 :=
  lastHit.le _ _

def send (L : Edges) (i : Nat) : Edges :=
  L ++ ((List.range (parent L i)).filter (fun j => decide ((i,j) ∈ L))).map
    (fun j => (parent L i,j))

theorem sent : (a,b) ∈ send L i ↔
    (a,b) ∈ L ∨ (a = parent L i ∧ b < parent L i ∧ (i,b) ∈ L) := by
  simp only [send,List.mem_append,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro (e | ⟨v,⟨lt,m⟩,t,rfl⟩)
    · exact .inl e
    exact .inr ⟨t.symm,lt,m⟩
  rintro (e | ⟨rfl,lt,m⟩)
  · exact .inl e
  exact .inr ⟨b,⟨lt,m⟩,rfl,rfl⟩

theorem Ordered.send (o : Ordered L n) (i : Nat) : Ordered (send L i) n := by
  intro a b e
  rcases sent.mp e with z|⟨rfl,lt,m⟩
  · exact o _ _ z
  have := o _ _ m
  have := small L i
  exact ⟨by omega,lt,by omega⟩

theorem earlier (le : i ≤ a) : (a,b) ∈ send L i ↔ (a,b) ∈ L := by
  rw [sent]
  have := small L i
  exact ⟨fun z => z.elim id (by rintro ⟨e,lt,_⟩;omega),Or.inl⟩

theorem fixed (le : i ≤ a) : parent (send L i) a = parent L a := by
  have t : (fun b => decide ((a,b) ∈ send L i)) = (fun b => decide ((a,b) ∈ L)) := by
    funext b
    exact decide_eq_decide.mpr (earlier le)
  unfold parent
  rw [t]

def Ready (L : Edges) (k : Nat) : Prop :=
  ∀ i j, k < i → (i,j) ∈ L → j = parent L i ∨ (parent L i,j) ∈ L

theorem Ready.send (ok : Ready L (k+1)) (o : Ordered L n) : Ready (send L (k+1)) k := by
  intro i j lt e
  have le : k+1 ≤ i := by omega
  have m := (earlier le).mp e
  rw [fixed le]
  rcases Nat.eq_or_lt_of_le le with eq|gt
  · subst i
    rcases Nat.eq_or_lt_of_le (greatest o m) with a|a
    · exact .inl a
    exact .inr (sent.mpr (.inr ⟨rfl,a,m⟩))
  exact (ok _ _ gt m).imp_right (fun v => sent.mpr (.inl v))

def close : Nat → Edges → Edges
  | 0, L => L
  | n+1, L => close n (send L (n+1))

theorem keep (e : (i,j) ∈ L) (k : Nat) : (i,j) ∈ close k L := by
  induction k generalizing L with
  | zero => exact e
  | succ k ih => exact ih (sent.mpr (.inl e))

theorem Ordered.close (o : Ordered L n) (k : Nat) : Ordered (close k L) n := by
  induction k generalizing L with
  | zero => exact o
  | succ k ih => exact ih (o.send _)

theorem final_ready (o : Ordered L n) : Ready (close n L) 0 := by
  have aux : ∀ k (S : Edges), Ordered S n → Ready S k → Ready (close k S) 0 := by
    intro k
    induction k with
    | zero => exact fun _ _ u => u
    | succ k ih => exact fun _ z u => ih _ (z.send _) (u.send z)
  apply aux n L o
  intro i j hi e
  have := o _ _ e
  omega

def Holds (L : Edges) (P : Table h) (f : Nat → Nat) (r : Nat) : Prop :=
  ∀ i j, (i,j) ∈ L → Chain P r (f i) (f j)

theorem Holds.send (v : Holds L P f r) (o : Ordered L n)
    (mono : ∀ {i j}, i < j → j ≤ n → f i < f j) (k : Nat) : Holds (send L k) P f r := by
  intro a b e
  rcases sent.mp e with z|⟨rfl,lt,m⟩
  · exact v _ _ z
  have hitK := hit (show 0 < parent L k by omega)
  exact (v _ _ m).squeeze (v _ _ hitK)
    (Nat.le_of_lt (mono lt (Nat.le_trans (Nat.le_of_lt (o _ _ hitK).2.1) (o _ _ m).2.2)))

theorem Holds.close (v : Holds L P f r) (o : Ordered L n)
    (mono : ∀ {i j}, i < j → j ≤ n → f i < f j) (k : Nat) : Holds (close k L) P f r := by
  induction k generalizing L with
  | zero => exact v
  | succ k ih => exact ih (v.send o mono _) (o.send _)

theorem realizes (o : Ordered L n)
    (eq : ∀ i, P.p i r = parent (close n L) i) : Holds L P id r := by
  intro i j e
  change Chain P r i j
  have strong : ∀ i, (i,j) ∈ close n L → Chain P r i j := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro m
      have ht := o.close n _ _ m
      apply Chain.step
      rw [eq t]
      rcases final_ready o t j (by omega) m with a|a
      · rw [a];exact .refl _
      exact ih _ (by have := small (close n L) t;omega) a
  exact strong _ (keep e n)

end BM.Table.Free.Demand
