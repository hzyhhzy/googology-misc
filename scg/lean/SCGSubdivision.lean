import SCGGraph

/-! Ordinary embedded subdivisions. One path for each oriented edge (a simple
cycle if its endpoints agree). The internal vertices are outside the branch
set and mutually disjoint. The reverse path uses the opposite darts. -/
namespace SCG.Graph

variable {V W : Type} {G : Graph V} {H : Graph W} {f : V → W}

def Dir (G : Graph V) := {p : Dart V // G.Used p}
namespace Dir
def src (p : Dir G) := p.val.1
def rev (p : Dir G) : Dir G := ⟨_,(G.used_mate p.val).mpr p.property⟩
@[simp] theorem rev_val (p : Dir G) : p.rev.val = G.mate p.val := rfl
@[simp] theorem rev_rev (p : Dir G) : p.rev.rev = p := Subtype.ext (G.flip _)
theorem ne_rev (p : Dir G) : p.rev ≠ p := fun e => p.property (congrArg Subtype.val e)

end Dir

/-- The path uses darts numbered 0 through d inclusive. Only internal vertices
must be pairwise distinct, so we can also represent a loop by a cycle. -/
structure Segment (H : Graph W) (f : V → W) (v w : V) where
  d : ℕ
  edge : ℕ → Dart W
  used : ∀ i, i ≤ d → H.Used (edge i)
  start : (edge 0).1 = f v
  stop : (H.mate (edge d)).1 = f w
  chain : ∀ i, i < d → (H.mate (edge i)).1 = (edge (i+1)).1
  away : ∀ i, i ≤ d → 0 < i → (edge i).1 ∉ Set.range f
  nodup : ∀ i j, i ≤ d → j ≤ d → (edge i).1 = (edge j).1 → i = j

namespace Segment
variable {v w : V}
def Each (s : Segment H f v w) (q : Dart W) : Prop := ∃ i, i ≤ s.d ∧ s.edge i = q
theorem Each.used {s : Segment H f v w} {q : Dart W} (h : s.Each q) : H.Used q := by
  obtain ⟨i,hi,rfl⟩ := h
  exact s.used _ hi

theorem first {s : Segment H f v w} {q : Dart W} (h : s.Each q) (b : q.1 ∈ Set.range f) :
    q = s.edge 0 := by
  obtain ⟨i,hi,rfl⟩ := h
  rcases i with _ | i
  · rfl
  exact (s.away _ hi (Nat.succ_pos i) b).elim

theorem same {s : Segment H f v w} {q r : Dart W} (hq : s.Each q) (hr : s.Each r)
    (eq : q.1 = r.1) : q = r := by
  obtain ⟨i,hi,rfl⟩ := hq
  obtain ⟨j,hj,rfl⟩ := hr
  rw [s.nodup i j hi hj eq]

end Segment

structure Subdivision (G : Graph V) (H : Graph W) (f : V → W) where
  inj : Function.Injective f
  path : ∀ p : Dir G, Segment H f p.src p.rev.src
  reverse : ∀ {p q}, (path p).Each q → (path p.rev).Each (H.mate q)
  edge_disjoint : ∀ {p r q}, (path p).Each q → (path r).Each q → p = r
  vertex_disjoint : ∀ {p r q s}, (path p).Each q → (path r).Each s →
    q.1 = s.1 → q.1 ∉ Set.range f → p = r ∨ p.rev = r

def Subdivision.routing (s : Subdivision G H f) : Routing G H f where
  inj := s.inj
  arc q p := ∃ a : Dir G, a.val = p ∧ (s.path a).Each q
  used := by
    rintro q _ ⟨a,rfl,h⟩
    exact ⟨h.used,a.property⟩
  unique := by
    rintro q _ _ ⟨a,rfl,h⟩ ⟨b,rfl,k⟩
    rw [s.edge_disjoint h k]
  distinct := by
    rintro w i j _ ⟨a,rfl,h⟩ ⟨b,e,k⟩
    obtain rfl : b = a := Subtype.ext e
    exact congrArg Prod.snd (Segment.same h k rfl)
  reverse := by
    rintro q _ ⟨a,rfl,h⟩
    exact ⟨a.rev,rfl,s.reverse h⟩
  branch := by
    intro v p
    constructor
    · rintro ⟨i,a,rfl,h⟩
      have hh := Segment.first h ⟨v,rfl⟩
      exact ⟨s.inj ((s.path a).start.symm.trans (congrArg Prod.fst hh.symm)),a.property⟩
    · rintro ⟨e,h⟩
      let a : Dir G := ⟨p,h⟩
      refine ⟨((s.path a).edge 0).2,a,rfl,0,Nat.zero_le _,?_⟩
      exact Prod.ext ((s.path a).start.trans (congrArg f e)) rfl
  turn := by
    rintro w i _ hw ⟨p,rfl,k,hk,e⟩
    cases k with
    | zero =>
      exact (hw ⟨p.src, (s.path p).start.symm.trans (congrArg Prod.fst e)⟩).elim
    | succ k =>
      have h := s.reverse (p := p) ⟨k,Nat.le_of_succ_le hk,rfl⟩
      refine ⟨(H.mate ((s.path p).edge k)).2,p.rev,rfl,?_⟩
      have fe : ((s.path p).edge (k+1)).1 = w := congrArg Prod.fst e
      have eq : H.mate ((s.path p).edge k) = (w,(H.mate ((s.path p).edge k)).2) :=
        Prod.ext (((s.path p).chain _ hk).trans fe) rfl
      exact eq ▸ h

namespace Routing

theorem same (a : Routing G H f) {q r : Dart W} {p : Dart V}
    (h : a.arc q p) (k : a.arc r p) (e : q.1 = r.1) : q = r := by
  rcases q with ⟨v,i⟩
  rcases r with ⟨w,j⟩
  change v = w at e
  subst w
  rw [a.distinct h k]

theorem vertex (a : Routing G H f) {q s : Dart W} {p r : Dart V}
    (h : a.arc q p) (k : a.arc s r) (e : q.1 = s.1) (hw : q.1 ∉ Set.range f) :
    p = r ∨ G.mate p = r := by
  obtain ⟨v,i⟩ := q
  obtain ⟨w,j⟩ := s
  change v = w at e
  subst w
  obtain ⟨l,hl⟩ := a.turn hw h
  obtain ⟨m,hm⟩ := a.turn hw k
  by_cases b : i = m
  · subst m
    right
    rw [a.unique h hm,G.flip_flip]
  by_cases c : j = l
  · subst l
    exact Or.inr (a.unique hl k)
  by_cases d : l = m
  · subst m
    exact Or.inl (G.flip.injective (a.unique hl hm))
  have ne1 : i ≠ l := by
    rintro rfl
    exact (a.used h).2 (a.unique hl h)
  have ne2 : j ≠ m := by
    rintro rfl
    exact (a.used k).2 (a.unique hm k)
  obtain rfl := collide i j l m b c ne1 ne2 d
  exact Or.inl (a.unique h k)

theorem arrive (a : Routing G H f) {p : Dart V} {q : Dart W}
    (h : a.arc q p) (hw : q.1 ∈ Set.range f) : q.1 = f p.1 := by
  obtain ⟨w,i⟩ := q
  obtain ⟨v,e⟩ := hw
  change f v = w at e
  subst w
  exact congrArg f ((a.branch v p).mp ⟨i,h⟩).1.symm

theorem trace [Finite W] (a : Routing G H f) (p : Dir G) :
    ∃ s : Segment H f p.src p.rev.src, ∀ q, s.Each q → a.arc q p.val := by
  classical
  obtain ⟨i,hi⟩ := (a.branch p.src p.val).mpr ⟨rfl,p.property⟩
  let q₀ : Dart W := (f p.src,i)
  have nxt (q : Dart W) : ∃ r : Dart W, a.arc r p.val ∧
      (a.arc q p.val → (H.mate q).1 ∉ Set.range f → r.1 = (H.mate q).1) := by
    by_cases h : a.arc q p.val ∧ (H.mate q).1 ∉ Set.range f
    · obtain ⟨j,hj⟩ := a.turn h.2 (a.reverse h.1)
      rw [G.flip_flip] at hj
      exact ⟨_,hj,fun _ _ => rfl⟩
    · exact ⟨_,hi,fun hq hq' => (h ⟨hq,hq'⟩).elim⟩
  choose step hs chain using nxt
  let run (n : ℕ) := step^[n] q₀
  have ar (n : ℕ) : a.arc (run n) p.val := by
    cases n with
    | zero => exact hi
    | succ n => simp only [run,Function.iterate_succ_apply']; apply hs
  let endAt (n : ℕ) := (H.mate (run n)).1 ∈ Set.range f
  have forward (n : ℕ) (hn : ¬ endAt n) : (run (n+1)).1 = (H.mate (run n)).1 := by
    unfold run
    rw [Function.iterate_succ_apply']
    exact chain _ (ar n) hn
  have distinct_run (n m : ℕ) (hn : ∀ k < n, ¬ endAt k) (hm : ∀ k < m, ¬ endAt k)
      (e : (run n).1 = (run m).1) : n = m := by
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => rfl
      | succ m =>
        exact (hm m (Nat.lt_succ_self _) ⟨p.src,e.trans (forward m (hm m (Nat.lt_succ_self _)))⟩).elim
    | succ n ih =>
      have an := forward n (hn n (Nat.lt_succ_self _))
      cases m with
      | zero => exact (hn n (Nat.lt_succ_self _) ⟨p.src,e.symm.trans an⟩).elim
      | succ m =>
        have am := forward m (hm m (Nat.lt_succ_self _))
        have z := a.same (a.reverse (ar n)) (a.reverse (ar m)) (an.symm.trans (e.trans am))
        exact congrArg Nat.succ (ih m (fun k hk => hn k (Nat.lt_succ_of_lt hk))
          (fun k hk => hm k (Nat.lt_succ_of_lt hk)) (congrArg Prod.fst (H.flip.injective z)))
  have ends : ∃ n, endAt n := by
    by_contra bad
    have hin : Function.Injective (fun n => (run n).1) :=
      fun n m e => distinct_run n m (fun k _ h => bad ⟨k,h⟩) (fun k _ h => bad ⟨k,h⟩) e
    letI := Finite.of_injective _ hin
    exact not_finite ℕ
  let d := Nat.find ends
  have minimal (n : ℕ) (hn : n < d) : ¬ endAt n := Nat.find_min ends hn
  refine ⟨{
    d := d
    edge := run
    used := fun n _ => (a.used (ar n)).1
    start := rfl
    stop := a.arrive (a.reverse (ar d)) (Nat.find_spec ends)
    chain := fun n hn => (forward n (minimal n hn)).symm
    away := ?_
    nodup := fun n m hn hm => distinct_run n m
      (fun k hk => minimal k (hk.trans_le hn)) (fun k hk => minimal k (hk.trans_le hm))
  },?_⟩
  · rintro (_|n) hn h
    · exact (lt_irrefl _ h).elim
    rw [forward _ (minimal n hn)]
    exact minimal _ hn
  · rintro _ ⟨n,_,rfl⟩
    exact ar n

end Routing

namespace Routing
variable (a : Routing G H f) (path : ∀ p : Dir G, Segment H f p.src p.rev.src)
    (ar : ∀ p q, (path p).Each q → a.arc q p.val)
include ar

theorem reversed (p : Dir G) (i : ℕ) (hi : i ≤ (path p).d) :
    (path p.rev).Each (H.mate ((path p).edge i)) := by
  have here := a.reverse (ar p _ ⟨i,hi,rfl⟩)
  by_cases last : i = (path p).d
  · subst i
    have first := ar p.rev _ ⟨0,Nat.zero_le _,rfl⟩
    exact ⟨0,Nat.zero_le _,a.same first here ((path p.rev).start.trans (path p).stop.symm)⟩
  have before := lt_of_le_of_ne hi last
  obtain ⟨j,hj,eq⟩ := reversed p (i+1) before
  have ne : j ≠ (path p.rev).d := by
    rintro rfl
    have hh := (path p.rev).stop
    rw [eq,H.flip_flip] at hh
    exact (path p).away _ before (Nat.succ_pos _) ⟨_,hh.symm⟩
  have hj' := lt_of_le_of_ne hj ne
  have he := (path p.rev).chain _ hj'
  rw [eq,H.flip_flip] at he
  exact ⟨j+1,hj',a.same (ar p.rev _ ⟨_,hj',rfl⟩) here
    (he.symm.trans ((path p).chain i before).symm)⟩
termination_by (path p).d - i

end Routing

theorem top_iff_subdivision [Finite W] :
    G.Top H ↔ ∃ f, Nonempty (Subdivision G H f) := by
  constructor
  · rintro ⟨f,⟨a⟩⟩
    choose path ar using a.trace
    refine ⟨f,⟨{
      inj := a.inj
      path := path
      reverse := ?_
      edge_disjoint := ?_
      vertex_disjoint := ?_
    }⟩⟩
    · rintro p q ⟨i,hi,rfl⟩
      exact a.reversed path ar p i hi
    · intro p r q h k
      exact Subtype.ext (a.unique (ar p q h) (ar r q k))
    · intro p r q s h k e hw
      exact (a.vertex (ar p q h) (ar r s k) e hw).imp Subtype.ext Subtype.ext
  · rintro ⟨f,⟨s⟩⟩
    exact ⟨f,⟨s.routing⟩⟩

#print axioms top_iff_subdivision

end SCG.Graph
