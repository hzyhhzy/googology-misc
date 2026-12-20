import BMAlign
/-!
A rebase replaces a background (the first t positions) by a larger
one (the first a positions). Edges in the background may be lengthened
into paths. The suffix is retargeted exactly.
-/
namespace BM.Table
set_option autoImplicit false
variable {h i j k l a b c p q v x y t r s z u d m : Nat} {P Q U V X Y : Table h}
  {f g F : Nat → Nat}

structure Rebase (P Q : Table h) (t a : Nat) (f : Nat → Nat) : Prop extends Emb P Q f where
  source : t ≤ P.n
  front : f t ≤ a
  length : Q.n+t = P.n+a
  place : ∀ {i}, t < i → i ≤ P.n → f i = a+(i-t)
  exact : ∀ {i}, t < i → i ≤ P.n → ∀ r, 0 < r → Q.p (f i) r = f (P.p i r)

namespace Rebase

theorem target (e : Rebase P Q t a f) : a ≤ Q.n := by
  have := e.source
  have := e.length
  omega

theorem le (e : Rebase P Q t a f) : t ≤ a := Nat.le_trans (e.tall e.source) e.front

theorem old (e : Rebase P Q t a f) (hi : i ≤ t) : f i ≤ a :=
  Nat.le_trans (e.weak hi e.source) e.front

theorem background (e : Rebase P Q t a f) : Emb (P.take t) (Q.take a) f := by
  apply (e.pre (P.take_pre t)).cut (Q.take_pre a)
  rw [take_n,take_n,Nat.min_eq_left e.source,Nat.min_eq_left e.target]
  exact e.front

theorem index (e : Rebase P Q t a f) (hu : 0 < u) (hv : t+u ≤ P.n) :
    f (t+u) = a+u := by rw [e.place (by omega) hv];omega

theorem row (e : Rebase P Q t a f) (hu : 0 < u) (hv : t+u ≤ P.n) (hr : 0 < r) :
    Q.p (a+u) r = f (P.p (t+u) r) := by
  rw [← e.index hu hv,e.exact (by omega) hv r hr]

theorem last (e : Rebase P Q t a f) (nt : t < P.n) : f P.n = Q.n := by
  rw [e.place nt (Nat.le_refl _)]
  have := e.length
  omega

theorem last_p (e : Rebase P Q t a f) (nt : t < P.n) (hr : 0 < r) :
    Q.p Q.n r = f (P.p P.n r) := by rw [← e.last nt,e.exact nt (Nat.le_refl _) r hr]

theorem top_eq (e : Rebase P Q t a f) (nt : t < P.n) : Q.top = P.top := by
  apply Q.control_unique
  · by_cases hl : P.Live
    · exact .inr (by rw [e.last_p nt hl,←hl.root_eq]
                     exact Nat.ne_of_gt (e.pos hl.pos (Nat.le_of_lt hl.lt)))
    exact .inl (by unfold Live at hl;omega)
  intro r hr
  rw [e.last_p nt (by omega : 0 < r),top_zero hr,e.zero]

theorem root_eq (e : Rebase P Q t a f) (nt : t < P.n) (hl : P.Live) :
    f P.root = Q.root := by
  rw [hl.root_eq,(e.live hl (e.last nt)).root_eq,e.top_eq nt,e.last_p nt hl]

theorem id (P : Table h) (ht : t ≤ P.n) : Rebase P P t t _root_.id :=
  ⟨Emb.id P,ht,Nat.le_refl _,rfl,fun hi _ => (Nat.add_sub_of_le (Nat.le_of_lt hi)).symm,
    fun _ _ _ _ => rfl⟩

theorem comp (e : Rebase P Q t a f) (l : Rebase Q U a b g) : Rebase P U t b (g ∘ f) := by
  have h := e.length
  refine ⟨e.toEmb.comp l.toEmb,e.source,l.old e.front,by have := l.length;omega,?_,?_⟩
  · intro i hi hu
    have eq := e.place hi hu
    rw [Function.comp_apply,l.place (by omega) (e.size hu)]
    omega
  intro i hi hu r hr
  have eq := e.place hi hu
  rw [Function.comp_apply,l.exact (by omega) (e.size hu) _ hr,e.exact hi hu _ hr]
  rfl

theorem slide (e : Rebase P Q t a f) (s : Slide Q U u d m) (hu : u ≤ a) :
    Rebase P U t (a+d) (move u d ∘ f) := by
  have hb := e.front
  have hw := e.length
  refine ⟨e.toEmb.comp s.emb,e.source,?_,by rw [s.len];omega,?_,?_⟩
  · exact Nat.le_trans (move_high _ _ _) (by omega)
  · intro i hi hi'
    rw [Function.comp_apply,e.place hi hi',move_ge (by omega)]
    omega
  intro i hi hi' r hr
  have := e.place hi hi'
  rw [Function.comp_apply,move_ge (by omega : u ≤ f i),
    s.copy (by omega : u < f i) (e.size hi'),e.exact hi hi' _ hr]
  rfl

theorem cut (e : Rebase P Q t a f) (ht : t+v ≤ P.n) :
    Rebase (P.take (t+v)) (Q.take (a+v)) t a f := by
  have := e.length
  have eq : (P.take (t+v)).n = t+v := Nat.min_eq_left ht
  have eq' : (Q.take (a+v)).n = a+v := Nat.min_eq_left (by omega)
  refine ⟨(e.pre (P.take_pre _)).cut (Q.take_pre _) ?_,by rw [eq];omega,e.front,
    by rw [eq,eq'];omega,?_,?_⟩
  · rw [eq,eq']
    by_cases h0 : v=0
    · simpa [h0] using e.front
    rw [e.index (by omega) ht]
    exact Nat.le_refl _
  · intro i hi hi'
    rw [eq] at hi'
    exact e.place hi (by omega)
  intro i hi hi' r hr
  rw [eq] at hi'
  have := e.place hi (by omega)
  rw [P.take_p hi',Q.take_p (by omega : f i ≤ a+v),e.exact hi (by omega) _ hr]

theorem marked (e : Rebase P Q t a f) (hp : P.Marked) (ha : (Q.take a).Marked) :
    Q.Marked := by
  intro i hi r
  by_cases hi0 : i ≤ a
  · rw [←Q.take_p hi0,←Q.take_p hi0]
    exact (ha i (by rw [take_n];omega) r).pre (Q.take_pre _)
      (by rw [take_n];have := (Q.take a).le i r;omega)
  by_cases hr0 : r = 0
  · subst r
    apply Chain.base
    rw [Q.base]
    exact Nat.le_sub_one_of_lt (Q.lt (by omega) _)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
  have h := e.length
  have hu : 0 < v := by omega
  have hv : t+v ≤ P.n := by omega
  rw [e.row hu hv (by omega : 0 < r),e.row hu hv (by omega : 0 < r+1)]
  exact e.path (Nat.le_trans (P.le _ _) hv) (hp _ hv _)

end Rebase
end BM.Table
