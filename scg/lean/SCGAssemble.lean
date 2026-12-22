import SCGSplice

namespace SCG.Graph
noncomputable section
open scoped Classical
variable {I J V W : Type} {X : I → Type} {Y : J → Type} {G : Graph V} {H : Graph W}
  {K : ∀ i : I, Graph (X i)} {L : ∀ j : J, Graph (Y j)}

def Torso.pullback {R : Type} {M : Graph R} {π : W → V} {σ : V → R}
    (t : Torso G M σ) (e : Torso.Expansion H G π) : Torso H M (σ ∘ π) where
  wire q p := ∃ r, e.put r = q ∧ t.wire r p
  out := by
    rintro _ p ⟨r,rfl,k⟩
    simpa only [Out,mem_fiber,Function.comp_apply,e.flip,e.start] using t.out k
  used := by rintro _ _ ⟨_,_,h⟩; exact t.used h
  same := by
    rintro _ _ _ ⟨r,rfl,h⟩ ⟨s,z,k⟩
    obtain rfl := e.inj z
    exact t.same h k
  unique := by
    rintro _ _ _ ⟨r,rfl,h⟩ ⟨s,rfl,k⟩
    exact congrArg _ (t.unique h k)
  cover := by
    intro x q h
    have d : π (H.mate q).1 ≠ π q.1 := fun z => h.2 ((congrArg σ z).trans h.1)
    obtain ⟨r,rfl⟩ := e.cover q d
    have u : G.Out (fiber σ x) r := by
      simpa only [Out,mem_fiber,Function.comp_apply,e.flip,e.start] using h
    obtain ⟨i,k⟩ := t.cover u
    exact ⟨i,r,rfl,k⟩
  reverse := by rintro _ _ ⟨r,rfl,k⟩; exact ⟨_,(e.flip _).symm,t.reverse k⟩

namespace Atlas
variable {d : Atlas G K} {i : I} {x : X i} {v : V}

def Owns (d : Atlas G K) (i : I) (v : V) : Prop := d.site i v ∈ d.Core i

theorem Owns.only (u : d.Owns i v) (z : V) : d.site i z = d.site i v ↔ z = v :=
  ⟨fun h => u h rfl, fun h => h ▸ rfl⟩

theorem Towards.noncore {j : I} (h : d.Towards i j x) : x ∉ d.Core i := by
  obtain ⟨y,u⟩ := h
  obtain ⟨w,l,_⟩ := d.third j y y
  obtain ⟨v,k,ne⟩ := d.third j y (d.site j w)
  exact fun hc => ne (congrArg (d.site j)
    (hc ((u v).resolve_right k) ((u w).resolve_right l)))

theorem Owns.unique {j : I} (u : d.Owns i v) (w : d.Owns j v) : i = j := by
  by_contra ne
  obtain ⟨x,y,r⟩ := d.apart i j ne
  rcases r v with a|a
  · have m : d.Towards i j x := ⟨y,r⟩
    exact m.noncore (a ▸ (show d.site i v ∈ d.Core i from u))
  have m : d.Towards j i y := ⟨x,fun z => (r z).symm⟩
  exact m.noncore (a ▸ (show d.site j v ∈ d.Core j from w))

def single (G : Graph V) (h : G.Full) (r : ∀ v w : V, ∃ u, u ≠ v ∧ u ≠ w) :
    Atlas G (fun _ : Unit => G) where
  origin := ()
  site _ := id
  part _ := Torso.Expansion.torso {
    put := id
    inj := Function.injective_id
    start := fun _ => rfl
    flip := fun _ => rfl
    cover := fun q _ => ⟨q,rfl⟩
  } h
  third _ := r
  edge _ _ n := (n fun _ u _ w => u.trans w.symm).elim
  apart := fun _ _ k => (k rfl).elim

end Atlas

namespace Splice
abbrev Both (X : I → Type) (Y : J → Type) : I ⊕ J → Type := Sum.elim X Y
def pieces (K : ∀ i : I, Graph (X i)) (L : ∀ j : J, Graph (Y j)) :
    ∀ z, Graph (Both X Y z)
  | Sum.inl i => K i
  | Sum.inr j => L j

variable {v : V} {w : W} {d : Atlas G K} {e : Atlas H L} {i : I} {j : J}

def sites (v : V) (w : W) (d : Atlas G K) (e : Atlas H L) :
    ∀ z, Space v w → Both X Y z
  | .inl i => d.site i ∘ left v w
  | .inr j => e.site j ∘ right v w

theorem collapse (u : d.Owns i v) (a : e.Owns j w) (z : Space v w) :
    d.site i (left v w z) = d.site i v ↔ e.site j (right v w z) ≠ e.site j w := by
  rw [u.only, ne_eq, a.only]
  exact sides v w z

theorem special {U : Type} (α : U → V) (v : V)
    (uni : ∀ {a b}, α a ≠ v → α b = α a → b = a) (x : X i)
    (small : x ∈ d.Core i) (k : d.site i v ≠ x) :
    (fiber (d.site i ∘ α) x).Subsingleton := by
  intro a ha b hb
  exact uni (a := b) (fun h => k ((congrArg (d.site i) h.symm).trans hb)) (small ha hb)

def assemble (g : G.Full) (h : H.Full) (u : d.Owns i v) (a : e.Owns j w) :
    Atlas (graph v w g h) (pieces K L) where
  origin := Sum.inl d.origin
  site := sites v w d e
  part := by
    rintro (k|k)
    · exact (d.part k).pullback (expandL v w g h)
    · exact (e.part k).pullback (expandR v w g h)
  third := by
    rintro (k|k) x y
    · obtain ⟨z,r⟩ := d.third k x y
      obtain ⟨p,rfl⟩ := ontoL v w h z
      exact ⟨p,r⟩
    · obtain ⟨z,r⟩ := e.third k x y
      obtain ⟨p,rfl⟩ := ontoR v w g z
      exact ⟨p,r⟩
  edge := by
    rintro (k|k) x bad
    · by_cases small : x ∈ d.Core k
      · have eq : d.site k v = x := by
          by_contra ne
          exact bad (special (d := d) (i := k) (left v w) v (@onlyL _ _ v w) x small ne)
        subst x
        obtain rfl := u.unique (show d.Owns k v from small)
        exact ⟨Sum.inr j,e.site j w,collapse u a⟩
      obtain ⟨b,y,f⟩ := d.edge k x small
      exact ⟨Sum.inl b,y,fun z => f (left v w z)⟩
    · by_cases small : x ∈ e.Core k
      · have eq : e.site k w = x := by
          by_contra ne
          exact bad (special (d := e) (i := k) (right v w) w (@onlyR _ _ v w) x small ne)
        subst x
        obtain rfl := a.unique (show e.Owns k w from small)
        refine ⟨Sum.inl i,d.site i v,?_⟩
        intro z
        change e.site j (right v w z) = e.site j w ↔ ¬ d.site i (left v w z) = d.site i v
        rw [collapse u a z, ne_eq,not_not]
      obtain ⟨b,y,f⟩ := e.edge k x small
      exact ⟨Sum.inr b,y,fun z => f (right v w z)⟩
  apart := by
    rintro (l|l) (r|r) ne
    · obtain ⟨x,y,f⟩ := d.apart l r (fun k => ne (congrArg Sum.inl k))
      exact ⟨x,y,fun z => f (left v w z)⟩
    · exact ⟨d.site l v,e.site r w,fun z => by
        cases z with
        | inl => exact .inr rfl
        | inr => exact .inl rfl⟩
    · exact ⟨e.site l w,d.site r v,fun z => by
        cases z with
        | inl => exact .inl rfl
        | inr => exact .inr rfl⟩
    · obtain ⟨x,y,f⟩ := e.apart l r (fun k => ne (congrArg Sum.inr k))
      exact ⟨x,y,fun z => f (right v w z)⟩

end Splice
end
end SCG.Graph
