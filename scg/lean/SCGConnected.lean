import SCGRings

namespace SCG
noncomputable section
open scoped Classical
variable {V W I J : Type} {R : V → V → Prop} {S : W → W → Prop}
  {s t u : Set V} {x y z : V}
def Close (R : V → V → Prop) (x y : V) : Prop := x = y ∨ R x y

def Touches (R : V → V → Prop) (s t : Set V) : Prop :=
  ∃ x ∈ s, ∃ y ∈ t, Close R x y

theorem Close.symm (h : Close R x y) (r : ∀ x y, R x y → R y x) : Close R y x :=
  h.imp Eq.symm (r _ _)

theorem Touches.symm (h : Touches R s t) (r : ∀ x y, R x y → R y x) : Touches R t s := by
  obtain ⟨x,hx,y,hy,k⟩ := h
  exact ⟨_,hy,_,hx,k.symm r⟩

theorem Touches.mono {s' t' : Set V} (h : Touches R s t) (p : s ⊆ s') (q : t ⊆ t') :
    Touches R s' t' := by
  obtain ⟨x,hx,y,hy,k⟩ := h
  exact ⟨_,p hx,_,q hy,k⟩

theorem Touches.meet (a : x ∈ s) (b : x ∈ t) : Touches R s t :=
  ⟨x,a,x,b,Or.inl rfl⟩

/-- Connectedness expressed by propagation of arbitrary predicates. -/
structure Joined (R : V → V → Prop) (s : Set V) : Prop where
  some : s.Nonempty
  go : ∀ P : V → Prop, (∀ x ∈ s, ∀ y ∈ s, R x y → P x → P y) →
    ∀ x ∈ s, P x → ∀ y ∈ s, P y

namespace Joined

theorem single (x : V) : Joined R {x} :=
  ⟨⟨x,rfl⟩,by
    intro P _ y ey h z ez
    exact ((show y = x from ey).trans (show z = x from ez).symm) ▸ h⟩

theorem across (h : Joined R s) {P : V → Prop} (a : x ∈ s) (b : y ∈ s)
    (u : P x) (v : ¬P y) : ∃ i ∈ s, ∃ j ∈ s, R i j ∧ P i ∧ ¬P j := by
  by_contra! no
  exact v (h.go P no x a u y b)

theorem mono {Q : V → V → Prop} (h : Joined R s)
    (f : ∀ x ∈ s, ∀ y ∈ s, R x y → Close Q x y) : Joined Q s := by
  refine ⟨h.some,?_⟩
  intro P k
  apply h.go
  intro i a j b r m
  rcases f _ a _ b r with rfl|v
  · exact m
  exact k _ a _ b v m

theorem image (h : Joined R s) (f : V → W)
    (k : ∀ x ∈ s, ∀ y ∈ s, R x y → Close S (f x) (f y)) : Joined S (f '' s) := by
  refine ⟨h.some.image _,?_⟩
  rintro P step _ ⟨a,ha,rfl⟩ u _ ⟨b,hb,rfl⟩
  refine h.go (P ∘ f) ?_ a ha u b hb
  intro i m j n e p
  rcases k i m j n e with eq|v
  · change P (f j)
    exact eq ▸ (show P (f i) from p)
  exact step _ ⟨i,m,rfl⟩ _ ⟨j,n,rfl⟩ v p

def region (U : V → Set W) (s : Set V) : Set W := {w | ∃ x ∈ s, w ∈ U x}

theorem combine (h : Joined R s) {U : V → Set W}
    (k : ∀ x ∈ s, Joined S (U x))
    (f : ∀ x ∈ s, ∀ y ∈ s, R x y → Touches S (U x) (U y)) :
    Joined S (region U s) := by
  obtain ⟨v,hv⟩ := h.some
  obtain ⟨a,ha⟩ := (k v hv).some
  refine ⟨⟨a,v,hv,ha⟩,?_⟩
  rintro P step w ⟨i,hi,hw⟩ pw z ⟨j,hj,hz⟩
  let Q := fun i => ∀ w ∈ U i, P w
  have prop (i : V) (l : i ∈ s) (t : W) (ht : t ∈ U i) (p : P t) : Q i :=
    (k i l).go P (fun _ m _ n => step _ ⟨_,l,m⟩ _ ⟨_,l,n⟩) t ht p
  refine h.go Q ?_ i hi (prop i hi w hw pw) j hj z hz
  intro x m y n g q
  obtain ⟨u,r,t,s,e⟩ := f x m y n g
  apply prop y n t s
  rcases e with rfl|e
  · exact q _ r
  exact step _ ⟨_,m,r⟩ _ ⟨_,n,s⟩ e (q _ r)

theorem touch_region {U : V → Set W} (g : Touches R s t) (n : ∀ x, (U x).Nonempty)
    (f : ∀ x y, R x y → Touches S (U x) (U y)) :
    Touches S (region U s) (region U t) := by
  obtain ⟨x,hx,y,hy,e⟩ := g
  rcases e with rfl|e
  · obtain ⟨w,h⟩ := n x
    exact Touches.meet (x := w) ⟨_,hx,h⟩ ⟨_,hy,h⟩
  obtain ⟨a,ha,b,hb,k⟩ := f x y e
  exact ⟨_,⟨_,hx,ha⟩,_,⟨_,hy,hb⟩,k⟩

end Joined

structure Minor (R : V → V → Prop) (S : W → W → Prop) where
  part : V → Set W
  connected : ∀ i, Joined S (part i)
  apart : ∀ {i j w}, w ∈ part i → w ∈ part j → i = j
  edge : ∀ i j, R i j → Touches S (part i) (part j)

theorem Minor.edge_of_ne (m : Minor R S) (r : R x y) (d : x ≠ y) :
    ∃ i ∈ m.part x, ∃ j ∈ m.part y, S i j := by
  obtain ⟨i,a,j,b,e⟩ := m.edge _ _ r
  rcases e with rfl|e
  · exact (d (m.apart a b)).elim
  exact ⟨_,a,_,b,e⟩

def Minor.comp {Z : Type} {T : Z → Z → Prop} (m : Minor R S) (n : Minor S T) :
    Minor R T where
  part v := Joined.region n.part (m.part v)
  connected v := (m.connected v).combine (fun i _ => n.connected i) (fun i _ j _ => n.edge i j)
  apart := by
    rintro v w z ⟨i,h,k⟩ ⟨j,l,o⟩
    obtain rfl := n.apart k o
    exact m.apart h l
  edge i j h := Joined.touch_region (m.edge i j h) (fun i => (n.connected i).some) n.edge

structure Bramble (R : V → V → Prop) (U : I → Set V) : Prop where
  conn : ∀ i, Joined R (U i)
  pair : ∀ i j, Touches R (U i) (U j)

theorem Bramble.push {U : I → Set V} (b : Bramble R U) (g : V → Set W)
    (c : ∀ x, Joined S (g x)) (e : ∀ x y, R x y → Touches S (g x) (g y)) :
    Bramble S (fun i => Joined.region g (U i)) :=
  ⟨fun i => (b.conn i).combine (fun x _ => c x) (fun x _ y _ => e x y),
    fun i j => Joined.touch_region (b.pair i j) (fun x => (c x).some) e⟩

#print axioms Minor.comp
#print axioms Bramble.push

end
end SCG
