import GM.ChargedWindow
import SCGClassify

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

variable {b0 : Charge}

theorem Paid.product (a : Paid b0 D R) (b : Paid b0 E S) : Paid b0 (D.pair E) (both R S) := by
  obtain ⟨n,⟨g⟩,⟨f⟩⟩ := a.pair b
  apply (rectangles g f (limit_large b0 n)).paid a.vis
  intro s
  refine ⟨[(g.stage s [],f.stage s [])],?_,?_⟩
  · intro p m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨g.allows (Live.nil _),f.allows (Live.nil _)⟩
  intro s' e x h
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change Fresh R [] x.1 ∧ Fresh S [] x.2
  simp [Fresh]

def chargedDiscrete (b0 : Charge) (D : Family P A) (R : A → A → Prop) (h : ∀ x, R x x) : Cover D R (limit b0 0) where
  Item := ULift A
  valid _ _ := True
  accepts i x := x = i.down
  key _ := 0
  bound _ := Ω_pos _
  ctrl _ := Hull.zero
  grow _ _ := trivial
  split := by
    rintro _ i _ _ _ rfl
    refine ⟨[],by simp,?_⟩
    rintro _ _ _ _ rfl k
    exact (k (h _)).elim

theorem Paid.finite [Finite A] (v : Visible b0 P) (D : Family P A) (R : A → A → Prop) (h : ∀ x, R x x) :
    Paid b0 D R := by
  classical
  let _ := Fintype.ofFinite A
  apply (chargedDiscrete b0 D R h).paid v
  intro s
  refine ⟨(Finset.univ : Finset (ULift.{1} A)).toList,fun _ _ => trivial,?_⟩
  intro _ _ x _
  exact ⟨ULift.up x,Finset.mem_toList.mpr (Finset.mem_univ (ULift.up x)),rfl⟩

variable {I M : Type} {C : I → Type} {U : ∀ i, Family P (C i)} {T : ∀ i, C i → C i → Prop}

theorem Paid.sigma [Finite I] (v : Visible b0 P) (a : ∀ i, Paid b0 (U i) (T i)) :
    Paid b0 (union U) (samePart T) := by
  let _ := Fintype.ofFinite I
  choose n h using fun i => (a i).cost
  let m := Finset.univ.sup n
  let g := fun i => Classical.choice (Ranked.mono (h i)
    (limit_mono (show n i ≤ m from Finset.le_sup (f := n) (Finset.mem_univ i))))
  apply (blocks g).paid v
  intro s
  let r := fun i => (⟨i,(g i).stage s []⟩ : Σ i, Stage (C i))
  refine ⟨Finset.univ.toList.map r,?_,?_⟩
  · intro p k
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp k
    exact (g i).allows (Live.nil _)
  rintro _ _ ⟨i,x⟩ _
  exact ⟨r i,List.mem_map.mpr ⟨i,by simp,rfl⟩,x,rfl,by change Fresh (T i) [] x; simp [Fresh]⟩

theorem Paid.sum (a : Paid b0 D R) (b : Paid b0 E S) : Paid b0 (D.sum E) (either R S) := by
  have c : ∀ i, Paid b0 (Binary.fam D E i) (Binary.rel R S i) := by
    rintro (_|_)
    · exact a
    exact b
  exact (Paid.sigma a.vis c).rename (f := Binary.join) (by rintro _ (_|_) e <;> exact e)
    (fun _ x y _ _ => Binary.reflect x y)

/-- Two overlapping subfamilies. The memberships must be chosen consistently
for each element, independently of the changing menu. -/
theorem Paid.split {U V : Family P A} (h : Paid b0 U R) (k : Paid b0 V R)
    (p : A → Prop)
    (a : ∀ s x, D.on s x → p x → U.on s x)
    (b : ∀ s x, D.on s x → ¬p x → V.on s x) : Paid b0 D R := by
  apply (h.sum k).rename (f := fun x => if p x then Sum.inl x else Sum.inr x)
  · intro s x d
    split
    · exact a s x d ‹_›
    exact b s x d ‹_›
  · intro s x y _ _ e
    split at e <;> split at e <;> cases e <;> assumption

theorem Paid.words (h : Paid b0 D R) : Paid b0 D.words (Subword R) := by
  apply (tails D R).under h.vis
  intro Q f Y _ k
  have u := (Paid.finite (h.vis.pull f) (allOf Q Unit) Eq (fun _ => rfl)).sum
    ((h.pull f).product (k.paid (h.vis.pull f)))
  apply u.rename (f := headTail)
  · rintro s (_|⟨x,l⟩) e
    · exact trivial
    exact ⟨e.1 _ (List.mem_cons_self ..),e.2 _ ⟨x,rfl⟩⟩
  rintro s (_|⟨x,l⟩) (_|⟨y,m⟩) _ _ e
  · exact .nil _
  · exact .nil _
  · cases e
  cases e with | right a => exact .cons a.1 a.2

theorem Paid.bag (k : Paid b0 E S) (I : A → Type) [∀ x, Fintype (I x)]
    (label : ∀ x, I x → B)
    (on : ∀ s x, D.on s x → ∀ i, E.on s (label x i))
    (refl : ∀ s x y, D.on s x → D.on s y → ∀ f : I x → I y, Function.Injective f →
      (∀ i, S (label x i) (label y (f i))) → R x y) : Paid b0 D R := by
  refine k.words.rename (f := fun x => pack (label x)) ?_ ?_
  · intro s x h y m
    obtain ⟨i,rfl⟩ := pack_mem m
    exact on _ _ h i
  intro s x y a b h
  obtain ⟨f,u,p⟩ := pack_match h
  exact refl _ _ _ a b f u p

theorem Paid.casesOnClass [Finite I] (v : Visible b0 P) (f : A → I)
    (h : ∀ i, Paid b0 (D.cut (fun x => f x = i)) (onCut R (fun x => f x = i))) :
    Paid b0 D R := by
  let C i := {x : A // f x = i}
  let g : A → Σ i, C i := fun x => ⟨f x,x,rfl⟩
  have proj : ∀ x y : (Σ i, C i), samePart (fun i => onCut R (fun z => f z = i)) x y →
      R x.2.val y.2.val := by
    rintro _ _ ⟨e⟩
    exact e
  exact (Paid.sigma v h).rename (f := g) (fun _ _ h => h)
    (fun _ _ _ _ _ h => proj _ _ h)

theorem Paid.casesOf (p : A → Prop)
    (h : Paid b0 (D.cut p) (onCut R p))
    (k : Paid b0 (D.cut (fun x => ¬p x)) (onCut R (fun x => ¬p x))) : Paid b0 D R := by
  let f : A → (Subtype p ⊕ {x : A // ¬p x}) :=
    fun x => if a : p x then .inl ⟨x,a⟩ else .inr ⟨x,a⟩
  apply (h.sum k).rename (f := f)
  · intro s x d
    dsimp only [f]
    split <;> exact d
  intro s x y _ _ e
  dsimp only [f] at e
  split at e <;> split at e <;> cases e <;> assumption

theorem Paid.tagged [Finite I] [Finite M] (h : Paid b0 E S)
    (tag : A → M) (leg : A → I → B)
    (mem : ∀ s x, D.on s x → ∀ i, E.on s (leg x i))
    (reflect : ∀ s x y, D.on s x → D.on s y → tag x = tag y →
      (∀ i, S (leg x i) (leg y i)) → R x y) : Paid b0 D R := by
  let _ := Fintype.ofFinite I
  let F : Family P (I × B) := (allOf P I).pair E
  have k : Paid b0 F (both Eq S) := (Paid.finite h.vis _ Eq (fun _ => rfl)).product h
  let U : Family P (I → B) := ⟨fun s a => ∀ i, E.on s (a i),fun e h i => E.grow e (h i)⟩
  have t : Paid b0 U (fun a b => ∀ i, S (a i) (b i)) := by
    refine k.bag (fun _ => I) (fun a i => (i,a i)) (fun _ _ h i => ⟨trivial,h i⟩) ?_
    intro s a b _ _ f _ r i
    obtain ⟨d,g⟩ := r i
    change S (a i) (b (f i)) at g
    rw [← (show i = f i from d)] at g
    exact g
  exact ((Paid.finite h.vis (allOf P M) Eq (fun _ => rfl)).product t).rename
    (f := fun x => (tag x,leg x)) (fun s x a => ⟨trivial,mem s x a⟩)
    (fun s x y a b d => reflect s x y a b d.1 d.2)

theorem Paid.merge {Y Z : Family P A} (p : A → Prop) (h : Paid b0 Y R) (k : Paid b0 Z R) :
    Paid b0 (Family.merge p Y Z) R :=
  Paid.split h k p (fun _ _ e => e.1) (fun _ _ e => e.2)

theorem Paid.vacuous (v : Visible b0 P) (R : A → A → Prop) (h : ∀ s x, ¬D.on s x) : Paid b0 D R :=
  (Paid.finite v (allOf P Unit) Eq (fun _ => rfl)).rename (f := fun _ => ())
    (fun _ _ _ => trivial) (fun _ _ _ e => (h _ _ e).elim)

#print axioms Paid.tagged

end
end SCG.Upper
