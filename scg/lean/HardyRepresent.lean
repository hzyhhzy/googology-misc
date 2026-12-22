import HardySized
import SCGEncoding

namespace SCG.Hardy
open scoped Classical
noncomputable section

open Upper Buchholz
variable {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {j k n d e : ℕ} {l m : List A} {x y z : A}
  {a b t u γ δ : O} {P : Frame j} {Q : Frame k}
  {D : Family P A} {E : Family P B} {s s' s'' : P.Pt}
variable {M : P.Pt → ℕ} {f : A → ℕ}

variable {g : B → ℕ} {N : Q.Pt → ℕ}

theorem Sized.pull {s : Q.Pt} {a : O} {d : ℕ} {l : List A} (q : Base P Q)
    (r : ∀ t, M (q.atP t) ≤ N t)
    (h : Sized D R γ M f (q.atP s) l a d) :
    Sized (D.pull q) R γ N f s l a d := by
  refine Sized.mk (h.name.mono le_rfl (q.names _)) h.size ?_
  intro t x p v fresh
  obtain ⟨b,u,j⟩ := h.step (q.mono p) v fresh
  exact ⟨b,u,(pull q r j).more (Nat.add_le_add_right (max_le_max le_rfl (r _)) _)⟩
termination_by a

theorem Priced.pull (h : Priced D R γ M d f) (q : Base P Q) (r : ∀ t, M (q.atP t) ≤ N t) :
    Priced (D.pull q) R γ N d f := by
  intro s
  obtain ⟨a,v,w⟩ := h (q.atP s)
  have l : a < κo (k+1) := by
    rcases q.le.eq_or_lt with e|e
    · exact v.trans_eq (congrArg (fun i => κo (i+1)) e)
    exact v.trans (level_lt (Nat.succ_lt_succ e))
  exact ⟨a,l,(w.pull q r).more (Nat.add_le_add_right (r _) _)⟩

theorem Sized.encode {s : P.Pt} {l : List A} {v : List B} {a : O} {d : ℕ}
    (e : Encoding D R E S)
    (get : ∀ s x, D.on s x → ∃ b, E.on s b ∧ e.rep s x b ∧ g b ≤ f x)
    (h : Sized E S γ M g s v a d)
    (prev : ∀ ⦃s' x b⦄, P.ext s s' → Fresh R l x → e.rep s' x b → Fresh S v b) :
    Sized D R γ M f s l a d := by
  refine Sized.mk h.name h.size ?_
  intro s' x p dx fresh
  obtain ⟨b,u,w,c⟩ := get s' x dx
  obtain ⟨b',t,z⟩ := h.step p u (prev p fresh w)
  refine ⟨b',t,(encode e get z ?_).more (Nat.add_le_add_left c _)⟩
  intro t y b' q v r
  have n : Fresh R l y := fun z i => v z (List.mem_cons_of_mem _ i)
  exact (prev (P.trans p q) n r).cons (fun m =>
    v x (List.mem_cons_self ..) (e.reflect (e.grow q w) r m))
termination_by a

theorem Priced.encode (h : Priced E S γ M d g) (e : Encoding D R E S)
    (get : ∀ s x, D.on s x → ∃ b, E.on s b ∧ e.rep s x b ∧ g b ≤ f x) :
    Priced D R γ M d f := by
  intro s
  obtain ⟨a,u,w⟩ := h s
  exact ⟨a,u,w.encode e get (by intro _ _ _ _ _ _ _ l; cases l)⟩

theorem Priced.represent (h : Priced E S γ M d g) (p : A → B → Prop)
    (get : ∀ s x, D.on s x → ∃ b, E.on s b ∧ p x b ∧ g b ≤ f x)
    (back : ∀ x y b c, p x b → p y c → S b c → R x y) : Priced D R γ M d f :=
  h.encode ⟨fun _ => p,fun _ a => a,fun u => by
    obtain ⟨b,r,q,_⟩ := get _ _ u
    exact ⟨b,r,q⟩,fun a b => back _ _ _ _ a b⟩ get

theorem Priced.rename (h : Priced E S γ M d g) (r : A → B)
    (on : ∀ s x, D.on s x → E.on s (r x))
    (cost : ∀ s x, D.on s x → g (r x) ≤ f x)
    (back : ∀ s x y, D.on s x → D.on s y → S (r x) (r y) → R x y) :
    Priced D R γ M d f := by
  let w : Encoding D R E S := {
    rep s x b := D.on s x ∧ r x = b
    grow q u := ⟨D.grow q u.1,u.2⟩
    pick h := ⟨_,on _ _ h,h,rfl⟩
    reflect := by rintro s x y b c ⟨u,rfl⟩ ⟨v,rfl⟩;exact back s x y u v
  }
  exact h.encode w (fun s x t => ⟨r x,on _ _ t,⟨t,rfl⟩,cost s x t⟩)

#print axioms Priced.pull
#print axioms Priced.encode
#print axioms Priced.rename

end
end SCG.Hardy
