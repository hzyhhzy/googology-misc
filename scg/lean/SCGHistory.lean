import SCGCredit

namespace SCG.Upper
noncomputable section
open Buchholz
open scoped Classical
variable {j k : ℕ} {a b t u γ δ : O}
  {A B : Type} {R : A → A → Prop} {S : B → B → Prop}
  {l m : List A} {x y z : A}
variable {P : Frame j} {Q : Frame k} {D : Family P A} {E : Family P B}
  {s s' s'' : P.Pt}

namespace Parts
variable {T : Parts D R} {v w : List (A × O)}

structure History (T : Parts D R) (γ : O) where
  pt : P.Pt
  log : List (A × O)
  time : O
  window : Window γ j (P.names pt) time
  live : Live D R pt (raw log)
  caps : T.Caps γ pt time log

namespace History

def ext (h h' : T.History γ) :=
  P.ext h.pt h'.pt ∧ h.time ≤ h'.time ∧ ∃ w, h'.log = w ++ h.log

def frame (T : Parts D R) (γ : O) : Frame (j+1) where
  Pt := T.History γ
  ext := ext
  refl h := ⟨P.refl _,le_rfl,[],rfl⟩
  trans := by
    rintro r s t ⟨p,e,u,h⟩ ⟨q,f,v,g⟩
    exact ⟨P.trans p q,e.trans f,v++u,by rw [g,h,List.append_assoc]⟩
  names h := Window.names γ j (P.names h.pt) h.time
  grow := fun h _ u => ⟨u.1.trans_le (psi_mono _ h.2.1),u.2.mono le_rfl (P.grow h.1)⟩
  small := fun h => h.1.trans (ψ_small _ _)

def project (T : Parts D R) (γ : O) : Base P (frame T γ) where
  atP h := h.pt
  le := Nat.le_succ _
  mono e := e.1
  names _ := fun _ u => ⟨(P.small u).trans_le (le_psi _ _),Hull.name u⟩

def parts (T : Parts D R) (γ : O) : Family (frame T γ) A where
  on h := T.seen h.log
  grow := by
    rintro s t x ⟨_,_,w,d⟩ e
    rw [d]
    exact seen_grow e _

variable {h h' : T.History γ}

theorem on (e : T.seen h.log x) : D.on h.pt x := by
  obtain ⟨y,g,r⟩ := e
  exact T.on (h.live.all _ g) r

def cost (h : T.History γ) (l : List A) :=
  if l = [] then κo (j+1) else sInf {a | Credit D R γ h.pt l h.log a}

theorem credit (g : Live (parts T γ) R h l) (n : l ≠ []) :
    Credit D R γ h.pt l h.log (h.cost l) := by
  rw [cost,if_neg n]
  refine csInf_mem (s := {a | Credit D R γ h.pt l h.log a}) ?_
  obtain ⟨x,e⟩ := List.exists_mem_of_ne_nil l n
  exact Credit.start h.caps (g.all x e) e

theorem cost_le (n : l ≠ []) (u : Credit D R γ h.pt l h.log a) : h.cost l ≤ a := by
  rw [cost,if_neg n]
  exact csInf_le' (s := {a | Credit D R γ h.pt l h.log a}) u

theorem cost_lt (g : Live (parts T γ) R h l) (n : l ≠ []) : h.cost l < κo (j+1) :=
  ((credit g n).fit.trans h.caps.total.1).trans (ψ_small _ _)

def gauge (T : Parts D R) (γ : O) : Gauge (parts T γ) R Λ where
  val := cost
  bound := by
    intro h l g
    by_cases n : l = []
    · subst l
      change κo (j+1) < κo (j+1+1)
      exact level_lt (Nat.lt_succ_self _)
    exact (cost_lt g n).trans (level_lt (Nat.lt_succ_self _))
  ctrl := by
    intro h l g
    by_cases n : l = []
    · subst l
      change Hull Λ _ (κo (j+1))
      exact Hull.cardinal (Ω_pos _) _
    have b := credit g n
    exact Hull.name ⟨b.fit.trans h.caps.total.1,b.ctrl h.caps⟩
  mono := by
    rintro h h' l ⟨p,_,w,e⟩ g
    by_cases n : l = []
    · simp [cost,n]
    apply cost_le n
    rw [e]
    exact ((credit g n).grow p).extend _
  step := by
    intro h x l g
    by_cases n : l = []
    · subst l
      exact (cost_lt g (List.cons_ne_nil _ _)).trans_eq (by simp [cost])
    have a := g.all x (List.mem_cons_self ..)
    have u := credit g.tail n
    obtain ⟨b,l,k⟩ := u.step h.caps h.live.bad (Or.inl a) (on a) g.bad.2
    exact (cost_le (List.cons_ne_nil _ _) k).trans_lt l

#print axioms gauge
end History

end Parts

end
end SCG.Upper
