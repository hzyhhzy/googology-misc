import SCGMarkRows

namespace SCG.F
open Raw YesMetaZFC.BMS
variable {i : Idx} {p d m n : ℕ} {a b t x : F} {P : Path} {A : Word}

/-- Earlier markers have no exceptional payload when a new marker can
be written at the same level. -/
def Payloads (p : ℕ) := All (fun i a => i = ⊤ ∧ AtMost ↑p a)

theorem payloads_of_lt (hi : Hi ⊤ a) (n : Physical a) (u : a < crown (p+1)) :
    Payloads p a := by
  apply (hi_top_strict hi n u).imp
  rintro i b ⟨rfl,l,g⟩
  exact ⟨rfl,(g.lo_of_lt l).imp fun _ _ h => idx_lt_succ_iff.mp h⟩

theorem payloads_of_mark (hi : Hi ⊤ a) (n : Physical (one ↑p (a ++ mark))) : Payloads p a :=
  payloads_of_lt hi (norm_cat n.args).1 (box_before_mark hi n).2.1

theorem cover_payload (h : AtMost ↑p a) (d m : ℕ) : Covered d p (word (d+2) m a) := by
  induction a with
  | nil => exact covered_nil
  | node i b t _ ih =>
    obtain ⟨q,rfl,g⟩ := WithTop.le_coe_iff.mp h.1
    rw [word_node,tag_coe,childCap_coe,← List.cons_append]
    exact (cover_tree (deep_word _ _ _) g).cat (ih h.2)

theorem payloads_covered (h : Payloads p a) (d : ℕ) : Covered d p (word (d+1) (p+1) a) := by
  induction a with
  | nil => exact covered_nil
  | node i b t _ ih =>
    obtain ⟨rfl,g⟩ := h.1
    rw [word_node,tag_top,childCap_top]
    exact cover_marker.cat ((cover_payload g _ _).cat (ih h.2))

theorem move_deep (h : Deep (d+2) A) (n : ℕ) :
    A.map (move d n) = shiftDepth n A := by
  apply List.map_congr_left
  intro c e
  simp only [move,Col.addDepth,if_neg (not_le.mpr (show d+1 < c.d from h _ e))]

theorem move_payload (h : AtMost ↑p a) (d n m k : ℕ) :
    (word (d+2) m a).map (move d n) = word (d+n+2) k a := by
  rw [move_deep (deep_word _ _ _),shift_word,show d+2+n = d+n+2 by omega]
  exact word_of_lo (h.lo (WithTop.coe_lt_top _)) _ _ _

theorem move_markers (h : Payloads p a) (d n : ℕ) :
    (word (d+1) (p+1) a).map (move d n) = word (d+n+1) (p+n+1) a := by
  induction a with
  | nil => rfl
  | node i b t _ ih =>
    obtain ⟨rfl,g⟩ := h.1
    rw [word_node,word_node,tag_top,tag_top,childCap_top,childCap_top,
      List.map_cons,List.map_append,ih h.2,move_payload g d n _ (p+n+2)]
    simp only [move,le_refl,↓reduceIte,show d+1+n = d+n+1 by omega,show p+1+n = p+n+1 by omega]

def piece (d p : ℕ) (a : F) := anchor d p :: word (d+1) (p+1) a

theorem move_piece (h : Payloads p a) (d n : ℕ) :
    (piece d p a).map (move d n) = piece (d+n) (p+n) a := by
  rw [piece,piece,List.map_cons,move_markers h]
  simp [move,anchor]

theorem word_climb (d m p n : ℕ) (a : F) :
    word d m (climb p a n) = (List.range n).flatMap fun k => piece (d+k) (p+k) a := by
  induction n generalizing d m p with
  | zero => rfl
  | succ n ih =>
    rw [climb_succ,word_one,tag_coe,childCap_coe,word_cat,ih,
      List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    have g : (fun k : ℕ => piece (d+1+k) (p+1+k) a) =
        (fun k : ℕ => piece (d+k.succ) (p+k.succ) a) := by
      funext k
      rw [show d+1+k = d+k.succ by omega,show p+1+k = p+k.succ by omega]
    rw [g]
    rfl

theorem expand_markers (h : Payloads p a) (A : Word) (d m n : ℕ) :
    expand (pack (A ++ word d m (one ↑p (a ++ mark)))) n =
      pack (A ++ word d m (climb p a (n+1))) := by
  rw [word_one,tag_coe,childCap_coe,word_cat,word_mark,word_climb]
  have g := expand_mark (deep_word (d+1) (p+1) a) (payloads_covered h d) A n
  have e : (fun k => (piece d p a).map (move d k)) =
      (fun k => piece (d+k) (p+k) a) := funext (move_piece h d)
  rw [← e]
  exact g

abbrev rawWord (a : F) := pack (word 0 0 a)

theorem Sweep.expansion {f : ℕ → F} (s : Sweep x f) (r : Physical x) (n : ℕ) :
    expand x.rawWord n = (f n).rawWord := by
  unfold rawWord
  cases s with
  | horizontal P i a =>
    rw [Path.render,Path.render]
    exact expand_horizontal _ _ _ _ _ _
  | vertical P p Q l =>
    rw [Path.render,Path.render]
    exact expand_stack l _ _ _ _
  | marked P p a hi =>
    rw [Path.render,Path.render]
    exact expand_markers (payloads_of_mark hi (P.norm_sub r)) _ _ _ _

theorem Plan.expansion {f : ℕ → F} (s : Plan x f) (r : Rooted x) (n : ℕ) :
    expand x.rawWord n = (f n).rawWord := by
  cases s with
  | zero => exact expand_zero_root _ _
  | copy g => exact g.expansion r.1 _

theorem expand_crest (n : ℕ) :
    expand crest.rawWord n = (first n).rawWord := by
  unfold rawWord crest first
  rw [Path.render,Path.render]
  exact expand_markers (payloads_of_lt (hi_crown 3) (physical_crown 3)
    (crown_strict (show 3 < 3+1 by decide))) _ _ _ _

#print axioms Plan.expansion
#print axioms expand_crest
end SCG.F
