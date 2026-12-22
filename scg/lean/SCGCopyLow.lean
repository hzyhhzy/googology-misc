import SCGWord

namespace SCG
open YesMetaZFC.BMS
namespace Raw
variable {A B : Word} {c v : Col} {d p i j k r m n z : ℕ}

@[simp] theorem shiftDepth_zero (w : Word) : shiftDepth 0 w = w := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [shiftDepth_cons,ih]; rfl

theorem mapIdx_shift (w : Word) (s : ℕ) :
    (w.mapIdx fun _ c => Col.addDepth s c) = shiftDepth s w := by
  simp [List.mapIdx_eq_iff,shiftDepth]

theorem copy_depth (h : Deep (c.d+1) B) (A : Word) (v : Col) (k : ℕ) :
    copyBlock (rows (site A B c v)) (rows (c :: B)) 1 A.length k v.vec =
      rows (shiftDepth (k * (v.d-c.d)) (c :: B)) := by
  rw [copy_alter (by decide) (raised_depth h (by decide)),← mapIdx_shift]
  rfl

theorem expand_flat (h : Deep (c.d+1) B) (A : Word) (n : ℕ) :
    expand (pack (site A B c ⟨c.d+1,0,0⟩)) n =
      pack (A ++ (List.range (n+1)).flatMap fun _ => c :: B) :=
  (active0 h).parts n _ (copy_flat _ _ _ _)

theorem expand_vertical (h : Deep (d+1) B) (l : d < z)
    (f : Ridge (p+1) z B) (A : Word) (n : ℕ) :
    expand (pack (site A B ⟨d,p,0⟩ ⟨z,p+1,0⟩)) n =
      pack (A ++ (List.range (n+1)).flatMap fun k =>
        shiftDepth (k * (z-d)) (⟨d,p,0⟩ :: B)) :=
  (active1 h l f).parts n _ (copy_depth (c := ⟨d,p,0⟩) h A ⟨z,p+1,0⟩)

end Raw
namespace F
open Raw

variable {i : Idx} {p d m n : ℕ} {a t x : F} {P : Path} {A : Word}

theorem word_tiles (d m n : ℕ) (i : Idx) (a : F) :
    word d m (tiles i a n) = (List.range n).flatMap (fun _ => word d m (one i a)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tiles_succ,word_node,ih,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
      word_one,List.cons_append]

theorem expand_horizontal (A : Word) (d m n : ℕ) (i : Idx) (a : F) :
    expand (pack (A ++ word d m (one i (a ++ leaf 0)))) n =
      pack (A ++ word d m (tiles i a (n+1))) := by
  rw [word_tiles,word_one,word_cat,word_leaf,word_one]
  exact expand_flat (c := tag d m i) (deep_word _ _ _) A n

theorem shift_block (P : Path) (d p k : ℕ) :
    shiftDepth k (⟨d,p,0⟩ :: P.text (d+1) (p+1)) =
    ⟨d+k,p,0⟩ :: P.text (d+k+1) (p+1) := by
  rw [shiftDepth_cons,Path.shift,show d+1+k = d+k+1 by omega]
  rfl

theorem word_stack (P : Path) (p d m n : ℕ) :
    word d m (stack p P n) = (List.range n).flatMap fun k =>
      shiftDepth (k * (1+P.depth)) (⟨d,p,0⟩ :: P.text (d+1) (p+1)) := by
  induction n generalizing d m with
  | zero => rfl
  | succ n ih =>
    rw [stack_succ,word_one,tag_coe,childCap_coe,Path.render,ih,
      List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,Nat.zero_mul,
      shiftDepth_zero,List.cons_append]
    suffices e : (fun k => shiftDepth (k * (1+P.depth))
        (⟨d+1+P.depth,p,0⟩ :: P.text (d+1+P.depth+1) (p+1))) =
        (fun k => shiftDepth (k.succ * (1+P.depth)) (⟨d,p,0⟩ :: P.text (d+1) (p+1))) by
      rw [e]
    funext k
    rw [shift_block,shift_block,Nat.succ_mul,
       show d+1+P.depth+k*(1+P.depth) = d+(k*(1+P.depth)+(1+P.depth)) by omega]

theorem expand_stack (l : P.live ↑(p+1)) (A : Word) (d m n : ℕ) :
    expand (pack (A ++ word d m (one ↑p (P.run (leaf (p+1)))))) n =
      pack (A ++ word d m (stack p P (n+1))) := by
  rw [word_one,tag_coe,childCap_coe,Path.render,word_leaf,word_stack,
    ← show d+1+P.depth-d = 1+P.depth by omega]
  exact expand_vertical (P.deep _ _) (by omega) (Path.ridge l _ _ le_rfl) A n

theorem expand_zero_root (t : F) (n : ℕ) :
    expand (pack (word 0 0 (t ++ leaf 0))) n = pack (word 0 0 t) := by
  rw [word_cat,word_leaf]
  exact erase_last _ _

#print axioms expand_horizontal
#print axioms expand_stack
end F
end SCG
