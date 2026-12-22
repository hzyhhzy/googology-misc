import SCGEncode

namespace SCG.F
variable {i j k : Idx} {p q : ℕ} {a b c t u v x y z : F} {P : Idx → F → Prop}

theorem Walk.pass (w : Walk ↑q (node ↑(p+1) b t) ↑q y) (l : (↑q : Idx) ≤ ↑p) :
    Walk ↑q b ↑q y ∨ Walk ↑q t ↑q y := by
  rcases walk_node.mp w with ⟨_,⟨e,_⟩|h⟩|h
  · exact ((l.trans_lt (coe_lt_succ p)).ne e).elim
  · exact .inl h
  exact .inr h

theorem Walk.of_layer (w : Walk ↑q (layer i x) ↑q y) (l : (↑q : Idx) ≤ i) :
    Walk ↑q x ↑q y := by
  cases i using WithTop.recTopCoe with
  | top => exact w
  | coe p =>
    rw [layer_coe,stair,walk_cat] at w
    rcases lt_or_ge x.hdTop (crown (p+1)) with g|g
    · rw [front_of_lt g,body_of_lt g] at w
      rcases w with h|h
      · exact h.full
      rcases regular_cases p x with e|⟨_,_,e⟩
      · rw [e] at h
        exact h.full'
      rw [e] at h
      exact (h.pass l).elim Walk.full Walk.full'
    rw [front_of_le g,body_of_le g] at w
    rcases w with w|w
    · rcases walk_node.mp w with ⟨_,⟨e,_⟩|h⟩|h
      · exact (WithTop.coe_ne_top e).elim
      · exact ((h.pass l).elim not_walk_nil not_walk_nil).elim
      exact (not_walk_nil h).elim
    exact (w.pass l).elim id (fun h => (not_walk_nil h).elim)

theorem Walk.first_encode (w : Walk k (encode x) j b) (h : x.All P) :
    ∃ i a, P i a ∧ k ≤ i ∧ (∀ y, (j = i ∧ y = a ∨ Walk k a j y) → Walk k x j y) ∧
      (j = i ∧ b = writeArg i a ∨ Walk k (writeArg i a) j b) := by
  induction x with
  | nil => exact (not_walk_nil w).elim
  | node i a t _ ih =>
    rw [encode_node,walk_node] at w
    rcases w with ⟨l,f⟩|w
    · exact ⟨i,a,h.1,l,fun _ g => walk_node.mpr (.inl ⟨l,g⟩),f⟩
    obtain ⟨i',a',m,l,g,u⟩ := ih w h.2
    exact ⟨i',a',m,l,fun y f => .next (g y f),u⟩

theorem Walk.of_writeArg {i : Idx} {x b : F} (w : Walk ↑q (writeArg i x) ↑q b)
    (n : Ready i x) (l : (↑q : Idx) ≤ i) :
    ∃ y, Ready ↑q y ∧ Walk ↑q x ↑q y ∧ b = writeArg ↑q y := by
  rw [writeArg_eq n] at w
  obtain ⟨j,a,⟨m,na⟩,g,u,e⟩ := w.first_encode (all_and.mpr ⟨n.below,n.layer.all⟩)
  rcases e with ⟨rfl,rfl⟩|h
  · exact ⟨a,na,(u _ (.inl ⟨rfl,rfl⟩)).of_layer l,rfl⟩
  obtain ⟨y,ny,f,eq⟩ := Walk.of_writeArg h na g
  exact ⟨y,ny,(u _ (.inr f)).of_layer l,eq⟩
termination_by (x.count,x.maxRoot - i.untopD 0)
decreasing_by exact m

theorem Ready.smaller (n : Ready ↑p a) (w : Walk ↑p (writeArg ↑p a) ↑p b) :
    b < writeArg ↑p a := by
  obtain ⟨y,ny,h,rfl⟩ := w.of_writeArg n le_rfl
  exact writeArg_strict ny n (n.clear h.hit)

theorem body_arg_bound (n : Ready ↑p x) :
    (body p x).All (fun j a => j = ↑(p+1) → a ≤ x) := by
  have ret : (tailAt p x).All (fun j a => j = ↑(p+1) → a ≤ x) := by
    have u : x.All (fun j a => j = ↑(p+1) → a ≤ x) := by
      apply All.walk
      intro j a w e
      subst j
      exact (n.clear (w.mono (coe_le_succ p)).hit).le
    exact u.low _
  rcases lt_or_ge x.hdTop (crown (p+1)) with l|l
  · rw [body_of_lt l]
    rcases regular_cases p x with e|⟨_,_,e⟩
    · rwa [e]
    rw [e]
    exact ⟨fun _ => high_le _ _,ret⟩
  rw [body_of_le l]
  exact all_one.mpr (fun _ => le_rfl)

theorem writeArg_box (r : Ready ↑p a) : Box p (writeArg ↑p a) := by
  constructor
  · rw [writeArg_head r]
    exact (encode_mono r.front (Shelf.crown 3) ((front_le _ _).trans r.cap)).trans_eq (encode_crown 3)
  · rw [writeArg_head r]
    exact (encode_mono r.front (Shelf.crown _) (front_limit _ _)).trans_eq (encode_crown _)
  · rw [writeArg_kids r]
    exact atMost_encode.mpr (body_bound r.ot _)
  · rw [writeArg_head r,writeArg_kids r]
    intro l
    have la : a.hdTop < crown (p+1) := by
      apply lt_of_not_ge
      intro s
      rw [front_of_le s,encode_crown] at l
      exact (lt_irrefl _ l)
    rw [front_of_lt la]
    apply all_encode.mpr
    apply (all_and.mpr ⟨r.body.all,body_arg_bound r⟩).imp
    rintro i b ⟨n,h⟩ e
    subst i
    rw [writeArg_head n]
    exact encode_mono n.front (r.shelf.high ⊤)
      ((front_le _ _).trans (high_mono ⊤ (h rfl)))
  · exact fun _ w => r.smaller w

theorem writeArg_shape (r : Ready i a) : Shape i (writeArg i a) := by
  cases i using WithTop.recTopCoe with
  | coe p => exact writeArg_box r
  | top =>
    rw [writeArg_eq r,layer_top,shape_top]
    exact lo_encode.mpr (r.marker rfl)

theorem encode_under (nx : Shelf x) (r : Ready i a) (u : Under (one i a) x) :
    Under (one i (writeArg i a)) (encode x) := by
  apply all_encode.mpr
  apply (all_and.mpr ⟨nx.all,u⟩).imp
  rintro j b ⟨n,l⟩
  exact encode_mono n.single r.single l

theorem encode_phys_of (nx : Shelf x) (all : x.All fun i a => Physical (writeArg i a)) :
    Physical (encode x) := by
  induction x with
  | nil => exact norm_nil
  | node i a t _ ih =>
    have t' : Shelf t := ⟨nx.ot.rest,nx.all.2⟩
    exact ⟨writeArg_shape nx.all.1,all.1,encode_under t' nx.all.1 nx.ot.under,ih t' all.2⟩

theorem writeArg_physical {i : Idx} {a : F} (n : Ready i a) :
    Physical (writeArg i a) := by
  rw [writeArg_eq n]
  apply encode_phys_of n.layer
  apply (all_and.mpr ⟨n.below,n.layer.all⟩).imp
  intro j b w
  exact writeArg_physical w.2
termination_by (a.count,a.maxRoot - i.untopD 0)
decreasing_by exact w.1

theorem encode_physical (n : Shelf x) : Physical (encode x) :=
  encode_phys_of n (n.all.imp (fun _ _ r => writeArg_physical r))

theorem encode_rooted (n : OT x) (l : x < E) : Rooted (encode x) := by
  obtain ⟨s,h⟩ := segment_shelf n l
  exact ⟨encode_physical s,atMost_encode.mpr h⟩

def writeSegment (x : Segment) : {x : F // Rooted x} :=
  ⟨encode x.val,encode_rooted x.property.1 x.property.2⟩

theorem encode_lt (nx : OT x) (lx : x < E) (ny : OT y) (ly : y < E) (h : x < y) :
    encode x < encode y := encode_strict (segment_shelf nx lx).1 (segment_shelf ny ly).1 h

#print axioms encode_rooted
#print axioms encode_lt

end SCG.F
