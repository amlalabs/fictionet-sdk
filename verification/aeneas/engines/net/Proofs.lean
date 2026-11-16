import FictionetEngines

/-! Every packet the network takes is delivered, dropped at a counted place,
or held in a link.

Each theorem is about the Aeneas translation of `engines/src/net.rs` and
`engines/src/net/front.rs`. `Accounted` is the law: the count taken equals
the count delivered, plus the three counted drops, plus the packets held in
the links. Taking a packet from a host, handing one to a host, time passing,
and a whole `step` all keep it. -/

open Aeneas Aeneas.Std Result
open fictionet_engines

namespace NetProofs

variable {P : Type}

def isHeld : net.Slot P → Bool
  | .Held _ => true
  | .Empty => false

/-- Packets held in the links. -/
def held (s : net.Net P) : Nat := s.slots.val.countP isHeld

/-- Taken equals delivered, plus every counted drop, plus what is held. -/
def Accounted (s : net.Net P) : Prop :=
  s.taken.val = s.delivered.val + s.drops.malformed.val + s.drops.unrouted.val +
    s.drops.full.val + held s

abbrev Queue := alloc.collections.vec_deque.VecDeque net.Dropped alloc.alloc.Global

/-- The sequence observed in Rust's opaque deque. These are the only
collection laws assumed for the notes. -/
structure DequeLaw (contents : Queue → List net.Dropped) : Prop where
  push_ok : ∀ q x, ∃ q1,
    alloc.collections.vec_deque.VecDeque.push_back q x = ok q1 ∧
    contents q1 = contents q ++ [x]
  pop_ok : ∀ q, ∃ q1,
    alloc.collections.vec_deque.VecDeque.pop_front q = ok ((contents q).head?, q1) ∧
    contents q1 = (contents q).tail

def Noted (contents : Queue → List net.Dropped) (s : net.Net P) (pulled : Nat) : Prop :=
  pulled + (contents s.notes).length =
    s.drops.malformed.val + s.drops.unrouted.val + s.drops.full.val

/-- Both conservation laws, with the world's number of notes pulled. -/
def Law (contents : Queue → List net.Dropped) (s : net.Net P) (pulled : Nat) : Prop :=
  Accounted s ∧ Noted contents s pulled

theorem push_contents (contents : Queue → List net.Dropped) (laws : DequeLaw contents)
    (q : Queue) (x : net.Dropped) (q1 : Queue)
    (h : alloc.collections.vec_deque.VecDeque.push_back q x = ok q1) :
    contents q1 = contents q ++ [x] := by
  obtain ⟨q2, h2, hc⟩ := laws.push_ok q x
  rw [h] at h2
  simp only [ok.injEq] at h2
  subst h2
  exact hc

theorem sat_succ (x : U64) (h : x.val < U64.max) :
    (core.num.U64.saturating_add x 1#u64).val = x.val + 1 := by
  have hmax : UScalar.max .U64 = U64.max := UScalar.max_UScalarTy_U64_eq
  have hm : U64.max = 18446744073709551615 := U64.max_eq
  have hmin : min (UScalar.max UScalarTy.U64) (x.val + 1) = x.val + 1 := by
    rw [hmax]
    omega
  have hlt : x.val + 1 < 2 ^ 64 := by
    omega
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val]
  simp
  omega

theorem set_opt_none (l : List α) (i : Nat) : l.set_opt i none = l := by
  induction l generalizing i with
  | nil => simp
  | cons y l ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.set_opt, ih]

theorem set_opt_some (l : List α) (i : Nat) (x : α) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons y l ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.set_opt, ih]

theorem push_val (v : alloc.vec.Vec α) (x : α) (v1 : alloc.vec.Vec α)
    (h : alloc.vec.Vec.push v x = ok v1) : v1.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  by_cases hc : (List.length v.val + 1 ≤ U32.max || List.length v.val + 1 ≤ Usize.max) = true
  · simp only [hc, ↓reduceDIte, ok.injEq] at h
    subst h
    simp [alloc.vec.Vec.from_val]
  · simp only [hc, Bool.false_eq_true, ↓reduceDIte] at h
    simp at h

theorem div_not_ok {α : Type} {a : α} : ¬ (Result.div : Result α) = .ok a := by
  intro h
  have := congrArg Result.match h
  simp [Result.match.div, Result.match.ok] at this

/-- A step of a `do` block that ends in `ok` began with an `ok`. -/
theorem bind_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (do let a ← x; f a) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases hm : x.match with
  | ok a =>
    have hx : x = ok a := Result.match.isOk.mp hm
    subst hx
    exact ⟨a, rfl, by simpa using h⟩
  | div =>
    have hx : x = div := Result.match.isDiv.mp hm
    subst hx
    simp only [bind_div] at h
    exact absurd h div_not_ok
  | vis e k =>
    have hx : x = Result.vis e k := Result.match.isVis.mp hm
    subst hx
    rw [bind_vis] at h
    have := congrArg Result.match h
    simp [Result.match.vis, Result.match.ok] at this

theorem held_le (s : net.Net P) (hs : Accounted s) :
    s.delivered.val + s.drops.malformed.val + s.drops.unrouted.val + s.drops.full.val +
      held s < U64.max + 1 := by
  have := s.taken.hBounds
  unfold Accounted at hs
  have hm : U64.max = 18446744073709551615 := U64.max_eq
  simp only [UScalarTy.U64_numBits_eq] at this
  omega

theorem get_some (l : Slice α) (i : Usize) (x : α) (h : l[i]? = some x) :
    i.val < l.val.length ∧ l.val[i.val]? = some x := by
  have h' : l.val[i.val]? = some x := by simpa using h
  exact ⟨(List.getElem?_eq_some_iff.mp h').1, h'⟩

theorem count_set (l : List (net.Slot P)) (i : Nat) (x y : net.Slot P)
    (h : l[i]? = some x) :
    (l.set i y).countP isHeld + (if isHeld x then 1 else 0) =
      l.countP isHeld + (if isHeld y then 1 else 0) := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.countP_set hi, hx]
  have : (if isHeld x then 1 else 0) ≤ l.countP isHeld := by
    split
    · exact List.countP_pos_iff.mpr ⟨x, hx ▸ List.getElem_mem hi, by assumption⟩
    · omega
  omega

/-- Placing a packet holds one more and changes nothing counted. -/
theorem place_held (s : net.Net P) (f : net.Flight P) (s1 : net.Net P)
    (h : net.Net.place s f = ok s1) :
    held s1 = held s + 1 ∧ s1.taken = s.taken ∧ s1.delivered = s.delivered ∧
      s1.drops = s.drops ∧ s1.notes = s.notes := by
  unfold net.Net.place at h
  obtain ⟨o, -, h⟩ := bind_inv h
  cases o with
  | none =>
    obtain ⟨v, hp, h⟩ := bind_inv h
    simp only [ok.injEq] at h
    subst h
    simp [held, push_val _ _ _ hp, List.countP_append, isHeld]
  | some i =>
    simp only [lift, bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut,
      core.slice.index.Usize.get_mut, alloc.vec.Vec.deref_mut] at h
    cases hg : s.slots.slice[i]? with
    | none =>
      simp only [hg] at h
      obtain ⟨v, hp, h⟩ := bind_inv h
      simp only [ok.injEq] at h
      subst h
      have hv := push_val _ _ _ hp
      simp only [held, alloc.vec.Vec.val] at hv ⊢
      simp [hv, Slice.set_opt, set_opt_none, List.countP_append, isHeld]
    | some slot =>
      simp only [hg] at h
      obtain ⟨-, hx⟩ := get_some _ _ _ hg
      have hc := count_set _ _ _ (net.Slot.Held f) hx
      cases slot with
      | Empty =>
        simp only [ok.injEq] at h
        subst h
        refine ⟨?_, rfl, rfl, rfl, rfl⟩
        simp only [held, alloc.vec.Vec.val, Slice.set_opt, set_opt_some]
        simp only [isHeld] at hc
        simpa using hc
      | Held g =>
        obtain ⟨v, hp, h⟩ := bind_inv h
        simp only [ok.injEq] at h
        subst h
        have hv := push_val _ _ _ hp
        have hc2 := count_set _ _ _ (net.Slot.Held g) hx
        refine ⟨?_, rfl, rfl, rfl, rfl⟩
        simp only [held, alloc.vec.Vec.val] at hv ⊢
        rw [hv]
        simp only [Slice.set_opt, set_opt_some, List.countP_append]
        simp only [isHeld] at hc2
        simp [isHeld]
        omega

/-- Taking a packet keeps the law: it is counted once, as a drop or as held. -/
theorem arrive_accounted (s : net.Net P) (now : fictionet_core.Time) (x : net.Sent P)
    (s1 : net.Net P) (hs : Accounted s) (hmax : s.taken.val < U64.max)
    (h : net.Net.arrive s now x = ok s1) :
    Accounted s1 ∧ s1.taken.val = s.taken.val + 1 := by
  have ht := sat_succ s.taken hmax
  unfold Accounted held at hs
  unfold net.Net.arrive at h
  simp only [lift, bind_ok] at h
  obtain ⟨fate, -, h⟩ := bind_inv h
  cases fate with
  | Malformed =>
    obtain ⟨notes, -, h⟩ := bind_inv h
    simp only [ok.injEq] at h
    subst h
    have hm := sat_succ s.drops.malformed (by omega)
    simp only [Accounted, held, ht, hm]
    exact ⟨by omega, trivial⟩
  | Unrouted =>
    obtain ⟨notes, -, h⟩ := bind_inv h
    simp only [ok.injEq] at h
    subst h
    have hm := sat_succ s.drops.unrouted (by omega)
    simp only [Accounted, held, ht, hm]
    exact ⟨by omega, trivial⟩
  | Full =>
    obtain ⟨notes, -, h⟩ := bind_inv h
    simp only [ok.injEq] at h
    subst h
    have hm := sat_succ s.drops.full (by omega)
    simp only [Accounted, held, ht, hm]
    exact ⟨by omega, trivial⟩
  | Due port due =>
    obtain ⟨hh, htk, hdl, hdr, -⟩ := place_held _ _ _ h
    simp only [held] at hh
    simp only [Accounted, held, htk, hdl, hdr, hh, ht]
    exact ⟨by omega, trivial⟩

/-- Taking a packet from a host keeps the law, whatever destination its
bytes give. -/
theorem take_accounted (AR : core.convert.AsRef P (Slice Std.U8)) (s : net.Net P)
    (now : fictionet_core.Time) (packet : P) (s1 : net.Net P)
    (hs : Accounted s) (hmax : s.taken.val < U64.max)
    (h : net.Net.Insts.Fictionet_enginesShapeTakes.take AR s now packet = ok s1) :
    Accounted s1 ∧ s1.taken.val = s.taken.val + 1 := by
  unfold net.Net.Insts.Fictionet_enginesShapeTakes.take at h
  obtain ⟨bytes, -, h⟩ := bind_inv h
  obtain ⟨dest, -, h⟩ := bind_inv h
  exact arrive_accounted _ _ _ _ hs hmax h

/-- Handing a packet to a host keeps the law: it leaves the links as one
delivered. -/
theorem deliver_accounted (s : net.Net P) (port : Std.Usize) (o : Option P) (s1 : net.Net P)
    (hs : Accounted s) (h : net.Net.deliver s port = ok (o, s1)) : Accounted s1 := by
  unfold net.Net.deliver at h
  obtain ⟨first, -, h⟩ := bind_inv h
  cases first with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact hs
  | some i =>
    simp only [lift, bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut,
      core.slice.index.Usize.get_mut, alloc.vec.Vec.deref_mut] at h
    cases hg : s.slots.slice[i]? with
    | none =>
      simp only [hg, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp only [Accounted, held, alloc.vec.Vec.val, Slice.set_opt, set_opt_none] at hs ⊢
      simpa using hs
    | some slot =>
      obtain ⟨-, hx⟩ := get_some _ _ _ hg
      have hc := count_set _ _ _ (net.Slot.Empty) hx
      cases slot with
      | Empty =>
        simp only [hg, core.mem.replace, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp only [isHeld] at hc
        simp only [Accounted, held, alloc.vec.Vec.val, Slice.set_opt, set_opt_some,
          Slice.from_val] at hs ⊢
        simp at hc
        omega
      | Held g =>
        simp only [hg, core.mem.replace, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        simp only [isHeld] at hc
        have hb := held_le s hs
        have hsat := sat_succ s.delivered (by simp only [held, alloc.vec.Vec.val] at hb; simp at hc; omega)
        simp only [Accounted, held, alloc.vec.Vec.val, Slice.set_opt, set_opt_some,
          Slice.from_val, hsat] at hs ⊢
        simp at hc
        omega

/-- Time passing changes nothing counted. -/
theorem tick_accounted (s : net.Net P) (now : fictionet_core.Time) (b : Bool) (s1 : net.Net P)
    (hs : Accounted s) (h : net.Net.Insts.Fictionet_enginesShapeTimed.tick s now = ok (b, s1)) :
    Accounted s1 := by
  unfold net.Net.Insts.Fictionet_enginesShapeTimed.tick at h
  obtain ⟨n, -, h⟩ := bind_inv h
  obtain ⟨b1, -, h⟩ := bind_inv h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact hs

/-! ## A whole step

`step` is the shared driver over `take`. For an input that gives its items
in order from a list, a step keeps the law while fewer packets have been
taken than the counter can hold. -/

/-- An input holds items in order: `next` gives the first. -/
structure Fifo {I T : Type} (src : fictionet_core.Source I T) (items : I → List T) : Prop where
  next_eq : ∀ i, match items i with
    | [] => ∃ i1, src.next i = ok (none, i1) ∧ items i1 = []
    | x :: tail => ∃ i1, src.next i = ok (some x, i1) ∧ items i1 = tail

theorem drive_loop_invariant {I : Type} (AR : core.convert.AsRef P (Slice Std.U8))
    (Inv : net.Net P → Prop)
    (take_inv : ∀ s now packet s1, Inv s → s.taken.val < U64.max →
      net.Net.Insts.Fictionet_enginesShapeTakes.take AR s now packet = ok s1 →
      Inv s1 ∧ s1.taken.val = s.taken.val + 1)
    (src : fictionet_core.Source I P) (items : I → List P) (hI : Fifo src items)
    (now : fictionet_core.Time) (l : List P) :
    ∀ (s : net.Net P) (i : I) (did going : Bool) (r : net.Net P × I × Bool),
      items i = l → Inv s → s.taken.val + l.length < U64.max + 1 →
      shape.drive_loop (net.Net.Insts.Fictionet_enginesShapeTakes AR) src s now i did going =
        ok r →
      Inv r.1 := by
  induction l with
  | nil =>
    intro s i did going r hl hs _ h
    cases going with
    | false =>
      unfold shape.drive_loop at h
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      subst h
      exact hs
    | true =>
      have hn := hI.next_eq i
      rw [hl] at hn
      obtain ⟨i1, hn, -⟩ := hn
      unfold shape.drive_loop at h
      simp only [↓reduceIte, hn, bind_ok, uncurry_apply_pair] at h
      unfold shape.drive_loop at h
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      subst h
      exact hs
  | cons x rest ih =>
    intro s i did going r hl hs hroom h
    cases going with
    | false =>
      unfold shape.drive_loop at h
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      subst h
      exact hs
    | true =>
      have hn := hI.next_eq i
      rw [hl] at hn
      obtain ⟨i1, hn, hl1⟩ := hn
      unfold shape.drive_loop at h
      simp only [↓reduceIte, hn, bind_ok, uncurry_apply_pair] at h
      obtain ⟨s2, ht, h⟩ := bind_inv h
      simp only [net.Net.Insts.Fictionet_enginesShapeTakes,
        net.Net.Insts.Fictionet_enginesShapeTakes.room, bind_ok] at h ht
      have hmax : s.taken.val < U64.max := by simp at hroom; omega
      obtain ⟨hs2, ht2⟩ := take_inv s now x s2 hs hmax ht
      exact ih s2 i1 true true r hl1 hs2 (by simp at hroom; omega) h

/-- A whole step keeps the law: however many packets a host steps in, each
is counted once, as delivered, dropped at a counted place, or held. -/
theorem step_accounted {I : Type} (AR : core.convert.AsRef P (Slice Std.U8))
    (src : fictionet_core.Source I P) (items : I → List P) (hI : Fifo src items)
    (s : net.Net P) (now : fictionet_core.Time) (i : I)
    (r : Option fictionet_core.Time × net.Net P × I)
    (hs : Accounted s) (hroom : s.taken.val + (items i).length < U64.max + 1)
    (h : net.Net.Insts.Fictionet_coreSM.step AR src s now i = ok r) : Accounted r.2.1 := by
  unfold net.Net.Insts.Fictionet_coreSM.step shape.drive at h
  obtain ⟨⟨did, s1⟩, ht, h⟩ := bind_inv h
  replace ht : net.Net.Insts.Fictionet_enginesShapeTimed.tick s now = ok (did, s1) := ht
  have hs1 := tick_accounted s now did s1 hs ht
  have htk : s1.taken = s.taken := by
    unfold net.Net.Insts.Fictionet_enginesShapeTimed.tick at ht
    obtain ⟨n, -, ht⟩ := bind_inv ht
    obtain ⟨b1, -, ht⟩ := bind_inv ht
    simp only [ok.injEq, Prod.mk.injEq] at ht
    rw [← ht.2]
  obtain ⟨going, -, h⟩ := bind_inv h
  obtain ⟨⟨s2, i2, did2⟩, hl, h⟩ := bind_inv h
  have hs2 := drive_loop_invariant AR Accounted (take_accounted AR) src items hI
    now (items i) s1 i did going _ rfl hs1
    (by rw [htk]; exact hroom) hl
  simp only [uncurry_apply_pair] at h
  split at h
  · simp only [ok.injEq] at h
    subst h
    exact hs2
  · obtain ⟨w, -, h⟩ := bind_inv h
    simp only [ok.injEq] at h
    subst h
    exact hs2

/-- Pulling from the network as a host keeps the law. -/
theorem next_accounted (AR : core.convert.AsRef P (Slice Std.U8))
    (s : net.Net P) (o : Option P) (s1 : net.Net P) (hs : Accounted s)
    (h : net.Net.Insts.Fictionet_coreSource.next AR s = ok (o, s1)) : Accounted s1 := by
  unfold net.Net.Insts.Fictionet_coreSource.next at h
  exact deliver_accounted s _ o s1 hs h

theorem arrive_noted (contents : Queue → List net.Dropped) (laws : DequeLaw contents)
    (s : net.Net P) (now : fictionet_core.Time) (x : net.Sent P) (s1 : net.Net P)
    (pulled : Nat) (hs : Law contents s pulled) (hmax : s.taken.val < U64.max)
    (h : net.Net.arrive s now x = ok s1) : Noted contents s1 pulled := by
  have hc := hs.1
  have hn := hs.2
  unfold Accounted at hc
  unfold Noted at hn ⊢
  unfold net.Net.arrive at h
  simp only [lift, bind_ok] at h
  obtain ⟨fate, -, h⟩ := bind_inv h
  cases fate with
  | Malformed =>
    obtain ⟨q, hp, h⟩ := bind_inv h
    have hq := push_contents contents laws _ _ _ hp
    simp only [ok.injEq] at h
    subst h
    have hm := sat_succ s.drops.malformed (by omega)
    simp only [hq, List.length_append, List.length_singleton, hm]
    omega
  | Unrouted =>
    obtain ⟨q, hp, h⟩ := bind_inv h
    have hq := push_contents contents laws _ _ _ hp
    simp only [ok.injEq] at h
    subst h
    have hm := sat_succ s.drops.unrouted (by omega)
    simp only [hq, List.length_append, List.length_singleton, hm]
    omega
  | Full =>
    obtain ⟨q, hp, h⟩ := bind_inv h
    have hq := push_contents contents laws _ _ _ hp
    simp only [ok.injEq] at h
    subst h
    have hm := sat_succ s.drops.full (by omega)
    simp only [hq, List.length_append, List.length_singleton, hm]
    omega
  | Due port due =>
    obtain ⟨-, -, -, hd, hq⟩ := place_held _ _ _ h
    simpa only [hd, hq] using hn

/-- Taking a packet keeps both laws; every counted drop appends one note. -/
theorem arrive_law (contents : Queue → List net.Dropped) (laws : DequeLaw contents)
    (s : net.Net P) (now : fictionet_core.Time) (x : net.Sent P) (s1 : net.Net P)
    (pulled : Nat) (hs : Law contents s pulled) (hmax : s.taken.val < U64.max)
    (h : net.Net.arrive s now x = ok s1) : Law contents s1 pulled :=
  ⟨(arrive_accounted s now x s1 hs.1 hmax h).1,
    arrive_noted contents laws s now x s1 pulled hs hmax h⟩

/-- Pulling a note always succeeds, preserves both laws and gives the
oldest retained note. The count pulled advances exactly when one leaves. -/
theorem next_note_law (contents : Queue → List net.Dropped) (laws : DequeLaw contents)
    (s : net.Net P) (pulled : Nat) (hs : Law contents s pulled) :
    ∃ (o : Option net.Dropped) (s1 : net.Net P),
      net.Net.Insts.Fictionet_coreSourceDropped.next s = ok (o, s1) ∧
      Law contents s1 (pulled + o.toList.length) ∧
      contents s.notes = o.toList ++ contents s1.notes := by
  obtain ⟨q, hp, ht⟩ := laws.pop_ok s.notes
  refine ⟨(contents s.notes).head?, { s with notes := q }, ?_, ?_, ?_⟩
  · simp [net.Net.Insts.Fictionet_coreSourceDropped.next, hp]
  · refine ⟨hs.1, ?_⟩
    have hn := hs.2
    unfold Noted at hn ⊢
    rw [ht]
    cases he : contents s.notes <;> simp_all
    omega
  · rw [ht]
    cases contents s.notes <;> rfl

/-- A packet pull changes neither the notes nor the drop counts. -/
theorem deliver_notes (s : net.Net P) (port : Usize) (o : Option P) (s1 : net.Net P)
    (h : net.Net.deliver s port = ok (o, s1)) :
    s1.notes = s.notes ∧ s1.drops = s.drops := by
  unfold net.Net.deliver at h
  obtain ⟨first, -, h⟩ := bind_inv h
  cases first with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | some i =>
    simp only [lift, bind_ok, uncurry_apply_pair, core.slice.Slice.get_mut,
      core.slice.index.Usize.get_mut, alloc.vec.Vec.deref_mut] at h
    cases hg : s.slots.slice[i]? with
    | none =>
      simp only [hg, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    | some slot =>
      cases slot <;>
        simp only [hg, core.mem.replace, uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      all_goals
        obtain ⟨-, rfl⟩ := h
        exact ⟨rfl, rfl⟩

theorem next_packet_law (AR : core.convert.AsRef P (Slice Std.U8))
    (contents : Queue → List net.Dropped) (s : net.Net P) (o : Option P)
    (s1 : net.Net P) (pulled : Nat) (hs : Law contents s pulled)
    (h : net.Net.Insts.Fictionet_coreSource.next AR s = ok (o, s1)) :
    Law contents s1 pulled := by
  have ha := next_accounted AR s o s1 hs.1 h
  unfold net.Net.Insts.Fictionet_coreSource.next at h
  obtain ⟨hq, hd⟩ := deliver_notes s _ o s1 h
  exact ⟨ha, by simpa only [Noted, hq, hd] using hs.2⟩

theorem tick_law (contents : Queue → List net.Dropped) (s : net.Net P)
    (now : fictionet_core.Time) (b : Bool) (s1 : net.Net P)
    (pulled : Nat) (hs : Law contents s pulled)
    (h : net.Net.Insts.Fictionet_enginesShapeTimed.tick s now = ok (b, s1)) :
    Law contents s1 pulled ∧ s1.taken = s.taken := by
  unfold net.Net.Insts.Fictionet_enginesShapeTimed.tick at h
  obtain ⟨n, -, h⟩ := bind_inv h
  obtain ⟨b1, -, h⟩ := bind_inv h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨hs, rfl⟩

theorem take_law (AR : core.convert.AsRef P (Slice Std.U8))
    (contents : Queue → List net.Dropped) (laws : DequeLaw contents)
    (pulled : Nat) (s : net.Net P) (now : fictionet_core.Time) (packet : P)
    (s1 : net.Net P) (hs : Law contents s pulled) (hmax : s.taken.val < U64.max)
    (h : net.Net.Insts.Fictionet_enginesShapeTakes.take AR s now packet = ok s1) :
    Law contents s1 pulled ∧ s1.taken.val = s.taken.val + 1 := by
  unfold net.Net.Insts.Fictionet_enginesShapeTakes.take at h
  obtain ⟨bytes, -, h⟩ := bind_inv h
  obtain ⟨dest, -, h⟩ := bind_inv h
  exact ⟨arrive_law contents laws s now _ s1 pulled hs hmax h,
    (arrive_accounted s now _ s1 hs.1 hmax h).2⟩

/-- Every ordered finite input preserves packet and note conservation. -/
theorem step_law {I : Type} (AR : core.convert.AsRef P (Slice Std.U8))
    (contents : Queue → List net.Dropped) (laws : DequeLaw contents)
    (src : fictionet_core.Source I P) (items : I → List P) (hI : Fifo src items)
    (s : net.Net P) (now : fictionet_core.Time) (i : I)
    (r : Option fictionet_core.Time × net.Net P × I) (pulled : Nat)
    (hs : Law contents s pulled) (hroom : s.taken.val + (items i).length < U64.max + 1)
    (h : net.Net.Insts.Fictionet_coreSM.step AR src s now i = ok r) :
    Law contents r.2.1 pulled := by
  unfold net.Net.Insts.Fictionet_coreSM.step shape.drive at h
  obtain ⟨⟨did, s1⟩, ht, h⟩ := bind_inv h
  replace ht : net.Net.Insts.Fictionet_enginesShapeTimed.tick s now = ok (did, s1) := ht
  obtain ⟨hs1, htk⟩ := tick_law contents s now did s1 pulled hs ht
  obtain ⟨going, -, h⟩ := bind_inv h
  obtain ⟨⟨s2, i2, did2⟩, hl, h⟩ := bind_inv h
  have hs2 := drive_loop_invariant AR (fun s => Law contents s pulled)
    (take_law AR contents laws pulled) src items hI now (items i) s1 i did going _
    rfl hs1 (by rw [htk]; exact hroom) hl
  simp only [uncurry_apply_pair] at h
  split at h
  · simp only [ok.injEq] at h
    subst h
    exact hs2
  · obtain ⟨w, -, h⟩ := bind_inv h
    simp only [ok.injEq] at h
    subst h
    exact hs2

end NetProofs

#print axioms NetProofs.push_contents
#print axioms NetProofs.sat_succ
#print axioms NetProofs.set_opt_none
#print axioms NetProofs.set_opt_some
#print axioms NetProofs.push_val
#print axioms NetProofs.div_not_ok
#print axioms NetProofs.bind_inv
#print axioms NetProofs.held_le
#print axioms NetProofs.get_some
#print axioms NetProofs.count_set
#print axioms NetProofs.place_held
#print axioms NetProofs.arrive_accounted
#print axioms NetProofs.take_accounted
#print axioms NetProofs.deliver_accounted
#print axioms NetProofs.tick_accounted
#print axioms NetProofs.drive_loop_invariant
#print axioms NetProofs.step_accounted
#print axioms NetProofs.next_accounted
#print axioms NetProofs.arrive_noted
#print axioms NetProofs.arrive_law
#print axioms NetProofs.next_note_law
#print axioms NetProofs.deliver_notes
#print axioms NetProofs.next_packet_law
#print axioms NetProofs.tick_law
#print axioms NetProofs.take_law
#print axioms NetProofs.step_law
