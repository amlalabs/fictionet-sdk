import TcpEngineRefines.View.Send
import TcpEngineRefines.Send.Lookup
import TcpEngineRefines.Runs

/-! # The write ranges and the gather ring

The Send fork's structure lemmas for `send::Ranges` against `RangesView`
(`View/Send.lean`): the retained octets from `base`, the ranges first, then
the gather ring.

- `ring_index_spec`: the place `count` after `head` in a ring of
  `capacity`, for `head ≤ capacity` and `count ≤ capacity`.
- `copy_into_spec`: `copy_into` copies the most octets that fit.
- `push_spec`: a write is taken (`Ok`) exactly when it fits, and then the
  view holds `text ++ octets`, with the gather ring's length unchanged;
  a refused write (`Err`) leaves the ranges as they were. A write is
  refused only on the copy path, when the gather ring has fewer than
  `size` free octets.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

/-! ## Ring places and copies -/

/-- `ring_index` is `head + count` around a ring of `capacity`. -/
theorem ring_index_spec (head count capacity : Usize) (hh : head.val ≤ capacity.val)
    (hc : count.val ≤ capacity.val) :
    ∃ i, send.ring_index head count capacity = ok i ∧
      (head.val + count.val < capacity.val → i.val = head.val + count.val) ∧
      (capacity.val ≤ head.val + count.val → i.val = head.val + count.val - capacity.val) ∧
      i.val ≤ capacity.val := by
  unfold send.ring_index
  obtain ⟨room, hr, hrv⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := capacity) (y := head) hh)
  simp only [hr, bind_ok]
  by_cases hge : count ≥ room
  · have hge' : room.val ≤ count.val := hge
    simp only [hge, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := count) (y := room) hge')
    refine ⟨i, hi, fun h => by omega, fun _ => by omega, by omega⟩
  · have hlt : count.val < room.val := by
      have : ¬ room.val ≤ count.val := hge
      omega
    simp only [hge, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := head) (y := count) (by scalar_tac))
    refine ⟨i, hi, fun _ => hiv, fun h => by omega, by omega⟩

/-- `copy_into` copies `min (source - from) limit (out - at)` octets of
`source` from `from` into `out` at `at`. -/
theorem copy_into_spec (out : Slice U8) (at_ : Usize) (source : Slice U8) (from_ limit : Usize)
    (ha : at_.val ≤ out.val.length) (hf : from_.val ≤ source.val.length) :
    ∃ n out', send.copy_into out at_ source from_ limit = ok (n, out') ∧
      n.val = min (min (source.val.length - from_.val) limit.val) (out.val.length - at_.val) ∧
      out'.val = out.val.setSlice! at_.val ((source.val.drop from_.val).take n.val) := by
  unfold send.copy_into
  have hn : ¬ ((at_ > Slice.len out) || (from_ > Slice.len source)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]
    exact ⟨by scalar_tac, by scalar_tac⟩
  simp only [hn, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨c0, h0, h0v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := Slice.len source) (y := from_) (by scalar_tac))
  simp only [h0, bind_ok]
  have e1 : ∃ c1 : Usize, (if c0 > limit then ok limit else ok c0) = ok c1 ∧
      c1.val = min c0.val limit.val := by
    by_cases h : c0 > limit
    · have h' : limit.val < c0.val := h
      exact ⟨limit, by simp only [h, ↓reduceIte], by omega⟩
    · have h' : c0.val ≤ limit.val := by have : ¬ limit.val < c0.val := h; omega
      exact ⟨c0, by simp only [h, ↓reduceIte], by omega⟩
  obtain ⟨c1, h1, h1v⟩ := e1
  simp only [h1, bind_ok]
  obtain ⟨room, hr, hrv⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := Slice.len out) (y := at_) (by scalar_tac))
  simp only [hr, bind_ok]
  have e2 : ∃ c2 : Usize, (if c1 > room then ok room else ok c1) = ok c2 ∧
      c2.val = min c1.val room.val := by
    by_cases h : c1 > room
    · have h' : room.val < c1.val := h
      exact ⟨room, by simp only [h, ↓reduceIte], by omega⟩
    · have h' : c1.val ≤ room.val := by have : ¬ room.val < c1.val := h; omega
      exact ⟨c1, by simp only [h, ↓reduceIte], by omega⟩
  obtain ⟨c2, h2, h2v⟩ := e2
  simp only [h2, bind_ok]
  have lo : out.length = (Slice.len out).val := by simp [Slice.len, Slice.length]
  have ls : source.length = (Slice.len source).val := by simp [Slice.len, Slice.length]
  obtain ⟨e, he, hev⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := at_) (y := c2) (by scalar_tac))
  simp only [he, bind_ok]
  have hm := core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    { start := at_, «end» := e } out (by show at_ ≤ e; scalar_tac)
    (by show e.val ≤ out.length; scalar_tac)
  obtain ⟨⟨s, back⟩, hs, sv, slen, sback⟩ := TableProofs.ok_of_spec hm
  rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs]
  simp only [bind_ok]
  obtain ⟨f, hf', hfv⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := from_) (y := c2) (by scalar_tac))
  simp only [hf', bind_ok]
  have hi := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := from_, «end» := f } source (by show from_ ≤ f; scalar_tac)
    (by show f.val ≤ source.length; scalar_tac)
  obtain ⟨s1, hs1, s1v, s1len⟩ := TableProofs.ok_of_spec hi
  rw [show core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) source
    { start := from_, «end» := f } = core.slice.index.SliceIndexRangeUsizeSlice.index
    { start := from_, «end» := f } source from rfl, hs1]
  simp only [bind_ok]
  obtain ⟨s2, hs2, hs2v⟩ := TableProofs.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s s1
      (by scalar_tac))
  refine ⟨c2, back s2, ?_, ?_, ?_⟩
  · show (core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 >>= fun s2 =>
        ok (c2, back s2)) = _
    rw [hs2]; simp
  · scalar_tac
  · rw [sback, hs2v, s1v]
    simp only [Slice.setSlice!_val, List.slice]
    rw [show f.val - from_.val = c2.val by omega]

/-! ## Formed octets -/

section Formed
variable {B S : Type}

/-- A formed value's `len` is the length of its octets. -/
theorem formed_length (view : B → Slice U8) (o : byte_stream.octets.Octets B)
    (h : Formed view o) : (OctetsProofs.length o).val = (octets view o).length := by
  cases o with
  | Range p =>
    obtain ⟨h1, h2⟩ := h
    have hs : (core.num.Usize.saturating_sub p.end p.start).val = p.end.val - p.start.val := by
      simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
      have b := p.end.hBounds
      simp only [UScalar.val, BitVec.toNat_ofNat] at b ⊢
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [OctetsProofs.length, octets, List.length_map, List.length_take, List.length_drop, hs]
    omega
  | Short s =>
    simp only [Formed] at h
    simp only [OctetsProofs.length, octets, List.length_map, List.length_take]
    omega

/-- A formed value's `bytes` are its octets. -/
theorem bytes_formed (W : World B S) (o : byte_stream.octets.Octets B) (h : Formed W.view o) :
    ∃ sl, byte_stream.octets.Octets.bytes W.asRef o = ok sl ∧
      sl.val.map octet = octets W.view o ∧ sl.val.length = (octets W.view o).length := by
  cases o with
  | Range p =>
    obtain ⟨h1, h2⟩ := h
    have hc : p.start ≤ p.end ∧ p.end.val ≤ (W.view p.bytes).length := ⟨h1, h2⟩
    simp only [byte_stream.octets.Octets.bytes, piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref,
      W.viewed p.bytes, bind_ok, core.slice.Slice.get,
      core.slice.index.SliceIndexRangeUsizeSlice.get, hc, and_self, ↓reduceIte, ok.injEq,
      exists_eq_left']
    simp [octets, List.slice]
  | Short s =>
    simp only [Formed] at h
    have hc : s.len.val ≤ (Array.to_slice s.octets).length := by
      simpa [Array.to_slice, Slice.length] using h
    simp only [byte_stream.octets.Octets.bytes, byte_stream.octets.Short.bytes, lift, bind_ok,
      core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get, hc, ↓reduceIte,
      ok.injEq, exists_eq_left']
    simp [octets, List.slice, Array.to_slice]

/-! ### A segment's payload, read as the `Octets` value it stands for -/

/-- No range is formed. -/
theorem payload_none_formed (view : B → Slice U8) (p : types.Payload B) (h : p.range = none) :
    Formed view (payloadOctets p) := by
  simp [payloadOctets, h, Formed, emptyShort]

/-- A formed payload's `bytes` are its octets. -/
theorem payload_bytes_formed (W : World B S) (p : types.Payload B)
    (h : Formed W.view (payloadOctets p)) :
    ∃ sl, types.Payload.bytes W.asRef p = ok sl ∧
      sl.val.map octet = payload W.view p ∧ sl.val.length = (payload W.view p).length := by
  obtain ⟨range⟩ := p
  cases range with
  | none =>
    refine ⟨Array.to_slice (Std.Array.empty Std.U8), rfl, ?_, ?_⟩ <;>
      simp [payload, payloadOctets, octets, emptyShort, Array.to_slice, Std.Array.empty]
  | some r =>
    obtain ⟨sl, hs, hv, hl⟩ := bytes_formed W (.Range r) h
    exact ⟨sl, hs, hv, hl⟩

end Formed

/-! ## Writing around the ring -/

/-- `x % c` for `x < 2c`. -/
theorem mod_lt_two (x c : Nat) (h : x < 2 * c) : x % c = if x < c then x else x - c := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The distance from `tail` forward to `p` in a ring of `c`. -/
def ahead (tail p c : Nat) : Nat := if tail ≤ p then p - tail else p + c - tail

/-- `push`'s two copies: `first` octets at `tail`, the rest at the front. Place
`p` then holds octet `ahead tail p` of `src` if there is one, and its old
octet otherwise. -/
theorem ring_write {α : Type} (g src : List α) (tail first : Nat) (ht : tail < g.length)
    (hs : src.length ≤ g.length) (hf : first = min src.length (g.length - tail)) (p : Nat)
    (hp : p < g.length) :
    ((g.setSlice! tail (src.take first)).setSlice! 0
        ((src.drop first).take (src.length - first)))[p]? =
      if ahead tail p g.length < src.length then src[ahead tail p g.length]? else g[p]? := by
  have l1 : (src.take first).length = first := by simp [hf]
  have l2 : ((src.drop first).take (src.length - first)).length = src.length - first := by
    simp
  unfold ahead
  by_cases htp : tail ≤ p
  · simp only [htp, ↓reduceIte]
    rw [List.setSlice!_getElem?_same _ _ _ _ (Or.inr (by rw [l2]; omega))]
    by_cases hin : p - tail < first
    · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨htp, by rw [l1]; exact hin, hp⟩,
        List.getElem?_take]
      simp only [hin, ↓reduceIte, show p - tail < src.length by omega]
    · rw [List.setSlice!_getElem?_same _ _ _ _ (Or.inr (by rw [l1]; omega))]
      simp only [show ¬ p - tail < src.length by omega, ↓reduceIte]
  · simp only [htp, ↓reduceIte]
    by_cases hin : p < src.length - first
    · rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨Nat.zero_le _, by rw [l2]; omega,
        by simp; omega⟩, List.getElem?_take, List.getElem?_drop]
      simp only [Nat.sub_zero, hin, ↓reduceIte,
        show p + g.length - tail < src.length by omega,
        show first + p = p + g.length - tail by omega]
    · rw [List.setSlice!_getElem?_same _ _ _ _ (Or.inr (by rw [l2]; omega)),
        List.setSlice!_getElem?_prefix _ _ _ _ (by omega)]
      simp only [show ¬ p + g.length - tail < src.length by omega, ↓reduceIte]

/-- After the ring write at `tail = head + n` (around the ring), the `n + size`
octets from `head` are the old `n`, then `src`. -/
theorem gather_append (g g2 src : List U8) (head n tail : Nat)
    (hl : g2.length = g.length) (hh : head ≤ g.length) (hs : 0 < src.length)
    (hn : n + src.length ≤ g.length) (ht : tail = (head + n) % g.length)
    (key : ∀ p < g.length, g2[p]? =
      if ahead tail p g.length < src.length then src[ahead tail p g.length]? else g[p]?) :
    (List.range (n + src.length)).map (fun i => octet (g2.getD ((head + i) % g2.length) 0#u8)) =
      (List.range n).map (fun i => octet (g.getD ((head + i) % g.length) 0#u8)) ++
        src.map octet := by
  have hc : 0 < g.length := by omega
  have htv : tail = if head + n < g.length then head + n else head + n - g.length := by
    rw [ht]; exact mod_lt_two _ _ (by omega)
  rw [hl, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    have hp : (head + i) % g.length < g.length := Nat.mod_lt _ hc
    have hpv := mod_lt_two (head + i) g.length (by omega)
    simp only [List.getD_eq_getElem?_getD, key _ hp]
    have : ¬ ahead tail ((head + i) % g.length) g.length < src.length := by
      rw [hpv, htv]; unfold ahead; split_ifs <;> omega
    simp only [this, ↓reduceIte]
  · apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [Function.comp_apply, List.getElem_map, List.getElem_range]
    have hp : (head + (n + k)) % g.length < g.length := Nat.mod_lt _ hc
    have hpv := mod_lt_two (head + (n + k)) g.length (by omega)
    have ha : ahead tail ((head + (n + k)) % g.length) g.length = k := by
      rw [hpv, htv]; unfold ahead; split_ifs <;> omega
    simp only [List.getD_eq_getElem?_getD, key _ hp, ha, h1, ↓reduceIte,
      List.getElem?_eq_getElem h1, Option.getD_some]

/-! ## The range slots -/

section Slots
variable {B S : Type} {SLOTS : Usize}

/-- `slot j` is the place `j` after the head, around the slots. -/
theorem ranges_slot_spec (W : World B S) (r : send.Ranges B SLOTS) (hh : r.head.val < SLOTS.val)
    (j : Usize) (hj : j.val < SLOTS.val) :
    ∃ i, send.Ranges.slot W.asRef W.asMut W.clone r j = ok i ∧
      i.val = (r.head.val + j.val) % SLOTS.val := by
  unfold send.Ranges.slot
  obtain ⟨room, hr, hrv⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := SLOTS) (y := r.head) (by omega))
  simp only [hr, bind_ok]
  by_cases hlt : j < room
  · have hlt' : j.val < room.val := hlt
    simp only [hlt, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := r.head) (y := j) (by scalar_tac))
    exact ⟨i, hi, by rw [hiv, Nat.mod_eq_of_lt (by omega)]⟩
  · have hge : room.val ≤ j.val := by
      have : ¬ j.val < room.val := hlt
      omega
    simp only [hlt, ↓reduceIte]
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := j) (y := room) hge)
    refine ⟨i, hi, ?_⟩
    rw [hiv.1, hrv.1, mod_lt_two _ _ (by omega)]
    simp only [show ¬ r.head.val + j.val < SLOTS.val by omega, ↓reduceIte]
    omega

/-- Storing a range in the place after the live ones appends it. -/
theorem liveSlots_store (r : send.Ranges B SLOTS) (hh : r.head.val < SLOTS.val)
    (hl : r.len.val < SLOTS.val) (x : byte_stream.octets.Octets B) (at_ : Usize)
    (hat : at_.val = (r.head.val + r.len.val) % SLOTS.val) (len' : Usize)
    (hlen : len'.val = r.len.val + 1) :
    liveSlots { r with slots := r.slots.set at_ (some x), len := len' } =
      liveSlots r ++ [some x] := by
  have hs : r.slots.val.length = SLOTS.val := r.slots.property
  have hlt : at_.val < SLOTS.val := by rw [hat]; exact Nat.mod_lt _ (by omega)
  unfold liveSlots
  simp only [hlen, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    Array.set_val_eq]
  congr 1
  · apply List.map_congr_left
    intro j hj
    simp only [List.mem_range] at hj
    have hne : (r.head.val + j) % SLOTS.val ≠ at_.val := by
      rw [hat, mod_lt_two _ _ (by omega), mod_lt_two _ _ (by omega)]
      split_ifs <;> omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm]
  · rw [← hat, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
    rfl

/-- The released prefix lies within the ranges' octets. -/
theorem skip_le (W : World B S) (r : send.Ranges B SLOTS) (base : Int) (text : List UInt8)
    (view : RangesView W r base text) :
    r.skip.val ≤ ((liveSlots r).flatMap fun o => (o.map (octets W.view)).getD []).length := by
  rcases view.skip with h | ⟨o, ho, hlt⟩
  · omega
  · cases hl : liveSlots r with
    | nil => rw [hl] at ho; simp at ho
    | cons y ys =>
      rw [hl] at ho
      simp only [List.head?_cons, Option.some.injEq] at ho
      subst ho
      simp only [List.flatMap_cons, Option.map_some, Option.getD_some, List.length_append]
      omega

end Slots

/-! ## A write -/

section Push
variable {B S : Type} {SLOTS : Usize}

/-- `push` takes a write: an empty one, one with a free slot while nothing is
gathered, or one the gather ring has room for. -/
def Takes (r : send.Ranges B SLOTS) (size : Nat) : Prop :=
  size = 0 ∨ (r.gathered.val = 0 ∧ r.len.val < SLOTS.val) ∨
    r.gathered.val + size ≤ r.gather.val.length

/-- The slot path: the write gets the next range slot. -/
theorem push_slot (W : World B S) (r : send.Ranges B SLOTS) (base : Int) (text : List UInt8)
    (view : RangesView W r base text) (o : byte_stream.octets.Octets B) (ho : Formed W.view o)
    (hl : r.len.val < SLOTS.val) (hg : r.gathered.val = 0) (size : Usize)
    (hsize : size.val = (octets W.view o).length)
    (hb : r.bytes.val + (octets W.view o).length ≤ U64.max) :
    ∃ r', (do
        let «at» ← send.Ranges.slot W.asRef W.asMut W.clone r r.len
        massert («at» < SLOTS)
        let (o1, index_mut_back) ← Array.index_mut_usize r.slots «at»
        let a := index_mut_back o1
        let a1 ← Array.update a «at» (some o)
        let i ← r.len + 1#usize
        let i1 ← lift (UScalar.cast .U64 size)
        let i2 ← r.bytes + i1
        ok ((core.result.Result.Ok () : core.result.Result Unit
          (byte_stream.octets.Octets B)), { r with slots := a1, len := i, bytes := i2 })) =
        ok (.Ok (), r') ∧
      r'.gather = r.gather ∧ RangesView W r' base (text ++ octets W.view o) := by
  have hh := view.head
  obtain ⟨at_, hat, hatv⟩ := ranges_slot_spec W r hh r.len hl
  have hlt : at_.val < SLOTS.val := by rw [hatv]; exact Nat.mod_lt _ (by omega)
  have hs : r.slots.val.length = SLOTS.val := r.slots.property
  have hlt' : at_ < SLOTS := hlt
  obtain ⟨⟨o1, back⟩, hm, ho1, hback⟩ := TableProofs.ok_of_spec
    (Array.index_mut_usize_spec r.slots at_ (by scalar_tac))
  obtain ⟨a1, ha1, ha1v⟩ := TableProofs.ok_of_spec
    (Array.update_spec (back o1) at_ (some o) (by scalar_tac))
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := r.len) (y := 1#usize) (by scalar_tac))
  have hcast : (UScalar.cast .U64 size).val = size.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := r.bytes) (y := UScalar.cast .U64 size) (by rw [hcast, hsize]; exact hb))
  have hslots : a1 = r.slots.set at_ (some o) := by
    rw [ha1v, hback, Aeneas.Std.Array.eq_iff]
    simp only [Array.set_val_eq, List.set_set]
  refine ⟨{ r with slots := a1, len := i, bytes := i2 }, ?_, rfl, ?_⟩
  · simp only [hat, massert, hlt', ↓reduceIte, bind_ok, hm, hi, lift, hi2]
    show (Array.update (back o1) at_ (some o) >>= fun a1 => ok (_, _)) = _
    rw [ha1]; simp
  · have hiv' : i.val = r.len.val + 1 := by simpa using hiv
    have live : liveSlots ({ r with slots := a1, len := i, bytes := i2 } : send.Ranges B SLOTS) =
        liveSlots r ++ [some o] := by
      rw [hslots]; exact liveSlots_store r hh hl o at_ hatv i hiv'
    have hlen := skip_le W r base text view
    have hgt : gatherText r = [] := by simp [gatherText, hg]
    refine
      { head := hh
        len := by show i.val ≤ SLOTS.val; omega
        present := ?_
        formed := ?_
        skip := ?_
        gatherHead := view.gatherHead
        gathered := view.gathered
        base := view.base
        bytes := ?_
        text := ?_ }
    · rw [live]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact view.present x hx
      · simp at hx; rw [hx]; rfl
    · rw [live]
      intro x hx y hy
      rcases List.mem_append.mp hx with hx | hx
      · exact view.formed x hx y hy
      · simp at hx; rw [hx] at hy; cases hy; exact ho
    · rcases view.skip with h | ⟨o0, ho0, hlt0⟩
      · exact Or.inl h
      · refine Or.inr ⟨o0, ?_, hlt0⟩
        rw [live, List.head?_append, ho0]; rfl
    · show i2.val = (text ++ octets W.view o).length
      rw [hi2v, hcast, hsize, List.length_append, view.bytes]
    · show text ++ octets W.view o = rangesText W.view
        ({ r with slots := a1, len := i, bytes := i2 } : send.Ranges B SLOTS) ++ gatherText r
      rw [hgt, List.append_nil, view.text, hgt, List.append_nil]
      unfold rangesText
      rw [live, List.flatMap_append, List.drop_append_of_le_length hlen]
      simp

/-- `Ranges::push`, both sides. It returns normally and keeps the gather
ring's length. It takes the write exactly when `Takes` holds, and then
the view holds the text with the write's octets at its end; otherwise it
answers `Err` with the write and leaves the ranges unchanged. -/
theorem push_spec (W : World B S) (r : send.Ranges B SLOTS) (base : Int) (text : List UInt8)
    (view : RangesView W r base text) (o : byte_stream.octets.Octets B) (ho : Formed W.view o)
    (hb : r.bytes.val + (octets W.view o).length ≤ U64.max) :
    ∃ res r', send.Ranges.push W.asRef W.asMut W.clone r o = ok (res, r') ∧
      r'.gather.val.length = r.gather.val.length ∧
      (res = .Ok () ↔ Takes r (octets W.view o).length) ∧
      (res = .Ok () → RangesView W r' base (text ++ octets W.view o)) ∧
      (res ≠ .Ok () → res = .Err o ∧ r' = r) := by
  have hlen : (OctetsProofs.length o).val = (octets W.view o).length := formed_length W.view o ho
  unfold send.Ranges.push
  rw [OctetsProofs.len_spec]
  simp only [bind_ok]
  by_cases h0 : OctetsProofs.length o = 0#usize
  · have hz : (octets W.view o).length = 0 := by rw [← hlen, h0]; rfl
    simp only [h0, ↓reduceIte]
    refine ⟨_, _, rfl, rfl, ⟨fun _ => Or.inl hz, fun _ => rfl⟩, fun _ => ?_, fun h => absurd rfl h⟩
    rw [List.eq_nil_of_length_eq_zero hz, List.append_nil]
    exact view
  simp only [h0, ↓reduceIte]
  have hpos : 0 < (octets W.view o).length := by
    rw [← hlen]
    have : (OctetsProofs.length o).val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simp [e]))
    omega
  by_cases hs : (r.gathered = 0#usize) && (r.len < SLOTS)
  · simp only [hs, ↓reduceIte]
    have hg : r.gathered.val = 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rw [hs.1]; rfl
    have hl : r.len.val < SLOTS.val := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.2
    obtain ⟨r', h, hgather, hview⟩ := push_slot W r base text view o ho hl hg _ hlen hb
    refine ⟨_, r', h, by rw [hgather], ⟨fun _ => Or.inr (Or.inl ⟨hg, hl⟩), fun _ => rfl⟩,
      fun _ => hview, fun h => absurd rfl h⟩
  simp only [hs, Bool.false_eq_true, ↓reduceIte]
  have hgl := view.gathered
  have hgh := view.gatherHead
  have hcap : (alloc.vec.Vec.len r.gather).val = r.gather.val.length := by simp
  obtain ⟨free, hfree, hfreev⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := alloc.vec.Vec.len r.gather) (y := r.gathered) (by scalar_tac))
  simp only [hfree, bind_ok]
  have hnt : ¬ (r.gathered.val = 0 ∧ r.len.val < SLOTS.val) := by
    rintro ⟨a, b⟩
    apply hs
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨UScalar.eq_of_val_eq (by simp [a]), b⟩
  by_cases hbig : OctetsProofs.length o > free
  · have hbig' : free.val < (octets W.view o).length := by rw [← hlen]; exact hbig
    simp only [hbig, ↓reduceIte]
    refine ⟨_, _, rfl, rfl, ⟨fun h => (by cases h), fun h => ?_⟩, fun h => (by cases h),
      fun _ => ⟨rfl, rfl⟩⟩
    rcases h with h | h | h
    · omega
    · exact absurd h hnt
    · omega
  have hfit : (octets W.view o).length ≤ free.val := by
    rw [← hlen]; have : ¬ free.val < (OctetsProofs.length o).val := hbig; omega
  simp only [hbig, ↓reduceIte]
  -- The copy path: the octets go into the gather ring after its `gathered`.
  have hsl : r.gather.slice.val.length = r.gather.val.length := rfl
  have hfit' : r.gathered.val + (octets W.view o).length ≤ r.gather.val.length := by omega
  obtain ⟨tail, htail, ht1, ht2, ht3⟩ := ring_index_spec r.gather_head r.gathered
    (alloc.vec.Vec.len r.gather) (by rw [hcap]; exact hgh) (by rw [hcap]; exact hgl)
  rw [hcap] at ht1 ht2 ht3
  have htlt : tail.val < r.gather.val.length := by
    by_cases hw : r.gather_head.val + r.gathered.val < r.gather.val.length
    · rw [ht1 hw]; omega
    · rw [ht2 (by omega)]; omega
  have htmod : tail.val = (r.gather_head.val + r.gathered.val) % r.gather.val.length := by
    rw [mod_lt_two _ _ (by omega)]
    split
    · exact ht1 ‹_›
    · exact ht2 (by omega)
  obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := alloc.vec.Vec.len r.gather) (y := tail) (by scalar_tac))
  have hmin : ∀ a b : U64, control.min64 a b = ok (if a < b then a else b) := fun a b => by
    unfold control.min64; split <;> rfl
  have e1 := wide (OctetsProofs.length o)
  have e2 := wide i2
  obtain ⟨m, hm, hmv⟩ : ∃ m : U64, (if UScalar.cast .U64 (OctetsProofs.length o) <
      UScalar.cast .U64 i2 then UScalar.cast .U64 (OctetsProofs.length o)
      else UScalar.cast .U64 i2) = m ∧
      m.val = min (octets W.view o).length (r.gather.val.length - tail.val) := by
    refine ⟨_, rfl, ?_⟩
    split
    · rename_i h
      have : (UScalar.cast .U64 (OctetsProofs.length o)).val < (UScalar.cast .U64 i2).val := h
      omega
    · rename_i h
      have : ¬ (UScalar.cast .U64 (OctetsProofs.length o)).val < (UScalar.cast .U64 i2).val := h
      omega
  have hfirst : (UScalar.cast .Usize m).val =
      min (octets W.view o).length (r.gather.val.length - tail.val) := by
    rw [narrow m (by scalar_tac), hmv]
  obtain ⟨s1, hs1, s1o, s1len⟩ := bytes_formed W o ho
  obtain ⟨n1, g1, hc1, hn1, hg1⟩ := copy_into_spec r.gather.slice tail s1 0#usize
    (UScalar.cast .Usize m) (by rw [hsl]; omega) (by scalar_tac)
  have hn1v : n1.val = min (octets W.view o).length (r.gather.val.length - tail.val) := by
    have z : (0#usize : Usize).val = 0 := rfl
    rw [hn1, hfirst, hsl, z]; omega
  have hg1len : g1.val.length = r.gather.val.length := by rw [hg1, List.length_setSlice!]; rfl
  obtain ⟨i5, hi5, hi5v⟩ := TableProofs.ok_of_spec
    (Usize.sub_spec (x := OctetsProofs.length o) (y := n1) (by omega))
  obtain ⟨n2, g2, hc2, hn2, hg2⟩ := copy_into_spec g1 0#usize s1 n1 i5
    (by scalar_tac) (by omega)
  have hn2v : n2.val = (octets W.view o).length -
      min (octets W.view o).length (r.gather.val.length - tail.val) := by
    have z : (0#usize : Usize).val = 0 := rfl
    rw [hn2, hi5v.1, hlen, hn1v, hg1len, s1len, z]; omega
  obtain ⟨i6, hi6, hi6v⟩ := TableProofs.ok_of_spec
    (Usize.add_spec (x := r.gathered) (y := OctetsProofs.length o) (by scalar_tac))
  obtain ⟨i8, hi8, hi8v⟩ := TableProofs.ok_of_spec
    (U64.add_spec (x := r.bytes) (y := UScalar.cast .U64 (OctetsProofs.length o))
      (by rw [e1, hlen]; exact hb))
  have hg2len : g2.val.length = r.gather.val.length := by
    rw [hg2, List.length_setSlice!, hg1len]
  have z0 : (0#usize : Usize).val = 0 := rfl
  refine ⟨.Ok (), { r with bytes := i8, gather := ⟨g2⟩, gathered := i6 }, ?_, ?_,
    ⟨fun _ => Or.inr (Or.inr hfit'), fun _ => rfl⟩, fun _ => ?_, fun h => absurd rfl h⟩
  · simp only [htail, lift, bind_ok, hi2, hmin, hm, alloc.vec.Vec.deref_mut, hs1]
    show (send.copy_into r.gather.slice tail s1 0#usize (UScalar.cast .Usize m) >>=
      fun (p : Usize × Slice U8) => _) = _
    rw [hc1]
    simp only [bind_tc_ok]
    show (OctetsProofs.length o - n1 >>= fun i5 => _) = _
    rw [hi5]
    simp only [bind_tc_ok]
    show (send.copy_into g1 0#usize s1 n1 i5 >>= fun (p : Usize × Slice U8) => _) = _
    rw [hc2]
    simp only [bind_tc_ok]
    show (r.gathered + OctetsProofs.length o >>= fun i6 => _) = _
    rw [hi6]
    simp only [bind_tc_ok, bind_ok, hi8]
  · exact hg2len
  · have hsrc : s1.val.length = (octets W.view o).length := s1len
    have hi6' : i6.val = r.gathered.val + s1.val.length := by rw [hi6v, hlen, hsrc]
    have hg2v : g2.val = ((r.gather.val.setSlice! tail.val (s1.val.take n1.val)).setSlice! 0
        ((s1.val.drop n1.val).take (s1.val.length - n1.val))) := by
      rw [hg2, hg1, z0, List.drop_zero, hn2v, ← hn1v, ← hsrc]
      rfl
    have key : ∀ p < r.gather.val.length, g2.val[p]? =
        if ahead tail.val p r.gather.val.length < s1.val.length
        then s1.val[ahead tail.val p r.gather.val.length]? else r.gather.val[p]? := by
      intro p hp
      rw [hg2v]
      exact ring_write r.gather.val s1.val tail.val n1.val htlt (by rw [hsrc]; omega)
        (by rw [hn1v, hsrc]) p hp
    have gt := gather_append r.gather.val g2.val s1.val r.gather_head.val r.gathered.val tail.val
      hg2len hgh (by omega) (by omega) htmod key
    refine
      { head := view.head
        len := view.len
        present := view.present
        formed := view.formed
        skip := view.skip
        gatherHead := by show r.gather_head.val ≤ g2.val.length; omega
        gathered := by show i6.val ≤ g2.val.length; omega
        base := view.base
        bytes := ?_
        text := ?_ }
    · show i8.val = (text ++ octets W.view o).length
      rw [hi8v, e1, hlen, List.length_append, view.bytes]
    · show text ++ octets W.view o = rangesText W.view r ++
        (List.range i6.val).map (fun i => octet (g2.val.getD ((r.gather_head.val + i) %
          g2.val.length) 0#u8))
      rw [hi6', gt, view.text, s1o]
      unfold gatherText
      simp only [List.append_assoc]

end Push

/-! ## Reset and rebase -/

section Reset
variable {B S : Type} {SLOTS : Usize}

/-- `reset`'s loop drops every live range: it returns normally with no
range left and the gather ring as it was. -/
theorem ranges_reset_loop_spec (r : send.Ranges B SLOTS) (hh : r.head.val < SLOTS.val)
    (hl : r.len.val ≤ SLOTS.val) :
    ∃ a, send.Ranges.reset_loop r = ok (a, 0#usize, r.gather) := by
  generalize hd : r.len.val = d
  induction d generalizing r with
  | zero =>
    unfold send.Ranges.reset_loop
    have : ¬ r.len > 0#usize := by
      intro h; have : 0 < r.len.val := h; omega
    simp only [this, ↓reduceIte]
    have e : r.len = 0#usize := UScalar.eq_of_val_eq (by simp [hd])
    exact ⟨_, by rw [e]⟩
  | succ d ih =>
    unfold send.Ranges.reset_loop
    have hpos : r.len > 0#usize := by show 0 < r.len.val; omega
    simp only [hpos, ↓reduceIte]
    obtain ⟨⟨o, back⟩, hm, -, -⟩ := TableProofs.ok_of_spec
      (Array.index_mut_usize_spec r.slots r.head (by scalar_tac))
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := r.head) (y := 1#usize) (by scalar_tac))
    obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := r.len) (y := 1#usize) (by scalar_tac))
    have hiv' : i.val = r.head.val + 1 := by simpa using hiv
    have hi2v' : i2.val = r.len.val - 1 := by simpa using hi2v.1
    have e : ∃ i1 : Usize, (if i < SLOTS then ok i else ok 0#usize) = ok i1 ∧
        i1.val < SLOTS.val := by
      by_cases h : i < SLOTS
      · exact ⟨i, by simp only [h, ↓reduceIte], h⟩
      · exact ⟨0#usize, by simp only [h, ↓reduceIte], by simp; omega⟩
    obtain ⟨i1, h1, h1v⟩ := e
    simp only [hm, hi, h1, hi2, bind_ok]
    let r1 : send.Ranges B SLOTS :=
      { r with slots := back (core.option.Option.take o).2, head := i1, len := i2 }
    obtain ⟨a, ha⟩ := ih r1 h1v (by show i2.val ≤ SLOTS.val; omega) (by show i2.val = d; omega)
    exact ⟨a, ha⟩

/-- `reset base`: no text is retained, from `base`, and the gather ring is
the one allocated at setup. -/
theorem ranges_reset_spec (W : World B S) (r : send.Ranges B SLOTS) (base0 : Int)
    (text : List UInt8)
    (view : RangesView W r base0 text) (b : U64) :
    ∃ r', send.Ranges.reset W.asRef W.asMut W.clone r b = ok r' ∧
      RangesView W r' (b.val : Int) [] ∧ r'.gather = r.gather := by
  obtain ⟨a, ha⟩ := ranges_reset_loop_spec r view.head view.len
  unfold send.Ranges.reset
  simp only [ha, bind_ok]
  refine ⟨_, rfl, ?_, rfl⟩
  have hs : 0 < SLOTS.val := by have := view.head; omega
  exact
    { head := by simpa using hs
      len := by simp
      present := by simp [liveSlots]
      formed := by simp [liveSlots]
      skip := Or.inl rfl
      gatherHead := by simp
      gathered := by simp
      base := rfl
      bytes := by simp
      text := by simp [rangesText, liveSlots, gatherText] }

/-- `rebase base`: the same text from a new position. -/
theorem ranges_rebase_spec (W : World B S) (r : send.Ranges B SLOTS) (base0 : Int)
    (text : List UInt8)
    (view : RangesView W r base0 text) (b : U64) :
    ∃ r', send.Ranges.rebase W.asRef W.asMut W.clone r b = ok r' ∧
      RangesView W r' (b.val : Int) text ∧ r'.gather = r.gather :=
  ⟨_, rfl, { view with base := rfl }, rfl⟩

end Reset

#print axioms ring_index_spec
#print axioms copy_into_spec
#print axioms bytes_formed
#print axioms push_spec
#print axioms ranges_reset_spec
#print axioms ranges_rebase_spec

end TcpEngineRefines
