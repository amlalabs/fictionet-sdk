import DhcpClientAccept
import DhcpEngineSpec.ClientOfferBytes

/-! # Whose reply it is

`identified_spec`: the translated `identified` is the identity part of
`replyMatches` (RFC 6842 section 3, RFC 2131 section 4.1): when the reply
carries a client identifier, it is the configured one; otherwise 'htype'
and the first 'hlen' octets of 'chaddr' are the configured hardware type
and address. `reads_build` gives the index `input` builds before it
asks, and `matches_spec` puts the transaction test in front: the two
together are `replyMatches`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-- The loop of `same` from element `i`, for an element equality `inst`
that decides equality. -/
theorem same_loop_spec {T : Type} [DecidableEq T] (inst : Same T)
    (hs : ∀ x y, inst.same x y = ok (decide (x = y))) (a b : Slice T)
    (hab : a.val.length = b.val.length) :
    ∀ (k : Nat) (eq : Bool) (i : Usize), a.val.length - i.val ≤ k → i.val ≤ a.val.length →
      same_loop inst a b eq i = ok (eq && decide (a.val.drop i.val = b.val.drop i.val)) := by
  have hlen : (Slice.len a).val = a.val.length := by simp
  intro k
  induction k with
  | zero =>
    intro eq i hk hle
    have hge : ¬ i < Slice.len a := by rw [UScalar.lt_equiv, hlen]; omega
    rw [same_loop]
    simp only [hge, ↓reduceIte]
    have ha : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    have hb : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [ha, hb]
  | succ k ih =>
    intro eq i hk hle
    by_cases hi : i.val < a.val.length
    · have hlt : i < Slice.len a := by rw [UScalar.lt_equiv, hlen]; exact hi
      obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec a i hi)
      obtain ⟨y, hy, hyv⟩ := ok_of_spec (Slice.index_usize_spec b i
        (by simp only [Slice.length]; omega))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi2' : i2.val = i.val + 1 := by rw [hi2v]; rfl
      have hda : a.val.drop i.val = x :: a.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hi, ← hxv]
      have hdb : b.val.drop i.val = y :: b.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons (by omega), ← hyv]
      rw [same_loop]
      simp only [hlt, ↓reduceIte, hx, hy, bind_ok, hs, hi2]
      rw [ih _ i2 (by omega) (by omega), hda, hdb, hi2']
      simp only [List.cons.injEq, Bool.decide_and, Bool.and_assoc]
    · have hge : ¬ i < Slice.len a := by rw [UScalar.lt_equiv, hlen]; omega
      rw [same_loop]
      simp only [hge, ↓reduceIte]
      have ha : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      have hb : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [ha, hb]

/-- `same`: the two slices hold the same elements. -/
theorem same_eq {T : Type} [DecidableEq T] (inst : Same T)
    (hs : ∀ x y, inst.same x y = ok (decide (x = y))) (a b : Slice T) :
    same inst a b = ok (decide (a.val = b.val)) := by
  unfold same
  by_cases hl : a.val.length = b.val.length
  · have heq : Slice.len a = Slice.len b := UScalar.eq_of_val_eq (by simp [hl])
    have hne : ¬ (Slice.len a != Slice.len b) = true := by simp [heq]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [same_loop_spec inst hs a b hl a.val.length true 0#usize (by simp) (by simp)]
    simp
  · have hne : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro e
      apply hl
      have := congrArg UScalar.val e
      simpa using this
    simp only [hne, ↓reduceIte]
    have : a.val ≠ b.val := fun e => hl (by rw [e])
    simp [this]

theorem same_u8 (x y : U8) : U8.Insts.Fictionet_engine_dhcpSame.same x y = ok (decide (x = y)) :=
  rfl

theorem same_u16 (x y : U16) : U16.Insts.Fictionet_engine_dhcpSame.same x y = ok (decide (x = y)) :=
  rfl

theorem same_u32 (x y : U32) : U32.Insts.Fictionet_engine_dhcpSame.same x y = ok (decide (x = y)) :=
  rfl

theorem same_pair (x y : U32 × U32) :
    PairU32U32.Insts.Fictionet_engine_dhcpSame.same x y = ok (decide (x = y)) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp [PairU32U32.Insts.Fictionet_engine_dhcpSame.same]

/-- `same` of octets. -/
theorem same_spec (a b : Slice U8) :
    same U8.Insts.Fictionet_engine_dhcpSame a b = ok (decide (a.val = b.val)) :=
  same_eq _ same_u8 a b

/-- The `hlen` of a decoded message is at most 16 (RFC 2131 section 2,
Figure 1; the decoder rejects more). -/
theorem decoded_hlen {B : Type} {bytes : B → Slice U8} {m : Received B} (h : Decoded bytes m) :
    m.reading.header.hlen.val ≤ 16 := by
  obtain ⟨rd, hd, hm, -⟩ := decoded_wire h
  obtain ⟨ov, fs, ss, hf, -, hmsg⟩ := DhcpEngineSpec.ClientOfferBytes.decode_shape hd
  have h1 : rd.msg.hlen = Dhcp.byteAt (DhcpDecode.wire (bytes m.payload)) 2 := by
    rw [hmsg]; rfl
  have h2 : rd.msg.hlen = DhcpRead.ofW m.reading.header.hlen := by rw [hm]; rfl
  have := hf.hlen
  rw [← h1, h2, DhcpRead.ofW_toNat] at this
  omega

theorem octets_eq_iff (l l' : List U8) : l.map DhcpRead.ofW = l'.map DhcpRead.ofW ↔ l = l' := by
  constructor
  · intro h
    have := congrArg (List.map DhcpRead.toW) h
    simpa [List.map_map, Function.comp_def] using this
  · intro h; rw [h]

theorem octs_beq (id : alloc.vec.Vec U8) (l : List U8) :
    (some (octs id) == some (l.map DhcpRead.ofW)) = decide (id.val = l) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Option.some.injEq]
  exact octets_eq_iff _ _

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {bytes : B → Slice U8}

/-- The identity half of `replyMatches` (RFC 6842 section 3). -/
def identity (c : DhcpEngineSpec.ClientConfig) (m : DhcpEngineSpec.Message) : Bool :=
  match m.clientId with
  | none => m.htype == c.htype && m.hwAddr == c.hwAddr
  | some id => c.clientId == some id

/-- `replyMatches` is the transaction test, then `identity`. -/
theorem replyMatches_identity (c : DhcpEngineSpec.ClientConfig) (a : DhcpEngineSpec.ClientState)
    (m : DhcpEngineSpec.Message) :
    DhcpEngineSpec.replyMatches c a m = (m.xid == a.xid && identity c m) := rfl

/-- `identified`: the identity half of `replyMatches`. Only the scratch
buffer changes. -/
theorem identified_spec {c : DhcpEngineSpec.ClientConfig} (hb : AsBytes inst bytes)
    (s : Client B OFFERS OUT) (hf : Fixed c s) (m : Received B) (hd : Decoded bytes m)
    (hr : Reads s bytes m) :
    ∃ sc, Client.identified inst cl s m = ok (identity c (msgOf bytes m), { s with scratch := sc }) ∧
      sc.val.length = s.scratch.val.length := by
  have hc := hf.config
  obtain ⟨r, sc, hloc, hlen, hv⟩ := client_locate_spec (cl := cl) hb s m 61#u8 hr
  have hcid : (msgOf bytes m).clientId = Dhcp.collect (instsOf bytes m) (DhcpRead.ofW 61#u8) := by
    rw [msgOf_eq hd]; rfl
  have hht : (msgOf bytes m).htype = w8 m.reading.header.htype := by rw [msgOf_eq hd]; rfl
  have hhw : (msgOf bytes m).hwAddr =
      (Dhcp.slice (DhcpDecode.wire (bytes m.payload)) 28 16).take m.reading.header.hlen.val := by
    rw [msgOf_eq hd]; rfl
  -- The hardware test, shared by `Absent` and `NoRoom`.
  have hw_test : ∀ (sc' : alloc.vec.Vec U8),
      (if m.reading.header.htype != s.config.htype then ok (false, { s with scratch := sc' })
      else do
        let bytes1 ← inst.as_ref m.payload
        let hw ← fictionet_proto_dhcp.dhcp.chaddr bytes1
        let i ← lift (UScalar.cast .Usize m.reading.header.hlen)
        let s1 ← core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) hw { «end» := i }
        let b ← same U8.Insts.Fictionet_engine_dhcpSame s1 (alloc.vec.Vec.deref s.config.hw_addr)
        ok (b, { s with scratch := sc' })) =
        ok ((msgOf bytes m).htype == c.htype && (msgOf bytes m).hwAddr == c.hwAddr,
          { s with scratch := sc' }) := by
    intro sc'
    rw [hht, hhw, hc.htype, hc.hwAddr]
    by_cases hty : m.reading.header.htype = s.config.htype
    · have hne : ¬ (m.reading.header.htype != s.config.htype) = true := by simp [hty]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hb m.payload, bind_ok]
      obtain ⟨hw, hhw1, hhwv⟩ := DhcpValues.chaddr_spec (bytes m.payload)
        (by have := hr.long; omega)
      have hhwl : hw.val.length = 16 := by
        have := congrArg List.length hhwv
        simp only [List.length_map, Dhcp.slice, List.length_take, List.length_drop] at this
        have := hr.long
        omega
      have hhl := decoded_hlen hd
      have hj : (UScalar.cast .Usize m.reading.header.hlen).val = m.reading.header.hlen.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      obtain ⟨sl, hsl, hslv⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          { «end» := UScalar.cast .Usize m.reading.header.hlen } hw
          (by simp only [Slice.length]; omega))
      have hsl' : sl.val = hw.val.take m.reading.header.hlen.val := by
        rw [hslv.1, List.slice, Nat.sub_zero, List.drop_zero, hj]
      have hsl2 : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) hw
          { «end» := UScalar.cast .Usize m.reading.header.hlen } = ok sl := hsl
      simp only [hhw1, bind_ok, lift, hsl2, same_spec]
      have hderef : (alloc.vec.Vec.deref s.config.hw_addr).val = s.config.hw_addr.val := by
        simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
      rw [hderef, hsl', hty]
      have hmap : (Dhcp.slice (DhcpDecode.wire (bytes m.payload)) 28 16).take
          m.reading.header.hlen.val = (hw.val.take m.reading.header.hlen.val).map DhcpRead.ofW := by
        rw [List.map_take, hhwv]; rfl
      have key : (w8 s.config.htype == w8 s.config.htype &&
          ((hw.val.take m.reading.header.hlen.val).map DhcpRead.ofW == octs s.config.hw_addr)) =
          decide (hw.val.take m.reading.header.hlen.val = s.config.hw_addr.val) := by
        rw [Bool.eq_iff_iff]
        simp only [beq_self_eq_true, Bool.true_and, beq_iff_eq, decide_eq_true_eq, octs, w8]
        exact octets_eq_iff _ _
      rw [hmap, key]
    · have hne : (m.reading.header.htype != s.config.htype) = true := by simp [hty]
      simp only [hne, ↓reduceIte]
      have : (w8 m.reading.header.htype == w8 s.config.htype) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun e => hty (w8_inj e)
      rw [this, Bool.false_and]
  unfold Client.identified
  rw [hloc, bind_ok]
  unfold identity
  cases r with
  | Absent =>
    rw [hcid, hv]
    exact ⟨sc, hw_test sc, hlen⟩
  | NoRoom => exact hv.elim
  | At pos n =>
    obtain ⟨hfit, hcv⟩ := hv
    rw [hcid, hcv, hc.clientId]
    refine ⟨sc, ?_, hlen⟩
    dsimp only
    cases hid : s.config.client_id with
    | none => simp [hid]
    | some id =>
      obtain ⟨i, hi', hiv⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := n) (by scalar_tac))
      have hiv' : i.val = pos.val + n.val := hiv
      obtain ⟨sl, hsl, hslv⟩ := DhcpValues.range_index (bytes m.payload) pos i (by omega)
        (by omega)
      have hderef : (alloc.vec.Vec.deref id).val = id.val := by
        simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
      have hsl2 : core.slice.index.SliceIndexRangeUsizeSlice.index { start := pos, «end» := i }
          (bytes m.payload) = ok sl := hsl
      rw [Option.map_some, DhcpValues.area, octs_beq]
      simp [hid, hb m.payload, hi', hsl2, same_spec, hderef, hslv, hiv']
  | Held n =>
    obtain ⟨hn, hcv⟩ := hv
    rw [hcid, hcv, hc.clientId]
    refine ⟨sc, ?_, hlen⟩
    dsimp only
    cases hid : s.config.client_id with
    | none => simp [hid]
    | some id =>
      obtain ⟨sl, hsl, hslv⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } sc.slice
          (by simpa [Slice.length, alloc.vec.Vec.val] using hn))
      have hsl' : sl.val = sc.val.take n.val := by
        rw [hslv.1, List.slice, Nat.sub_zero, List.drop_zero]; rfl
      have hderef : (alloc.vec.Vec.deref id).val = id.val := by
        simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
      rw [Option.map_some, octs_beq]
      simp [hid, alloc.vec.Vec.index, hsl, same_spec, hderef, hsl']

/-- The transaction test of `replyMatches` on the reading's 'xid'. -/
theorem xid_test {m : Received B} (hd : Decoded bytes m) (x : U32) :
    ((msgOf bytes m).xid == w32 x) = decide (m.reading.header.xid = x) := by
  rw [msgOf_xid hd, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact w32_eq_iff _ _

/-- The index `input` builds for a decoded message reads it. -/
theorem reads_build {c : DhcpEngineSpec.ClientConfig} (s : Client B OFFERS OUT) (hf : Fixed c s)
    (m : Received B) (hd : Decoded bytes m) :
    ∃ idx, fictionet_proto_dhcp.dhcp.Index.build s.index (bytes m.payload) m.reading.overload =
        ok idx ∧ Reads { s with index := idx } bytes m := by
  obtain ⟨hl, hm⟩ := decoded_length hd
  obtain ⟨idx, h, hi⟩ := DhcpIndex.build_spec s.index (bytes m.payload) m.reading.overload hl hm
  exact ⟨idx, h, hl, by simp only [hf.scratch]; exact hm, hi⟩

/-- The front of `input` for a message of this transaction: the index of
the message, then `identified`, which is the identity half of
`replyMatches`. The state keeps everything but the index and the scratch
buffer, which reads the message afterwards. -/
theorem identified_after_build {c : DhcpEngineSpec.ClientConfig} (hb : AsBytes inst bytes)
    (s : Client B OFFERS OUT) (hf : Fixed c s) (m : Received B) (hd : Decoded bytes m) :
    ∃ idx sc, fictionet_proto_dhcp.dhcp.Index.build s.index (bytes m.payload) m.reading.overload =
        ok idx ∧
      Client.identified inst cl { s with index := idx } m =
        ok (identity c (msgOf bytes m), { s with index := idx, scratch := sc }) ∧
      sc.val.length = s.scratch.val.length ∧ Reads { s with index := idx, scratch := sc } bytes m := by
  obtain ⟨idx, h, hr⟩ := reads_build s hf m hd
  have hf' : Fixed c { s with index := idx } := hf
  obtain ⟨sc, hi, hl⟩ := identified_spec (cl := cl) hb { s with index := idx } hf' m hd hr
  exact ⟨idx, sc, h, hi, hl, hr.scratch sc hl⟩

end Client

end DhcpClient

#print axioms DhcpClient.same_spec
#print axioms DhcpClient.decoded_hlen
#print axioms DhcpClient.identified_spec
#print axioms DhcpClient.identified_after_build
