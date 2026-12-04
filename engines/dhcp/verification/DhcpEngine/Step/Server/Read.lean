import DhcpEngine.Lemmas.Server.Step
import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Values.ValidLoops
import DhcpEngine.Effect.Values.Address
import DhcpDecodeExact

/-! # The server reads a request as the RFC spec does

`read_contract` proves `DhcpServerStep.ReadContract`: the request
`Request::read` (`engines/dhcp/src/server/request.rs`) returns is the spec's
reading `msgOf` of the payload (`Dhcp.decode`, RFC 2131 sections 2 to 4.1,
RFC 2132, RFC 3396 section 7), field by field (`ReqOf`); the key
`Request::key` gives is the spec's `Message.key` (RFC 2131 section 4.2);
and `Request::requests` is the spec's `Message.requests` (RFC 2132 section
9.8).

One lemma per translated function, each proved from its callees' lemmas:
`value_spec`, `gather_spec`, `address_spec`, `duration_spec`,
`scalars_spec`, `lists_spec`, `chaddr_spec`, `read_spec`, `key_spec`,
`requests_spec`. The joined values go into the joined-value arena, three
regions of 65507 octets (the longest message the codec decodes, so any
joined value fits one): options 54, 50 and 51, each read as soon as it is
gathered, then option 55 in the first region, 60 in the second and 61 in
the third. The
codec's theorems (`DhcpDecode.decode_spec`, `DhcpRfc.accepted`,
`DhcpDecode.option_spec`, `DhcpRfc.direction_rfc`) give the reading of the
payload. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerStep

namespace DhcpServerRead

/-! ## The spec's reading of a payload the codec accepts -/

/-- The spec's octets of a payload are the codec's. -/
theorem octs_eq (sl : Slice U8) : octs sl.val = DhcpDecode.wire sl := rfl

/-- A message the spec reads has a hardware address length of at most 16
(RFC 2131 section 2, Figure 1). -/
theorem decode_hlen {b : Dhcp.Bytes} {rd : Dhcp.Reading} (h : Dhcp.decode b = .ok rd) :
    rd.msg.hlen.toNat ≤ 16 := by
  obtain ⟨hl, h65, hop, h16, hck, -, o, hoi, fi, si, hex, h52, v, hv, t, ht⟩ :=
    Dhcp.decode_ok_facts h
  obtain ⟨o', hoi', hfi, hsi⟩ := hex
  obtain rfl := Dhcp.overloadIs_unique hoi' hoi
  have hf : DhcpSpecFacts.FixedOk b := ⟨by unfold Dhcp.lenOk at hl; omega, h65, hop, h16, hck⟩
  have hfs : ∃ fs : Dhcp.AreaScan, DhcpSpecFacts.FileIs b o' fs ∧ fs.insts = fi := by
    unfold DhcpSpecFacts.FileIs
    by_cases hu : Dhcp.usesFile o' = true
    · simp only [hu, ↓reduceIte] at hfi ⊢
      obtain ⟨s, hs, hsi⟩ := hfi
      exact ⟨s, hs, hsi⟩
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hfi ⊢
      exact ⟨⟨[], []⟩, rfl, hfi.symm⟩
  have hss : ∃ ss : Dhcp.AreaScan, DhcpSpecFacts.SnameIs b o' ss ∧ ss.insts = si := by
    unfold DhcpSpecFacts.SnameIs
    by_cases hu : Dhcp.usesSname o' = true
    · simp only [hu, ↓reduceIte] at hsi ⊢
      obtain ⟨s, hs, hsi⟩ := hsi
      exact ⟨s, hs, hsi⟩
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hsi ⊢
      exact ⟨⟨[], []⟩, rfl, hsi.symm⟩
  obtain ⟨fs, hfs, rfl⟩ := hfs
  obtain ⟨ss, hss, rfl⟩ := hss
  obtain ⟨rd', hrd', hm'⟩ := DhcpSpecFacts.decode_ok b hf o' fs ss
    ⟨⟨hoi.2.1, hoi.2.2⟩, hfs, hss⟩ h52 v hv t ht
  rw [h, Except.ok.injEq] at hrd'
  rw [hrd', hm']
  exact Nat.le_of_not_lt h16

/-- The spec's reading of a payload the translated `decode` accepts: the
message `msgOf` gives, with the codec's fixed fields and type. -/
theorem msg_spec (sl : Slice U8) (m : dhcp.Message) (hd : dhcp.decode sl = ok (.Ok m)) :
    ∃ rd, Dhcp.decode (octs sl.val) = .ok rd ∧ msgOf (octs sl.val) = rd.msg ∧
      rd.msg = DhcpDecode.messageOf (DhcpDecode.wire sl) m ∧
      rd.msg.msgType = some (DhcpDecode.typeOf m.kind) ∧ 240 ≤ sl.val.length := by
  obtain ⟨r, hr, hv⟩ := DhcpDecode.decode_spec sl
  rw [hd, Result.ok.injEq] at hr
  subst hr
  obtain ⟨rd, hrd, hmsg, htype⟩ := hv
  obtain ⟨-, -, -, hl, -⟩ := DhcpRfc.accepted sl m hd
  refine ⟨rd, hrd, ?_, hmsg, htype, hl⟩
  unfold msgOf
  rw [octs_eq, hrd]

/-! ## Slices and arrays -/

/-- The first `n` octets of an array, written in place. -/
theorem prefix_mut {N : Usize} (a : Array U8 N) (n : Usize) (hn : n.val ≤ N.val) :
    ∃ s back, core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := n } = ok (s, back) ∧
      s.val.length = n.val ∧
      ∀ src : Slice U8, src.val.length = n.val → (back src).val.take n.val = src.val := by
  have hle : n.val ≤ (Array.to_slice a).length := by
    simp [Array.to_slice, Slice.length, a.property, hn]
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, hle, ↓reduceIte, bind_tc_ok]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · simp [List.slice, Array.to_slice, a.property, hn]
  · intro src hsrc
    rw [Array.from_slice_val _ _ (by simp [Array.to_slice, a.property])]
    simp [List.setSlice!, Array.to_slice, a.property, hsrc, hn]

/-- The first `n` octets of an array, read in place. -/
theorem prefix_index {N : Usize} (a : Array U8 N) (n : Usize) (hn : n.val ≤ N.val) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := n } = ok s ∧
      s.val = a.val.take n.val := by
  have hle : n.val ≤ (Array.to_slice a).length := by
    simp [Array.to_slice, Slice.length, a.property, hn]
  simp only [Array.index_SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, hle, ↓reduceIte]
  exact ⟨_, rfl, by simp [List.slice, Array.to_slice]⟩

/-- An array's octets as a slice. -/
theorem to_slice_length {N : Usize} (a : Array U8 N) : (Array.to_slice a).val.length = N.val := by
  simp [Array.to_slice, a.property]

/-! ## The joined-value arena -/

theorem region_val : server.request.REGION_BYTES.val = 65507 := by
  unfold server.request.REGION_BYTES
  rfl

theorem client_id_val : server.request.CLIENT_ID_START.val = 131014 := by
  unfold server.request.CLIENT_ID_START
  rfl

/-- Writing at `a` keeps the octets before `i ≤ a`. -/
theorem take_setSlice_le (l sub : List U8) (a i : Nat) (hi : i ≤ a)
    (h : a + sub.length ≤ l.length) : (l.setSlice! a sub).take i = l.take i := by
  rw [DhcpEncode.setSlice_eq_append l sub a h, List.append_assoc,
    List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left hi]

/-- A value inside the first `i` octets reads the same from them. -/
theorem valueOf_take (l : List U8) (x : server.request.Octets) (i : Nat)
    (h : x.start.val + x.length.val ≤ i) : valueOf (l.take i) x = valueOf l x := by
  unfold valueOf
  rw [List.drop_take, List.take_take]
  congr 1
  omega

theorem octetsOf_take (l : List U8) (x : server.request.Octets) (i : Nat)
    (h : x.start.val + x.length.val ≤ i) : octetsOf (l.take i) x = octetsOf l x := by
  unfold octetsOf
  rw [valueOf_take l x i h]

/-- `Octets::value`: the value's octets in the arena. -/
theorem value_spec (o : server.request.Octets) (j : Slice U8)
    (h : o.start.val + o.length.val ≤ j.val.length) :
    ∃ s, server.request.Octets.value o j = ok s ∧ s.val = valueOf j.val o := by
  unfold server.request.Octets.value
  obtain ⟨e, he, hev⟩ := Library.ok_of_spec
    (Usize.add_spec (x := o.start) (y := o.length) (by have := j.property; scalar_tac))
  rw [he, bind_ok]
  have hev' : e.val = o.start.val + o.length.val := by simpa using hev
  obtain ⟨r, hr, hrv⟩ := DhcpValues.range_index j o.start e (by omega) (by omega)
  refine ⟨r, hr, ?_⟩
  rw [hrv]
  simp only [List.slice, valueOf, hev']
  congr 1
  omega

/-- `gather`: the joined value of `code` (RFC 3396 section 7) the spec reads
in the payload, gathered into the 65507-octet region of the arena from
`start`; the arena keeps its length and every octet before `start`. -/
theorem gather_spec (payload : Slice U8) (m : dhcp.Message) (code : U8) (arena : Slice U8)
    (start : Usize) (hd : dhcp.decode payload = ok (.Ok m))
    (hroom : start.val + 65507 ≤ arena.val.length) :
    ∃ x arena', server.request.gather payload m.overload code arena start =
        ok (some x, arena') ∧
      arena'.val.length = arena.val.length ∧
      (∀ i, i ≤ start.val → arena'.val.take i = arena.val.take i) ∧
      x.start.val + x.length.val ≤ start.val + 65507 ∧ (x.present = false → x.length.val = 0) ∧
      (msgOf (octs payload.val)).opts (oct code) = octetsOf arena'.val x := by
  obtain ⟨rd, -, hmo, hmsg, -, hl⟩ := msg_spec payload m hd
  obtain ⟨-, -, -, -, hmax⟩ := DhcpRfc.accepted payload m hd
  unfold server.request.gather
  obtain ⟨e, he, hev⟩ := Library.ok_of_spec
    (Usize.add_spec (x := start) (y := server.request.REGION_BYTES) (by
      have := arena.property; rw [region_val]; scalar_tac))
  have hev' : e.val = start.val + 65507 := by rw [hev, region_val]
  rw [he, bind_ok]
  obtain ⟨reg, back, hreg, hregv, hback⟩ :=
    DhcpValues.range_index_mut arena start e (by omega) (by omega)
  have hregl : reg.val.length = 65507 := by
    rw [hregv]; simp [List.slice]; omega
  simp only [hreg, bind_ok, uncurry]
  obtain ⟨r, out', ho, hlen', hv⟩ := DhcpDecode.option_spec payload m.overload code reg hl
    (by omega)
  simp only [ho, bind_ok, uncurry]
  have hopts : (msgOf (octs payload.val)).opts (oct code) =
      Dhcp.collect (DhcpDecode.instsR (DhcpDecode.wire payload) (DhcpDecode.ovOf m.overload))
        (DhcpRead.ofW code) := by
    rw [hmo, hmsg]
    rfl
  have hbl : (back out').val.length = arena.val.length := by
    rw [hback]; simp
  have hbt : ∀ i, i ≤ start.val → (back out').val.take i = arena.val.take i := by
    intro i hi
    rw [hback]
    exact take_setSlice_le _ _ _ _ hi (by omega)
  rw [hopts]
  cases r with
  | Absent =>
    refine ⟨_, _, rfl, hbl, hbt, by simp [server.request.Octets.ABSENT],
      fun _ => by simp [server.request.Octets.ABSENT], ?_⟩
    · rw [hv]; simp [octetsOf, server.request.Octets.ABSENT]
  | Held n =>
    obtain ⟨hn, hval⟩ := hv
    refine ⟨_, _, rfl, hbl, hbt, (by simp only; omega), (fun h => by cases h), ?_⟩
    rw [hval]
    simp only [octetsOf, ↓reduceIte, valueOf]
    rw [hback, DhcpEncode.setSlice_eq_append _ _ _ (by omega), List.append_assoc,
      List.drop_append_of_le_length (by simp; omega)]
    have hd0 : (arena.val.take start.val).length = start.val := by simp; omega
    rw [List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.take_append_of_le_length (by omega)]
    rfl
  | NoRoom => exact hv.elim

/-! ## Addresses and durations -/

theorem addr_value (msg : Dhcp.Message) (c : UInt8) (hk : Dhcp.kindOf c = some .addr)
    (v : Dhcp.Bytes) (hv : msg.opts c = some v) :
    msg.addrOpt c = if v.length = 4 then some (Dhcp.word32 v 0) else none := by
  unfold Dhcp.Message.addrOpt Dhcp.Message.value
  rw [hv, hk]
  by_cases h4 : v.length = 4 <;> simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h4]

/-- The spec reads option 51 (`Kind.duration`) as the big-endian word of a
four-octet value, 0xffffffff infinity, and refuses any other length (RFC
2132 sections 2, 9.2). -/
theorem duration_value (msg : Dhcp.Message) (v : Dhcp.Bytes) (hv : msg.opts 51 = some v) :
    msg.durationOpt 51 =
      if v.length = 4 then some (Dhcp.Duration.ofWord (Dhcp.word32 v 0)) else none := by
  unfold Dhcp.Message.durationOpt Dhcp.Message.value
  rw [hv, show Dhcp.kindOf 51 = some .duration from rfl]
  by_cases h4 : v.length = 4 <;> simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h4]

/-- The spec's word of a value's four octets is the arena's word at its
start. -/
theorem word32_value (l : List U8) (x : server.request.Octets) (h4 : x.length.val = 4) :
    Dhcp.word32 (octs (valueOf l x)) 0 = Dhcp.word32 (octs l) x.start.val := by
  simp only [Dhcp.word32, Dhcp.byteAt, valueOf, octs, h4, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_take, List.getElem?_drop]
  simp

/-- `be32` at the value's start: the spec's word of its four octets. -/
theorem word_spec (x : server.request.Octets) (j : Slice U8) (h4 : x.length.val = 4)
    (hin : x.start.val + x.length.val ≤ j.val.length) :
    ∃ w, values.be32 j x.start = ok w ∧ ip w = Dhcp.word32 (octs (valueOf j.val x)) 0 := by
  obtain ⟨w, hw, hwv⟩ := DhcpEngineValues.values_be32_spec j x.start (by omega)
  refine ⟨w, hw, ?_⟩
  rw [word32_value j.val x h4, octs_eq, DhcpDecode.word32_wire j x.start.val (by omega)]
  unfold ip
  rw [hwv]

/-- `address`: an address option as the server reads it is the spec's
(`AddrRel`). -/
theorem address_spec (o : server.request.Octets) (j : Slice U8) (msg : Dhcp.Message) (c : UInt8)
    (hk : Dhcp.kindOf c = some .addr) (hv : msg.opts c = octetsOf j.val o)
    (hin : o.start.val + o.length.val ≤ j.val.length) :
    ∃ a, server.request.address o j = ok a ∧ AddrRel a (msg.opts c) (msg.addrOpt c) := by
  unfold server.request.address
  cases hp : o.present with
  | false =>
    have hn : msg.opts c = none := by rw [hv]; simp [octetsOf, hp]
    refine ⟨_, rfl, ?_⟩
    simp only [AddrRel]
    refine ⟨hn, ?_⟩
    unfold Dhcp.Message.addrOpt Dhcp.Message.value
    rw [hn]
  | true =>
    have hv' : msg.opts c = some (octs (valueOf j.val o)) := by
      rw [hv]; simp [octetsOf, hp]
    have hlen : (octs (valueOf j.val o)).length = o.length.val := by
      simp [octs, valueOf]; omega
    simp only [↓reduceIte]
    rw [addr_value msg c hk _ hv', hlen, hv']
    by_cases h4 : o.length = 4#usize
    · have h4' : o.length.val = 4 := by rw [h4]; rfl
      obtain ⟨w, hw, hwv⟩ := word_spec o j h4' hin
      rw [ite_eq_left_of_eq_true _ _ (eq_true h4), hw, bind_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [AddrRel, Option.isSome_some, h4', ↓reduceIte, hwv, and_self]
    · have h4' : o.length.val ≠ 4 := fun e => h4 (UScalar.eq_of_val_eq e)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
      refine ⟨_, rfl, ?_⟩
      simp only [AddrRel, Option.isSome_some, h4', ↓reduceIte, and_self]

/-- A translated duration as the spec's. -/
theorem durOf_eq (d : Duration) : durOf d = DhcpEngineValues.specDuration d := by
  cases d <;> rfl

/-- `duration`: option 51 as the server reads it is the spec's
`durationOpt 51`. -/
theorem duration_spec (o : server.request.Octets) (j : Slice U8) (msg : Dhcp.Message)
    (hv : msg.opts 51 = octetsOf j.val o) (hin : o.start.val + o.length.val ≤ j.val.length) :
    ∃ d, server.request.duration o j = ok d ∧ msg.durationOpt 51 = d.map durOf := by
  unfold server.request.duration
  cases hp : o.present with
  | false =>
    have hn : msg.opts 51 = none := by rw [hv]; simp [octetsOf, hp]
    refine ⟨_, rfl, ?_⟩
    unfold Dhcp.Message.durationOpt Dhcp.Message.value
    rw [hn]
    rfl
  | true =>
    have hv' : msg.opts 51 = some (octs (valueOf j.val o)) := by
      rw [hv]; simp [octetsOf, hp]
    have hlen : (octs (valueOf j.val o)).length = o.length.val := by
      simp [octs, valueOf]; omega
    simp only [↓reduceIte]
    rw [duration_value msg _ hv', hlen]
    by_cases h4 : o.length = 4#usize
    · have h4' : o.length.val = 4 := by rw [h4]; rfl
      obtain ⟨w, hw, hwv⟩ := word_spec o j h4' hin
      obtain ⟨d, hd, hdv⟩ := DhcpEngineValues.duration_of_spec w
      rw [ite_eq_left_of_eq_true _ _ (eq_true h4), hw, bind_ok, hd, bind_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [h4', ↓reduceIte, Option.map_some, durOf_eq, hdv]
      rw [← hwv]
      rfl
    · have h4' : o.length.val ≠ 4 := fun e => h4 (UScalar.eq_of_val_eq e)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
      exact ⟨_, rfl, by simp [h4']⟩

/-! ## The options the server reads -/

/-- `scalars`: options 54, 50 and 51 as the spec reads them; the arena
keeps its length. -/
theorem scalars_spec (payload : Slice U8) (m : dhcp.Message) (arena : Slice U8)
    (hd : dhcp.decode payload = ok (.Ok m)) (hroom : 196521 ≤ arena.val.length) :
    ∃ s arena', server.request.scalars payload m.overload arena = ok (some s, arena') ∧
      arena'.val.length = arena.val.length ∧
      AddrRel s.server_id ((msgOf (octs payload.val)).opts 54)
        (msgOf (octs payload.val)).serverId ∧
      AddrRel s.requested ((msgOf (octs payload.val)).opts 50)
        (msgOf (octs payload.val)).requestedIp ∧
      (msgOf (octs payload.val)).durationOpt 51 = s.lease.map durOf := by
  unfold server.request.scalars
  obtain ⟨x1, a1, h1, hl1, -, hs1, -, hv1⟩ :=
    gather_spec payload m 54#u8 arena 0#usize hd (by simp; omega)
  simp only [h1, bind_ok, uncurry]
  obtain ⟨s1, hs1', hr1⟩ := address_spec x1 a1 _ 54 rfl hv1 (by simp at hs1; omega)
  simp only [hs1', bind_ok]
  obtain ⟨x2, a2, h2, hl2, -, hs2, -, hv2⟩ :=
    gather_spec payload m 50#u8 a1 0#usize hd (by simp; omega)
  simp only [h2, bind_ok, uncurry]
  obtain ⟨s2, hs2', hr2⟩ := address_spec x2 a2 _ 50 rfl hv2 (by simp at hs2; omega)
  simp only [hs2', bind_ok]
  obtain ⟨x3, a3, h3, hl3, -, hs3, -, hv3⟩ :=
    gather_spec payload m 51#u8 a2 0#usize hd (by simp; omega)
  simp only [h3, bind_ok, uncurry]
  obtain ⟨d, hd3, hdv⟩ := duration_spec x3 a3 _ hv3 (by simp at hs3; omega)
  simp only [hd3, bind_ok]
  exact ⟨_, _, rfl, by omega, hr1, hr2, hdv⟩

/-- `lists`: options 55, 60 and 61 as the spec reads them, each in its
region of the arena, which keeps its length. -/
theorem lists_spec (payload : Slice U8) (m : dhcp.Message) (arena : Slice U8)
    (hd : dhcp.decode payload = ok (.Ok m)) (hroom : 196521 ≤ arena.val.length) :
    ∃ l arena', server.request.lists payload m.overload arena = ok (some l, arena') ∧
      arena'.val.length = arena.val.length ∧
      (msgOf (octs payload.val)).opts 55 = octetsOf arena'.val l.prl ∧
      (msgOf (octs payload.val)).opts 60 = octetsOf arena'.val l.class ∧
      (msgOf (octs payload.val)).opts 61 = octetsOf arena'.val l.client_id ∧
      l.prl.start.val + l.prl.length.val ≤ arena'.val.length ∧
      l.class.start.val + l.class.length.val ≤ arena'.val.length ∧
      l.client_id.start.val + l.client_id.length.val ≤ arena'.val.length ∧
      (l.prl.present = false → l.prl.length.val = 0) ∧
      (l.class.present = false → l.class.length.val = 0) ∧
      (l.client_id.present = false → l.client_id.length.val = 0) := by
  unfold server.request.lists
  obtain ⟨x1, a1, h1, hl1, -, hs1, ha1, hv1⟩ :=
    gather_spec payload m 55#u8 arena 0#usize hd (by simp; omega)
  simp only [h1, bind_ok, uncurry]
  obtain ⟨x2, a2, h2, hl2, ht2, hs2, ha2, hv2⟩ :=
    gather_spec payload m 60#u8 a1 server.request.REGION_BYTES hd (by rw [region_val]; omega)
  simp only [h2, bind_ok, uncurry]
  obtain ⟨x3, a3, h3, hl3, ht3, hs3, ha3, hv3⟩ :=
    gather_spec payload m 61#u8 a2 server.request.CLIENT_ID_START hd
      (by rw [client_id_val]; omega)
  simp only [h3, bind_ok, uncurry]
  rw [region_val] at ht2 hs2
  rw [client_id_val] at ht3 hs3
  simp only [show (0#usize : Usize).val = 0 from rfl] at hs1
  have hp1 : octetsOf a3.val x1 = octetsOf a1.val x1 := by
    rw [← octetsOf_take a3.val x1 65507 (by omega), ht3 65507 (by omega),
      ht2 65507 (by omega), octetsOf_take a1.val x1 65507 (by omega)]
  have hp2 : octetsOf a3.val x2 = octetsOf a2.val x2 := by
    rw [← octetsOf_take a3.val x2 131014 (by omega), ht3 131014 (by omega),
      octetsOf_take a2.val x2 131014 (by omega)]
  refine ⟨_, _, rfl, by omega, hv1.trans hp1.symm, hv2.trans hp2.symm, hv3, ?_, ?_, ?_,
    ha1, ha2, ha3⟩
  · simp only; omega
  · simp only; omega
  · simp only; omega

/-- `chaddr`: the 16 octets of 'chaddr' (RFC 2131 Figure 1). -/
theorem chaddr_spec (payload : Slice U8) (hl : 44 ≤ payload.val.length) :
    ∃ a, server.request.chaddr payload = ok a ∧
      octs a.val = Dhcp.slice (octs payload.val) 28 16 := by
  unfold server.request.chaddr
  obtain ⟨s, hs, hsv⟩ := DhcpValues.chaddr_spec payload hl
  have hsl : s.val.length = 16 := by
    have := congrArg List.length hsv
    simp [Dhcp.slice] at this
    omega
  simp only [lift, Array.to_slice_mut, bind_ok, uncurry, hs,
    DhcpEncode.copy_from_slice_ok (Array.to_slice (Array.repeat 16#usize 0#u8)) s
      (by rw [to_slice_length, hsl]; rfl)]
  refine ⟨_, rfl, ?_⟩
  rw [Array.from_slice_val _ _ (by rw [hsl]; rfl)]
  exact hsv

/-! ## The request -/

/-- The spec allows no maximum message size below 576 (RFC 2132 section
9.10). -/
theorem max_size (msg : Dhcp.Message) : ∀ n, msg.u16Opt 57 = some n → 576 ≤ n.toNat := by
  intro n h
  unfold Dhcp.Message.u16Opt Dhcp.Message.value at h
  rw [show Dhcp.kindOf 57 = some (.u16Min 576) from rfl] at h
  cases hv : msg.opts 57 with
  | none => simp [hv] at h
  | some v =>
    simp only [hv, Dhcp.Kind.decode] at h
    split at h <;> simp_all

/-- 'op' and the message type agree (RFC 2131 section 3): the spec's
`directionOk` as `ReqOf` states it. -/
theorem direction_of (msg : Dhcp.Message) (t : Dhcp.MessageType) (ht : msg.msgType = some t)
    (h : DhcpDirection.directionOk msg = true) : (msg.op = .bootRequest) = t.fromClient := by
  unfold DhcpDirection.directionOk at h
  rw [ht] at h
  cases hop : msg.op <;> cases hf : t.fromClient <;> simp_all

/-- `Request::read`, into a joined-value arena of at least 196521 octets:
the arena keeps its length; a request it returns is the spec's reading of
the payload, field by field, with options 55, 60 and 61 in the arena; and
it returns none only for a payload the spec does not read, or reads with
'op' against the message type. -/
theorem read_spec (payload arena : Slice U8) (o : Option server.request.Request)
    (arena' : Slice U8) (hroom : 196521 ≤ arena.val.length)
    (h : server.request.Request.read payload arena = ok (o, arena')) :
    arena'.val.length = arena.val.length ∧
    match o with
    | some r => ReqOf r (msgOf (octs payload.val)) arena'.val
    | none => (∃ e, Dhcp.decode (octs payload.val) = .error e) ∨
        ∃ rd, Dhcp.decode (octs payload.val) = .ok rd ∧
          Dhcp.Deviation.opMismatch ∈ rd.deviations := by
  unfold server.request.Request.read at h
  obtain ⟨dr, hdr, hdv⟩ := DhcpDecode.decode_spec payload
  rw [hdr, bind_ok] at h
  cases dr with
  | Err e =>
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, Or.inl ⟨_, by rw [octs_eq]; exact hdv⟩⟩
  | Ok m =>
  obtain ⟨rd0, okq, hrd0, hdir, hiff⟩ := DhcpRfc.direction_rfc payload m hdr
  simp only [hdir, bind_ok] at h
  cases okq with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, Or.inr ⟨rd0, by rw [octs_eq]; exact hrd0, ?_⟩⟩
    by_contra hn
    exact absurd (hiff.mpr hn) (by simp)
  | true =>
  obtain ⟨s2, a1, hs, hl1, hsid, hreq, hlease⟩ := scalars_spec payload m arena hdr hroom
  simp only [↓reduceIte, hs, bind_ok, uncurry] at h
  obtain ⟨l, a2, hlo, hl2, hprl, hclass, hcid, hpi, hci, hii, hpa, hca, hia⟩ :=
    lists_spec payload m a1 hdr (by omega)
  obtain ⟨rd, hrd, hmo, hmsg, htype, hl⟩ := msg_spec payload m hdr
  obtain ⟨a, ha, hav⟩ := chaddr_spec payload (by omega)
  simp only [hlo, bind_ok, uncurry, ha, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨by omega, ?_⟩
  have hrd' : rd0 = rd := by
    have e := hrd0.symm.trans hrd
    exact Except.ok.inj e
  subst hrd'
  have hdok : DhcpDirection.directionOk rd0.msg = true :=
    (DhcpDirection.decode_direction hrd).mp (hiff.mp rfl)
  have hM : msgOf (octs payload.val) = DhcpDecode.messageOf (DhcpDecode.wire payload) m :=
    hmo.trans hmsg
  have hhlen := decode_hlen hrd
  rw [hmsg] at hhlen
  have hop : msgOf (octs payload.val) = DhcpDecode.messageOf (DhcpDecode.wire payload) m := hM
  refine ⟨?op, ?type, ?dir, ?htype, ?hlen, hhlen, ?hops, ?xid, ?bc, ?res, ?ci, ?yi, ?si, ?gi,
    ?ch, hsid, hreq, hlease, hprl, hclass, hcid, hpi, hci, hii, hpa, hca, hia, max_size _,
    ⟨_, rd0, hrd, hmo.symm⟩⟩
  case op =>
    rw [hop]
    show (if m.header.op = 1#u8 then Dhcp.Op.bootRequest else .bootReply) = .bootRequest ↔
      m.header.op = 1#u8
    by_cases h1 : m.header.op = 1#u8 <;> simp [h1]
  case type => rw [hmo]; exact htype
  case dir => rw [hmo]; exact direction_of _ _ htype hdok
  case ch => rw [hop, hav]; rfl
  all_goals (rw [hop]; rfl)

/-- `Request::key`, for a client identifier of at most 255 octets: the
client identifier when the request has one, else 'htype' and the first
'hlen' octets of 'chaddr' (RFC 2131 section 4.2, `Message.key`). -/
theorem key_spec (r : server.request.Request) (m : Dhcp.Message) (j : Slice U8)
    (hr : ReqOf r m j.val) (hcl : r.client_id.length.val ≤ 255) :
    ∃ k, server.request.Request.key r j = ok k ∧ keyOf k = m.key ∧ k.length.val ≤ 255 := by
  unfold server.request.Request.key
  cases hp : r.client_id.present with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨s, back, hs, hsl, hback⟩ :=
      prefix_mut server.Key.EMPTY.octets r.client_id.length (by simpa using hcl)
    obtain ⟨s1, hs1, hs1v⟩ := value_spec r.client_id j hr.clientIdIn
    have hs1l : s1.val.length = r.client_id.length.val := by
      rw [hs1v]
      have := hr.clientIdIn
      simp [valueOf]
      omega
    simp only [hs, hs1, DhcpEncode.copy_from_slice_ok s s1 (hsl.trans hs1l.symm), bind_ok,
      uncurry]
    refine ⟨_, rfl, ?_, hcl⟩
    simp only [keyOf, Dhcp.Message.key, hr.clientId, octetsOf, hp, ↓reduceIte, hback s1 hs1l,
      hs1v]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    have hcast : (UScalar.cast .Usize r.header.hlen : Usize).val = r.header.hlen.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have h1 := hr.hlenLe
      have h2 := DhcpEngineValues.usize_big32
      simp [UScalarTy.numBits]
      omega
    obtain ⟨s, back, hs, hsl, hback⟩ := prefix_mut server.Key.EMPTY.octets
      (UScalar.cast .Usize r.header.hlen) (by rw [hcast]; have := hr.hlenLe; simp; omega)
    obtain ⟨s1, hs1, hs1v⟩ := prefix_index r.chaddr
      (UScalar.cast .Usize r.header.hlen) (by rw [hcast]; have := hr.hlenLe; simp; omega)
    have hs1l : s1.val.length = (UScalar.cast .Usize r.header.hlen : Usize).val := by
      rw [hs1v, List.length_take, r.chaddr.property, hcast]
      have := hr.hlenLe
      simp
      omega
    simp only [hs, hs1, DhcpEncode.copy_from_slice_ok s s1 (hsl.trans hs1l.symm), bind_ok,
      uncurry]
    refine ⟨_, rfl, ?_, by rw [hcast]; have := hr.hlenLe; omega⟩
    have hn : m.opts 61 = none := by rw [hr.clientId]; simp [octetsOf, hp]
    have hk2 : octs ((back s1).val.take (UScalar.cast .Usize r.header.hlen : Usize).val) =
        (octs r.chaddr.val).take (oct r.header.hlen).toNat := by
      rw [hback s1 hs1l, hs1v, hcast, octs, octs, List.map_take]
      rfl
    simp only [keyOf, Dhcp.Message.key, hn, Dhcp.Message.hwAddr, hr.htype, hr.chaddr, hr.hlen,
      hk2]

/-- An octet as the spec's is the octet. -/
theorem oct_inj {a b : U8} : oct a = oct b ↔ a = b := by
  constructor
  · intro h
    have e := congrArg UInt8.toNat h
    exact UScalar.eq_of_val_eq e
  · rintro rfl
    rfl

/-- The loop of `requests`: whether the list from `i` holds `code`. -/
theorem requests_loop_spec (code : U8) (list : Slice U8) :
    ∀ k (i : Usize), list.val.length - i.val = k → i.val ≤ list.val.length →
      server.request.Request.requests_loop code list i =
        ok (((list.val.drop i.val).map oct).contains (oct code)) := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    have hi' : i.val = list.val.length := by omega
    rw [server.request.Request.requests_loop]
    have hc : ¬ i < Slice.len list := by scalar_tac
    simp [hc, hi']
  | succ k ih =>
    intro i hk hi
    have hlt : i.val < list.val.length := by omega
    rw [server.request.Request.requests_loop]
    have hc : i < Slice.len list := by scalar_tac
    simp only [hc, ↓reduceIte, DhcpArea.idx list i hlt, bind_ok]
    split
    · next he =>
      rw [List.drop_eq_getElem_cons hlt]
      simp [he]
    · next he =>
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi3v' : i3.val = i.val + 1 := by simpa using hi3v
      rw [hi3, bind_ok, ih i3 (by omega) (by omega), hi3v']
      have key : oct code ∈ (list.val.drop (i.val + 1)).map oct ↔
          oct code ∈ (list.val.drop i.val).map oct := by
        rw [List.drop_eq_getElem_cons hlt, List.map_cons, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · exact absurd (oct_inj.mp h).symm he
          · exact h
      congr 1
      exact Bool.eq_iff_iff.mpr (by simpa using key)

/-- `Request::requests`: whether the parameter request list holds `code`
(RFC 2132 section 9.8, `Message.requests`). -/
theorem requests_spec (r : server.request.Request) (m : Dhcp.Message) (j : Slice U8)
    (hr : ReqOf r m j.val) (c : U8) :
    server.request.Request.requests r j c = ok (m.requests (oct c)) := by
  unfold server.request.Request.requests
  obtain ⟨s, hs, hsv⟩ := value_spec r.prl j hr.prlIn
  rw [hs, bind_ok, requests_loop_spec c s _ 0#usize rfl (by simp)]
  unfold Dhcp.Message.requests Dhcp.Message.prl
  rw [hr.prl, hsv]
  unfold octetsOf
  cases hp : r.prl.present
  · simp [valueOf, hr.prlAbsent hp]
  · simp [octs]

/-! ## The contract -/

/-- `Request::read` accepts only the spec's readings, and its key and
request list are the spec's. -/
theorem read_contract : ReadContract := by
  intro payload arena o arena' hroom h
  obtain ⟨hl, hv⟩ := read_spec payload arena o arena' hroom h
  refine ⟨hl, ?_⟩
  cases o with
  | none => exact hv
  | some r =>
    refine ⟨hv, fun jsl hj hcl => ?_, fun jsl hj c => ?_⟩
    · exact key_spec r _ jsl (hj ▸ hv) hcl
    · exact requests_spec r _ jsl (hj ▸ hv) c

#print axioms read_contract

end DhcpServerRead
