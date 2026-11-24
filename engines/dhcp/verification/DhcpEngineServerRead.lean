import DhcpEngineServerStep
import DhcpEngineValues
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
`joined_spec`, `address_spec`, `duration_spec`, `scalars_spec`,
`lists_spec`, `chaddr_spec`, `read_spec`, `key_spec`, `requests_spec`. The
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

/-! ## Options -/

/-- An option the server read holds the spec's joined value `v`: present
exactly when the message has one, its first `length` octets the value, no
longer than 255 octets, and empty when absent. -/
structure Holds (o : server.request.Octets) (v : Option Dhcp.Bytes) : Prop where
  value : v = octetsOf o
  len : o.length.val ≤ 255
  absent : o.present = false → o.length.val = 0

theorem option_max : server.request.OPTION_BYTES_MAX = 255#usize := by
  unfold server.request.OPTION_BYTES_MAX
  rfl

/-- `Octets::value`: the first `length` octets. -/
theorem value_spec (o : server.request.Octets) (h : o.length.val ≤ 255) :
    ∃ s, server.request.Octets.value o = ok s ∧ s.val = o.bytes.val.take o.length.val := by
  unfold server.request.Octets.value
  exact prefix_index o.bytes o.length h

/-- `joined`: the joined value of `code` (RFC 3396 section 7) the spec reads
in the payload, gathered through the scratch buffer; none only when it is
longer than 255 octets. -/
theorem joined_spec (payload : Slice U8) (m : dhcp.Message) (code : U8) (scratch : Slice U8)
    (hd : dhcp.decode payload = ok (.Ok m)) (hroom : payload.val.length ≤ scratch.val.length) :
    ∃ o scratch', server.request.joined payload m.overload code scratch = ok (o, scratch') ∧
      scratch'.val.length = scratch.val.length ∧
      match o with
      | some x => Holds x ((msgOf (octs payload.val)).opts (oct code))
      | none => ∃ v, (msgOf (octs payload.val)).opts (oct code) = some v ∧ 255 < v.length := by
  obtain ⟨rd, -, hmo, hmsg, -, hl⟩ := msg_spec payload m hd
  obtain ⟨r, out', ho, hlen', hv⟩ := DhcpDecode.option_spec payload m.overload code scratch hl hroom
  have hopts : (msgOf (octs payload.val)).opts (oct code) =
      Dhcp.collect (DhcpDecode.instsR (DhcpDecode.wire payload) (DhcpDecode.ovOf m.overload))
        (DhcpRead.ofW code) := by
    rw [hmo, hmsg]
    rfl
  rw [hopts]
  unfold server.request.joined
  simp only [ho, bind_ok, uncurry]
  cases r with
  | Absent =>
    refine ⟨_, _, rfl, hlen', ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hv]
      simp [octetsOf, server.request.Octets.ABSENT]
    · simp [server.request.Octets.ABSENT]
    · intro _
      simp [server.request.Octets.ABSENT]
  | Held n =>
    obtain ⟨hn, hval⟩ := hv
    by_cases hbig : n > server.request.OPTION_BYTES_MAX
    · simp only [hbig, ↓reduceIte]
      refine ⟨_, _, rfl, hlen', _, hval, ?_⟩
      rw [option_max] at hbig
      have : 255 < n.val := hbig
      simp [Nat.min_eq_left hn]
      omega
    · simp only [hbig, ↓reduceIte]
      rw [option_max] at hbig
      have hn255 : n.val ≤ 255 := Nat.le_of_not_lt hbig
      obtain ⟨s, back, hs, hsl, hback⟩ :=
        prefix_mut server.request.Octets.ABSENT.bytes n (by simpa using hn255)
      obtain ⟨s1, hs1, hs1v⟩ := DhcpEncode.range_to_index out' n hn
      have hs1l : s1.val.length = n.val := by rw [hs1v, List.length_take]; omega
      simp only [hs, hs1, DhcpEncode.copy_from_slice_ok s s1 (hsl.trans hs1l.symm), bind_ok,
        uncurry]
      refine ⟨_, _, rfl, hlen', ?_, hn255, fun h => by cases h⟩
      rw [hval]
      simp only [octetsOf, ↓reduceIte, hback s1 hs1l, hs1v]
      rfl
  | NoRoom => exact hv.elim

/-! ## Addresses and durations -/

/-- The spec reads an address option (`Kind.addr`) as the big-endian word
of a four-octet value, and refuses any other length (RFC 2132 sections 2,
9.1, 9.7). -/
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

/-- An option's value as the spec's octets has the option's length. -/
theorem octets_length (o : server.request.Octets) (h : o.length.val ≤ 255) :
    (octs (o.bytes.val.take o.length.val)).length = o.length.val := by
  simp [octs, o.bytes.property, h]

/-- `word`: the big-endian word of the first four octets. -/
theorem word_spec (o : server.request.Octets) (h4 : o.length.val = 4) :
    ∃ w, server.request.word o = ok w ∧
      ip w = Dhcp.word32 (octs (o.bytes.val.take o.length.val)) 0 := by
  unfold server.request.word
  have hl := to_slice_length o.bytes
  obtain ⟨w, hw, hwv⟩ := DhcpEngineValues.values_be32_spec (Array.to_slice o.bytes) 0#usize
    (by simp at hl ⊢)
  simp only [lift, bind_ok]
  refine ⟨w, hw, ?_⟩
  have hword := DhcpDecode.word32_wire (Array.to_slice o.bytes) 0 (by simp at hl ⊢)
  unfold ip
  rw [hwv, show (0#usize).val = 0 from rfl, ← hword, h4]
  simp [Dhcp.word32, Dhcp.byteAt, DhcpDecode.wire, octs, oct, DhcpRead.ofW,
    List.getD_eq_getElem?_getD, Array.to_slice]

/-- `address`: an address option as the server reads it is the spec's
(`AddrRel`). -/
theorem address_spec (o : server.request.Octets) (msg : Dhcp.Message) (c : UInt8)
    (hk : Dhcp.kindOf c = some .addr) (h : Holds o (msg.opts c)) :
    ∃ a, server.request.address o = ok a ∧ AddrRel a (msg.opts c) (msg.addrOpt c) := by
  unfold server.request.address
  cases hp : o.present with
  | false =>
    have hn : msg.opts c = none := by rw [h.value]; simp [octetsOf, hp]
    refine ⟨_, rfl, ?_⟩
    simp only [AddrRel]
    refine ⟨hn, ?_⟩
    unfold Dhcp.Message.addrOpt Dhcp.Message.value
    rw [hn]
  | true =>
    have hv : msg.opts c = some (octs (o.bytes.val.take o.length.val)) := by
      rw [h.value]; simp [octetsOf, hp]
    simp only [↓reduceIte]
    rw [addr_value msg c hk _ hv, octets_length o h.len, hv]
    by_cases h4 : o.length = 4#usize
    · have h4' : o.length.val = 4 := by rw [h4]; rfl
      obtain ⟨w, hw, hwv⟩ := word_spec o h4'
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
theorem duration_spec (o : server.request.Octets) (msg : Dhcp.Message)
    (h : Holds o (msg.opts 51)) :
    ∃ d, server.request.duration o = ok d ∧ msg.durationOpt 51 = d.map durOf := by
  unfold server.request.duration
  cases hp : o.present with
  | false =>
    have hn : msg.opts 51 = none := by rw [h.value]; simp [octetsOf, hp]
    refine ⟨_, rfl, ?_⟩
    unfold Dhcp.Message.durationOpt Dhcp.Message.value
    rw [hn]
    rfl
  | true =>
    have hv : msg.opts 51 = some (octs (o.bytes.val.take o.length.val)) := by
      rw [h.value]; simp [octetsOf, hp]
    simp only [↓reduceIte]
    rw [duration_value msg _ hv, octets_length o h.len]
    by_cases h4 : o.length = 4#usize
    · have h4' : o.length.val = 4 := by rw [h4]; rfl
      obtain ⟨w, hw, hwv⟩ := word_spec o h4'
      obtain ⟨d, hd, hdv⟩ := DhcpEngineValues.duration_of_spec w
      rw [ite_eq_left_of_eq_true _ _ (eq_true h4), hw, bind_ok, hd, bind_ok]
      refine ⟨_, rfl, ?_⟩
      rw [h4'] at hwv
      simp only [h4', ↓reduceIte, Option.map_some, durOf_eq, hdv]
      rw [← hwv]
      rfl
    · have h4' : o.length.val ≠ 4 := fun e => h4 (UScalar.eq_of_val_eq e)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
      exact ⟨_, rfl, by simp [h4']⟩

/-! ## The options the server reads -/

/-- `scalars`: options 54, 50 and 51 as the spec reads them. -/
theorem scalars_spec (payload : Slice U8) (m : dhcp.Message) (scratch : Slice U8)
    (hd : dhcp.decode payload = ok (.Ok m)) (hroom : payload.val.length ≤ scratch.val.length) :
    ∃ o scratch', server.request.scalars payload m.overload scratch = ok (o, scratch') ∧
      scratch'.val.length = scratch.val.length ∧
      ∀ s, o = some s →
        AddrRel s.server_id ((msgOf (octs payload.val)).opts 54)
          (msgOf (octs payload.val)).serverId ∧
        AddrRel s.requested ((msgOf (octs payload.val)).opts 50)
          (msgOf (octs payload.val)).requestedIp ∧
        (msgOf (octs payload.val)).durationOpt 51 = s.lease.map durOf := by
  unfold server.request.scalars
  obtain ⟨o1, sc1, h1, hl1, hv1⟩ := joined_spec payload m 54#u8 scratch hd hroom
  simp only [h1, bind_ok, uncurry]
  cases o1 with
  | none => exact ⟨_, _, rfl, hl1, fun s h => by cases h⟩
  | some x1 =>
    obtain ⟨a1, ha1, hr1⟩ := address_spec x1 _ 54 rfl hv1
    obtain ⟨o2, sc2, h2, hl2, hv2⟩ := joined_spec payload m 50#u8 sc1 hd (by omega)
    simp only [ha1, h2, bind_ok, uncurry]
    cases o2 with
    | none => exact ⟨_, _, rfl, by omega, fun s h => by cases h⟩
    | some x2 =>
      obtain ⟨a2, ha2, hr2⟩ := address_spec x2 _ 50 rfl hv2
      obtain ⟨o3, sc3, h3, hl3, hv3⟩ := joined_spec payload m 51#u8 sc2 hd (by omega)
      simp only [ha2, h3, bind_ok, uncurry]
      cases o3 with
      | none => exact ⟨_, _, rfl, by omega, fun s h => by cases h⟩
      | some x3 =>
        obtain ⟨d, hd3, hdv⟩ := duration_spec x3 _ hv3
        simp only [hd3, bind_ok]
        refine ⟨_, _, rfl, by omega, ?_⟩
        rintro s ⟨⟩
        exact ⟨hr1, hr2, hdv⟩

/-- `lists`: options 55, 60 and 61 as the spec reads them. -/
theorem lists_spec (payload : Slice U8) (m : dhcp.Message) (scratch : Slice U8)
    (hd : dhcp.decode payload = ok (.Ok m)) (hroom : payload.val.length ≤ scratch.val.length) :
    ∃ o scratch', server.request.lists payload m.overload scratch = ok (o, scratch') ∧
      ∀ l, o = some l →
        Holds l.prl ((msgOf (octs payload.val)).opts 55) ∧
        Holds l.class ((msgOf (octs payload.val)).opts 60) ∧
        Holds l.client_id ((msgOf (octs payload.val)).opts 61) := by
  unfold server.request.lists
  obtain ⟨o1, sc1, h1, hl1, hv1⟩ := joined_spec payload m 55#u8 scratch hd hroom
  simp only [h1, bind_ok, uncurry]
  cases o1 with
  | none => exact ⟨_, _, rfl, fun s h => by cases h⟩
  | some x1 =>
    obtain ⟨o2, sc2, h2, hl2, hv2⟩ := joined_spec payload m 60#u8 sc1 hd (by omega)
    simp only [h2, bind_ok, uncurry]
    cases o2 with
    | none => exact ⟨_, _, rfl, fun s h => by cases h⟩
    | some x2 =>
      obtain ⟨o3, sc3, h3, -, hv3⟩ := joined_spec payload m 61#u8 sc2 hd (by omega)
      simp only [h3, bind_ok, uncurry]
      cases o3 with
      | none => exact ⟨_, _, rfl, fun s h => by cases h⟩
      | some x3 =>
        refine ⟨_, _, rfl, ?_⟩
        rintro l ⟨⟩
        exact ⟨hv1, hv2, hv3⟩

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

/-- `Request::read`: a request it returns is the spec's reading of the
payload, field by field; its parameter request list and client identifier
are the spec's options 55 and 61; its client identifier is at most
`id_max` octets and the payload at most 1472. -/
theorem read_spec (payload : Slice U8) (idmax : Usize) (r : server.request.Request)
    (h : server.request.Request.read payload idmax = ok (some r)) :
    ReqOf r (msgOf (octs payload.val)) ∧ Holds r.prl ((msgOf (octs payload.val)).opts 55) ∧
      r.client_id.length.val ≤ idmax.val ∧ payload.val.length ≤ 1472 := by
  unfold server.request.Request.read at h
  have hmax : server.request.REQUEST_BYTES_MAX = 1472#usize := by
    unfold server.request.REQUEST_BYTES_MAX
    rfl
  by_cases hbig : Slice.len payload > server.request.REQUEST_BYTES_MAX
  · simp only [hbig, ↓reduceIte] at h
    simp at h
  simp only [hbig, ↓reduceIte] at h
  have hle : payload.val.length ≤ 1472 := by
    rw [hmax] at hbig
    scalar_tac
  obtain ⟨dr, hdr, -⟩ := DhcpDecode.decode_spec payload
  rw [hdr, bind_ok] at h
  cases dr with
  | Err e => simp at h
  | Ok m =>
  obtain ⟨rd0, okq, hrd0, hdir, hiff⟩ := DhcpRfc.direction_rfc payload m hdr
  simp only [hdir, bind_ok] at h
  cases okq with
  | false => simp at h
  | true =>
  have hroom : payload.val.length ≤
      (Array.to_slice (Array.repeat 1472#usize 0#u8)).val.length := by
    rw [to_slice_length]; exact hle
  obtain ⟨so, sc1, hs, -, hsv⟩ := scalars_spec payload m _ hdr hroom
  simp only [↓reduceIte, lift, Array.to_slice_mut, bind_ok, uncurry, hs] at h
  cases so with
  | none => simp at h
  | some s2 =>
  obtain ⟨lo, sc2, hlo, hlv⟩ := lists_spec payload m (Array.to_slice (Array.from_slice
    (Array.repeat 1472#usize 0#u8) sc1)) hdr (by rw [to_slice_length]; exact hle)
  simp only [hlo, bind_ok, uncurry] at h
  cases lo with
  | none => simp at h
  | some l =>
  by_cases hid : l.client_id.length > idmax
  · simp [hid] at h
  obtain ⟨rd, hrd, hmo, hmsg, htype, hl⟩ := msg_spec payload m hdr
  obtain ⟨a, ha, hav⟩ := chaddr_spec payload (by omega)
  simp only [hid, ↓reduceIte, ha, bind_ok, Result.ok.injEq, Option.some.injEq] at h
  subst h
  have hrd' : rd0 = rd := by
    have e := hrd0.symm.trans hrd
    exact Except.ok.inj e
  subst hrd'
  have hdok : DhcpDirection.directionOk rd0.msg = true :=
    (DhcpDirection.decode_direction hrd).mp (hiff.mp rfl)
  have hM : msgOf (octs payload.val) = DhcpDecode.messageOf (DhcpDecode.wire payload) m :=
    hmo.trans hmsg
  obtain ⟨hsid, hreq, hlease⟩ := hsv s2 rfl
  obtain ⟨hprl, hclass, hcid⟩ := hlv l rfl
  have hhlen := decode_hlen hrd
  rw [hmsg] at hhlen
  have hop : msgOf (octs payload.val) = DhcpDecode.messageOf (DhcpDecode.wire payload) m := hM
  refine ⟨⟨?op, ?type, ?dir, ?htype, ?hlen, hhlen, ?hops, ?xid, ?bc, ?res, ?ci, ?yi, ?si, ?gi,
    ?ch, hsid, hreq, hlease, hprl.value, hclass.value, hcid.value, hprl.len, hclass.len,
    hcid.len, max_size _, ⟨_, rd0, hrd, hmo.symm⟩⟩, hprl, Nat.le_of_not_lt hid, hle⟩
  case op =>
    rw [hop]
    show (if m.header.op = 1#u8 then Dhcp.Op.bootRequest else .bootReply) = .bootRequest ↔
      m.header.op = 1#u8
    by_cases h1 : m.header.op = 1#u8 <;> simp [h1]
  case type => rw [hmo]; exact htype
  case dir => rw [hmo]; exact direction_of _ _ htype hdok
  case ch => rw [hop, hav]; rfl
  all_goals (rw [hop]; rfl)

/-- `Request::key`: the client identifier when the request has one, else
'htype' and the first 'hlen' octets of 'chaddr' (RFC 2131 section 4.2,
`Message.key`). -/
theorem key_spec (r : server.request.Request) (m : Dhcp.Message) (hr : ReqOf r m) :
    ∃ k, server.request.Request.key r = ok k ∧ keyOf k = m.key ∧ k.length.val ≤ 255 := by
  unfold server.request.Request.key
  cases hp : r.client_id.present with
  | true =>
    simp only [↓reduceIte]
    obtain ⟨s, back, hs, hsl, hback⟩ :=
      prefix_mut server.Key.EMPTY.octets r.client_id.length (by simpa using hr.clientIdLen)
    obtain ⟨s1, hs1, hs1v⟩ := value_spec r.client_id hr.clientIdLen
    have hs1l : s1.val.length = r.client_id.length.val := by
      rw [hs1v, List.length_take, r.client_id.bytes.property]
      have := hr.clientIdLen
      simp
      omega
    simp only [hs, hs1, DhcpEncode.copy_from_slice_ok s s1 (hsl.trans hs1l.symm), bind_ok,
      uncurry]
    refine ⟨_, rfl, ?_, hr.clientIdLen⟩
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
theorem requests_spec (r : server.request.Request) (v : Option Dhcp.Bytes) (h : Holds r.prl v)
    (c : U8) : server.request.Request.requests r c = ok ((v.getD []).contains (oct c)) := by
  unfold server.request.Request.requests
  obtain ⟨s, hs, hsv⟩ := value_spec r.prl h.len
  rw [hs, bind_ok, requests_loop_spec c s _ 0#usize rfl (by simp)]
  rw [h.value, hsv]
  unfold octetsOf
  cases hp : r.prl.present
  · simp [h.absent hp]
  · simp [octs]

/-! ## The contract -/

/-- `Request::read` accepts only the spec's readings, and its key and
request list are the spec's. -/
theorem read_contract : ReadContract := by
  intro payload idmax r h
  obtain ⟨hr, hprl, hidle, hle⟩ := read_spec payload idmax r h
  refine ⟨hr, hidle, hle, key_spec r _ hr, fun c => ?_⟩
  rw [requests_spec r _ hprl c]
  rfl

#print axioms read_contract

end DhcpServerRead
