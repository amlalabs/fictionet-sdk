import DhcpDerived
import DhcpIndex

/-! # The DHCP codec against the RFC spec

The top theorems of `protocols/dhcp/src/dhcp.rs`, each stated with the
translated Rust and the DHCP spec (`rfc/dhcp`, `DhcpProtoSpec`) alone. The
maps between translated values and the spec's (an octet, a reject reason,
a message type, the overload, the message a reading stands for) are
written out in the statements as local notations, so a statement names no
definition of this package. `Acceptance.lean` checks them.

* `decoder_rfc`: the decoder made of the translated `decode`, `chaddr`,
  `sname`, `file` and `option` meets `Dhcp.DecoderCorrect` (RFC 2131 §3,
  §4.1; RFC 2132 §9.3, §9.6; RFC 3396 §5 to §7).
* `conforms_rfc`: that decoder accepts every conforming payload, with its
  meaning.
* `decode_rfc`: the translated `decode` rejects exactly when the spec's
  `decode` does, for the same reason, and otherwise returns the spec's
  fixed fields, overload and message type.
* `option_rfc`, `locate_rfc`: an option's value read by `option`, or
  through `Index::build` and `locate`, is the spec's joined value.
* `direction_rfc`, `flags_rfc`, `scan_rfc`, `message_type_rfc`,
  `from_client_rfc`, `overload_rfc`: the remaining public functions. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp

namespace DhcpRfc

/- The notations below build values with anonymous constructors and
structure literals, which Lean cannot precheck before their arguments are
known. -/
set_option quotPrecheck false

/- A translated octet as the spec's octet. -/
local notation "specOctet " x:max => (⟨UScalar.bv x⟩ : UInt8)

/- Translated octets as the spec's octets. -/
local notation "specBytes " l:max => List.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) l

/- A spec octet as a translated octet. -/
local notation "wireOctet " c:max => (⟨UInt8.toBitVec c⟩ : U8)

/- The spec's name for a translated reject reason. -/
local notation "specReject " e:max => (match e with
  | dhcp.Reject.TooShort => Dhcp.Reject.tooShort
  | dhcp.Reject.TooLong => Dhcp.Reject.tooLong
  | dhcp.Reject.BadOp => Dhcp.Reject.badOp
  | dhcp.Reject.BadHlen => Dhcp.Reject.badHlen
  | dhcp.Reject.BadCookie => Dhcp.Reject.badCookie
  | dhcp.Reject.OptionsOverrun => Dhcp.Reject.optionsOverrun
  | dhcp.Reject.BadOverload => Dhcp.Reject.badOverload
  | dhcp.Reject.FileOverrun => Dhcp.Reject.fileOverrun
  | dhcp.Reject.SnameOverrun => Dhcp.Reject.snameOverrun
  | dhcp.Reject.OverloadOutsideOptions => Dhcp.Reject.overloadOutsideOptions
  | dhcp.Reject.NoMessageType => Dhcp.Reject.noMessageType
  | dhcp.Reject.BadMessageType => Dhcp.Reject.badMessageType : Dhcp.Reject)

/- The spec's name for a translated message type. -/
local notation "specType " k:max => (match k with
  | dhcp.MessageType.Discover => Dhcp.MessageType.discover
  | dhcp.MessageType.Offer => Dhcp.MessageType.offer
  | dhcp.MessageType.Request => Dhcp.MessageType.request
  | dhcp.MessageType.Decline => Dhcp.MessageType.decline
  | dhcp.MessageType.Ack => Dhcp.MessageType.ack
  | dhcp.MessageType.Nak => Dhcp.MessageType.nak
  | dhcp.MessageType.Release => Dhcp.MessageType.release
  | dhcp.MessageType.Inform => Dhcp.MessageType.inform : Dhcp.MessageType)

/- The spec's overload for a translated one: none when only the options
field holds options. -/
local notation "specOverload " o:max => (match o with
  | dhcp.Overload.None => none
  | dhcp.Overload.File => some Dhcp.Overload.file
  | dhcp.Overload.Sname => some Dhcp.Overload.sname
  | dhcp.Overload.Both => some Dhcp.Overload.both : Option Dhcp.Overload)

/- The octets a translated call returned. -/
local notation "resultBytes " r:max => (match Result.match r with
  | MatchResult.ok s => List.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) s.val
  | _ => [] : Dhcp.Bytes)

/- The flag a translated call returned. -/
local notation "resultFlag " r:max => (match Result.match r with
  | MatchResult.ok b => b
  | _ => false : Bool)

/- The value a translated `option` call returned: the octets it wrote. -/
local notation "resultValue " r:max => (match Result.match r with
  | MatchResult.ok (dhcp.Value.Held n, out) =>
      some (List.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) (out.val.take n.val))
  | _ => none : Option Dhcp.Bytes)

/- The message a translated reading `m` of the payload `sl` stands for: the
fixed fields `decode` returned, 'chaddr', 'sname' and 'file' as the
translated `chaddr`, `sname` and `file` return them, and each option's
value as the translated `option` returns it into an output as long as the
payload. -/
local notation "specReading " sl:max m:max => ({
  op := if (m).header.op = 1#u8 then Dhcp.Op.bootRequest else Dhcp.Op.bootReply
  htype := (⟨UScalar.bv (m).header.htype⟩ : UInt8)
  hlen := (⟨UScalar.bv (m).header.hlen⟩ : UInt8)
  hops := (⟨UScalar.bv (m).header.hops⟩ : UInt8)
  xid := UInt32.ofNat (m).header.xid.val
  secs := UInt16.ofNat (m).header.secs.val
  broadcast := decide (32768 ≤ (m).header.flags.val)
  reservedFlags := UInt16.ofNat ((m).header.flags.val % 32768)
  ciaddr := UInt32.ofNat (m).header.ciaddr.val
  yiaddr := UInt32.ofNat (m).header.yiaddr.val
  siaddr := UInt32.ofNat (m).header.siaddr.val
  giaddr := UInt32.ofNat (m).header.giaddr.val
  chaddr := resultBytes (dhcp.chaddr sl)
  sname := if resultFlag (dhcp.Overload.sname (m).overload) then Dhcp.FieldContent.options
    else Dhcp.FieldContent.text (resultBytes (dhcp.sname sl))
  file := if resultFlag (dhcp.Overload.file (m).overload) then Dhcp.FieldContent.options
    else Dhcp.FieldContent.text (resultBytes (dhcp.file sl))
  opts := fun c => resultValue (dhcp.option sl (m).overload (wireOctet c)
    (Slice.from (List.replicate (sl).val.length 0#u8)
      (by rw [List.length_replicate]; exact (sl).property)))
  } : Dhcp.Message)

/- The decoder: the translated `decode` on a payload a slice holds, with the
message its reading stands for; a payload longer than any slice is longer
than 65507 octets, so too long. -/
local notation "translatedDecoder" => fun (b : Dhcp.Bytes) =>
  if h : b.length ≤ Usize.max then
    match Result.match (dhcp.decode (Slice.from (b.map fun x => (⟨UInt8.toBitVec x⟩ : U8))
        (by simpa using h))) with
    | MatchResult.ok (core.result.Result.Ok m) =>
        Except.ok (specReading (Slice.from (b.map fun x => (⟨UInt8.toBitVec x⟩ : U8))
          (by simpa using h)) m)
    | MatchResult.ok (core.result.Result.Err e) =>
        (Except.error (Dhcp.DecodeError.reject (specReject e)) : Except Dhcp.DecodeError Dhcp.Message)
    | _ => Except.error (Dhcp.DecodeError.reject Dhcp.Reject.tooLong)
  else Except.error (Dhcp.DecodeError.reject Dhcp.Reject.tooLong)

open DhcpRead DhcpDecode in
theorem translatedDecoder_eq : translatedDecoder = decoder := by
  funext b
  rfl

/-- The decoder made of the translated `decode`, `chaddr`, `sname`, `file`
and `option` meets the spec's decoder contract: on every payload it
accepts only with the RFC reading, and rejects only a payload with no
reading, naming a rule it breaks. -/
theorem decoder_rfc : Dhcp.DecoderCorrect translatedDecoder := by
  rw [translatedDecoder_eq]
  exact DhcpDecode.decoder_correct

/-- A decoder that meets the contract accepts every conforming payload, as
its meaning. -/
theorem conforms_of_correct (dec : Dhcp.Bytes → Except Dhcp.DecodeError Dhcp.Message)
    (hdec : Dhcp.DecoderCorrect dec) (b : Dhcp.Bytes) (m : Dhcp.Message)
    (h : Dhcp.Conforms b m) : dec b = .ok m := by
  obtain ⟨rd, hd, hm, hdev⟩ := h
  have hc := hdec b
  revert hc
  cases hb : dec b with
  | ok m' =>
    intro hc
    obtain ⟨rd', hd', hm'⟩ := hc
    rw [hd, Except.ok.injEq] at hd'
    subst hd'
    rw [← hm', hm]
  | error e =>
    intro hc
    cases e with
    | reject r => exact absurd hd (hc.1 rd)
    | deviation d =>
      obtain ⟨rd', hd', hmem⟩ := hc
      rw [hd, Except.ok.injEq] at hd'
      subst hd'
      rw [hdev] at hmem
      cases hmem

/-- Every payload that obeys every format rule and means `m` is accepted
by the decoder, as `m`. -/
theorem conforms_rfc (b : Dhcp.Bytes) (m : Dhcp.Message) (h : Dhcp.Conforms b m) :
    translatedDecoder b = .ok m :=
  conforms_of_correct _ decoder_rfc b m h

open DhcpRead DhcpDecode DhcpSpecFacts in
/-- A translated `decode` that accepts a payload found the overload its
options field gives. -/
theorem decode_overload (sl : Slice U8) (m : dhcp.Message) (hd : dhcp.decode sl = ok (.Ok m)) :
    FixedOk (wire sl) ∧ OptionsOk (wire sl) (ovOf m.overload) := by
  unfold dhcp.decode at hd
  obtain ⟨r1, hr1, hv1⟩ := fixed_spec sl
  rw [hr1, bind_ok] at hd
  cases r1 with
  | Err e =>
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
      Result.ok.injEq, reduceCtorEq] at hd
  | Ok hdr =>
    obtain ⟨hf, -⟩ := hv1
    simp only [Library.result_branch_ok, bind_ok] at hd
    obtain ⟨r2, hr2, hv2⟩ := areas_spec sl hf
    rw [hr2, bind_ok] at hd
    cases r2 with
    | Err e =>
      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
        Result.ok.injEq, reduceCtorEq] at hd
    | Ok p =>
      obtain ⟨o, j⟩ := p
      obtain ⟨fs, ss, ha, -, hcj⟩ := hv2
      simp only [Library.result_branch_ok, bind_ok] at hd
      obtain ⟨r3, hr3, -⟩ := kind_spec j _ hcj
      simp only [uncurry, hr3, bind_ok] at hd
      cases r3 with
      | Err e =>
        simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
          Result.ok.injEq, reduceCtorEq] at hd
      | Ok k =>
        simp only [Library.result_branch_ok, bind_ok, Result.ok.injEq,
          core.result.Result.Ok.injEq] at hd
        subst hd
        exact ⟨hf, ha.options⟩

/-- The translated `decode`, on every payload, returns; it rejects exactly
when the spec's `decode` does, for the same reason; and when it accepts,
the spec's reading has the fixed fields it returned, the options field
gives the overload it returned, and the message type is the one it
returned. -/
theorem decode_rfc (sl : Slice U8) :
    ∃ r, dhcp.decode sl = ok r ∧
      match r with
      | .Ok m => ∃ rd, Dhcp.decode (specBytes sl.val) = .ok rd ∧
          Dhcp.OverloadIs (specBytes sl.val) (specOverload m.overload) ∧
          rd.msg.msgType = some (specType m.kind) ∧
          rd.msg.op = (if m.header.op = 1#u8 then .bootRequest else .bootReply) ∧
          rd.msg.htype = specOctet m.header.htype ∧
          rd.msg.hlen = specOctet m.header.hlen ∧
          rd.msg.hops = specOctet m.header.hops ∧
          rd.msg.xid = UInt32.ofNat m.header.xid.val ∧
          rd.msg.secs = UInt16.ofNat m.header.secs.val ∧
          rd.msg.broadcast = decide (32768 ≤ m.header.flags.val) ∧
          rd.msg.reservedFlags = UInt16.ofNat (m.header.flags.val % 32768) ∧
          rd.msg.ciaddr = UInt32.ofNat m.header.ciaddr.val ∧
          rd.msg.yiaddr = UInt32.ofNat m.header.yiaddr.val ∧
          rd.msg.siaddr = UInt32.ofNat m.header.siaddr.val ∧
          rd.msg.giaddr = UInt32.ofNat m.header.giaddr.val
      | .Err e => Dhcp.decode (specBytes sl.val) = .error (specReject e) := by
  obtain ⟨r, hr, hv⟩ := DhcpDecode.decode_spec sl
  refine ⟨r, hr, ?_⟩
  cases r with
  | Err e => cases e <;> exact hv
  | Ok m =>
    obtain ⟨rd, hrd, hmsg, htype⟩ := hv
    obtain ⟨hf, ho⟩ := decode_overload sl m hr
    have hlen : Dhcp.lenOk (specBytes sl.val) := Nat.le_of_not_lt hf.long
    refine ⟨rd, hrd, ⟨hlen, ho.stop, ho.overload.trans ?_⟩, htype.trans ?_, ?_⟩
    · generalize m.overload = o
      cases o <;> rfl
    · generalize m.kind = k
      cases k <;> rfl
    · rw [hmsg]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

open DhcpRead DhcpDecode DhcpSpecFacts in
/-- A payload the translated `decode` accepts is a message's length, and the
spec reads it with the options of `instsR`. -/
theorem accepted (sl : Slice U8) (m : dhcp.Message) (hd : dhcp.decode sl = ok (.Ok m)) :
    ∃ rd, Dhcp.decode (wire sl) = .ok rd ∧ rd.msg = messageOf (wire sl) m ∧
      240 ≤ sl.val.length ∧ sl.val.length ≤ 65507 := by
  obtain ⟨r, hr, hv⟩ := decode_spec sl
  rw [hd, Result.ok.injEq] at hr
  subst hr
  obtain ⟨rd, hrd, hmsg, -⟩ := hv
  obtain ⟨hf, -⟩ := decode_overload sl m hd
  have h1 := hf.long
  have h2 := hf.short
  rw [wire_length] at h1 h2
  simp only [Dhcp.optionsOffset] at h1
  exact ⟨rd, hrd, hmsg, by omega, by omega⟩

/-- `option` on a payload `decode` accepted, with an output as long as the
payload: it returns, the value always fits, and it is the spec's joined
value of the code (RFC 3396 §7) over the option areas in the order of
interpretation (RFC 2131 §4.1). -/
theorem option_rfc (sl out : Slice U8) (m : dhcp.Message) (code : U8)
    (hd : dhcp.decode sl = ok (.Ok m)) (hroom : sl.val.length ≤ out.val.length) :
    ∃ rd r out', Dhcp.decode (specBytes sl.val) = .ok rd ∧
      dhcp.option sl m.overload code out = ok (r, out') ∧
      match r with
      | .Absent => rd.msg.opts (specOctet code) = none
      | .Held n => n.val ≤ out'.val.length ∧
          rd.msg.opts (specOctet code) = some (specBytes (out'.val.take n.val))
      | .NoRoom => False := by
  obtain ⟨rd, hrd, hmsg, hl, -⟩ := accepted sl m hd
  obtain ⟨r, out', ho, -, hv⟩ := DhcpDecode.option_spec sl m.overload code out hl hroom
  refine ⟨rd, r, out', hrd, ho, ?_⟩
  rw [hmsg]
  cases r <;> exact hv

open DhcpRead DhcpDecode in
/-- Through the index `Index::build` makes of a payload `decode` accepted,
`has` and `locate` find each option's value: in place when one instance
holds it, else gathered to the front of an output as long as the payload,
and it is the spec's joined value (RFC 3396 §7). -/
theorem locate_rfc (sl out : Slice U8) (m : dhcp.Message) (idx : dhcp.Index) (code : U8)
    (hd : dhcp.decode sl = ok (.Ok m)) (hroom : sl.val.length ≤ out.val.length) :
    ∃ rd idx' r out', Dhcp.decode (specBytes sl.val) = .ok rd ∧
      dhcp.Index.build idx sl m.overload = ok idx' ∧
      dhcp.Index.has idx' code = ok (rd.msg.opts (specOctet code)).isSome ∧
      dhcp.locate sl m.overload idx' code out = ok (r, out') ∧
      match r with
      | .Absent => rd.msg.opts (specOctet code) = none
      | .At pos n => pos.val + n.val ≤ sl.val.length ∧
          rd.msg.opts (specOctet code) = some (specBytes (sl.val.slice pos.val (pos.val + n.val)))
      | .Held n => n.val ≤ out'.val.length ∧
          rd.msg.opts (specOctet code) = some (specBytes (out'.val.take n.val))
      | .NoRoom => False := by
  obtain ⟨rd, hrd, hmsg, hl, hm⟩ := accepted sl m hd
  obtain ⟨idx', hb, hix⟩ := DhcpIndex.build_spec idx sl m.overload hl hm
  obtain ⟨r, out', hlo, -, hv⟩ := DhcpIndex.locate_spec sl m.overload idx' code out hl hroom hix
  refine ⟨rd, idx', r, out', hrd, hb, ?_, hlo, ?_⟩
  · rw [DhcpIndex.has_spec, hmsg]
    have hc := (hix code).count
    show ok (idx'.count.val[code.val]! != 0#u8) = ok (Dhcp.collect
      (instsR (wire sl) (ovOf m.overload)) (DhcpRead.ofW code)).isSome
    rw [DhcpSpecFacts.collect_isSome]
    have key : (idx'.count.val[code.val]!).val ≠ 0 ↔
        (instsR (wire sl) (ovOf m.overload)).any (fun p => p.1 == DhcpRead.ofW code) = true := by
      rw [hc, List.any_eq_true]
      unfold DhcpIndex.ofCode
      constructor
      · intro h
        have : 0 < (List.filter (fun p => p.1 == DhcpRead.ofW code)
            (instsR (wire sl) (ovOf m.overload))).length := by omega
        obtain ⟨x, hx⟩ := List.length_pos_iff_exists_mem.mp this
        rw [List.mem_filter] at hx
        exact ⟨x, hx⟩
      · rintro ⟨x, hx, hp⟩
        have hmem : x ∈ List.filter (fun p => p.1 == DhcpRead.ofW code)
            (instsR (wire sl) (ovOf m.overload)) := List.mem_filter.mpr ⟨hx, hp⟩
        have := List.length_pos_of_mem hmem
        omega
    have hne : (idx'.count.val[code.val]! != 0#u8) = true ↔ (idx'.count.val[code.val]!).val ≠ 0 := by
      simp [DhcpArea.u8_eq_iff]
    rw [Bool.eq_iff_iff.mpr (hne.trans key)]
  · rw [hmsg]
    cases r <;> exact hv

/-- 'op' agrees with the message type (RFC 2131 §3: BOOTREQUEST from
clients, BOOTREPLY from servers) exactly when `direction_ok` says so: the
spec's reading then has no `opMismatch` deviation. -/
theorem direction_rfc (sl : Slice U8) (m : dhcp.Message) (hd : dhcp.decode sl = ok (.Ok m)) :
    ∃ rd ok?, Dhcp.decode (specBytes sl.val) = .ok rd ∧
      dhcp.Message.direction_ok m = ok ok? ∧
      (ok? = true ↔ Dhcp.Deviation.opMismatch ∉ rd.deviations) := by
  obtain ⟨r, hr, hv⟩ := DhcpDecode.decode_spec sl
  rw [hd, Result.ok.injEq] at hr
  subst hr
  obtain ⟨rd, hrd, hmsg, htype⟩ := hv
  have hfc : dhcp.MessageType.from_client m.kind =
      ok (Dhcp.MessageType.fromClient (DhcpDecode.typeOf m.kind)) := by
    generalize m.kind = k
    cases k <;> rfl
  have hdir : ∃ v, dhcp.Message.direction_ok m = ok v ∧ (v = true ↔
      (m.header.op = 1#u8 ↔ Dhcp.MessageType.fromClient (DhcpDecode.typeOf m.kind) = true)) := by
    unfold dhcp.Message.direction_ok
    rw [hfc, bind_ok]
    refine ⟨_, rfl, ?_⟩
    generalize Dhcp.MessageType.fromClient (DhcpDecode.typeOf m.kind) = f
    by_cases h : m.header.op = 1#u8 <;> cases f <;> simp [h]
  obtain ⟨v, hv, hvi⟩ := hdir
  refine ⟨rd, v, hrd, hv, ?_⟩
  rw [DhcpDirection.decode_direction hrd, hvi]
  have hop : rd.msg.op = if m.header.op = 1#u8 then .bootRequest else .bootReply := by
    rw [hmsg]
    rfl
  simp only [DhcpDirection.directionOk, htype, hop]
  generalize Dhcp.MessageType.fromClient (DhcpDecode.typeOf m.kind) = f
  by_cases h1 : m.header.op = 1#u8 <;> cases f <;> simp [h1]

/-- The BROADCAST bit and the other 15 bits of 'flags' (RFC 2131 Figure 2),
as `Header::broadcast` and `Header::reserved_flags` read them from a header
`decode` returned, are the spec's. -/
theorem flags_rfc (sl : Slice U8) (m : dhcp.Message) (hd : dhcp.decode sl = ok (.Ok m)) :
    ∃ rd r, Dhcp.decode (specBytes sl.val) = .ok rd ∧
      dhcp.Header.broadcast m.header = ok rd.msg.broadcast ∧
      dhcp.Header.reserved_flags m.header = ok r ∧ rd.msg.reservedFlags = UInt16.ofNat r.val := by
  obtain ⟨rd, hrd, hmsg, -, -⟩ := accepted sl m hd
  obtain ⟨r, hr, hrv⟩ := DhcpDerived.reserved_flags_spec m.header
  refine ⟨rd, r, hrd, ?_, hr, ?_⟩
  · rw [DhcpDerived.broadcast_spec, hmsg]
    rfl
  · rw [hmsg, hrv]
    rfl

/-- A joined value of one octet, as `Joined::octet` reads it from a `Joined`
that holds `o`. -/
theorem octet_of_canon (j : dhcp.Joined) (o : Option Dhcp.Bytes) (h : DhcpRead.Canon j o) :
    dhcp.Joined.octet j = ok (match (generalizing := false) o with
      | some [x] => some (DhcpRead.toW x)
      | _ => none) := by
  rw [DhcpArea.octet_spec]
  obtain ⟨-, hl, hf⟩ := h
  have e : j.len = 1#u8 ↔ j.len.val = 1 := by
    rw [DhcpArea.u8_eq_iff]
    rfl
  rcases o with _ | _ | ⟨x, _ | ⟨y, w⟩⟩
  · simp only [Option.getD_none, List.length_nil] at hl
    have : ¬ j.len = 1#u8 := by rw [e]; omega
    simp only [this, ↓reduceIte]
  · simp only [Option.getD_some, List.length_nil] at hl
    have : ¬ j.len = 1#u8 := by rw [e]; omega
    simp only [this, ↓reduceIte]
  · simp only [Option.getD_some, List.length_cons, List.length_nil] at hl
    have : j.len = 1#u8 := by rw [e]; omega
    simp only [this, ↓reduceIte, hf x [] rfl]
  · simp only [Option.getD_some, List.length_cons] at hl
    have : ¬ j.len = 1#u8 := by rw [e]; omega
    simp only [this, ↓reduceIte]

/-- The translated `scan` of an option area `bytes[start..end]` stops as the
spec's `scan` does (RFC 2132 §2, RFC 2131 §4.1: at 'end', at the end of the
area between options, or inside an option that runs past the area), and,
unless an option ran past the area, holds the joined values of options 52
and 53 (RFC 3396 §7): whether an instance came, and the value when it is
one octet. -/
theorem scan_rfc (bytes : Slice U8) (start stop : Usize) (h1 : start.val ≤ stop.val)
    (h2 : stop.val ≤ bytes.val.length) :
    ∃ a, dhcp.scan bytes start stop = ok a ∧
      dhcp.Area.stop a = ok (match (Dhcp.scan (specBytes (bytes.val.slice start.val stop.val))).stop with
        | .ended _ => .Ended
        | .unterminated => .Unterminated
        | .overrun => .Overrun) ∧
      ((Dhcp.scan (specBytes (bytes.val.slice start.val stop.val))).stop ≠ .overrun →
        a.overload.seen =
          (Dhcp.collect (Dhcp.scan (specBytes (bytes.val.slice start.val stop.val))).insts 52).isSome ∧
        dhcp.Joined.octet a.overload = ok (match
            Dhcp.collect (Dhcp.scan (specBytes (bytes.val.slice start.val stop.val))).insts 52 with
          | some [x] => some (wireOctet x)
          | _ => none) ∧
        a.kind.seen =
          (Dhcp.collect (Dhcp.scan (specBytes (bytes.val.slice start.val stop.val))).insts 53).isSome ∧
        dhcp.Joined.octet a.kind = ok (match
            Dhcp.collect (Dhcp.scan (specBytes (bytes.val.slice start.val stop.val))).insts 53 with
          | some [x] => some (wireOctet x)
          | _ => none)) := by
  have hr := DhcpDecode.area_read (bytes.val.slice start.val stop.val)
  refine ⟨_, DhcpArea.scan_spec bytes start stop h1 h2, ?_⟩
  generalize (CodecInputProofs.feed DhcpArea.fullM DhcpArea.byteM dhcp.Area.START
    (bytes.val.slice start.val stop.val)).1 = a at hr ⊢
  have hr' : DhcpRead.StopIs a.phase
        (Dhcp.scan (specBytes (bytes.val.slice start.val stop.val))).stop ∧
      ((Dhcp.scan (specBytes (bytes.val.slice start.val stop.val))).stop ≠ .overrun →
        DhcpRead.Canon a.overload
          (Dhcp.collect (Dhcp.scan (specBytes (bytes.val.slice start.val stop.val))).insts 52) ∧
        DhcpRead.Canon a.kind
          (Dhcp.collect (Dhcp.scan (specBytes (bytes.val.slice start.val stop.val))).insts 53)) := hr
  clear hr
  generalize Dhcp.scan (specBytes (bytes.val.slice start.val stop.val)) = s at hr' ⊢
  obtain ⟨hst, hcan⟩ := hr'
  refine ⟨?_, fun hne => ?_⟩
  · rw [DhcpDerived.stop_spec]
    cases hss : s.stop with
    | ended rest =>
      rw [hss] at hst
      simp only [DhcpRead.StopIs] at hst
      rw [hst]
    | unterminated =>
      rw [hss] at hst
      simp only [DhcpRead.StopIs] at hst
      rw [hst]
    | overrun =>
      rw [hss] at hst
      simp only [DhcpRead.StopIs] at hst
      rcases hst with h | h <;> rw [h]
  · obtain ⟨c52, c53⟩ := hcan hne
    exact ⟨c52.1, octet_of_canon _ _ c52, c53.1, octet_of_canon _ _ c53⟩

/-- `MessageType::of` names the type RFC 2132 §9.6 gives a value octet. -/
theorem message_type_rfc (code : U8) :
    ∃ r, dhcp.MessageType.of code = ok r ∧
      r.map (fun k => specType k) = Dhcp.MessageType.ofCode code.val := by
  obtain ⟨r, hr, hv⟩ := DhcpDecode.of_spec code
  refine ⟨r, hr, ?_⟩
  rw [← hv]
  cases r with
  | none => rfl
  | some k => cases k <;> rfl

/-- `MessageType::from_client` says whether a client sends the type (RFC
2131 §3), as the spec's `fromClient` does. -/
theorem from_client_rfc (k : dhcp.MessageType) :
    dhcp.MessageType.from_client k = ok (Dhcp.MessageType.fromClient (specType k)) := by
  cases k <;> rfl

/-- `Overload::file` and `Overload::sname` say whether 'file' and 'sname'
hold options (RFC 2132 §9.3), as the spec's `usesFile` and `usesSname`
do. -/
theorem overload_rfc (o : dhcp.Overload) :
    dhcp.Overload.file o = ok (Dhcp.usesFile (specOverload o)) ∧
      dhcp.Overload.sname o = ok (Dhcp.usesSname (specOverload o)) := by
  cases o <;> exact ⟨rfl, rfl⟩

end DhcpRfc
