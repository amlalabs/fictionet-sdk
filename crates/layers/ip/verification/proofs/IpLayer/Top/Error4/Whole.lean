import IpLayer.Lemmas.V4.Base.ChecksumOctets
import IpLayer.Lemmas.V4.Base.Icmp4Cases
import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import RfcFormIpHost.State
import IpLayer.Top.Error4.Cut

/-! # The error a cut ICMPv4 error is cut from

`v4::send` writes the quote it is given, and `v4::cut_to_fit` may have cut that quote to a small MTU.
The error the rules allow quotes at least the header and eight octets (RFC 1122 3.2.2), so it is the
one with the whole quote. `sent_error_whole` gives that error `full` for every datagram the writers
made, and `CarriesCut` says how a frame carries it: whole, or cut as `QuoteCut` allows. -/

open Aeneas Aeneas.Std Result
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

/-- The frame `f` carries the error `full`: whole, or with its quote `quote` cut to an MTU of `mtu`. -/
def CarriesCut (mtu : Nat) (quote : Slice U8) (full : Ipv4Datagram) (f : StackBoundary.Frame) : Prop :=
  (∃ b, Ipv4Encodes full b) ∧ ∃ out, Carries4 out f ∧ (out = full ∨
    (mtu < 28 + quote.length ∧ full.header.options = [] ∧
      out.payload = withChecksum (full.payload.take (mtu - 20)) 2 ∧
      out.header = { full.header with
        totalLength := BitVec.ofNat 16 mtu, checksum := out.header.checksum }))

/-- When the quote fits the MTU, the frame carries the whole error. -/
theorem CarriesCut.carries {mtu : Nat} {quote : Slice U8} {full : Ipv4Datagram} {f : StackBoundary.Frame}
    (sent : CarriesCut mtu quote full f) (fits : 28 + quote.length ≤ mtu) : Carries4 full f := by
  obtain ⟨_, out, carries, rfl | ⟨small, _⟩⟩ := sent
  · exact carries
  · omega

/-- The frame carries a datagram with the key of the whole error. -/
theorem CarriesCut.key {mtu : Nat} {quote : Slice U8} {full : Ipv4Datagram} {f : StackBoundary.Frame}
    (sent : CarriesCut mtu quote full f) :
    ∃ out, Carries4 out f ∧ key4Datagram out = key4Datagram full := by
  obtain ⟨_, out, carries, rfl | ⟨_, _, _, header⟩⟩ := sent
  · exact ⟨_, carries, rfl⟩
  · exact ⟨out, carries, by unfold key4Datagram; rw [header]⟩

/-- The frame is the reply the rules allow about `orig`, which `quote` quotes. -/
theorem CarriesCut.reply {mtu : Nat} {quote : Slice U8} {full : Ipv4Datagram} {f : StackBoundary.Frame}
    {orig : List UInt8} (sent : CarriesCut mtu quote full f) (quoted : Quotes mtu orig quote)
    (fits : f.bytes.length ≤ mtu) :
    ∃ out, (out = full ∨ QuoteCut mtu orig full out) ∧ Carries4Reply mtu out [f] := by
  obtain ⟨_, out, carries, whole⟩ := sent
  refine ⟨out, whole.imp_right fun ⟨small, rest⟩ => ⟨?_, rest⟩, .inl ⟨f, rfl, carries, fits⟩⟩
  have inside := quoted.quote.1.length_le
  rw [wire_length] at inside
  have : quote.val.length = quote.length := rfl
  have := quoted.tight
  omega

private theorem checksummed_of_same {a b : List UInt8} (sum : a = withChecksum a 2)
    (length : a.length = b.length)
    (same : ∀ i, i ≠ 2 → i ≠ 3 → byteAt a i = byteAt b i) : a = withChecksum b 2 := by
  have octet : ∀ i, i ≠ 2 → i ≠ 3 → a[i]? = b[i]? := by
    intro i two three
    by_cases inside : i < a.length
    · have read := same i two three
      have insideB : i < b.length := length ▸ inside
      simp only [byteAt, List.getElem?_eq_getElem inside, List.getElem?_eq_getElem insideB,
        Option.map_some, Option.getD_some] at read
      rw [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem insideB, UInt8.toNat_inj.mp read]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have zeroed : overwrite a 2 [0, 0] = overwrite b 2 [0, 0] := by
    unfold overwrite
    congr 1
    · congr 1
      refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_take, List.getElem?_take]
      split
      · exact octet i (by omega) (by omega)
      · rfl
    · refine List.ext_getElem? fun i => ?_
      rw [List.getElem?_drop, List.getElem?_drop]
      exact octet _ (by simp; omega) (by simp; omega)
  refine sum.trans ?_
  unfold withChecksum
  dsimp only
  rw [zeroed]

private theorem header_of_same {a b : Ipv4Header} (ihl : a.ihl = b.ihl) (tos : a.tos = b.tos)
    (identification : a.identification = b.identification) (reserved : a.reservedFlag = b.reservedFlag)
    (df : a.df = b.df) (mf : a.mf = b.mf) (offset : a.fragmentOffset = b.fragmentOffset)
    (ttl : a.ttl = b.ttl) (protocol : a.protocol = b.protocol) (src : a.src = b.src)
    (dst : a.dst = b.dst) (options : a.options = b.options) :
    a = { b with totalLength := a.totalLength, checksum := a.checksum } := by
  cases a; cases b; simp_all

/-- The message `msg` that `v4.reply_to` writes with the octets `whole` says `meaning`: an Echo Reply, a Destination
Unreachable of a transport, or a Time Exceeded of a reassembly. -/
abbrev Says4 (msg : fictionet_proto_ip.icmp.Message) (whole : Slice U8) (meaning : Icmp4Message) : Prop :=
  match msg with
  | .V4EchoReply e => meaning = .echoReply 0 e.identifier.bv e.sequence.bv (wire whole.val)
  | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
      meaning = .destinationUnreachable code.bv none (wire whole.val)
  | .V4TimeExceeded code => code.val = 1 ∧ meaning = .timeExceeded code.bv (wire whole.val)
  | _ => False

/-- Such a message is none that a host may not send of its own. -/
theorem Says4.own {msg : fictionet_proto_ip.icmp.Message} {whole : Slice U8} {meaning : Icmp4Message}
    (said : Says4 msg whole meaning) {octets : List UInt8} (read : icmp4Meaning octets = some meaning) :
    OwnMessage4 octets := by
  have cases_ := (IpLayerV4.icmp4Meaning_cases _ _ read).2
  unfold OwnMessage4
  unfold Says4 at said
  split at said
  · subst said; dsimp only at cases_; omega
  · obtain ⟨code, rfl⟩ := said
    dsimp only at cases_
    rw [UScalar.bv_toNat] at cases_
    omega
  · obtain ⟨-, rfl⟩ := said; dsimp only at cases_; omega
  · exact said.elim

/-- The octets `whole` that an error `msg` quotes begin with a whole IPv4 header. -/
abbrev Quotes4 (msg : fictionet_proto_ip.icmp.Message) (whole : Slice U8) : Prop :=
  match msg with
  | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ =>
    (wire whole.val).length ≥ 20 ∧ v4Version (wire whole.val) = 4 ∧
      v4Ihl (wire whole.val) ≥ 5 ∧ (wire whole.val).length ≥ v4HeaderLen (wire whole.val)
  | _ => True

/-- The octets a message slice holds after writing and sealing encode its meaning over `quote`, the
octets after its first eight. -/
private theorem icmp4_message_encodes {msg : fictionet_proto_ip.icmp.Message} {quote : Slice U8}
    {meaning : Icmp4Message}
    (message : Says4 msg quote meaning) (quotable : Quotes4 msg quote)
    {room written sealed : Slice U8} {flag : Bool} (rest : room.val.drop 8 = quote.val)
    (wrote : fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } room =
      ok ((core.result.Result.Ok 8#usize : core.result.Result Usize fictionet_proto_ip.icmp.Error), written))
    (seals : fictionet_proto_ip.icmp.seal4 written = ok (flag, sealed)) :
    Icmp4Encodes meaning (wire sealed.val) := by
  have quoted : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) room.val).drop 8 = wire quote.val := by
    rw [← List.map_drop, rest]; rfl
  have readable : match ({ checksum := 0#u16, message := msg } : fictionet_proto_ip.icmp.Header).message with
      | .V4DestinationUnreachable _ _ | .V4Redirect _ _ | .V4TimeExceeded _ =>
          let q := (List.map (fun x : U8 => UInt8.ofBitVec x.bv) room.val).drop 8
          q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q
      | .V4ParameterProblem c p =>
          let q := (List.map (fun x : U8 => UInt8.ofBitVec x.bv) room.val).drop 8
          (q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q) ∨
          (c.val = 0 ∧ p.val = 0 ∧ V4BadIhlReportable q)
      | .V4TimestampRequest _ | .V4TimestampReply _ => room.length = 20
      | .V4InformationRequest _ | .V4InformationReply _ => room.length = 8
      | _ => True := by
    cases msg <;> simp only [quoted] at message quotable ⊢
    all_goals trivial
  have encodes := IcmpWrite.icmp4_write_seal { checksum := 0#u16, message := msg } room readable
  rw [wrote, bind_ok] at encodes
  change (do let (ok', o') ← fictionet_proto_ip.icmp.seal4 written; ok (core.result.Result.Ok (8#usize, ok'), o')) ⦃ _ ⦄ at encodes
  rw [seals, bind_ok] at encodes
  change ok (core.result.Result.Ok (8#usize, flag), sealed) ⦃ _ ⦄ at encodes
  rw [WP.spec_ok] at encodes
  obtain ⟨_, _, _, encodes⟩ := encodes
  have bits8 : ∀ u : U8, BitVec.ofNat 8 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp)
  have bits16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp)
  cases msg with
  | V4EchoReply e =>
    obtain rfl := message
    simpa [wire, quoted, bits16] using encodes
  | V4DestinationUnreachable code mtu =>
    cases mtu with
    | Unused =>
      obtain ⟨_, same⟩ := message; subst same
      simpa [wire, quoted, bits8] using encodes
    | Mtu _ => exact message.elim
  | V4TimeExceeded code =>
    obtain ⟨_, same⟩ := message; subst same
    simpa [wire, quoted, bits8] using encodes
  | _ => exact message.elim

/-- What `icmp::seal4` leaves of a message long enough to hold a checksum: the same octets, but for a
checksum that is right. -/
theorem seal4_answers {message sealed : Slice U8} {flag : Bool}
    (seals : fictionet_proto_ip.icmp.seal4 message = ok (flag, sealed)) :
    sealed.length = message.length ∧ (4 ≤ message.length →
      wire sealed.val = withChecksum (wire sealed.val) 2 ∧
      ∀ i, i ≠ 2 → i ≠ 3 → byteAt (wire sealed.val) i = byteAt (wire message.val) i) := by
  have answer := IcmpChecksum.icmp4_seal message
  rw [seals, WP.spec_ok] at answer
  obtain ⟨length, _, long⟩ := answer
  exact ⟨length, fun fits => (long fits).2⟩

/-- What `icmp::write` leaves in `room` when it writes the eight octets before a quote. -/
private theorem icmp_write_answers {msg : fictionet_proto_ip.icmp.Message} {room written : Slice U8}
    (wrote : fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } room =
      ok ((core.result.Result.Ok 8#usize : core.result.Result Usize fictionet_proto_ip.icmp.Error), written)) :
    ∃ family, ∃ kind code : U8, fictionet_proto_ip.icmp.kind_and_code msg = ok (family, kind, code) ∧
      8 = 4 + (IcmpWrite.fieldsOf msg).length ∧ written.length = room.length ∧
      written.val = [kind, code] ++ Wire.beBytes 2 (0#u16 : U16).val ++ IcmpWrite.fieldsOf msg ++
        room.val.drop 8 := by
  have answer := IcmpWrite.write_ok_cases { checksum := 0#u16, message := msg } room
  rw [wrote, WP.spec_ok] at answer
  obtain ⟨family, kind, code, kinds, _, _, _, fields, _, length, octets⟩ := answer
  exact ⟨family, kind, code, kinds, fields, length, octets⟩

/-- What `ipv4::write` says of the datagram its octets encode. -/
private theorem ipv4_write_answers {packet packet' : Slice U8} {og : fictionet_proto_ip.ipv4.Outgoing}
    {out : Ipv4Datagram} (wrote : fictionet_proto_ip.ipv4.write packet og = ok (true, packet'))
    (encodes : Ipv4Encodes out (wire packet'.val)) :
    out.payload = wire (packet.val.drop 20) ∧ out.header.totalLength.toNat = packet.length ∧
      out.header.options = [] ∧ out.header.ihl.toNat = 5 ∧ out.header.tos.toNat = og.tos.val ∧
      out.header.identification.toNat = og.identification.val ∧ out.header.reservedFlag = false ∧
      out.header.df = og.dont_fragment ∧ out.header.mf = false ∧ out.header.fragmentOffset.toNat = 0 ∧
      out.header.ttl.toNat = og.ttl.val ∧ out.header.protocol.toNat = og.protocol.val ∧
      out.header.src.toNat = og.source.val ∧ out.header.dst.toNat = og.destination.val := by
  have answer := Ipv4Write.ipv4_header_write packet og
  rw [wrote, WP.spec_ok] at answer
  obtain ⟨_, _, _, _, same, read, ihl, total, tos, identification, reserved, df, mf, offset, ttl, protocol, src, dst,
    options, payload⟩ := answer
  cases Option.some.inj (read.2.2.2.2.symm.trans encodes.2.2.2.2)
  exact ⟨by rw [payload, ← wire_eq, ← wire_drop], total, options, ihl, tos, identification, reserved, df, mf, offset,
    ttl, protocol, src, dst⟩

/-- Two datagrams written from one description differ in the length and checksum alone. -/
private theorem ipv4_write_same_header {a a' b b' : Slice U8} {og : fictionet_proto_ip.ipv4.Outgoing}
    {left right : Ipv4Datagram} (wroteA : fictionet_proto_ip.ipv4.write a og = ok (true, a'))
    (wroteB : fictionet_proto_ip.ipv4.write b og = ok (true, b')) (encodesA : Ipv4Encodes left (wire a'.val))
    (encodesB : Ipv4Encodes right (wire b'.val)) :
    left.header = { right.header with
      totalLength := left.header.totalLength, checksum := left.header.checksum } := by
  obtain ⟨_, _, options, ihl, tos, identification, reserved, df, mf, offset, ttl, protocol, src, dst⟩ :=
    ipv4_write_answers wroteA encodesA
  obtain ⟨_, _, options', ihl', tos', identification', reserved', df', mf', offset', ttl', protocol', src', dst'⟩ :=
    ipv4_write_answers wroteB encodesB
  exact header_of_same (BitVec.eq_of_toNat_eq (ihl.trans ihl'.symm)) (BitVec.eq_of_toNat_eq (tos.trans tos'.symm))
    (BitVec.eq_of_toNat_eq (identification.trans identification'.symm)) (reserved.trans reserved'.symm)
    (df.trans df'.symm) (mf.trans mf'.symm) (BitVec.eq_of_toNat_eq (offset.trans offset'.symm))
    (BitVec.eq_of_toNat_eq (ttl.trans ttl'.symm)) (BitVec.eq_of_toNat_eq (protocol.trans protocol'.symm))
    (BitVec.eq_of_toNat_eq (src.trans src'.symm)) (BitVec.eq_of_toNat_eq (dst.trans dst'.symm))
    (options.trans options'.symm)

/-- For every datagram `out` the writers made of `msg` over the sent quote `data`, the error `full`
over the whole quote: it has the header `out` has but for the length and checksum, it means what
`msg` says about the whole quote, and a frame that carries `out` carries it whole or cut, and whole when all of the quote is
sent. -/
theorem sent_error_whole {mtu : Nat} (mtu_ge : 28 ≤ mtu) {msg : fictionet_proto_ip.icmp.Message}
    {whole data : Slice U8} (sent : QuoteSent mtu whole data) {meaning : Icmp4Message}
    (message : Says4 msg whole meaning) (quotable : Quotes4 msg whole)
    {room written sealed packet packet' : Slice U8} {flag : Bool}
    {og : fictionet_proto_ip.ipv4.Outgoing} {out : Ipv4Datagram}
    (rest : room.val.drop 8 = data.val) (length : room.length = 8 + data.length)
    (wrote : fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } room =
      ok ((core.result.Result.Ok 8#usize : core.result.Result Usize fictionet_proto_ip.icmp.Error), written))
    (seals : fictionet_proto_ip.icmp.seal4 written = ok (flag, sealed))
    (body : packet.val.drop 20 = sealed.val)
    (wrote4 : fictionet_proto_ip.ipv4.write packet og = ok (true, packet'))
    (encodes : Ipv4Encodes out (wire packet'.val)) :
    ∃ full : Ipv4Datagram, Icmp4Encodes meaning full.payload ∧
      full.header = { out.header with
        totalLength := full.header.totalLength, checksum := full.header.checksum } ∧
      full.header.totalLength.toNat = 28 + whole.length ∧
      ∀ f, Carries4 out f → CarriesCut mtu whole full f ∧ (data = whole → Carries4 full f) := by
  obtain ⟨payload, total, _⟩ := ipv4_write_answers wrote4 encodes
  rw [body] at payload
  obtain ⟨sealedLength, sealedOctets⟩ := seal4_answers seals
  obtain ⟨_, _, _, kinds, fields, writtenLength, writtenOctets⟩ := icmp_write_answers wrote
  have packetLength : packet.length = 28 + data.length := by
    have := congrArg List.length body
    rw [List.length_drop] at this
    have : packet.val.length = packet.length := rfl
    have : sealed.val.length = sealed.length := rfl
    omega
  rcases sent with rfl | ⟨small, short, cut⟩
  · exact ⟨out, payload ▸ icmp4_message_encodes message quotable rest wrote seals, rfl,
      total.trans packetLength,
      fun f carries => ⟨⟨⟨_, encodes⟩, out, carries, .inl rfl⟩, fun _ => carries⟩⟩
  have usize : (65535 : Nat) ≤ Usize.max := by scalar_tac
  have wholeLength : whole.val.length = whole.length := rfl
  have dataLength : data.length = mtu - 28 := by
    show data.val.length = _
    rw [cut, List.length_take]; omega
  let room' : Slice U8 := Slice.from (List.replicate 8 0#u8 ++ whole.val) (by simp; omega)
  have roomLength : room'.length = 8 + whole.length := by
    show room'.val.length = _
    simp only [room', Slice.from_val, List.length_append, List.length_replicate, wholeLength]
  have rest' : room'.val.drop 8 = whole.val := by
    simp [room']
  obtain ⟨written', wrote'⟩ := IpLayerV4.v4_icmp_write_ok msg room' (by omega) (by
    cases msg with
    | V4EchoReply _ => trivial
    | V4DestinationUnreachable _ mtu =>
      cases mtu with
      | Unused => exact message.1
      | Mtu _ => exact message
    | V4TimeExceeded _ => exact message.1
    | _ => exact message)
  obtain ⟨⟨flag', sealed'⟩, seals', _⟩ := Library.ok_of_spec (IcmpChecksum.icmp4_seal written')
  obtain ⟨sameLength', sealedOctets'⟩ := seal4_answers seals'
  obtain ⟨_, _, _, kinds', _, writtenLength', writtenOctets'⟩ := icmp_write_answers wrote'
  have sealedLength' : sealed'.val.length = 8 + whole.length :=
    (sameLength'.trans writtenLength').trans roomLength
  let packetWhole : Slice U8 := Slice.from (List.replicate 20 0#u8 ++ sealed'.val) (by simp; omega)
  have packetWholeLength : packetWhole.length = 28 + whole.length := by
    show packetWhole.val.length = _
    simp only [packetWhole, Slice.from_val, List.length_append, List.length_replicate, sealedLength']
    omega
  obtain ⟨⟨written4, packetWhole'⟩, wrote4', answer⟩ :=
    Library.ok_of_spec (Ipv4Write.ipv4_header_write packetWhole og)
  cases written4 with
  | false => exact absurd ⟨by omega, by omega⟩ answer.2
  | true =>
  obtain ⟨_, _, _, _, full, encodes', _⟩ := answer
  obtain ⟨payload', total', options', _⟩ := ipv4_write_answers wrote4' encodes'
  rw [show packetWhole.val.drop 20 = sealed'.val by simp [packetWhole]] at payload'
  have sameHeader := ipv4_write_same_header wrote4' wrote4 encodes' encodes
  have outLength : out.header.totalLength = BitVec.ofNat 16 mtu := BitVec.eq_of_toNat_eq (by
    rw [total, packetLength, BitVec.toNat_ofNat]; omega)
  have writtenCut : written.val = written'.val.take (mtu - 20) := by
    have same := kinds.symm.trans kinds'
    simp only [ok.injEq, Prod.mk.injEq] at same
    obtain ⟨_, rfl, rfl⟩ := same
    have head : ∀ k c : U8,
        ([k, c] ++ Wire.beBytes 2 (0#u16 : U16).val ++ IcmpWrite.fieldsOf msg).length = 8 := by
      intro k c
      simp only [List.length_append, Wire.length_beBytes, List.length_cons, List.length_nil]
      omega
    rw [writtenOctets, writtenOctets', rest, rest', cut, List.take_append,
      List.take_of_length_le (Nat.le_trans (Nat.le_of_eq (head _ _)) (by omega : 8 ≤ mtu - 20)), head]
    congr 2
  have sealedCut : wire sealed.val = withChecksum ((wire sealed'.val).take (mtu - 20)) 2 := by
    obtain ⟨sum, same⟩ := sealedOctets (by omega)
    obtain ⟨_, same'⟩ := sealedOctets' (by omega)
    have sealedAll : (wire sealed.val).length = mtu - 20 := by
      rw [wire_length]
      have : sealed.val.length = sealed.length := rfl
      omega
    refine checksummed_of_same sum ?_ fun i two three => ?_
    · rw [List.length_take, sealedAll, wire_length]; omega
    · refine (same i two three).trans ?_
      by_cases inside : i < mtu - 20
      · have all := same' i two three
        have left : byteAt (wire written.val) i = byteAt (wire written'.val) i := by
          rw [writtenCut, wire_take]; unfold byteAt; rw [List.getElem?_take_of_lt inside]
        have right : byteAt ((wire sealed'.val).take (mtu - 20)) i = byteAt (wire sealed'.val) i := by
          unfold byteAt; rw [List.getElem?_take_of_lt inside]
        exact left.trans (all.symm.trans right.symm)
      · have left : (wire written.val)[i]? = none :=
          List.getElem?_eq_none (by rw [wire_length, writtenCut, List.length_take]; omega)
        have right : ((wire sealed'.val).take (mtu - 20))[i]? = none :=
          List.getElem?_eq_none (by rw [List.length_take]; omega)
        show byteAt (wire written.val) i = _
        unfold byteAt; rw [left, right]
  refine ⟨full, payload' ▸ icmp4_message_encodes message quotable rest' wrote' seals', sameHeader,
    total'.trans packetWholeLength, fun f carries =>
    ⟨⟨⟨_, encodes'⟩, out, carries, .inr ⟨small, options', ?_, ?_⟩⟩, fun same => by subst same; omega⟩⟩
  · rw [payload, payload', sealedCut]
  · rw [sameHeader, ← outLength]

/-- A cut error has the source and destination of the whole one. -/
theorem ends_of_cut {limit : Nat} {orig : List UInt8} {full out : Ipv4Datagram}
    (cut : out = full ∨ QuoteCut limit orig full out) :
    out.header.src = full.header.src ∧ out.header.dst = full.header.dst := by
  rcases cut with rfl | ⟨_, _, _, header⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨congrArg (·.src) header, congrArg (·.dst) header⟩

end IpLayerTop
