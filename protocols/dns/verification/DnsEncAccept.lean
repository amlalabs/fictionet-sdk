import DnsEncWalkDefs

/-! # What `Message::emitter` accepts, once every name and RDATA passes

For borrowed fields whose names and RDATA the encoder's own walks accept
(names written in full, RDATA taking a `WalkPath`, OPT options read by the
spec), what is left of `Message::emitter`'s checks is a computation on the
fields: Z, the counts, OPCODE and the question count, and per record the
OPT placement rules, RDLENGTH, and the sender rules (`sender_record`),
threading whether OPT was met (and its TTL) and whether a TSIG or SIG(0)
record was met; then RCODE. `accepts` is that computation. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncAccept

open DnsEncWalk

/-- SIG(0) as `sig0` reads it: TYPE 24, its first two RDATA octets 0. -/
def isSig0 (bytes : Slice U8) (r : dns_message.Record) : Bool :=
  r.kind.val == 24 && Dns.octet (spec bytes) r.data.start.val == 0 &&
    Dns.octet (spec bytes) (r.data.start.val + 1) == 0

/-- The options of an OPT record carry no code 65535. -/
def optCodesOk (bytes : Slice U8) (r : dns_message.Record) : Bool :=
  match Dns.decodeOptions (spec bytes) r.data.end.val r.data.start.val with
  | .ok os => os.all (fun op => op.code.val != 65535)
  | .error _ => false

/-- What the checks have met: an OPT record, its TTL, a TSIG or SIG(0). -/
structure St where
  opt : Bool
  optTtl : Nat
  metaSeen : Bool

/-- One record of section `sec` (1 answer, 2 authority, 3 additional):
`none` when `check_record` refuses it, else what is met after it. -/
def recCheck (bytes : Slice U8) (sec : Nat) (st : St) (r : dns_message.Record) : Option St :=
  let k := r.kind.val
  let add := sec == 3
  if st.metaSeen then none
  else if r.data.end.val - r.data.start.val ≥ 2 ^ 16 then none
  else if k == 41 then
    if !add || st.opt then none
    else if r.ttl.val % 2 ^ 15 != 0 || !optCodesOk bytes r then none
    else some { st with opt := true, optTtl := r.ttl.val }
  else if r.ttl.val ≥ 2 ^ 31 || (251 ≤ k && k ≤ 255) then none
  else if !add then
    if k == 250 || r.class.val == 255 then none else some st
  else if k == 250 then
    if r.class.val != 255 || r.ttl.val != 0 then none else some { st with metaSeen := true }
  else if isSig0 bytes r then some { st with metaSeen := true }
  else if r.class.val == 255 then none
  else some st

/-- The RCODE rule of `check_rcode`. -/
def rcodeOk (flags : Nat) (st : St) : Bool :=
  let rc := (if st.opt then st.optTtl / 2 ^ 24 * 16 else 0) + flags % 16
  if flags / 2 ^ 15 % 2 == 0 then rc == 0
  else rc ≤ 6 || rc == 9 || (rc == 16 && st.opt)

/-- Everything `Message::emitter` checks beyond the names and RDATA. -/
def accepts (msg : dns_message.Message) (bytes : Slice U8) : Bool :=
  msg.flags.val / 64 % 2 == 0 &&
  msg.questions.length < 2 ^ 16 && msg.answers.length < 2 ^ 16 &&
  msg.authorities.length < 2 ^ 16 && msg.additionals.length < 2 ^ 16 &&
  (msg.flags.val / 2 ^ 11 % 16 != 0 || msg.questions.length ≤ 1) &&
  match (do
    let st ← msg.answers.val.foldlM (recCheck bytes 1) { opt := false, optTtl := 0, metaSeen := false }
    let st ← msg.authorities.val.foldlM (recCheck bytes 2) st
    msg.additionals.val.foldlM (recCheck bytes 3) st) with
  | some st => rcodeOk msg.flags.val st
  | none => false

end DnsEncAccept

namespace DnsEncAccept

open DnsEncWalk

/-! ## What the borrowed fields stand for

A question, a record and an entry of the additional section, as spans of
`bytes` and fixed fields, stand for the RFC spec's question, RR and
additional record that the spec reads from those spans with no table of
prior occurrences, the RDATA's octets being that RDATA written in full. -/

/-- The question `q` stands for `x`. -/
def QMean (bytes : Slice U8) (q : dns_message.Question) (x : Dns.Question) : Prop :=
  q.name.wire.end.val ≤ bytes.length ∧
  (∃ t, Dns.decodeName (spec bytes) [] q.name.wire.end.val q.name.wire.start.val =
    .ok (x.qname, q.name.wire.end.val, t)) ∧
  x.qtype.val = q.kind.val ∧ x.qclass.val = q.class.val

/-- The record `r` stands for the RR `x`. -/
def RMean (bytes : Slice U8) (r : dns_message.Record) (x : Dns.RR) : Prop :=
  r.name.wire.end.val ≤ bytes.length ∧
  (∃ t, Dns.decodeName (spec bytes) [] r.name.wire.end.val r.name.wire.start.val =
    .ok (x.name, r.name.wire.end.val, t)) ∧
  x.type.val = r.kind.val ∧ x.rclass.val = r.class.val ∧ x.ttlRaw.val = r.ttl.val ∧
  r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
  (∃ t, Dns.decodeRData (spec bytes) false [] (Dns.rdataFormat r.kind.val r.class.val)
    r.data.start.val r.data.end.val = .ok (x.rdata, t)) ∧
  Dns.slice (spec bytes) r.data.start.val (r.data.end.val - r.data.start.val) = Dns.flatRData x.rdata

/-- The record `r` of the additional section stands for `a`: an RR, or for
TYPE 41 the OPT pseudo-RR (RFC 6891 6.1.2, 6.1.3) owned by the root. -/
def AMean (bytes : Slice U8) (r : dns_message.Record) : Dns.AdditionalRecord → Prop
  | .rr x => r.kind.val ≠ 41 ∧ RMean bytes r x
  | .opt o => r.kind.val = 41 ∧ r.name.wire.end.val ≤ bytes.length ∧
    (∃ t, Dns.decodeName (spec bytes) [] r.name.wire.end.val r.name.wire.start.val =
      .ok ([], r.name.wire.end.val, t)) ∧
    o.udpPayloadSize.val = r.class.val ∧ o.extendedRcode.val = r.ttl.val / 2 ^ 24 ∧
    o.version.val = r.ttl.val / 2 ^ 16 % 2 ^ 8 ∧ o.dnssecOk = (r.ttl.val / 2 ^ 15 % 2 == 1) ∧
    o.z.val = r.ttl.val % 2 ^ 15 ∧
    r.data.start.val ≤ r.data.end.val ∧ r.data.end.val ≤ bytes.length ∧
    Dns.decodeOptions (spec bytes) r.data.end.val r.data.start.val = .ok o.options

/-- The borrowed message stands for `m`. -/
def Mean (msg : dns_message.Message) (bytes : Slice U8) (m : Dns.Message) : Prop :=
  m.header = Dns.decodeHeader (Dns.beBytes 2 msg.id.val ++ Dns.beBytes 2 msg.flags.val) ∧
  List.Forall₂ (QMean bytes) msg.questions.val m.question ∧
  List.Forall₂ (RMean bytes) msg.answers.val m.answer ∧
  List.Forall₂ (RMean bytes) msg.authorities.val m.authority ∧
  List.Forall₂ (AMean bytes) msg.additionals.val m.additional

end DnsEncAccept
