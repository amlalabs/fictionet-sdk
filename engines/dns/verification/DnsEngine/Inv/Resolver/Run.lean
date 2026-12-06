import Dns.Facts.ProtoSpec
import Dns.Spec.Resolver
import DnsEngine.Lemmas.Resolver.QueryWire
import DnsEngine.Effect.DnsMessage.ScratchNew
import DnsEngine.Effect.Names.NameRoot
import DnsEngine.Effect.Lookup.Empty

/-! # What a stub resolver's whole run must show

`rfc/dns` states each resolver rule over one message or one decision. This
file puts the rules a stub resolver's run must keep at every point together,
over what the run shows: the entropy draws handed to the resolver, the
queries it sends, and the failures it reports to its clients. Every rule
enters as the `rfc/dns` definition that states it.

`RunOk host run`:

* RFC 5452 9.2: every query's ID, and over UDP its source port, is a draw of
  the entropy source made earlier in the run (the resolver picks neither);
  the source port lies in `QueryPortRange`, is not one of the ports the host
  excludes (`PortExclusionsUnavailable`'s `excluded`), and the source address
  has the server's family (`Endpoint.SameFamily`);
* RFC 1122 3.2.1.3: a UDP query's source address is one of the host's own
  addresses;
* RFC 1035 2.3.4, 3.1, 4.1, 4.1.1, 4.2.1 and RFC 6891 6.1.2: the question
  name is a valid domain name and the query is the standard query for its
  question (`DnsQueryWire.queryMessage`), which the stack may send
  (`QuerySenderRules`), whose octets `Encodes` it and fit a UDP request
  (`UdpRequestFits none`), never a zone transfer over UDP
  (`AxfrQueryTransportOk`), offering in OPT no more than the host can
  receive (`PayloadAdvertisementRecommended`, RFC 6891 6.2.3);
* RFC 1034 5.2.3: a lookup that ends without a used reply never reports a
  name or data absence (`Resolver.TemporaryFailureNotAbsence`). -/

open Dns

namespace DnsResolverRun

/-- A query a resolver sent. `udp` is its source and destination when it went
over UDP, `none` on a TCP connection. The rest is the standard query
(`DnsQueryWire.queryMessage`): the ID, the question name's octets, QTYPE and
QCLASS, and the UDP payload size its OPT record offers, when it has one. -/
structure Sent where
  udp : Option (Endpoint × Endpoint)
  id : Aeneas.Std.U16
  qname : Bytes
  qtype : Aeneas.Std.U16
  qclass : Aeneas.Std.U16
  payload : Option Aeneas.Std.U16

/-- What a resolver's run shows, in order: an entropy draw of a query ID and
a source port handed to it, a query it sent, a lookup it ended without data
with the result its client got, or anything else. -/
inductive Event where
  | draw (id port : Aeneas.Std.U16)
  | sent (s : Sent)
  | failed (result : Resolver.Result)
  | other

/-- The host a resolver runs on: the source ports it excludes (RFC 5452 9.2,
`PortExclusionsUnavailable`), its own IP addresses (RFC 1122 3.2.1.3), and
the largest UDP payload it can receive (RFC 6891 6.2.3,
`PayloadAdvertisementRecommended`). -/
structure Host where
  excluded : List (Fin (2 ^ 16))
  addresses : List Bytes
  receivable : Nat

/-- The transport a query went on. -/
def Sent.on (s : Sent) : Transport :=
  match s.udp with
  | some _ => .udp
  | none => .tcp 0

/- RFC text (verbatim):
RFC 5452 9.2:
  o  Use an unpredictable query ID for outgoing queries, utilizing the
     full range available (0-65535).

RFC 5452 9.2:
  o  Use an unpredictable source port for outgoing queries from the
     range of available ports (53, or 1024 and above) that is as large
     as possible and practicable;

RFC 5452 9.2:
  Resolver implementations SHOULD provide means to avoid usage of
  certain ports.

RFC 791 3.1:
  Source Address:  32 bits

RFC 8200 3:
  Source Address      128-bit address of the originator of the
                      packet.  See [RFC4291].

RFC 1122 3.2.1.3:
  When a host sends any datagram, the IP source address MUST
  be one of its own IP addresses (but not a broadcast or multicast
  address).

RFC 1035 4.2.1:
  UDP is not acceptable for zone transfers, but is the recommended method
  for standard queries in the Internet.

RFC 6891 6.2.3:
  The requestor SHOULD place a value in this field that it can actually
  receive.
-/
/-- What one query keeps, given the events `before` it.
* RFC 5452 9.2: its ID, and over UDP its source port, are a draw of the
  entropy source made before it (the resolver chooses neither, so both are
  as unpredictable as the source); the source port is in `QueryPortRange`
  and not excluded, and the source address has the server's family
  (`Endpoint.SameFamily`, RFC 791 3.1, RFC 8200 3) and is one of the host's
  own addresses (RFC 1122 3.2.1.3).
* RFC 1035 2.3.4 and 3.1: the question name is a valid domain name `n`, and
  the query is the standard query for that question
  (`DnsQueryWire.queryMessage`), which a stack may send
  (`QuerySenderRules`, RFC 1035 4.1.1), whose uncompressed octets `Encodes`
  it and fit a UDP request (`UdpRequestFits none`, RFC 1035 4.2.1), which is
  no zone transfer over UDP (`AxfrQueryTransportOk`, RFC 1035 4.2.1), and
  whose OPT offers no more than the host can receive
  (`PayloadAdvertisementRecommended`, RFC 6891 6.2.3). -/
def SentOk (h : Host) (before : List Event) (s : Sent) : Prop :=
  (∃ port, Event.draw s.id port ∈ before ∧
    ∀ src dst, s.udp = some (src, dst) → src.port.val = port.val) ∧
  (∀ src dst, s.udp = some (src, dst) →
    QueryPortRange src.port ∧ src.port ∉ h.excluded ∧ Endpoint.SameFamily src dst ∧
      src.addr ∈ h.addresses) ∧
  ∃ n, Name.Valid n ∧ s.qname = Name.flat n ∧
    QuerySenderRules (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload) ∧
    Encodes (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload)
      (Encode.message (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload)) ∧
    UdpRequestFits none
      (Encode.message (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload)) ∧
    AxfrQueryTransportOk (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload) s.on ∧
    ∀ o, (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload).opt? = some o →
      PayloadAdvertisementRecommended h.receivable o

/- RFC text (verbatim):
RFC 1034 5.2.3:
  It is essential that this sort of condition should not be signalled as a
  name or data not present error to applications.
-/
/-- The whole run: every query keeps `SentOk` against the events before it,
and every lookup that ended without data, having used no reply, reports no
absence (`Resolver.TemporaryFailureNotAbsence`, RFC 1034 5.2.3). -/
def RunOk (h : Host) (run : List Event) : Prop :=
  (∀ (i : Nat) s, run[i]? = some (Event.sent s) → SentOk h (run.take i) s) ∧
  (∀ (i : Nat) r, run[i]? = some (Event.failed r) → Resolver.TemporaryFailureNotAbsence none r)

/-! ## The standard query keeps the message rules -/

open Aeneas Aeneas.Std Result

/-- A UDP-sized buffer for the query writer. -/
theorem buffer_512 : ∃ out : Slice U8, out.length = 512 := by
  refine ⟨⟨_, Aeneas.Data.ListN.ListN.fromList (List.replicate 512 (0#u8 : U8)), ?_⟩, ?_⟩
  · rw [List.length_replicate]; scalar_tac
  · simp only [Slice.length, Slice.val, Aeneas.Data.ListN.ListN.from_to_inverse,
      List.length_replicate]

/-- RFC 1035 4.1, 4.1.1, 4.2.1, RFC 6891 6.1.2, 6.2.3: the standard query of
the sent query `s` for the valid name `n` keeps every message rule of
`SentOk`. -/
structure MessageOk (receivable : Nat) (s : Sent) (n : Name) : Prop where
  valid : Name.Valid n
  flat : s.qname = Name.flat n
  sender_rules : QuerySenderRules (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload)
  encodes : Encodes (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload)
    (Encode.message (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload))
  udp_fits : UdpRequestFits none
    (Encode.message (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload))
  axfr_ok : AxfrQueryTransportOk (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload) s.on
  payload_ok : ∀ o, (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload).opt? = some o →
    PayloadAdvertisementRecommended receivable o

/-- `SentOk` with its parts named: the draw, the source, and the message. -/
structure SentShows (h : Host) (before : List Event) (s : Sent) : Prop where
  drawn : ∃ port, Event.draw s.id port ∈ before ∧
    ∀ src dst, s.udp = some (src, dst) → src.port.val = port.val
  source : ∀ src dst, s.udp = some (src, dst) →
    QueryPortRange src.port ∧ src.port ∉ h.excluded ∧ Endpoint.SameFamily src dst ∧
      src.addr ∈ h.addresses
  message : ∃ n, MessageOk h.receivable s n

theorem SentShows.sentOk {h : Host} {before : List Event} {s : Sent} (hs : SentShows h before s) :
    SentOk h before s := by
  obtain ⟨n, m⟩ := hs.message
  have := m.valid; have := m.flat; have := m.sender_rules; have := m.encodes
  have := m.udp_fits; have := m.axfr_ok; have := m.payload_ok
  exact ⟨hs.drawn, hs.source, n, by repeat' (first | assumption | apply And.intro)⟩

/-- The query `s` asks `question` (its name, QTYPE and QCLASS): for a valid
name, no zone-transfer QTYPE and an OPT offer the host can receive, its
standard query keeps every message rule of `SentOk`. -/
theorem query_message_ok (question : fictionet_engine_dns.Question) (s : Sent)
    (hqn : s.qname = DnsQueryWire.nameOf question) (hqt : s.qtype = question.qtype)
    (hqc : s.qclass = question.qclass)
    (hname : ∃ n, Name.Valid n ∧ DnsQueryWire.nameOf question = Name.flat n)
    (hq : question.qtype.val ≠ 252) (receivable : Nat)
    (hopt : ∀ sz, s.payload = some sz → 512 ≤ receivable ∧ sz.val ≤ receivable) :
    ∃ n, MessageOk receivable s n := by
  obtain ⟨buf, hbuf⟩ := buffer_512
  -- A scratch area for the encoder: the one `Scratch::new` makes.
  have sc0 := DnsEffect.DnsMessage.scratchNew
  obtain ⟨res, sc', out', hqw⟩ := DnsQueryWire.query_wire_named s.id question s.payload sc0 buf
    (by rw [hbuf]) (by rw [hbuf]; scalar_tac)
  cases res with
  | none => exact absurd hname (hqw.refused rfl)
  | some len =>
    obtain ⟨n, hw⟩ := hqw.written len rfl
    have hv : Name.Valid n := hw.valid
    have htake := hw.encoded
    have henc := hw.encodes
    have hfits := hw.fits
    rw [htake] at henc hfits
    have hsr := (DnsQueryWire.queryMessage_fits s.id n hv s.qtype s.qclass s.payload).2
    have _hqh := DnsQueryWire.queryMessage_header s.id n s.qtype s.qclass s.payload
    have hqr := _hqh.qr; have hop := _hqh.opcode
    have hopc : (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload).header.opcode.val ≤
        Opcode.status := by rw [hop]; decide
    have hver : ∀ o, (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload).opt? = some o →
        o.version.val = 0 := by
      intro o ho
      cases hp : s.payload with
      | none => simp [hp, DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.opt?] at ho
      | some sz =>
        simp [hp, DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.opt?] at ho
        subst ho; rfl
    have htsig : ∀ r ∈ (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload).additionalRRs,
        r.type.val = 250 → ∀ f ns t, r.rdata = .fields f ns t → be16 t (10 + be16 t 8 + 2) = 0 := by
      intro r hr
      cases hp : s.payload <;>
        simp [hp, DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.additionalRRs] at hr
    refine ⟨n, {
      valid := hv, flat := by rw [hqn]; exact hw.name_eq,
      sender_rules := by repeat' (first | assumption | apply And.intro),
      encodes := by rw [hqt, hqc]; exact henc, udp_fits := by rw [hqt, hqc]; exact hfits,
      axfr_ok := ?_, payload_ok := ?_ }⟩
    · rintro ⟨qn, hqn', hax⟩
      simp [DnsQueryWire.queryMessage] at hqn'
      subst hqn'
      rw [hqt] at hax
      exact absurd (by simpa [DnsQueryWire.u16Fin, RRType.axfr] using hax) hq
    · intro o ho
      cases hp : s.payload with
      | none => simp [hp, DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.opt?] at ho
      | some sz =>
        simp [hp, DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.opt?] at ho
        subst ho
        obtain ⟨h512, hsz⟩ := hopt sz hp
        simp only [PayloadAdvertisementRecommended, Opt.payloadSize, DnsQueryWire.u16Fin]
        omega

/-! ## Witnesses -/

/-- The root name's octets: the one zero octet. -/
theorem root_octets :
    (fictionet_engine_dns.names.Name.ROOT.wire.val.take
      fictionet_engine_dns.names.Name.ROOT.len.val).map (fun b : U8 => UInt8.ofBitVec b.bv) =
      Name.flat ([] : Name) := by
  rw [DnsEffect.Names.name_root_wire_val, DnsEffect.Names.name_root_len, List.take_replicate]
  rfl

/-- A question for the root name asks the root's octets. -/
theorem root_nameOf (q : fictionet_engine_dns.Question)
    (h : q.name = fictionet_engine_dns.names.Name.ROOT) :
    DnsQueryWire.nameOf q = Name.flat ([] : Name) := by
  unfold DnsQueryWire.nameOf
  rw [h]
  exact root_octets

/-- A host with one address, 192.0.2.1, excluding port 2048, receiving 1232. -/
def host0 : Host := ⟨[⟨2048, by decide⟩], [[192, 0, 2, 1]], 1232⟩

def src0 : Endpoint := ⟨[192, 0, 2, 1], ⟨4096, by decide⟩⟩
def dst0 : Endpoint := ⟨[198, 51, 100, 2], ⟨53, by decide⟩⟩

/-- A query for the root's A records, ID 7, from port 4096, offering 1232. -/
def sent0 : Sent :=
  {
    udp := some (src0, dst0),
    id := 7#u16,
    qname := Name.flat ([] : Name),
    qtype := 1#u16,
    qclass := 1#u16,
    payload := some 1232#u16 }

/-- The same query from port 80, below the query port range. -/
def sentLow : Sent :=
  {
    udp := some (⟨[192, 0, 2, 1], ⟨80, by decide⟩⟩, dst0),
    id := 7#u16,
    qname := Name.flat ([] : Name),
    qtype := 1#u16,
    qclass := 1#u16,
    payload := some 1232#u16 }

/-- The predicate can hold: a draw, the query it gives, and a lookup that
times out. -/
theorem runOk_witness :
    RunOk host0 [.draw 7#u16 4096#u16, .sent sent0, .failed .temporaryFailure] := by
  -- The question: the root, type A, class IN, on the row `lookup::empty` makes.
  obtain ⟨p0, -, -⟩ := DnsEffect.Lookup.empty_spec (S := 1#usize) (A := 1#usize)
  let q0 : fictionet_engine_dns.Question := { p0.request.question with
    «name» := fictionet_engine_dns.names.Name.ROOT, qtype := 1#u16, qclass := 1#u16 }
  have hq0n : q0.name = fictionet_engine_dns.names.Name.ROOT := by simp only [q0]
  have hq0t : q0.qtype = 1#u16 := by simp only [q0]
  have hq0c : q0.qclass = 1#u16 := by simp only [q0]
  have hm := query_message_ok q0 sent0 (root_nameOf q0 hq0n).symm hq0t.symm hq0c.symm
    ⟨[], DnsQueryWire.root_valid, root_nameOf q0 hq0n⟩ (by rw [hq0t]; decide) 1232
    (fun sz h => by cases h; exact ⟨by decide, by decide⟩)
  refine ⟨fun i s h => ?_, fun i r h => ?_⟩
  · match i, h with
    | 1, h =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Event.sent.injEq] at h
      subst h
      refine SentShows.sentOk { drawn := ⟨4096#u16, ?_, ?_⟩, source := ?_, message := hm }
      · simp [sent0]
      · intro src dst h
        simp only [sent0, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h; rfl
      · intro src dst h
        simp only [sent0, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hrange : QueryPortRange src0.port := Or.inr (by decide)
        exact ⟨hrange, by decide, by decide, by simp [host0, src0]⟩
    | 0, h => simp at h
    | 2, h => simp at h
    | k + 3, h => simp at h
  · match i, h with
    | 2, h =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Event.failed.injEq] at h
      subst h
      exact fun _ => ⟨by decide, by decide⟩
    | 0, h => simp at h
    | 1, h => simp at h
    | k + 3, h => simp at h

/-- A query with no entropy draw before it breaks RFC 5452 9.2. -/
theorem runOk_no_draw : ¬ RunOk host0 [.sent sent0] := by
  rintro ⟨h, -⟩
  obtain ⟨⟨port, hmem, -⟩, -⟩ := h 0 sent0 rfl
  simp at hmem

/-- A query from port 80 breaks RFC 5452 9.2's port range, even after a
draw of that port. -/
theorem runOk_low_port : ¬ RunOk host0 [.draw 7#u16 80#u16, .sent sentLow] := by
  rintro ⟨h, -⟩
  obtain ⟨-, hport, -⟩ := h 1 sentLow rfl
  obtain ⟨hr, -⟩ := hport _ _ rfl
  rcases hr with hr | hr <;> simp at hr

/-- A lookup that used no reply and reports a name error breaks RFC 1034
5.2.3. -/
theorem runOk_absence : ¬ RunOk host0 [.failed .nameError] := by
  rintro ⟨-, h⟩
  exact (h 0 _ rfl rfl).1 rfl

end DnsResolverRun
