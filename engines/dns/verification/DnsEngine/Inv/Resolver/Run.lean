import Dns.Facts.ProtoSpec
import Dns.Spec.Resolver
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.QueryWire
import DnsEngine.Effect.Names.NameRoot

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

/-- RFC 1035 4.1, 4.1.1, 4.2.1, RFC 6891 6.1.2, 6.2.3: for a question whose
name is a valid domain name, with no zone-transfer QTYPE and an OPT offer the
host can receive, the standard query keeps every message rule of `SentOk`. -/
structure QueryMessageOk (id : U16) (question : fictionet_engine_dns.Question)
    (opt : Option U16) (receivable : Nat) (on : Transport) (n : Name) : Prop where
  valid : Name.Valid n
  flat : DnsQueryWire.nameOf question = Name.flat n
  sender_rules : QuerySenderRules (DnsQueryWire.queryMessage id n question.qtype question.qclass opt)
  encodes : Encodes (DnsQueryWire.queryMessage id n question.qtype question.qclass opt)
    (Encode.message (DnsQueryWire.queryMessage id n question.qtype question.qclass opt))
  udp_fits : UdpRequestFits none
    (Encode.message (DnsQueryWire.queryMessage id n question.qtype question.qclass opt))
  axfr_ok : AxfrQueryTransportOk (DnsQueryWire.queryMessage id n question.qtype question.qclass opt) on
  payload_ok : ∀ o, (DnsQueryWire.queryMessage id n question.qtype question.qclass opt).opt? = some o →
    PayloadAdvertisementRecommended receivable o

theorem query_message_ok (id : U16) (question : fictionet_engine_dns.Question)
    (hname : ∃ n, Name.Valid n ∧ DnsQueryWire.nameOf question = Name.flat n)
    (opt : Option U16) (hq : question.qtype.val ≠ 252) (receivable : Nat)
    (hopt : ∀ sz, opt = some sz → 512 ≤ receivable ∧ sz.val ≤ receivable) (on : Transport) :
    ∃ n, QueryMessageOk id question opt receivable on n := by
  obtain ⟨buf, hbuf⟩ := buffer_512
  -- A scratch area for the encoder: the one `Scratch::new` makes.
  obtain ⟨sc0, -⟩ := DnsQueryWire.scratch_new_ok
  obtain ⟨res, sc', out', _hr2⟩ := DnsQueryWire.query_wire_rfc id question opt sc0 buf
    (by rw [hbuf]) (by rw [hbuf]; scalar_tac)
  obtain ⟨-, hres⟩ := _hr2
  cases res with
  | none => exact absurd hname hres
  | some len =>
    obtain ⟨n, hv, hflat, _hr1⟩ := hres; obtain ⟨htake, henc, hfits⟩ := _hr1
    rw [htake] at henc hfits
    obtain ⟨-, hsr⟩ := DnsQueryWire.queryMessage_fits id n hv question.qtype question.qclass opt
    have _hqh := DnsQueryWire.queryMessage_header id n question.qtype question.qclass opt
    have hqr := _hqh.qr; have hop := _hqh.opcode
    refine ⟨n, {
      valid := hv, flat := hflat, sender_rules := ⟨hsr, hqr, .intro ?_ ⟨?_, ?_⟩⟩,
      encodes := henc, udp_fits := hfits, axfr_ok := ?_, payload_ok := ?_ }⟩
    · rw [hop]; decide
    · intro o ho
      cases opt with
      | none => simp [DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.opt?] at ho
      | some sz =>
        simp [DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.opt?] at ho
        subst ho; rfl
    · intro r hr
      cases opt <;>
        simp [DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.additionalRRs] at hr
    · rintro ⟨qn, hqn, hax⟩
      simp [DnsQueryWire.queryMessage] at hqn
      subst hqn
      exact absurd (by simpa [DnsQueryWire.u16Fin, RRType.axfr] using hax) hq
    · intro o ho
      cases opt with
      | none => simp [DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.opt?] at ho
      | some sz =>
        simp [DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.opt?] at ho
        subst ho
        obtain ⟨h512, hsz⟩ := hopt sz rfl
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
  obtain ⟨p0, -⟩ : ∃ p, fictionet_engine_dns.lookup.empty 1#usize 1#usize = ok p := ⟨_, rfl⟩
  obtain ⟨q0, hq0n, hq0t, hq0c⟩ : ∃ q : fictionet_engine_dns.Question,
      q.name = fictionet_engine_dns.names.Name.ROOT ∧ q.qtype = 1#u16 ∧ q.qclass = 1#u16 :=
    ⟨{ p0.request.question with
        «name» := fictionet_engine_dns.names.Name.ROOT, qtype := 1#u16, qclass := 1#u16 },
      rfl, rfl, rfl⟩
  obtain ⟨n, _hqm⟩ :=
    query_message_ok 7#u16 q0 ⟨[], DnsQueryWire.root_valid, root_nameOf q0 hq0n⟩
      (some 1232#u16) (by rw [hq0t]; decide) 1232
      (fun sz h => by cases h; exact ⟨by decide, by decide⟩) .udp
  have hv := _hqm.valid; have hflat := _hqm.flat; have hsr := _hqm.sender_rules
  have henc := _hqm.encodes; have hfits := _hqm.udp_fits; have hax := _hqm.axfr_ok; have hpay := _hqm.payload_ok
  rw [root_nameOf q0 hq0n] at hflat
  simp only [hq0t, hq0c] at hsr henc hfits hax hpay
  refine ⟨fun i s h => ?_, fun i r h => ?_⟩
  · match i, h with
    | 1, h =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Event.sent.injEq] at h
      subst h
      refine ⟨⟨4096#u16, by simp [sent0], fun src dst h => ?_⟩, fun src dst h => ?_, .intro n ⟨hv, hflat, hsr, .intro henc ⟨hfits, hax, hpay⟩⟩⟩
      · simp only [sent0, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h; rfl
      · simp only [sent0, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨Or.inr (by decide), by decide, by decide, by simp [host0, src0]⟩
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
