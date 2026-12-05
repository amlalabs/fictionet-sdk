import DnsEngine.Top.Resolver
import DnsEngine.Effect.Reply.Lookup

/-! # Every reply the resolver takes up matches one of its queries

RFC 5452 9.1: "A resolver implementation MUST match responses to all of the
following attributes of the query: Source address against query destination
address, Destination address against query source address, Destination port
against query source port, Query ID, Query name, Query class and type". And
RFC 1035 7.3: "Discard datagrams which are queries when responses are
expected".

`replies_match_udp`: in every run of the translated engine from `Dns::new`
(`DnsResolverInv.Called`), whenever a one-question UDP reply is handed in the
way the stack hands one in (`Call.reply`: `reply_lookup`, then `take_reply`
at its position), and `reply_lookup` names a lookup, then the reply has QR set
and that lookup recorded a UDP transmission whose standard query
(`DnsQueryWire.queryMessage` with the transmission's ID and OPT offer and the
lookup's question, the message `DnsResolverRun.SentOk` describes for a sent
query) the reply matches as `Dns.ResolverResponseMatches` and
`Dns.ResponseMatches` require. A reply with QR clear names no lookup. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

variable {B : Type} {L S A C Q P X R : Usize}

local macro "wire(" l:term ")" : term => `(List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) $l)

/-- The standard query carries its ID (RFC 1035 4.1.1). -/
theorem queryMessage_id (id : U16) (n : Dns.Name) (qtype qclass : U16) (opt : Option U16) :
    (DnsQueryWire.queryMessage id n qtype qclass opt).header.id.val = id.val := by
  simp only [DnsQueryWire.queryMessage, Dns.decodeHeader, Dns.bits]
  rw [Dns.be16_beBytes_two (by scalar_tac)]
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-- What the first `n` calls keep: the invariant, at every state of the run. -/
theorem run_inv (inst : message.Octets B)
    (cfg : Config P X) (s0 : Dns L S A C Q P X) (hnew : Dns.new L S A C Q cfg = ok (some s0))
    (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned)
    (hst : st 0 = s0) (n : Nat) (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1))) :
    Inv cfg (drawsUpTo call n) (st n) :=
  (prefix_ok inst cfg st call ans (hst ▸ new_inv cfg s0 hnew) n hcalls).1

/-- The UDP transmission `replies_match_udp` names for a matched reply, by
name: at position `k` of the row `p`, from `qLocal` to `qRemote`, for a valid
name `nm` of the lookup's question, and the reply matches its standard query
as `Dns.ResolverResponseMatches` and `Dns.ResponseMatches` require. -/
@[mk_iff replySent_iff]
inductive ReplySent (p : Pending S A) (r : Dns.Message) (rLocal rRemote : Endpoint) : Prop
  | intro (k : Nat) (a : Attempt) (qLocal qRemote : Endpoint) (nm : Dns.Name)
      (lt : k < p.attempt_count.val) (at_k : p.attempts.val[k]? = some a)
      (route : a.route = .Udp qLocal qRemote) (valid : Dns.Name.Valid nm)
      (name_eq : DnsQueryWire.nameOf p.request.question = Dns.Name.flat nm)
      (resolver : Dns.ResolverResponseMatches (epOf qLocal) (epOf qRemote) (epOf rRemote) (epOf rLocal)
        (DnsQueryWire.queryMessage a.id nm p.request.question.qtype
          p.request.question.qclass a.opt) r)
      (response : Dns.ResponseMatches
        (DnsQueryWire.queryMessage a.id nm p.request.question.qtype
          p.request.question.qclass a.opt) r)

/-- The lookup in slot `slot`, row `p`, that a matched reply names, with the
transmission (`ReplySent`). -/
@[mk_iff replyRow_iff]
structure ReplyRow (s0 : Dns L S A C Q P X) (r : Dns.Message) (rLocal rRemote : Endpoint)
    (at_ slot : Usize) (p : Pending S A) : Prop where
  slot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s0.lookups at_ = ok slot
  row : s0.lookups.rows.val[slot.val]? = some p
  sent : ∃ (k : Nat) (a : Attempt) (qLocal qRemote : Endpoint) (nm : Dns.Name),
    k < p.attempt_count.val ∧ p.attempts.val[k]? = some a ∧
    a.route = .Udp qLocal qRemote ∧ Dns.Name.Valid nm ∧
    DnsQueryWire.nameOf p.request.question = Dns.Name.flat nm ∧
    Dns.ResolverResponseMatches (epOf qLocal) (epOf qRemote) (epOf rRemote) (epOf rLocal)
      (DnsQueryWire.queryMessage a.id nm p.request.question.qtype
        p.request.question.qclass a.opt) r ∧
    Dns.ResponseMatches
      (DnsQueryWire.queryMessage a.id nm p.request.question.qtype
        p.request.question.qclass a.opt) r

/-- RFC 5452 9.1 and RFC 1035 7.3 over every run: see the module comment.
`bytes` are the reply's octets as the engine's message view reads them, `r`
its decoding with the one question `rq` (where the view locates it). -/
theorem replies_match_udp (inst : message.Octets B)
    (cfg : Config P X) (s0 : Dns L S A C Q P X) (hnew : Dns.new L S A C Q cfg = ok (some s0))
    (n : Nat) (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned)
    (hst : st 0 = s0) (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1)))
    (i : Nat) (hi : i < n) (rLocal rRemote : Endpoint) (msg : message.Message B R)
    (at_ : Usize) (t : Option reply.Taken)
    (hc : call i = .reply (.Udp rLocal rRemote) msg) (ha : ans i = .replied at_ t)
    (bytes : Slice U8) (r : Dns.Message) (rq : Dns.Question)
    (hoct : inst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val)))
    (hqd1 : Dns.be16 (wire(bytes.val)) 4 = 1)
    (hAtEnd : msg.question_at.val + (Dns.Name.flat rq.qname).length + 4 = msg.question_end.val)
    (hEndLen : msg.question_end.val ≤ bytes.length)
    (hValidR : Dns.Name.Valid rq.qname)
    (hRName : wire((bytes.val.drop msg.question_at.val).take (Dns.Name.flat rq.qname).length) =
      Dns.Name.flat rq.qname)
    (hRType : Dns.be16 (wire(bytes.val)) (msg.question_end.val - 4) = rq.qtype.val)
    (hRClass : Dns.be16 (wire(bytes.val)) (msg.question_end.val - 2) = rq.qclass.val)
    (hrQ : r.question = [rq]) :
    (r.header.qr = false → at_ = (st i).lookups.count) ∧
    (at_.val < (st i).lookups.count.val →
      ∃ slot p, slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) (st i).lookups at_ = ok slot ∧
        (st i).lookups.rows.val[slot.val]? = some p ∧
        ∃ (k : Nat) (a : Attempt) (qLocal qRemote : Endpoint) (nm : Dns.Name),
          k < p.attempt_count.val ∧ p.attempts.val[k]? = some a ∧
          a.route = .Udp qLocal qRemote ∧ Dns.Name.Valid nm ∧
          DnsQueryWire.nameOf p.request.question = Dns.Name.flat nm ∧
          Dns.ResolverResponseMatches (epOf qLocal) (epOf qRemote) (epOf rRemote) (epOf rLocal)
            (DnsQueryWire.queryMessage a.id nm p.request.question.qtype
              p.request.question.qclass a.opt) r ∧
          Dns.ResponseMatches
            (DnsQueryWire.queryMessage a.id nm p.request.question.qtype
              p.request.question.qclass a.opt) r) := by
  have hinv := run_inv inst cfg s0 hnew st call ans hst i (fun j hj => hcalls j (by omega))
  have hcall := hcalls i hi
  rw [hc, ha] at hcall
  obtain ⟨hlk, -, -⟩ := hcall
  obtain ⟨hq0, hmatch⟩ := DnsEngineReplyLookup.reply_lookup_udp_rfc inst (st i) rLocal rRemote
    msg bytes r rq hoct hlen hdec hqd1 hAtEnd hEndLen hValidR hRName hRType hRClass hrQ
  refine ⟨fun hqr => ?_, fun hat => ?_⟩
  · rw [hq0 hqr] at hlk
    exact (ok_eq_ok.mp hlk).symm
  · obtain ⟨slot, p, hrm⟩ := hmatch at_ hlk hat
    have hr := (DnsEngineReplyLookup.udpRowMatched_iff ..).mpr hrm
    have hrow := hr.row
    match (DnsEngineReplyLookup.udpSentMatched_iff ..).mpr hr.sent with
    | .intro (i := k) (a := a) (qLocal := qLocal) (qRemote := qRemote) (lt := hk) (at_i := hka)
        (route := hroute) (answers_q := hm) =>
    have hsl : slot.val < L.val := by
      have := (List.getElem?_eq_some_iff.mp hrow).1
      rw [(st i).lookups.rows.property] at this
      exact this
    have hro := hinv.rows slot.val hsl
    have hcur := hro.current
    obtain ⟨nm, hv, hflat⟩ := hro.name_ok
    have hp : (st i).lookups.rows.val[slot.val]'(by
        rw [(st i).lookups.rows.property]; exact hsl) = p :=
      Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hrow)
    rw [hp] at hcur hflat
    have hname : DnsQueryWire.nameOf p.request.question = Dns.Name.flat nm := hflat
    have hqr := (DnsQueryWire.queryMessage_header a.id nm
      p.request.question.qtype p.request.question.qclass a.opt).qr
    obtain ⟨hres, hresp⟩ := hm _ ⟨nm, DnsQueryWire.u16Fin p.request.question.qtype,
        DnsQueryWire.u16Fin p.request.question.qclass⟩ hqr
      (queryMessage_id _ _ _ _ _) rfl hv (by scalar_tac)
      (by rw [hcur]; exact hname) rfl rfl
    exact ⟨slot, p, (replyRow_iff ..).mp
      { slot_eq := hr.slot_eq, row := hrow
        sent := (replySent_iff ..).mp (.intro (k := k) (a := a) (qLocal := qLocal) (qRemote := qRemote)
          (nm := nm) (lt := hk) (at_k := hka) (route := hroute) (valid := hv) (name_eq := hname)
          (resolver := hres) (response := hresp)) }⟩

#print axioms replies_match_udp

end DnsResolverInv
