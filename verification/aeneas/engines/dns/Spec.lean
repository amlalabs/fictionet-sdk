import FictionetDns

open Aeneas Aeneas.Std fictionet_dns dns.state

namespace DnsSpec

/-- RFC 1035 sections 4.1.1 and 7.3, strengthened by RFC 5452
section 9.1: ID, canonical name, Internet type and both UDP endpoints. -/
def Matches (q : Query) (r : Reply) : Prop :=
  q.id = r.id ∧ q.name = r.name ∧ q.kind = r.kind ∧
  q.server = r.source ∧ q.local = r.destination

/-- RFC 1035 section 7: a stub has no lookup, an outstanding lookup,
or a terminal result waiting for its caller. -/
inductive ResolverState where
  | idle
  | waiting (query : Query)
  | complete (resolution : Resolution)

def observe : State → ResolverState
  | .Idle => .idle
  | .Waiting q => .waiting q
  | .Complete r => .complete r

/-- Packets have already passed syntax, QR, opcode, TC and class checks.
A successful address comes only from an answer record whose owner and
Internet type match the question. -/
inductive Receive (now : U64) (r : Reply) : ResolverState → ResolverState → Prop
  | idle : Receive now r .idle .idle
  | complete (value) : Receive now r (.complete value) (.complete value)
  | timeout (q) : now ≥ q.deadline → Receive now r (.waiting q)
      (.complete ⟨q, .Err .Timeout⟩)
  | answer (q) : now < q.deadline → Matches q r → Receive now r (.waiting q)
      (.complete ⟨q, r.result⟩)
  | discard (q) : now < q.deadline → ¬ Matches q r →
      Receive now r (.waiting q) (.waiting q)

/-- RFC 1035 section 7.2: a lookup expires at its deadline; expiration
does not read a datagram and discards any unsent query. -/
inductive Expire (now : U64) : ResolverState → ResolverState → Prop
  | idle : Expire now .idle .idle
  | complete (value) : Expire now (.complete value) (.complete value)
  | timeout (q) : now ≥ q.deadline → Expire now (.waiting q)
      (.complete ⟨q, .Err .Timeout⟩)
  | wait (q) : now < q.deadline → Expire now (.waiting q) (.waiting q)

/-- Command admission and caller publication. Only idle admits a query;
only complete publishes a result. Unsupported address types and expired
commands complete without emitting a packet. -/
inductive Command (now : U64) (q : Query) : ResolverState → ResolverState → Prop
  | start : (q.kind = 1#u16 ∨ q.kind = 28#u16) → now < q.deadline →
      Command now q .idle (.waiting q)
  | unsupported : (q.kind ≠ 1#u16 ∧ q.kind ≠ 28#u16) →
      Command now q .idle (.complete ⟨q, .Err .Unsupported⟩)
  | expired : (q.kind = 1#u16 ∨ q.kind = 28#u16) → now ≥ q.deadline →
      Command now q .idle (.complete ⟨q, .Err .Timeout⟩)

inductive Publish : ResolverState → Resolution → ResolverState → Prop
  | result (r) : Publish (.complete r) r .idle

/-- Positive authority messages, under RFC 1035 sections 4.1 and 6.2.
The configured table supplies one Internet address per name and type.
Unserved questions are refused without claiming authority for them. -/
structure AuthorityRecord where
  «name» : Name
  address : Address
  ttl : U32

def addressKind : Address → U16
  | .V4 _ => 1#u16
  | .V6 _ => 28#u16

structure AuthorityAnswer where
  question : Query
  record : Option AuthorityRecord
  authoritative : Bool
  code : U8

inductive AuthorityState where
  | ready
  | pending (answer : AuthorityAnswer)

inductive AuthorityReceive (records : List AuthorityRecord) (q : Query) :
    AuthorityState → AuthorityState → Prop
  | positive (record) : record ∈ records → record.name = q.name →
      addressKind record.address = q.kind →
      AuthorityReceive records q .ready (.pending ⟨q, some record, true, 0#u8⟩)
  | refused : (∀ record ∈ records,
      record.name ≠ q.name ∨ addressKind record.address ≠ q.kind) →
      AuthorityReceive records q .ready (.pending ⟨q, none, false, 5#u8⟩)

inductive AuthorityPublish : AuthorityState → AuthorityAnswer → AuthorityState → Prop
  | answer (a) : AuthorityPublish (.pending a) a .ready

/-- The decoded reply obligation for the translated receive function.
Correspondence from datagram bytes to Reply is a separate obligation. -/
def ReplyMatchingObligation : Prop :=
  ∀ (q : Query) (r : Reply) (now : U64) (address : Address),
    now < q.deadline → r.result = .Ok address →
    State.receive (.Waiting q) now r = .ok (.Complete ⟨q, .Ok address⟩) →
    Matches q r

end DnsSpec
