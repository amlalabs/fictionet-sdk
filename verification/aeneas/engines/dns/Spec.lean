import FictionetEngines

open Aeneas Aeneas.Std fictionet_engines dns.state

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

/-- An authority retains each question, announces it once, accepts one
matching answer, and keeps the answer only until transport pull or expiry. -/
inductive AuthorityState where
  | empty
  | question (id : U64) (query : Query) (recursion announced : Bool)
  | answer (query : Query) (recursion : Bool) (address : Option Address) (ttl : U32)

def observeSlot : Slot → AuthorityState
  | .Empty => .empty
  | .Question id q rd shown => .question id q rd shown
  | .Answer q rd a ttl => .answer q rd a ttl

def addressKind : Address → U16
  | .V4 _ => 1#u16
  | .V6 _ => 28#u16

def ValidAnswer (q : Query) : Option Address → Prop
  | none => True
  | some a => addressKind a = q.kind

inductive AuthorityReceive (id : U64) (q : Query) (rd : Bool) :
    AuthorityState → AuthorityState → Prop
  | question : AuthorityReceive id q rd .empty (.question id q rd false)

inductive AuthorityAnnounce : AuthorityState → Option AuthorityEvent → AuthorityState → Prop
  | question (id q rd) : AuthorityAnnounce (.question id q rd false)
      (some (.Question id q)) (.question id q rd true)
  | quiet (s) : (∀ id q rd, s ≠ .question id q rd false) →
      AuthorityAnnounce s none s

inductive AuthorityAnswer (id : U64) (a : Option Address) (ttl : U32) :
    AuthorityState → AuthorityState → Prop
  | answer (q rd) : ValidAnswer q a →
      AuthorityAnswer id a ttl (.question id q rd true) (.answer q rd a ttl)
  | discard (s) : (∀ q rd, s = .question id q rd true → ¬ ValidAnswer q a) →
      AuthorityAnswer id a ttl s s

inductive AuthorityExpire (now : U64) : AuthorityState → AuthorityState → Prop
  | empty : AuthorityExpire now .empty .empty
  | question (id q rd shown) : now ≥ q.deadline →
      AuthorityExpire now (.question id q rd shown) .empty
  | answer (q rd a ttl) : now ≥ q.deadline →
      AuthorityExpire now (.answer q rd a ttl) .empty
  | waiting (id q rd shown) : now < q.deadline →
      AuthorityExpire now (.question id q rd shown) (.question id q rd shown)
  | sending (q rd a ttl) : now < q.deadline →
      AuthorityExpire now (.answer q rd a ttl) (.answer q rd a ttl)

inductive AuthorityPublish : AuthorityState → AuthorityState → Prop
  | answer (q rd a ttl) : AuthorityPublish (.answer q rd a ttl) .empty

/-- The bounded table never has more live entries than storage slots. -/
def occupied (slots : List AuthorityState) : Nat :=
  (slots.filter fun s => match s with | .empty => false | _ => true).length

/-- The decoded reply obligation for the translated receive function.
Correspondence from datagram bytes to Reply is a separate obligation. -/
def ReplyMatchingObligation : Prop :=
  ∀ (q : Query) (r : Reply) (now : U64) (address : Address),
    now < q.deadline → r.result = .Ok address →
    State.receive (.Waiting q) now r = .ok (.Complete ⟨q, .Ok address⟩) →
    Matches q r

end DnsSpec
