import FictionetEngineDns

/-! # Parts of the resolver's records

Each part of `Dns` and `Pending` is one constructor of `DnsPart` or
`PendingPart`. `Same` says a step keeps a part equal. Effect lemmas and
invariant frames name only the parts a step changes; every other part is
kept by `∀ p, p ∉ changed → p.Same s s'`. -/

open Aeneas Aeneas.Std fictionet_engine_dns

namespace DnsResolverRecord

/-- The fields of `fictionet_engine_dns.Dns`. -/
inductive DnsPart where
  | now
  | connection_count
  | opening_count
  | client_credits
  | draw
  | server_idle
  | output
  | config
  | lookups
  | rtts
  | connections
  | opening
  deriving DecidableEq

/-- The fields of `fictionet_engine_dns.Pending`. -/
inductive PendingPart where
  | request
  | current
  | attempts
  | attempt_count
  | removed
  | round
  | round_count
  | sent
  | sent_count
  | udp_sends
  | tcp_sends
  | next
  | server_next
  | remaining
  | tcp
  | edns
  | udp_size
  | middle_size_tried
  | preferred
  deriving DecidableEq

section
variable {L S A C Q P X : Usize}

/-- Resolver state `s'` keeps part `p` of `s`. -/
def DnsPart.Same (s s' : Dns L S A C Q P X) : DnsPart → Prop
  | .now => s'.now = s.now
  | .connection_count => s'.connection_count = s.connection_count
  | .opening_count => s'.opening_count = s.opening_count
  | .client_credits => s'.client_credits = s.client_credits
  | .draw => s'.draw = s.draw
  | .server_idle => s'.server_idle = s.server_idle
  | .output => s'.output = s.output
  | .config => s'.config = s.config
  | .lookups => s'.lookups = s.lookups
  | .rtts => s'.rtts = s.rtts
  | .connections => s'.connections = s.connections
  | .opening => s'.opening = s.opening

theorem DnsPart.Same.refl (p : DnsPart) (s : Dns L S A C Q P X) : p.Same s s := by
  cases p <;> rfl

theorem DnsPart.Same.symm {p : DnsPart} {s s' : Dns L S A C Q P X}
    (h : p.Same s s') : p.Same s' s := by
  cases p <;> exact Eq.symm h

theorem DnsPart.Same.trans {p : DnsPart} {s1 s2 s3 : Dns L S A C Q P X}
    (h1 : p.Same s1 s2) (h2 : p.Same s2 s3) : p.Same s1 s3 := by
  cases p <;> exact Eq.trans h2 h1

theorem DnsPart.same_of_eq {s s' : Dns L S A C Q P X} (h : s' = s) (p : DnsPart) :
    p.Same s s' := by
  rw [h]; exact DnsPart.Same.refl p s

/-- Pending lookup `p'` keeps part `k` of `p`. -/
def PendingPart.Same (p p' : Pending S A) : PendingPart → Prop
  | .request => p'.request = p.request
  | .current => p'.current = p.current
  | .attempts => p'.attempts = p.attempts
  | .attempt_count => p'.attempt_count = p.attempt_count
  | .removed => p'.removed = p.removed
  | .round => p'.round = p.round
  | .round_count => p'.round_count = p.round_count
  | .sent => p'.sent = p.sent
  | .sent_count => p'.sent_count = p.sent_count
  | .udp_sends => p'.udp_sends = p.udp_sends
  | .tcp_sends => p'.tcp_sends = p.tcp_sends
  | .next => p'.next = p.next
  | .server_next => p'.server_next = p.server_next
  | .remaining => p'.remaining = p.remaining
  | .tcp => p'.tcp = p.tcp
  | .edns => p'.edns = p.edns
  | .udp_size => p'.udp_size = p.udp_size
  | .middle_size_tried => p'.middle_size_tried = p.middle_size_tried
  | .preferred => p'.preferred = p.preferred

theorem PendingPart.Same.refl (k : PendingPart) (p : Pending S A) : k.Same p p := by
  cases k <;> rfl

theorem PendingPart.Same.symm {k : PendingPart} {p p' : Pending S A}
    (h : k.Same p p') : k.Same p' p := by
  cases k <;> exact Eq.symm h

theorem PendingPart.Same.trans {k : PendingPart} {p1 p2 p3 : Pending S A}
    (h1 : k.Same p1 p2) (h2 : k.Same p2 p3) : k.Same p1 p3 := by
  cases k <;> exact Eq.trans h2 h1

theorem PendingPart.same_of_eq {p p' : Pending S A} (h : p' = p) (k : PendingPart) :
    k.Same p p' := by
  rw [h]; exact PendingPart.Same.refl k p

end

/-- Close every kept `DnsPart` that holds by `rfl` or an assumption, leaving
one goal per remaining kept part, named by the part. -/
macro "dns_same" : tactic =>
  `(tactic| (intro p hp; cases p <;>
    first
    | exact absurd hp (by decide)
    | (clear hp; dsimp only [DnsPart.Same]; try with_reducible (first | rfl | assumption))))

/-- Close every kept `PendingPart` that holds by `rfl` or an assumption,
leaving one goal per remaining kept part, named by the part. -/
macro "pending_same" : tactic =>
  `(tactic| (intro p hp; cases p <;>
    first
    | exact absurd hp (by decide)
    | (clear hp; dsimp only [PendingPart.Same]; try with_reducible (first | rfl | assumption))))

end DnsResolverRecord
