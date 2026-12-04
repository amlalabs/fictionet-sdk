import FictionetEngineDns

/-! # Parts of the responder's records

Each part of `responder.Server` (with `arenas` split into its six arenas) and
of `responder.write.Reply` is one constructor of `ServerPart` or `ReplyPart`.
`Same` says a step keeps a part equal. Effect lemmas and invariant frames
name only the parts a step changes; every other part is kept by
`∀ p, p ∉ changed → p.Same s s'`. -/

open Aeneas Aeneas.Std fictionet_engine_dns

namespace DnsResponderRecord

/-- The fields of `responder.Server`, with `arenas` expanded into its six arenas. -/
inductive ServerPart where
  | zones_len
  | records_len
  | blocked_len
  | octets_len
  | config
  | zones
  | records
  | blocked
  | octets
  | stage
  | sections
  | scratch
  deriving DecidableEq

/-- The fields of `responder.write.Reply`. -/
inductive ReplyPart where
  | rcode
  | aa
  | echo
  | qname_len
  | qtype
  | qclass
  | answers
  | authorities
  | opt
  | glue
  | extra
  | blocked
  | staged
  deriving DecidableEq

section
variable {M Z R B O S X : Type}

/-- Responder server `s'` keeps part `p` of `s`. -/
def ServerPart.Same (s s' : responder.Server M Z R B O S X) : ServerPart → Prop
  | .zones_len => s'.zones_len = s.zones_len
  | .records_len => s'.records_len = s.records_len
  | .blocked_len => s'.blocked_len = s.blocked_len
  | .octets_len => s'.octets_len = s.octets_len
  | .config => s'.config = s.config
  | .zones => s'.arenas.zones = s.arenas.zones
  | .records => s'.arenas.records = s.arenas.records
  | .blocked => s'.arenas.blocked = s.arenas.blocked
  | .octets => s'.arenas.octets = s.arenas.octets
  | .stage => s'.arenas.stage = s.arenas.stage
  | .sections => s'.arenas.sections = s.arenas.sections
  | .scratch => s'.scratch = s.scratch

theorem ServerPart.Same.refl (p : ServerPart) (s : responder.Server M Z R B O S X) :
    p.Same s s := by
  cases p <;> rfl

theorem ServerPart.Same.symm {p : ServerPart} {s s' : responder.Server M Z R B O S X}
    (h : p.Same s s') : p.Same s' s := by
  cases p <;> exact Eq.symm h

theorem ServerPart.Same.trans {p : ServerPart} {s1 s2 s3 : responder.Server M Z R B O S X}
    (h1 : p.Same s1 s2) (h2 : p.Same s2 s3) : p.Same s1 s3 := by
  cases p <;> exact Eq.trans h2 h1

theorem ServerPart.same_of_eq {s s' : responder.Server M Z R B O S X} (h : s' = s)
    (p : ServerPart) : p.Same s s' := by
  rw [h]; exact ServerPart.Same.refl p s

end

/-- Reply header `rp'` keeps part `p` of `rp`. -/
def ReplyPart.Same (rp rp' : responder.write.Reply) : ReplyPart → Prop
  | .rcode => rp'.rcode = rp.rcode
  | .aa => rp'.aa = rp.aa
  | .echo => rp'.echo = rp.echo
  | .qname_len => rp'.qname_len = rp.qname_len
  | .qtype => rp'.qtype = rp.qtype
  | .qclass => rp'.qclass = rp.qclass
  | .answers => rp'.answers = rp.answers
  | .authorities => rp'.authorities = rp.authorities
  | .opt => rp'.opt = rp.opt
  | .glue => rp'.glue = rp.glue
  | .extra => rp'.extra = rp.extra
  | .blocked => rp'.blocked = rp.blocked
  | .staged => rp'.staged = rp.staged

theorem ReplyPart.Same.refl (p : ReplyPart) (rp : responder.write.Reply) : p.Same rp rp := by
  cases p <;> rfl

theorem ReplyPart.Same.symm {p : ReplyPart} {rp rp' : responder.write.Reply}
    (h : p.Same rp rp') : p.Same rp' rp := by
  cases p <;> exact Eq.symm h

theorem ReplyPart.Same.trans {p : ReplyPart} {rp1 rp2 rp3 : responder.write.Reply}
    (h1 : p.Same rp1 rp2) (h2 : p.Same rp2 rp3) : p.Same rp1 rp3 := by
  cases p <;> exact Eq.trans h2 h1

theorem ReplyPart.same_of_eq {rp rp' : responder.write.Reply} (h : rp' = rp) (p : ReplyPart) :
    p.Same rp rp' := by
  rw [h]; exact ReplyPart.Same.refl p rp

/-- Close every kept `ServerPart` that holds by `rfl` or an assumption, leaving
one goal per remaining kept part, named by the part. -/
macro "server_same" : tactic =>
  `(tactic| (intro p hp; cases p <;>
    first
    | exact absurd hp (by decide)
    | (clear hp; dsimp only [ServerPart.Same]; try with_reducible (first | rfl | assumption))))

/-- Close every kept `ReplyPart` that holds by `rfl` or an assumption, leaving
one goal per remaining kept part, named by the part. -/
macro "reply_same" : tactic =>
  `(tactic| (intro p hp; cases p <;>
    first
    | exact absurd hp (by decide)
    | (clear hp; dsimp only [ReplyPart.Same]; try with_reducible (first | rfl | assumption))))

end DnsResponderRecord
