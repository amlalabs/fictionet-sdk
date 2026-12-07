import FictionetEngineDns.Groups.responder_write_NOTIMP
import Library

/-! # `Server::answer_truncated`, the one place proofs read it

`answer_truncated` answers a UDP query with `truncate` set to `Always`, forcing
`Server::finish` to emit a truncated reply with `TC` set, and then restores
`truncate` to `AsNeeded`. `answer_truncated_effect` states its run in terms of
`Server::answer`; this file is the only one that unfolds
`responder.resolve.Server.answer_truncated`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Resolve

variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- The effect lemma of `Server::answer_truncated`: it runs `Server::answer`
over UDP with `truncate := .Always` and restores `truncate := .AsNeeded`. -/
theorem answer_truncated_effect (s : responder.Server M Z R B O S X)
    (query out : Slice Std.U8) (ask : responder.Ask)
    (res : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice Std.U8) :
    responder.resolve.Server.answer_truncated mem s query out ask = ok (res, s', out') ↔
      ∃ s1, responder.resolve.Server.answer mem { s with truncate := .Always }
          .Udp query out ask = ok (res, s1, out') ∧
        s' = { s1 with truncate := .AsNeeded } := by
  unfold responder.resolve.Server.answer_truncated
  constructor
  · intro h
    obtain ⟨⟨res1, s1, out1⟩, hans, hok⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at hok
    have heq := Library.ok_inj hok
    rcases Prod.mk.inj heq with ⟨hres, heq⟩
    rcases Prod.mk.inj heq with ⟨hs', hout⟩
    subst hres; subst hout
    exact ⟨s1, hans, hs'.symm⟩
  · rintro ⟨s1, hans, rfl⟩
    rw [hans, bind_ok]
    rfl

/-- `Server::answer_truncated` always leaves `truncate` restored to `AsNeeded`. -/
theorem answer_truncated_restores {s : responder.Server M Z R B O S X}
    {query out : Slice Std.U8} {ask : responder.Ask}
    {res : responder.Outcome} {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
    (h : responder.resolve.Server.answer_truncated mem s query out ask = ok (res, s', out')) :
    s'.truncate = .AsNeeded := by
  obtain ⟨_, _, rfl⟩ := (answer_truncated_effect mem s query out ask res s' out').mp h
  rfl

end DnsEffect.Responder.Resolve
