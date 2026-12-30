import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic
import DnsEngine.Effect.Responder.Store.NextType

/-! # `Server::lookup`, the one place proofs read it

Runs `follow`. When one RRset answers QTYPE ANY and has no room, `follow` runs again from the same reply for each other TYPE held, until an
RRset has room. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Resolve

variable {M Z R B O S X : Type}

/-- Whether one RRset answers QTYPE ANY. -/
def isOne : responder.write.AnyAnswer → Bool
  | .All => false
  | .One _ => true

namespace Lookup

/-- The runs of `follow` for `reply`, from the one whose TYPE is `any`. `tried` is the last TYPE that was tried. -/
inductive Walk (MI : responder.Memory M Z R B O S X) (reply : responder.write.Reply) (ask : responder.Ask) :
    responder.Server M Z R B O S X → responder.write.AnyAnswer → Std.U16 → core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | found {s s' any tried step reply'} (follow : responder.resolve.Server.follow MI s { reply with any } ask = ok (.Ok step, s', reply')) :
      Walk MI reply ask s any tried (.Ok step) s' reply'
  | full {s s' any tried reply'} (follow : responder.resolve.Server.follow MI s { reply with any } ask = ok (.Err (), s', reply'))
      (last : reply.qtype = responder.resolve.ANY → isOne reply.any = true → responder.store.Server.next_type MI s' tried = ok none) :
      Walk MI reply ask s any tried (.Err ()) s' reply'
  | again {s s1 s' any tried kind res reply1 reply'}
      (follow : responder.resolve.Server.follow MI s { reply with any } ask = ok (.Err (), s1, reply1))
      (isAny : reply.qtype = responder.resolve.ANY) (one : isOne reply.any = true)
      (next : responder.store.Server.next_type MI s1 tried = ok (some kind)) (rest : Walk MI reply ask s1 (.One (some kind)) kind res s' reply') :
      Walk MI reply ask s any tried res s' reply'

variable {MI : responder.Memory M Z R B O S X}

/-- The loop of `lookup`. -/
abbrev loop (MI : responder.Memory M Z R B O S X) (reply : responder.write.Reply) (ask : responder.Ask) (s : responder.Server M Z R B O S X)
    (any : responder.write.AnyAnswer) (tried : Std.U16) :=
  responder.resolve.Server.lookup_loop MI ask s { reply with any } reply.rcode reply.aa reply.echo reply.qname_len reply.qtype reply.qclass
    reply.answers reply.authorities reply.opt reply.glue reply.extra reply.blocked reply.staged
    (reply.qtype = responder.resolve.ANY && isOne reply.any) tried

theorem of_walk {reply : responder.write.Reply} {ask : responder.Ask} {s s' : responder.Server M Z R B O S X}
    {any : responder.write.AnyAnswer} {tried : Std.U16} {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {reply' : responder.write.Reply} (walk : Walk MI reply ask s any tried res s' reply') : loop MI reply ask s any tried = ok (res, s', reply') := by
  induction walk with
  | found follow => rw [loop, responder.resolve.Server.lookup_loop]; simp only [follow, bind_ok, uncurry_apply_pair]
  | full follow last =>
    rw [loop, responder.resolve.Server.lookup_loop]
    simp only [follow, bind_ok, uncurry_apply_pair]
    split
    · rename_i one
      simp only [Bool.and_eq_true, decide_eq_true_eq] at one
      simp only [last one.1 one.2, bind_ok]
    · rfl
  | again follow isAny one next _ rest =>
    have both : (decide (reply.qtype = responder.resolve.ANY) && isOne reply.any) = true := by simp [isAny, one]
    rw [loop, responder.resolve.Server.lookup_loop]
    simp only [follow, bind_ok, uncurry_apply_pair, both, ↓reduceIte, next]
    simpa only [loop, both] using rest

theorem to_walk {reply : responder.write.Reply} {ask : responder.Ask} {s s' : responder.Server M Z R B O S X}
    {any : responder.write.AnyAnswer} {tried : Std.U16} {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {reply' : responder.write.Reply} (run : loop MI reply ask s any tried = ok (res, s', reply')) : Walk MI reply ask s any tried res s' reply' := by
  rw [loop, responder.resolve.Server.lookup_loop] at run
  obtain ⟨r, s1, reply1, both⟩ := bind_inv3 run
  have follow := both.run
  have rest := both.rest
  simp only [uncurry_apply_pair] at rest
  cases r with
  | Ok step =>
    obtain ⟨rfl, rfl, rfl⟩ := triple_inj rest
    exact .found follow
  | Err =>
  dsimp only at rest
  split at rest
  · rename_i one
    simp only [Bool.and_eq_true, decide_eq_true_eq] at one
    obtain ⟨found, next, rest⟩ := bind_inv rest
    cases found with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj rest
      exact .full follow fun _ _ => next
    | some kind =>
      have above := Store.next_type_above next
      exact .again follow one.1 one.2 next (to_walk rest)
  · rename_i notOne
    obtain ⟨rfl, rfl, rfl⟩ := triple_inj rest
    exact .full follow fun isAny one => absurd (by simp [isAny, one]) notOne
termination_by Std.U16.max - tried.val
decreasing_by scalar_tac

end Lookup

/-- The effect lemma of `lookup`. -/
theorem lookup_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (reply : responder.write.Reply)
    (ask : responder.Ask) (res : core.result.Result responder.resolve.Step responder.resolve.Full) (s' : responder.Server M Z R B O S X)
    (reply' : responder.write.Reply) :
    responder.resolve.Server.lookup MI s reply ask = ok (res, s', reply') ↔ Lookup.Walk MI reply ask s reply.any 0#u16 res s' reply' := by
  have same : responder.resolve.Server.lookup MI s reply ask = Lookup.loop MI reply ask s reply.any 0#u16 := by
    rw [responder.resolve.Server.lookup, Lookup.loop]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, any⟩ := reply
    cases any <;> simp only [isOne, bind_ok]
  exact same ▸ ⟨Lookup.to_walk, Lookup.of_walk⟩

end DnsEffect.Responder.Resolve
