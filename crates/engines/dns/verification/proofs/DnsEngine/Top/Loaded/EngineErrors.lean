import DnsEngine.Lemmas.Responder.Writes.Rcode
import DnsEngine.Top.Loaded.EngineReplies
import DnsEngine.Top.Loaded.FromLoads
import DnsEngine.Top.Loaded.HasRoom
import DnsEngine.Top.Loaded.Room

/-! # The server that runs fails for a loop, or for want of room

The reply that the call finishes has a cause for its RCODE (`reply_ends`, `Cause`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderFinish DnsResponderWrites DnsResponderFull

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

theorem _root_.DnsResponderFull.Loops.into {p : Dns.Run.Responder} {q : Dns.Message} {qn : Dns.Question} (loops : Loops p.zones q qn)
    (one : q.question = [qn]) : LeadsIntoLoop p q :=
  let ⟨n, again, way, around, same⟩ := loops
  have on : ∀ n m, LeadsTo p.zones q qn n m → LeadsOn p q qn n m := fun _ _ => LeadsTo.on
  ⟨qn, by simp [one], n, again, Relation.ReflTransGen.mono on _ _ way, Relation.TransGen.mono on _ _ around, same⟩

/-- Whatever a program loaded, REFUSED and SERVFAIL have a cause. -/
theorem engine_errs_for_loop_or_room (hlaw : DnsResponderArena.MemoryLawful MI) : ErrsForLoopOrRoom (engine MI) := by
  intro limits udp loads s given on query out out' ask length s' q isQuery isOut run read
  have held := tables hlaw given
  obtain ⟨full, reply, allowed⟩ := held.allowed hlaw isQuery isOut run read
  obtain ⟨_, good, -⟩ := held.good
  have asks : IsQuery (wireOf query.val) := by
    by_contra not
    cases DnsEffect.Lib.ok_inj ((not_query_dropped not).symm.trans run)
  suffices cause : Cause MI s on query reply.rcode by
    refine ⟨_, full, reply, held.serves, allowed, fun refused => ?_, fun failed => ?_⟩
    · cases cause with
      | other not => exact (not refused).elim
      | failed failed => rw [refused] at failed; cases failed
      | refused _ read' one why =>
        cases read.symm.trans read'
        exact ⟨_, one ▸ List.mem_singleton_self _, held.not_given why⟩
    · cases cause with
      | other _ not => exact (not failed).elim
      | refused refused => rw [failed] at refused; cases refused
      | @failed _ qn _ read' one standard version why =>
        cases read.symm.trans read'
        by_cases loops : Loops (dataOf MI s).zones q qn
        · exact .inl (loops.into one)
        · have valid := Dns.Wire.decode_question_names read _ (one ▸ List.mem_singleton_self _)
          exact .inr (held.out_of_room (room_left hlaw given).seats standard version one valid loops (why.resolve_left loops))
  cases reply_ends hlaw (DnsResponderLookupMeets.doneContent MI hlaw) good isQuery.short asks run with
  | missing missing => cases DnsEffect.Lib.ok_inj (missing.symm.trans run)
  | replies sends cause =>
    obtain ⟨_, sent, -, -, chosen, fits, answers⟩ := sends.sendable.as_needed hlaw on
    obtain ⟨_, _, _, finish, said, -⟩ := answers isOut.short
    cases DnsEffect.Lib.ok_inj ((sends.run finish).symm.trans run)
    cases said with | whole wrote =>
    obtain ⟨_, -, -, -, -, encodes, -⟩ := allowed.cut
    rw [wrote.octets] at encodes
    rwa [rcode_sent fits encodes, rcode_chosen sends.sendable.rcode chosen]

/-- Whatever a program loaded, a reply says REFUSED or SERVFAIL only for a reason. -/
theorem engine_errs (hlaw : DnsResponderArena.MemoryLawful MI) : ErrsForAReason (engine MI) :=
  ErrsForLoopOrRoom.for_a_reason (engine_errs_for_loop_or_room hlaw)

end DnsLoaded
