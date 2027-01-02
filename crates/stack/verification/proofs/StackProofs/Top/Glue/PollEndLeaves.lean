import StackProofs.Top.Glue.PollEndWakeRound

/-! # What the egress loop leaves, the device full or not

`EgressLoopAnswered.leaves`: a loop ends by a turn of the transports, or by a frame of the layers below that the device did not
take. So a fact holds of the stack where any loop ends when it holds where a transport may send and such a frame leaves it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {now : fictionet_core.Time} {isIp : Bool} {Leaves : stackOn! p.link p.ip → Prop}
  (laws : PublicPollStepLaws p) (turned : ∀ {s : p.State} {finds : Prop}, PublicTurnState p isIp s finds → Leaves s.ifaceState.stack)
  (refused : ∀ {s : p.Iface} {dev dev' : p.D} {set : p.Sockets} {stack : stackOn! p.link p.ip},
    PublicLowerState p isIp ⟨s, dev, set⟩ →
    iface.egress.InterfaceOf.lower_step p.link.mem p.ip.mem p.driver s.stack now dev = ok (.Full, stack, dev') → Leaves stack)

include laws turned refused

/-- The step that stopped a drain. -/
private theorem step_leaves {s out : p.State} {went : iface.Went}
    (step : drainStep isIp p.driver now p.tcp p.udp s = ok (went, out)) (none_ : went ≠ .Sent) (some_ : went ≠ .Nothing)
    (here : PublicLowerState p isIp s) : Leaves out.ifaceState.stack := by
  have frame {s : p.State} (here : PublicLowerState p isIp s) (step : lowerFrame p.driver now s = ok (went, out)) :
      Leaves out.ifaceState.stack := by
    obtain ⟨⟨_, _, _⟩, ran, same⟩ := Library.bind_ok_inv step
    cases Library.ok_inj same
    cases went with
    | Sent => exact absurd rfl none_
    | Nothing => exact absurd rfl some_
    | Full => exact refused here ran
    | Retry => exact (lower_step_not_retry _ _ _ _ _ _ ran).elim
  obtain ⟨⟨first, mid⟩, begins, step⟩ := Library.bind_ok_inv step
  unfold transportsFirst at begins
  split at begins
  · cases between_ran.mp begins with
    | still => exact frame here step
    | @turn _ _ _ gave sent _ _ _ clocked run =>
      have there := (here.clocks laws clocked).turn laws run
      cases sent with
      | true => cases Library.ok_inj step; exact absurd rfl none_
      | false =>
        cases gave with
        | Nothing => exact frame there.below step
        | _ => cases Library.ok_inj step; exact turned there
  · cases Library.ok_inj begins
    exact frame here step

/-- A drain that did not end with nothing to send. -/
private theorem drain_leaves {s out : p.State} {before changed : Bool} {went : iface.Went}
    (run : LowerDrain isIp p.driver now p.tcp p.udp s before went out changed) (some_ : went ≠ .Nothing)
    (here : PublicLowerState p isIp s) : Leaves out.ifaceState.stack := by
  induction run with
  | idle => exact absurd rfl some_
  | stop step none_ => exact step_leaves laws turned refused step none_ some_ here
  | dropped step _ _ ih | sent step _ ih =>
    exact ih some_ ((LoopCarries.nothing.phase false false).step laws step here trivial).1

omit refused in
private theorem rounds_leave {s out : p.State} {udpEmpty tcpIdle before changed noFull : Bool} {ended : EgressEnd}
    (run : EgressRoundsAnswered isIp udpEmpty tcpIdle p.driver now p.tcp p.udp s before out changed ended noFull)
    (here : PublicTurnState p isIp s) : Leaves out.ifaceState.stack := by
  induction run with
  | next advanced _ ih => exact ih (round_next laws (LoopCarries.nothing.phase udpEmpty tcpIdle) here trivial advanced).1
  | stop done =>
    cases done with
    | quiet reads => exact turned (here.reads reads)
    | nothing reads _ turn | full reads _ turn _ | retry reads _ turn =>
      exact turned ((here.reads reads).turn laws (after := ⟨_, _, _⟩) turn)

theorem EgressLoopAnswered.leaves {start out : p.State} {udpEmpty before changed noFull : Bool}
    (run : EgressLoopAnswered p.driver now p.tcp p.udp isIp udpEmpty start out before changed noFull)
    (here : PublicLoopState p isIp start)
    (place : ∀ {s stack : stackOn! p.link p.ip}, StackEffect.Tx.PlaceTaken s stack → Leaves s → Leaves stack)
    (above : ∀ {stack : stackOn! p.link p.ip} {ip lookups}, Leaves stack → Leaves { stack with ip, lookups }) :
    PublicLoopState p isIp out ∧ Leaves out.ifaceState.stack :=
  run.of_phases (Ends := fun out => Leaves out.ifaceState.stack) laws here fun here phase => by
    have ends {s out : p.State} {ended : EgressEnd} {marked : Bool} {answer : Bool × Bool}
        (leaves : Leaves s.ifaceState.stack) (settled : ended.settle p.tcp p.udp s marked = ok (answer, out)) :
        Leaves out.ifaceState.stack := by
      obtain ⟨_, taken, -, _, _, told, -⟩ := EgressEnd.settle_iface settled
      rw [told]
      exact above (place taken leaves)
    cases phase with
    | full inside lower _ settled | again inside lower settled =>
      have here := here.inside laws inside
      exact ends (drain_leaves laws turned refused lower nofun here) settled
    | ready inside lower turns settled =>
      have here := (here.inside laws inside).drained laws lower
      exact ends (rounds_leave laws turned turns here) settled

#print axioms EgressLoopAnswered.leaves

end StackGlue.Poll
