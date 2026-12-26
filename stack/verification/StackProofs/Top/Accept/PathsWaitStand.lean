import StackProofs.Acceptance.PublicNetStart
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Accept.PutOffSincePoll
import StackProofs.Top.Accept.WaitsCalls
import StackProofs.Top.Glue.PathsWaitKept
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollNetTraceSawTexts
import StackProofs.Top.Glue.PollStackConfigGen
import StackProofs.Top.Glue.PollTcpSetsNamed
import TcpLayer.Top.Calls.PutOffOnlyStart

/-! # The paths of the segments TCP put off still wait, between any two calls

They wait until something below changes by itself (`PathsRest`): so they do at the time of any rest that follows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- A new net: TCP put nothing off, and the sockets have taken no configuration. -/
theorem PathsRest.start (start : PublicNetStart p before) :
    WaitsStand (PathsRest p) before.ifaceState.stack before.sockets where
  marked := by
    rw [← Library.ok_inj ((StackEffect.set_receive_limit_eq _ _).symm.trans start.limited)]
    exact iface_new_config_gen_marked start.ifaceNew
  waits := by
    intro t _
    unfold SegmentsPutOff
    rw [(socket_set_new_fields start.socketsNew).tcpHostEq]
    exact .start p.storage.tcpLayer start.tcpNew start.installed
  inStep := .inr (by rw [(socket_set_new_fields start.socketsNew).configGen]; decide)

/-- **Every public call**, where TCP's clock is not past the stack's. -/
theorem PathsRest.step (saw : call.Saw m next seen) (reached : PublicReached p before m) (there : PublicReached p after next)
    (due : TcpDueKept before)
    (table : PublicTcpTableKept p before.sockets.tcp)
    (clock : before.sockets.tcp.host.clock.val ≤ before.ifaceState.stack.last_now.val)
    (stands : WaitsStand (PathsRest p) before.ifaceState.stack before.sockets) :
    WaitsStand (PathsRest p) after.ifaceState.stack after.sockets := by
  have put (t : U64) (past : t.val ≤ before.ifaceState.stack.last_now.val) :
      TcpTop.PutOffOnly p.tcp.fictionet_layer_tcpmemoryMemoryInst t.val (SegmentRests before.ifaceState.stack t)
        (tcpAtMtu before.sockets.tcp.host m.base.mtu) := TcpTop.PutOffOnly.at_mtu.mpr (stands.waits t past)
  have kept := PutOffUpToNow.intake (p := p) (Q := SegmentRests) SegmentRests.unmoved
  refine kept.public_call (PathsWait.kept p) PathsRest.waits call reached stands (fun _ later t _ => ?_) (fun still => ?_)
    fun sending waits => waits.rests there.lower.ready (put_off_since_poll due reached there sending)
  · -- What was put off by the old clock waits as before, and nothing was put off after it.
    rcases le_or_gt t.val before.ifaceState.stack.last_now.val with old | new
    · refine (stands.waits t old).weaker fun _ network _ waits u upTo early => ?_
      have waits := waits u upTo (early.imp_right fun rests => ⟨rests.timer, rests.routes⟩)
      cases network with
      | V4 => exact waits
      | V6 =>
        exact fun bare away past view hop reads held route =>
          .inr ((waits bare away (later.le.trans past) view hop reads held route).resolve_left
            fun ethernet => nomatch bare.symm.trans ethernet.1)
    · exact TcpTop.PutOffOnly.at_mtu.mp ((put _ le_rfl).past_clock p.storage.tcpLayer reached.tcp.1 (clock.trans_lt new))
  · rcases saw.tcp_or_kept still with ⟨_, _, named, ran⟩ | same
    · exact fun t past =>
        TcpTop.PutOffOnly.at_mtu.mp (ran.1.keeps_put_off reached.tcp.1 (named.sets_options table) (put t past))
    · exact fun t past => by unfold SegmentsPutOff; rw [same]; exact stands.waits t past

#print axioms PathsRest.start
#print axioms PathsRest.step

end StackAccept
