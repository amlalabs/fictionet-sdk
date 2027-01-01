import StackProofs.Top.Glue.PollEgressBlocked
import StackProofs.Top.Glue.PollPublicPollJoinInside
import StackProofs.Top.Glue.PollReturnsEgressTurn
import StackProofs.Top.Glue.PollReturnsInsideOwed

/-! # What IP owes the host itself is settled, and that returns

A message taken in may give the transports more to do, but IP owes one fewer then. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Tx (ipMem settleDue)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {b : PublicBase p} {Holds : p.D → Prop} {tick : U64}

/-- The settling returns. -/
private theorem PublicPollAt.settle_returns {s : p.State} {m : PublicModel p} (at_ : PublicPollAt p s m)
    (synced : PublicSynced p s m) :
    ∃ r, settleDue (socketUpper p.tcp p.udp) s.ifaceState.stack s.sockets = ok r := by
  unfold settleDue tx.Stack.inside_due fictionet_layer_ip.reasm.Reassembly.wake
  simp only [bind_ok]
  split
  case isFalse => exact ⟨_, rfl⟩
  obtain ⟨-, within, most⟩ := callTime_eq_val_of_le_max_instant at_.lower.maxTime
  have clock := at_.lower.ready.ipClock
  obtain ⟨ticked, ticks⟩ : ∃ host, fictionet_layer_ip.Host.set_now (ipMem p.ip) s.ifaceState.stack.ip.host
      s.ifaceState.stack.last_now = ok host :=
    ⟨_, IpLayerHost.set_now_route_cache_eq ..⟩
  obtain ⟨_, _, _, _, _, _, atSt⟩ := at_.lower.lower.elim (·.ip) (·.ip)
  obtain ⟨ended, _, _, ends, -⟩ := IpLayerTop.expire_routed (atSt.routedAt.set_now ticks) s.ifaceState.stack.last_now
    (max_eq_left ((IpLayerTop.LocalCall.ticks ticks).kept.late.trans (max_le (by rw [within]; exact clock) (by rw [within])))).symm
  obtain ⟨joined, here, -⟩ := publicJoined_ended (links := fun link h => link = s.ifaceState.stack.link ∧ h = []) (heard := True)
      within clock
    (by have := at_.clock_early; omega) ticks ends
    (at_.joined_over synced ⟨by rw [most]; exact clock, .nil⟩ initControl ⟨rfl, rfl⟩)
  let settled : p.Iface := { s.ifaceState with stack := { s.ifaceState.stack with ip := ended } }
  obtain ⟨r, drained⟩ := drain_local_icmp_returns (public_udp_lawful_since p) at_.crossed.lower.linked
    (by rintro _ _ ⟨-, rfl⟩; exact (at_.link_rests s.ifaceState.stack.ip).related.imp fun _ rel => ⟨_, rel⟩)
    (s := settled) rfl within here
    (publicJoined_ip (s := settled) joined (publicIp_opens (older := fun _ => True) fun _ => trivial))
  exact ⟨r, by unfold tx.Stack.settle_inside; rw [ticks, bind_ok, ends, bind_ok]; exact drained⟩

/-- **A phase settles what IP owes the host itself.** Less is left to do, or the sockets are as they were. -/
theorem InEgress.settles {s : p.State} (live : InEgress b Holds tick s) : ∃ ip set,
    let settled := { s.withIp ip with sockets := set }
    PhaseSettles p.tcp p.udp s settled ∧ AtLower b Holds tick settled ∧
      (egressLeft tick settled < egressLeft tick s ∨
        set = s.sockets ∧ egressLeft tick settled ≤ egressLeft tick s) := by
  obtain ⟨m, stands⟩ := live
  obtain ⟨⟨stack, set⟩, call⟩ := PublicPollAt.settle_returns stands.reached stands.synced
  have beside := (StackEffect.Tx.SettlesInside.of_due call).beside
  obtain ⟨next, _, follows, _, _, _, _, _, _, _, _, there, synced, -, done, -, -, takes, -⟩ :=
    (public_poll_step_laws p).inside (.mk call) m stands.reached stands.synced
  generalize stack.ip = ip at beside
  subst beside
  refine ⟨ip, set, .mk call, ⟨⟨next, follows.base.trans stands.base, there, synced, stands.holds, stands.clock⟩, done⟩, ?_⟩
  rcases takes with ⟨rfl, le⟩ | less
  · exact .inr ⟨rfl, egressLeft_le rfl le le_rfl⟩
  · exact .inl (egressLeft_ip rfl less)

#print axioms InEgress.settles

end StackGlue.Poll
