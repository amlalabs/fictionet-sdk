import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinarySent
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinaryRetry
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingSent

/-! # Every native `udp_step` from a table with waiting wildcards -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- Whatever the step answered and whichever packet it chose, the history goes on
at the sockets it returned. -/
theorem coldWildcardResolving_udp_step_reaches
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets} {went : iface.Went}
    {history : ColdWildcardResolvingHistory}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (went, s', dev', set'))
    (initial : history.At udp c₀ facts₀ n set) :
    history.Reaches udp c₀ facts₀ n set' := by
  have same_ : ∀ {header ready header' ready'},
      udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now = ok (some header, ready) →
      udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now = ok (some header', ready') →
      ready' = ready := fun a b => (Prod.mk.inj (Library.ok_inj (a.symm.trans b))).2.symm
  by_cases sent : went = .Sent
  · subst sent
    by_cases wild : ∃ header ready, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp
        s.stack.last_now = ok (some header, ready) ∧ coldWildcardAt history.base.tracked ready.chosen 0 = true
    · obtain ⟨_, _, prepare, top⟩ := wild
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, at_⟩ := coldWildcardResolving_udp_step_sent_of_run storage step
        initial fun _ _ other => by rw [same_ prepare other]; exact top
      exact ⟨_, _, _, at_, rfl, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, at_⟩ := coldWildcardResolving_udp_step_ordinary_sent_of_run storage
        sendFacts step initial fun _ _ prepare => Bool.eq_false_iff.mpr fun top => wild ⟨_, _, prepare, top⟩
      exact ⟨_, _, _, at_, rfl, rfl⟩
  · rcases coldWildcardResolving_udp_step_no_send_reaches storage sent step initial with
      reached | ⟨rfl, _, _, _, head⟩
    · exact reached
    · cases (coldWildcardResolving_udp_step_ordinary_retry_of_run storage sendFacts step initial
        fun _ _ other => by rw [same_ head.prepare other, head.chosen]; exact head.ordinary).1 with
      | refused _ _ _ _ _ _ _ _ _ at_ | waits _ _ _ _ _ _ _ _ _ _ _ _ _ _ at_ | deferred _ _ _ at_ =>
        exact ⟨_, _, _, at_, rfl, rfl⟩

#print axioms coldWildcardResolving_udp_step_reaches

end StackGlue.Poll
