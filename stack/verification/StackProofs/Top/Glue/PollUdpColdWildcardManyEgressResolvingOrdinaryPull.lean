import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOrdinaryOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingPull

/-! # The pull that reports an ordinary refusal while wildcards wait -/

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

/-- Native `deferred` leaves the report slot alone. -/
private theorem UdpDeferredRow.keeps_error {mem : memory.Memory UM U P Rows Addr} {s s' : UdpState} {at_ : U64}
    {i : Usize} (put : UdpDeferredRow mem n s s' at_ i) : s'.send_error = s.send_error := by
  by_cases early : at_ < core.num.U64.MAX
  · rw [(put.marked early).1]
  · rw [put.idle early]

/-- The native pull after the refused case: `why` goes up for row `i`, and the
slot is empty after it. Every lookup stays. -/
theorem ColdWildcardResolvingOrdinaryRetry.pull_refused
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {tick later : U64} {history : ColdWildcardResolvingHistory} {set set' : Sockets} {u : UdpState}
    {p : layer.Pulled Ab} {why : fictionet_interface_datagrams.SendRefusal}
    (done : ColdWildcardResolvingOrdinaryRetry udp c₀ facts₀ n isIp tick history set set')
    (owed : set'.udp.udp.send_error = some why)
    (run : udpPull udp.fictionet_layer_udpmemoryMemoryInst set'.udp.udp later = ok (p, u)) :
    p = .Up (.IpResult (some set'.udp.udp.send_error_at) (.Refused why)) ∧
    u = { set'.udp.udp with send_error := none } ∧
    ∃ facts request src sent header,
      (history.next
        ⟨[.retainedSend facts request src sent,
            .configured (.pull (.base (.ordinary (.takeError (ipSendRefusalOf why))))),
            coldWildcardDeliverEvent (ipSendRefusalOf why)],
          [.down (.request header), .unsent why] ++ pulled p, []⟩
        (history.base.tracked.map fun t => t.settled.behindHead set'.udp.udp.send_error_at) none
        history.lookups []).At
        udp c₀ facts₀ n { set' with udp := { set'.udp with udp := u } } := by
  have rows := udpRowsOkOfLawful storage.rows
  cases done with
  | waits _ _ head _ _ _ alone onlyWait before =>
    have free := (udp_deferred_row_of_run rows before.body.count (head.chosen ▸ head.inside) alone).keeps_error.trans
      head.noError.2
    rw [onlyWait.frame] at owed
    cases owed.symm.trans free
  | deferred head _ put _ => cases owed.symm.trans (put.keeps_error.trans head.noError.2)
  | @refused i ready header why' q tagged earlier later packet src addrs sent head _ _ before selected left _ _ after
      at_ _ =>
    have slot := left.frame
    have sameWhy : set'.udp.udp.send_error = some why' := by rw [slot]
    obtain rfl := Option.some.inj (owed.symm.trans sameWhy)
    have row : set'.udp.udp.send_error_at = i := by rw [slot]; exact head.chosen
    have sound := before.lookupSound head.noError.2
    have noErrors : q.res.udp.errors = [] := by
      have := before.body.report; rw [ColdWildcardManyReport, head.noError.2] at this; exact this
    obtain ⟨answer, _, l₁, h₁, q₁, _, taken, refill⟩ :=
      after.pull_send_error rows history.base.events.wildcards owed run
    cases taken with
    | ordinary _ _ =>
      cases refill with
      | empty _ frame state =>
        refine ⟨answer, frame, udpSendFactsAt c₀ q packet, packet.request, src, sent, header.requested, at_.1,
          by rw [row]; exact at_.2.1,
          coldWildcardDelivered (udpRunRefused q (earlier ++ later) why), earlier ++ later, ?_⟩
        rw [row]
        simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
          ColdWildcardEgressEvents.append, List.append_nil, List.append_assoc, List.cons_append,
          List.nil_append] using state
      | wildcard _ _ occ _ hop _ was => exact (sound _ _ was).elim
      | ordinary j other token earlier' later' _ _ _ split_ _ failed =>
        -- No queued packet had a failed lookup when IP refused this one.
        have member : other ∈ q.res.pending := by
          rw [← before.body.queueMap, selected.split]
          have : (j, other) ∈ earlier ++ later := by
            rw [split_]; exact List.mem_append_right _ List.mem_cons_self
          refine List.mem_map.mpr ⟨(j, other), ?_, rfl⟩
          exact (List.mem_append.mp this).elim (List.mem_append_left _)
            fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
        have good := before.slotSound head.noError.2 noErrors other member
        rw [failed] at good; cases good

#print axioms ColdWildcardResolvingOrdinaryRetry.pull_refused

end StackGlue.Poll
