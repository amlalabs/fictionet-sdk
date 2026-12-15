import StackProofs.Top.Glue.PollEntryFailedV6
import StackProofs.Top.Glue.PollEntryUdpErrors
import StackProofs.Top.Glue.PollEntryLiveSocket

/-! A link notice can change TCP and drain several UDP errors. The
following unblock invalidates TCP's cached wake before the next notice. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P D A : Type}

theorem PrefixUdp.error_drain {mem : fictionet_layer_udp.memory.Memory UM U P D A}
    {u after : fictionet_layer_udp.Udp UM U P D A} {named : Usize} {tick : U64}
    (law : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) (live : PrefixUdp mem named u)
    (run : UdpSendErrorDrain mem tick u after) :
    PrefixUdp mem named after ∧ after.deferred_at = u.deferred_at ∧
      after.chosen = u.chosen := by
  induction run with
  | done => exact ⟨live, rfl, rfl⟩
  | step err once _ ih =>
    obtain ⟨_, pull⟩ := pull_once_to_pull mem once
    obtain ⟨kept, eq, chosen⟩ := PrefixUdp.pull_error law live err pull
    obtain ⟨final, stamp, pick⟩ := ih kept
    exact ⟨final, stamp.trans eq, pick.trans chosen⟩

namespace PrefixSockets

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P D A}
  {now : U64} {ss after : sockets.SocketSet TM UM TE B G C O UE U P D A}
  (rows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
  (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)

local notation "Ready" => PrefixSockets tcp udp now
local notation "upperOps" => socketUpper tcp udp
local notation "mem" => udp.fictionet_layer_udpmemoryMemoryInst

include rows entries

theorem failed_udp (live : Ready ss) {tick hop}
    (run : (upperOps).failed_v6 ss tick hop = ok after) :
    PrefixUdp mem after.udp.count after.udp.udp ∧ after.udp.udp.deferred_at = ss.udp.udp.deferred_at ∧
      after.udp.udp.chosen = ss.udp.udp.chosen := by
  obtain ⟨middle, _, failed, drain, count⟩ := socket_failed_v6_fields tcp udp entries run
  change (udpLayerTakes mem).LayerInst.failed_v6 ss.udp.udp tick hop = ok middle at failed
  obtain ⟨kept, eq, chosen⟩ := PrefixUdp.failed_v6 rows live.ready failed
  obtain ⟨final, stamp, pick⟩ := PrefixUdp.error_drain rows kept drain
  rw [count]
  exact ⟨final, stamp.trans eq, pick.trans chosen⟩

theorem drain_loop (live : Ready ss) {start ip out tick}
    (run : StackEffect.DrainRun (R := R) (MB := MB) upperOps tick start ip ss out) :
    Ready out.2.2 := by
  induction run with
  | stop => exact live
  | taken _ told _ ih => exact ih (unblocked rows live told)
  | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
    apply ih
    apply unblocked_of_udp rows _ told
    cases failure with
    | none => cases Library.ok_inj handed; exact live.ready
    | some => exact (failed_udp rows entries live handed).1

theorem drain (live : Ready ss) {s lower : Stack R MB}
    (run : Stack.drain_link_up upperOps s ss = ok (lower, after)) :
    Ready after := by
  unfold Stack.drain_link_up at run
  obtain ⟨⟨l, i, last⟩, drain, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  exact drain_loop rows entries live
    ((StackEffect.drain_link_up_loop_iff upperOps s.link s.ip ss s.last_now (l, i, after)).1 drain)

#print axioms PrefixUdp.error_drain
#print axioms failed_udp
#print axioms drain

end PrefixSockets

end StackGlue.Poll
