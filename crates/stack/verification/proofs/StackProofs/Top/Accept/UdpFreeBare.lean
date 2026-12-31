import StackProofs.Top.Glue.PollNetStartMemory
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollNetTraceSteps
import StackProofs.Top.Glue.PollPublicUdpSizesStayCalls

/-! # Where a row takes its queues at an open, a free row has none

So it is of a new network, and every public call keeps it (`public_net_free_udp_rows_bare`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackEffect
open StackEffect.StorageSliceVec (UdpStorageLaws)

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {m : PublicModel p}

private theorem _root_.StackGlue.Poll.UdpTableSteady.bare {UM UE U P Rows Addr : Type}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity)
    (kept : UdpTableSteady udp before after) (bare : UdpFreeBare udp before) : UdpFreeBare udp after := by
  intro gives entries readNew i e row _ found free now
  obtain ⟨old, read, -⟩ := table.backing
  obtain ⟨_, again, length, each⟩ := kept.entries old read
  cases Library.ok_inj (readNew.symm.trans again)
  obtain ⟨was, there⟩ : ∃ was, old.val[i.val]? = some was :=
    ⟨_, List.getElem?_eq_getElem ((List.getElem?_eq_some_iff.mp found).1.trans_eq length)⟩
  obtain ⟨_, now', same_⟩ := each _ _ there
  cases Option.some.inj (found.symm.trans now')
  obtain rfl := same_.resolve_right fun named => nomatch named.2.1.symm.trans free
  obtain ⟨_ | held, _, readRow, -⟩ := storage.rows.1 before.udp.rows i
  · cases Library.ok_inj ((kept.none_ i readRow).symm.trans now)
  · obtain ⟨_, again, sizes⟩ := kept.sizes storage readRow
    cases Library.ok_inj (now.symm.trans again)
    exact sizes.receive (bare gives old read i e held nofun there free readRow)

/-- Every public call keeps it. -/
theorem _root_.StackGlue.Poll.PublicReached.udp_free_bare (reached : PublicReached p before m)
    (call : PublicCall p before after) (bare : UdpFreeBare p.udp before.sockets.udp) :
    UdpFreeBare p.udp after.sockets.udp := by
  have table := reached.udp.carrier.table
  cases reached.udp_effect call with
  | steady kept => exact kept.bare p.storage.udpLayer table bare
  | added kept _ _ _ _ keeps => exact keeps (kept.bare p.storage.udpLayer table bare)
  | ended _ _ _ _ _ keeps => exact keeps bare
  | gave _ _ _ _ keeps => exact keeps bare

theorem _root_.StackGlue.Poll.PublicNetStart.udp_free_bare (start : PublicNetStart p before) :
    UdpFreeBare p.udp before.sockets.udp := by
  intro gives _ _ i _ row _ _ _ now
  have storage := p.storage.udpLayer
  obtain ⟨_, _, places, -⟩ := storage.metas row.rx.meta
  obtain ⟨_, _, octets, -⟩ := storage.payload row.rx.payload
  have holds : UdpRowHolds p.udp row _ := UdpLayerSim.sizes_of_reads places octets
  rw [(socket_set_new_fields start.socketsNew).udpLayerEq] at now
  exact start.udpNoneYet gives i _ (udpQueueSizes_iff.mpr ⟨row, now, holds⟩) ▸ holds

/-- After any sequence of public calls. -/
theorem _root_.StackGlue.Poll.PublicTrace.udp_free_bare (calls : PublicTrace p before after)
    (reached : PublicReached p before m) (bare : UdpFreeBare p.udp before.sockets.udp) :
    UdpFreeBare p.udp after.sockets.udp := by
  induction calls generalizing m with
  | nil => exact bare
  | cons call _ ih =>
    obtain ⟨_, _, _, there⟩ := public_call_steps call reached
    exact ih there (reached.udp_free_bare call bare)

theorem public_net_free_udp_rows_bare (start : PublicNetStart p before) (calls : PublicTrace p before after) :
    UdpFreeBare p.udp after.sockets.udp :=
  have ⟨_, _, reached⟩ := public_net_constructed_reached start
  calls.udp_free_bare reached start.udp_free_bare

end StackAccept
