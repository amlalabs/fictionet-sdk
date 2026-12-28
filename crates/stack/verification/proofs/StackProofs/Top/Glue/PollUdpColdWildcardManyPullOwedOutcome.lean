import StackProofs.Top.Glue.PollUdpColdWildcardManySizePop

/-! # `Udp.pull` with a SEND error owed and cold wildcards queued: the outcome

The pull hands up what the `send_error` slot holds, then native code looks once
for the next report to put there.

- `ColdWildcardOwedTaken` is the report handed up. A wildcard's is recorded in
  the wildcard log, and the ordinary run and history stay. An ordinary packet's
  is one delivery event and one history item.
- `ColdWildcardOwedRefill` is the slot after it: empty, or filled by the first
  row whose IPv6 lookup failed, which loses its first entry. That entry is always
  an ordinary packet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The ordinary run hands `reason` up to the application. -/
def coldWildcardDeliverEvent (reason : StackBoundary.SendRefusal) : RetainedUdpEvent :=
  .configured (.pull (.base (.ordinary (.deliverError reason))))

/-- The ordinary run puts a failed lookup's report in the report slot. -/
def coldWildcardRefillEvent : RetainedUdpEvent :=
  .configured (.pull (.base .refill))

/-- The run after its one owed report is handed up. -/
def coldWildcardDelivered (q : RunWithConfig) : RunWithConfig :=
  { q with res := { q.res with udp := { q.res.udp with
      host := { q.res.udp.host with sent := q.res.udp.host.sent - 1 }, errors := [] } } }

/-- The run after a packet whose lookup failed leaves its queue. `tagged'` are
the packets still queued. -/
def coldWildcardLookupRefused (q : RunWithConfig) (tagged' : List (Usize × Udp.Host.PendingSend)) :
    RunWithConfig :=
  { q with res := coldWildcardRunWith q.res tagged' (q.res.udp.host.sent + 1) [.addressUnreachable6] }

section ColdWildcardManyPullOwed

variable {UM U P Rows Addr : Type}
private abbrev uRowsOwed (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- No row of index below `k` has a failed IPv6 lookup for its first entry. -/
def NoFailedLookupBelow (mem : memory.Memory UM U P Rows Addr) (rows : Rows) (k : Nat) : Prop :=
  ∀ (i : Usize) sock, i.val < k → (uRowsOwed mem).row rows i = ok (some sock) →
    sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed

end ColdWildcardManyPullOwed

end StackGlue.Poll
