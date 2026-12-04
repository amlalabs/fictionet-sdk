import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Settle
import TcpLayer.Lemmas.Scoreboard

/-! # A passive SYN-RECEIVED row whose port another LISTEN row holds: `blocked`

`Tcp.settle_listen` closes a passive SYN-RECEIVED row that returned to LISTEN
when another slot holds a LISTEN row on the same local port whose bound
overlaps (`ListenConflict`, `TcpLayerTopHandshakeSynRecvSettle`). The host
rule `ToListenOk` (`RfcFormTcpHost`) closes the log in the same case: another
record listens on a binding that overlaps the one the record's passive OPEN
awaits (`blocked`). These lemmas read the host rule's side off the rows:

* `awaitsOverlap_of_rows`: two LISTEN rows on the same port with overlapping
  bounds have overlapping passive OPEN bindings (`awaitsOverlap`), the
  converse of `TcpLayerTopHandshakeSynRecvSettle.awaitsOverlap_rows`;
* `blocked_of_conflict`: a conflicting LISTEN row makes the SYN-RECEIVED
  record's return to LISTEN `blocked`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvCloseBlocked

/-- Two passive OPEN bindings on the same port whose bounds overlap
(`bounds_overlap`, the row rule) overlap (`awaitsOverlap`, the host rule). -/
theorem awaitsOverlap_of_rows (b1 b2 : conn.Bound) (p : U16)
    (h : bounds_overlap b1 b2 = ok true) :
    awaitsOverlap
      (⟨boundToAddr b1, UInt16.ofNat p.val, none⟩ : Lookup.Awaits AddressesRoutes.Address)
      ⟨boundToAddr b2, UInt16.ofNat p.val, none⟩ = true := by
  unfold awaitsOverlap
  cases b1 <;> cases b2 <;> simp_all [boundToAddr, bounds_overlap]

variable {M Bf Rn Rw Ow : Type}

/-- Another slot's LISTEN row on the SYN-RECEIVED row's port with an
overlapping bound: the SYN-RECEIVED row's record awaits its binding, and
another record listens on an overlapping one (`ToListenOk`'s `blocked`). -/
theorem blocked_of_conflict {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hconf : TcpLayerTopHandshakeSynRecvSettle.ListenConflict mem s at_ row.ends.local_port row.bound)
    (haw : awaitsAt (slotRecordId at_ row) (toHostLog l) =
      some ⟨boundToAddr row.bound, UInt16.ofNat row.ends.local_port.val, none⟩) :
    ∃ aw, awaitsAt (slotRecordId at_ row) (toHostLog l) = some aw ∧
      otherListenerAt cs (toHostLog l) (slotRecordId at_ row) aw := by
  obtain ⟨j, r2, hj, hs2, hl2, hp, hov⟩ := hconf
  obtain ⟨-, inc2, -, hm2, -⟩ := (hRows.slot_wf j r2 hs2).listener hl2
  have hrec := TcpLayerTopHandshakeArriveDispatch.recordAt_listen hR hRows hs2 hl2
  refine ⟨_, haw, slotRecordId j r2, hm2.in_names, ?_,
    ⟨boundToAddr r2.bound, UInt16.ofNat r2.ends.local_port.val, none⟩, ?_, ?_⟩
  · intro heq
    have h1 : ({ row := j, generation := r2.generation } : fictionet_interface_streams.tcp.TcpName) =
        { row := at_, generation := row.generation } := tcpNameId_inj heq
    exact hj (congrArg fictionet_interface_streams.tcp.TcpName.row h1)
  · rw [hrec]
    exact List.mem_singleton_self _
  · rw [hp]
    exact awaitsOverlap_of_rows r2.bound row.bound row.ends.local_port hov

#print axioms awaitsOverlap_of_rows
#print axioms blocked_of_conflict

end TcpLayerTopHandshakeSynRecvCloseBlocked
