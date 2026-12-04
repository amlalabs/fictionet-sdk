import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Host.Due.Clauses.SlotClauses

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataKept
open TcpLayerTopFrame (Part)

set_option autoImplicit false

namespace TcpLayerTopFrameHostDue

section
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- `ChangedNotBefore` is its clauses. -/
theorem changedNotBefore_iff {s' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {row' : conn.Conn Bf Rn} {inc2 : Inc Msg} :
    ChangedNotBefore mem laws s' cs' l' at_ row' inc2 ↔
      ∀ c : NBClause, c.holds (ActiveRowInc mem laws s' cs' l' at_ row' inc2) s'.clock row' inc2 := by
  constructor
  · intro h c
    cases c
    case rto_floor => exact h.rto_floor
    case persist_floor => exact h.persist_floor
    case persist_at_una => exact h.persist_at_una
    case time_wait_exact => exact h.time_wait_exact
    case time_wait_only => exact h.time_wait_only
    case user_timeout_valid => exact h.user_timeout_valid
    case idle_positive_and_eligible => exact h.idle_positive_and_eligible
    case idle_deadlines_exact => exact h.idle_deadlines_exact
    case rtt_min_floor => exact h.rtt_min_floor
    case timers_wake_eq => exact h.timers_wake_eq
  · intro h
    exact
      { rto_floor := h .rto_floor, persist_floor := h .persist_floor,
        persist_at_una := h .persist_at_una, time_wait_exact := h .time_wait_exact,
        time_wait_only := h .time_wait_only, user_timeout_valid := h .user_timeout_valid,
        idle_positive_and_eligible := h .idle_positive_and_eligible,
        idle_deadlines_exact := h .idle_deadlines_exact, rtt_min_floor := h .rtt_min_floor,
        timers_wake_eq := h .timers_wake_eq }

end

end TcpLayerTopFrameHostDue

#print axioms TcpLayerTopFrameHostDue.changedNotBefore_iff
