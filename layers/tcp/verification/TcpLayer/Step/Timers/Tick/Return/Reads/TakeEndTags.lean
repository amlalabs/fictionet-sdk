import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Return.Reads.HostReadsAppendReincarnateEntriesOfMidTcbs

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRecoverable (extendLast total total_cons names_append subLog_append
  subLog_take_length_le mem_subLog subLog_of_mem incAt_append key current_cons_ne current_last
  stateOf_congr evOk_congr)
open TcpLayerTopTimersTickShared (csReincarnate current_key_reincarnate current_reincarnate_new
  incAt_pair_reincarnate incAt_reincarnate_new linked_append_reincarnate
  pairsLinked_append_reincarnate hostPrefixAt_snoc_self awaitsOverlap_comm stateOf_listening_eq
  mem_names_of_listening nextStart_toListenTimeout_reopened nextStart_toListenTimeout_listen)
open TcpLayerTopTimersTickReads

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickReturnReads

theorem endInc_own_length (c : Inc Msg) (E : List (Entry Msg)) (t : Nat) :
    (endInc c E t).own.length = c.own.length + E.length + 1 := by
  simp [endInc, extendMany]; omega

theorem endInc_start (c : Inc Msg) (E : List (Entry Msg)) (t : Nat) :
    (endInc c E t).start = c.start := rfl

theorem endInc_pair (c : Inc Msg) (E : List (Entry Msg)) (t : Nat) :
    (endInc c E t).pair = c.pair := rfl

/-- The tagged host events of the entries `E` and the deletion. -/
theorem endTags_ev (p : Pair AddressesRoutes.Address) (E : List (Entry Msg)) (t : Nat) :
    ((E ++ [closedTL t]).map (tickTag p)).map (·.ev) = (E ++ [closedTL t]).map Ev.entry :=
  tickTag_ev p _

theorem current_key_endInc_mid (pre : List (Inc Msg)) (c c_new : Inc Msg)
    (E : List (Entry Msg)) (t j : Nat) (hj : j ≤ E.length) :
    (current (pre ++ [endInc c E t, c_new]) (total pre + c.own.length + j)).map key =
      (current (pre ++ [extendMany c ((E.take j).map Ev.entry)])
        (total pre + c.own.length + j)).map key :=
  current_key_endIncWith_mid pre c c_new E (closedTL t) j hj

theorem current_key_endInc_old (pre : List (Inc Msg)) (c c_new : Inc Msg)
    (E : List (Entry Msg)) (t k : Nat) (hk : k ≤ total pre + c.own.length) :
    (current (pre ++ [endInc c E t, c_new]) k).map key = (current (pre ++ [c]) k).map key :=
  current_key_endIncWith_old pre c c_new E (closedTL t) k hk

theorem incAt_pair_endInc (pre : List (Inc Msg)) (c c_new : Inc Msg) (E : List (Entry Msg))
    (t k : Nat) (hk : k < total pre + c.own.length) :
    (incAt (pre ++ [endInc c E t, c_new]) k).map Inc.pair = (incAt (pre ++ [c]) k).map Inc.pair :=
  incAt_pair_endIncWith pre c c_new E (closedTL t) k hk

theorem incAt_endInc_new (pre : List (Inc Msg)) (c c_new : Inc Msg) (E : List (Entry Msg))
    (t j : Nat) (hj : j < E.length + 1) :
    incAt (pre ++ [endInc c E t, c_new]) (total pre + c.own.length + j) = some (endInc c E t) :=
  incAt_endIncWith_new pre c c_new E (closedTL t) j hj

theorem take_endTags (p : Pair AddressesRoutes.Address) (E : List (Entry Msg)) (t j : Nat)
    (hj : j ≤ E.length) :
    ((E ++ [closedTL t]).map (tickTag p)).take j = (E.take j).map (tickTag p) :=
  take_endTagsWith p E (closedTL t) j hj

end TcpLayerTopTimersTickReturnReads
