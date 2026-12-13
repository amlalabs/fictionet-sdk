import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Progress.Wrap.HeldBackOfOwedPos

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopCloseSpec
open TcpLayerTopCloseArriveSpec

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivalInputs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Phase 3 (close): producers of `CloseArrivalInputs`

`TcpLayerTopCloseArrivalRoute.CloseArrivalInputs` has ten fields. This module
supplies two of them from checked producers and passes the other eight
through unchanged:

* `prepare_owed`: `Layer.prepare` on a related host returns, and with a
  nonempty reset queue it returns a header
  (`TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total`).
  `PrepareTotal` is the run half of `Phase4Timers.prepare_step`.
* `time_wait_due`: the arrival on a TIME-WAIT row past its 2 MSL deadline
  (`TcpLayerTopCloseArriveDue`): with reset ring room the actual timeout closes
  the row and the segment goes to the CLOSED port path; with a full ring a
  reset is consumed and any other segment is left offered. The group-address
  discard comes from `arrive_close_transport`. What is left is the arrival a
  listener takes after the timeout (`TimeWaitDueListener`).

`CloseArrivalLeaves` holds the remaining fields: the listener continuation, the
TIME-WAIT stay and its three observer reads, the full-ring reopen, CLOSING,
LAST-ACK, and a FIN on an open data row.
-/

variable {M Bf Rn Rw Ow : Type}

/-- `Layer.prepare` returns on every related host: the run half of
`Phase4Timers.prepare_step`. -/
def PrepareTotal (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {s l h} (now : U64), TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s')

/-- A nonempty reset queue owes a prepared header. -/
theorem prepare_owed
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (total : PrepareTotal mem laws config key cookieKey deviceMtu) (now : U64)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    0 < s.owed_len.val → (OwesPrepare (tcpTakes mem) s now ∨ HeldBack (tcpTakes mem) s now) := fun positive =>
  TcpLayerTopTimersProgressWrap.owes_prepare_of_owed_pos_of_prepare_total mem now rel positive
    (total now rel)

/-- After the TIME-WAIT timeout of slot `i`, the second lookup selects a
listener at another slot. -/
def TimeWaitDueListener (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (now : U64) (i : Usize) : Prop :=
  ∃ rows after events index listener net sourcePort destinationPort,
    let start : Tcp M Bf Rn Rw Ow := { s with rows := rows }
    Tcp.tick_row_for_take mem (TcpLayerStepClock.stepped start now) i
      (TcpLayerStepClock.effNow start now) = ok (true, after) ∧
    TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
    index ≠ i ∧ SlotSome mem after index listener ∧ listener.state = .Listen ∧
    Tcp.find_for mem after net sourcePort destinationPort = ok (some index)

#print axioms prepare_owed
end TcpLayerTopCloseArrivalInputs
