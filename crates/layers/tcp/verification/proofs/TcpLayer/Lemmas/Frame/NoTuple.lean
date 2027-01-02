import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

/-! # The match of a row without a four-tuple (`TcpLayerTopFrameNoTuple`)

A row in LISTEN or CLOSED has no four-tuple, and every field of `RowMatchesInc` that opens with
`HasFourTuple row.state →` says nothing about it (`Fld.tupleGated`, `Fld.tupleGated_holds`).
`rowMatchesInc_of_noTuple` builds the match of such a row from the other fields, less those its
state also leaves vacuous (`Fld.offIn`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopFrame

/-- Field `f` opens with `HasFourTuple row.state →`. -/
def Fld.tupleGated : Fld → Bool
  | .pair_eq | .agreed_scaling_sync | .agreed_sack_sync | .repair_sack_sync | .live_sync
  | .state_sync | .fin_called_iff | .fin_sent_iff | .snd_sync | .edge_sync | .unsent_syn_no_syns | .rcv_sync | .window_offered
  | .rx_ack_window_sync | .rx_urgent_sync | .agreed_sync | .ts_sync | .cong_sync | .cubic_sync
  | .ecn_sync | .owed_sync | .receive_mss_ok | .device_mss_sync | .v6_device | .smss_le_send_mss | .syn_unacked_no_text | .syn_ack_peer_sync
  | .ecn_setup_syn_ack | .urgent_sync | .alive_sync | .ack_allowance_sync | .ack_owed_read
  | .ack_timer_unacked | .syn_probe_unanswered | .retrans_sync | .rto_sync
  | .retrans_timer_ge_lastSend | .last_send_rto | .karn_sync | .sent_before | .written_eq
  | .send_buf_bytes | .recv_buf_bytes | .recv_early_bytes | .early_above_next | .kept_fin_backed
  | .rx_urgent_floor | .crossing_offers | .syn_unacked_fin_sent | .early_fin_below_edge
  | .syn_unacked_syn_acks | .syn_ack_ts_stamps | .syn_ack_ts_offer | .unacked_rx_le
  | .early_last_newest | .orphan_release | .ka_owed_rxs_due | .invalid_ack_sync => true
  | _ => false

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- A field that opens with `HasFourTuple row.state →` holds for a row without one. -/
theorem Fld.tupleGated_holds (f : Fld) (hg : f.tupleGated = true)
    (hnft : ¬ HasFourTuple row.state) : f.holds deviceMtu lwB lwE l nm row inc := by
  cases f <;> first
    | exact absurd hg Bool.false_ne_true
    | exact fun h => absurd h hnft

/-- The match of a row without a four-tuple, from the fields that neither open with
`HasFourTuple row.state →` nor say nothing in the row's state. -/
theorem rowMatchesInc_of_noTuple (hnft : ¬ HasFourTuple row.state)
    (h : ∀ f : Fld, f.tupleGated = false → f.offIn row.state = false →
      f.holds deviceMtu lwB lwE l nm row inc) :
    RowMatchesInc deviceMtu lwB lwE l nm row inc := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases hg : f.tupleGated with
  | true => exact f.tupleGated_holds hg hnft
  | false =>
    cases hoff : f.offIn row.state with
    | true => exact f.off_holds hoff
    | false => exact h f hg hoff

end

end TcpLayerTopFrame
