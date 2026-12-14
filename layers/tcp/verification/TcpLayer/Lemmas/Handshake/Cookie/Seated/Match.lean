import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Log
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Calls
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Recv
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Agreed
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Send
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.State
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Ecn
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Retrans
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.KarnFalse
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Reads.Facts

/-!
# The seated row against the seated log: every field but `karn_sync`

The row a cookie confirmation seats (RFC 4987 §3.6), between the seat and
the confirming <ACK>'s arrival in the same call, against the record's log
with the rebuilt <SYN> and <SYN,ACK> (`seatInc`, `seatCalls`):

* `seat_field`: every field of `RowMatchesInc` except `karn_sync` holds
  (`retrans_sync` given the accepted row's R1 advice flag cleared);
* `seat_not_rowMatchesInc`: `RowMatchesInc` itself fails, at `karn_sync`
  (`seat_not_karn_sync`): the rebuilt <SYN,ACK> is outstanding and untimed,
  with no RTT sample or loss signal after it on the log. This is the spec's
  own cookie exception (`RttPerRttOkWith cookie`, DEVIATIONS 5), which the
  row invariant's `karn_sync` does not carry.

`Run.seat` builds the shared facts (`Seat`) from the run and the record's
side.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {at_ : Usize} {seatedRow : conn.Conn Bf Rn}
  {l : List (CallsEv Msg)} {nm : Nat} {row accepted : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {net : Network}
  {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
  {s : Tx} {sm : SendMore} {y : Rx} {start sent : U64} {ackOwed : Bool}

/-- The shared facts of the seated row's match, from the run, the record's
side, the seat's numbers and the listener's port. -/
theorem Run.seat
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent)
    (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y)
    (hstart : start.val = seq.CYCLE.val + (sg.ack.val + 4294967296 - 1) % 4294967296)
    (hsent : sent.val = start.val + 1)
    (localPort : ends.local_port = row.ends.local_port) :
    Seat laws config key l nm row accepted inc eff sg ends peerMss deviceMtu net tag localMss p a r rm s sm y
      start sent :=
  { acc := run.acceptedFacts
    listening := run.listening
    ecnOff := run.ecnOff
    cold := run.acceptedCold
    localPort := localPort
    op := op
    startVal := hstart
    sentVal := hsent }

local notation "SEAT" => Seat laws config key l nm row accepted inc eff sg ends peerMss deviceMtu net tag localMss p a r rm s sm y start sent

/-- **Every field of the seated row's match but `karn_sync`.** -/
theorem seat_field (h : SEAT) (r1 : accepted.retrans.r1_advised = false) :
    ∀ f : Fld, f ≠ .karn_sync → SeatFld deviceMtu laws l nm accepted ackOwed start sent inc p a r rm s sm f := by
  intro f hf
  have off : ∀ g : Fld, g.offIn (seatRow accepted ackOwed start sent).state = true →
      SeatFld deviceMtu laws l nm accepted ackOwed start sent inc p a r rm s sm g :=
    fun g hg => Fld.off_holds g hg
  cases f
  case in_names => exact seat_in_names h
  case not_ended => exact seat_not_ended h
  case not_awaiting_rst => exact seat_not_awaiting_rst h
  case not_pending_abort => exact seat_not_pending_abort h
  case no_abort_call => exact seat_no_abort_call h
  case no_owed_rst => exact seat_no_owed_rst h
  case no_pending_obl => exact seat_no_pending_obl h
  case sent_le_now => exact seat_sent_le_now h
  case pair_eq => exact seat_pair_eq h
  case phase_eq => exact seat_phase_eq h
  case listening_eq => exact seat_listening_eq h
  case listen_sync => exact off _ (by rw [h.state]; rfl)
  case syn_sent_syns => exact off _ (by rw [h.state]; rfl)
  case syn_recv_passive => exact seat_syn_recv_passive h
  case syn_recv_reopened => exact seat_syn_recv_reopened h
  case syn_recv_reopen_log => exact seat_syn_recv_reopen_log h
  case syn_recv_not_resumed => exact seat_syn_recv_not_resumed h
  case syn_recv_listen_carried => exact seat_syn_recv_listen_carried h
  case agreed_scaling_sync => exact seat_agreed_scaling_sync h
  case agreed_sack_sync => exact seat_agreed_sack_sync h
  case repair_sack_sync => exact seat_repair_sack_sync h
  case live_sync => exact seat_live_sync h
  case state_sync => exact seat_state_sync h
  case fin_called_iff => exact seat_fin_called_iff h
  case fin_in_closing => exact off _ (by rw [h.state]; rfl)
  case fin_sent_iff => exact seat_fin_sent_iff h
  case snd_sync => exact seat_snd_sync h
  case unsent_syn_no_syns => exact seat_unsent_syn_no_syns h
  case rcv_sync => exact seat_rcv_sync h
  case rx_ack_window_sync => exact seat_rx_ack_window_sync h
  case rx_urgent_sync => exact seat_rx_urgent_sync h
  case agreed_sync => exact seat_agreed_sync h
  case our_syns_ws => exact seat_our_syns_ws h
  case ts_sync => exact seat_ts_sync h
  case settings_sync => exact seat_settings_sync h
  case cong_sync => exact seat_cong_sync h
  case cubic_sync => exact seat_cubic_sync h
  case ecn_sync => exact seat_ecn_sync h
  case owed_sync => exact seat_owed_sync h
  case receive_mss_ok => exact seat_receive_mss_ok h
  case device_mss_sync => exact seat_device_mss_sync h
  case v6_device =>
    -- NOT PROVED (yet): needs `TcpEffect.V6Device accepted.ends.network deviceMtu`, from the
    -- arrival evidence (`tcpArrivalEvidence`) of the cookie ACK, threaded from the top `arrive`.
    sorry
  case smss_le_send_mss => exact seat_smss_le_send_mss h
  case path_room => exact seat_path_room h
  case syn_unacked_no_text => exact off _ (by rw [h.state]; rfl)
  case syn_ack_peer_sync => exact seat_syn_ack_peer_sync h
  case ecn_setup_syn_ack => exact seat_ecn_setup_syn_ack h
  case urgent_sync => exact seat_urgent_sync h
  case alive_sync => exact seat_alive_sync h
  case ack_allowance_sync => exact seat_ack_allowance_sync h
  case ack_owed_read => exact seat_ack_owed_read h
  case ack_timer_unacked => exact seat_ack_timer_unacked h
  case syn_probe_unanswered => exact seat_syn_probe_unanswered h
  case tw_una_max => exact off _ (by rw [h.state]; rfl)
  case tw_retransmit_clear => exact off _ (by rw [h.state]; rfl)
  case settings_reads => exact seat_settings_reads h
  case retrans_sync => exact seat_retrans_sync h r1
  case probe_at_sync => exact seat_probe_at_sync h
  case rto_sync => exact seat_rto_sync h
  case retrans_timer_ge_lastSend => exact seat_retrans_timer_ge_lastSend h
  case last_send_rto => exact seat_last_send_rto h
  case karn_sync => exact absurd rfl hf
  case sent_before => exact seat_sent_before h
  case written_eq => exact seat_written_eq h
  case send_buf_bytes => exact seat_send_buf_bytes h
  case recv_buf_bytes => exact seat_recv_buf_bytes h
  case recv_early_bytes => exact seat_recv_early_bytes h
  case early_above_next => exact seat_early_above_next h
  case kept_fin_backed => exact seat_kept_fin_backed h
  case rx_urgent_floor => exact seat_rx_urgent_floor h
  case crossing_offers => exact seat_crossing_offers h
  case syn_recv_crossing_offer => exact seat_syn_recv_crossing_offer h
  case syn_unacked_fin_sent => exact off _ (by rw [h.state]; rfl)
  case early_fin_below_edge => exact seat_early_fin_below_edge h
  case syn_unacked_syn_acks => exact seat_syn_unacked_syn_acks h
  case syn_ack_ts_stamps => exact seat_syn_ack_ts_stamps h
  case syn_sent_edge => exact off _ (by rw [h.state]; rfl)
  case syn_ack_ts_offer => exact seat_syn_ack_ts_offer h
  case unacked_rx_le => exact seat_unacked_rx_le h
  case stream_closed => exact seat_stream_closed h
  case early_last_newest => exact seat_early_last_newest h
  case orphan_release => exact fun _ _ hfin _ => absurd (show accepted.send.fin = .None from h.acc.fin) hfin
  case ka_owed_rxs_due => exact seat_ka_owed_rxs_due h
  case invalid_ack_sync => exact seat_invalid_ack_sync h
  case passive_binding_sync => exact seat_passive_binding_sync h
  case release_orphaned => exact seat_release_orphaned h

/-- **The seated row does not match the seated log** (`karn_sync` fails), so
the SYN-RECEIVED go lemmas' `hm` premise is false for it. -/
theorem seat_not_rowMatchesInc (h : SEAT) :
    ¬ RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (seatCalls l nm p r rm s sm) nm
      (seatRow accepted ackOwed start sent) (seatInc inc p a r rm s sm) :=
  fun hm => seat_not_karn_sync h (rowMatchesInc_field hm .karn_sync)

/-- The match holds exactly when `karn_sync` does. -/
theorem seat_rowMatchesInc_iff (h : SEAT) (r1 : accepted.retrans.r1_advised = false) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (seatCalls l nm p r rm s sm) nm
        (seatRow accepted ackOwed start sent) (seatInc inc p a r rm s sm) ↔
      SeatFld deviceMtu laws l nm accepted ackOwed start sent inc p a r rm s sm .karn_sync := by
  refine ⟨fun hm => rowMatchesInc_field hm .karn_sync, fun hk => rowMatchesInc_ofFields fun f => ?_⟩
  by_cases hf : f = .karn_sync
  · subst hf; exact hk
  · exact seat_field h r1 f hf

#print axioms seat_field
#print axioms seat_not_rowMatchesInc
#print axioms seat_rowMatchesInc_iff

end TcpLayerCookieSeatedPremises
