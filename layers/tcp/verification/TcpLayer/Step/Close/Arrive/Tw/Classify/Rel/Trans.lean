import TcpProtoSpec.Progress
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
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwClassify

theorem TwCoreEq.trans {Bf Rn : Type} {c1 c2 c3 : conn.Conn Bf Rn}
    (h1 : TwCoreEq c1 c2) (h2 : TwCoreEq c2 c3) : TwCoreEq c1 c3 :=
  ⟨h2.cold_mask.trans h1.cold_mask, h2.state.trans h1.state, h2.now.trans h1.now,
   h2.generation.trans h1.generation, h2.bound.trans h1.bound, h2.ends.trans h1.ends,
   h2.reports.trans h1.reports, h2.reset.trans h1.reset, h2.agreed.trans h1.agreed,
   h2.recv.trans h1.recv, h2.last_ack_sent.trans h1.last_ack_sent,
   h2.send_iss.trans h1.send_iss, h2.send_una.trans h1.send_una,
   h2.send_next.trans h1.send_next, h2.send_max.trans h1.send_max,
   h2.send_fin.trans h1.send_fin, h2.send_buf.trans h1.send_buf,
   h2.send_wl1.trans h1.send_wl1, h2.send_wl2.trans h1.send_wl2,
   h2.send_window.trans h1.send_window, h2.sacked.trans h1.sacked,
   h2.nagle.trans h1.nagle, h2.cc.trans h1.cc, h2.retrans.trans h1.retrans,
   h2.user_timeout_ms.trans h1.user_timeout_ms, h2.keep_alive_ms.trans h1.keep_alive_ms,
   h2.tos.trans h1.tos, h2.hop_limit.trans h1.hop_limit, h2.opened.trans h1.opened,
   h2.idle.trans h1.idle, h2.ack_delay_ms.trans h1.ack_delay_ms, h2.rtt.trans h1.rtt,
   h2.rtt_config.trans h1.rtt_config, h2.congestion.trans h1.congestion, h2.karn.trans h1.karn,
   h2.send_cold.trans h1.send_cold, h2.tx_base_sum.trans h1.tx_base_sum,
   h2.tx_max_len.trans h1.tx_max_len, h2.reopen_from_tw.trans h1.reopen_from_tw,
   h2.recv_cold_urg.trans h1.recv_cold_urg, h2.recv_cold_cons.trans h1.recv_cold_cons,
   h2.ecn_en.trans h1.ecn_en, h2.ecn_red.trans h1.ecn_red, h2.ecn_cwr.trans h1.ecn_cwr,
   h2.ecn_th.trans h1.ecn_th, h2.keep_alive_owed.trans h1.keep_alive_owed,
   h2.probes_unanswered.trans h1.probes_unanswered, h2.keep_alive_from.trans h1.keep_alive_from,
   h2.outstanding_since.trans h1.outstanding_since, h2.last_heard.trans h1.last_heard,
   h2.probe_answered.trans h1.probe_answered, h2.has_rx_ack_window.trans h1.has_rx_ack_window,
   h2.last_rx_ack_window.trans h1.last_rx_ack_window, h2.settings.trans h1.settings,
   h2.recv_buffer.trans h1.recv_buffer, h2.early.trans h1.early, h2.last_send.trans h1.last_send, h2.isn.trans h1.isn,
   h2.resend.trans h1.resend, h2.next_rtt_config.trans h1.next_rtt_config,
   h2.orphaned.trans h1.orphaned, h2.listener_port.trans h1.listener_port, h2.flight.trans h1.flight⟩

end TcpLayerTopCloseArriveTwClassify
