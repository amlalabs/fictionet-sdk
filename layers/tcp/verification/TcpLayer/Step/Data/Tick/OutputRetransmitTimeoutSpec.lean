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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataArriveAck

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataTick

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec)
open TcpLayerSackInv (RunsInv)

theorem output_retransmit_timeout_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (now : U64)
    (hne_synr : c.incarnation.state ≠ .SynReceived)
    (hflight : c.incarnation.send.max ≠ c.incarnation.send.una)
    (hwf_tx : RingWf lwB c.send_buffer)
    (hwf_rx : RingWf lwB c.recv_buffer)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535)
    (hrtt_cfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hrtt_b : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ c', output.Conn.retransmit_timeout bR bM eR eM c now = ok c' ∧
      RingWf lwB c'.send_buffer ∧
      RingWf lwB c'.recv_buffer ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.early.rows = c.early.rows ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      (RttProofs.config c'.incarnation.rtt_config).Valid ∧
      (RttProofs.tcp c'.incarnation.rtt).Bounded ∧
      c'.generation = c.generation ∧
      c'.incarnation.ends = c.incarnation.ends ∧
      c'.now = c.now ∧
      ((c'.incarnation.state = .Closed ∧ c'.reports.pending = true) ∨
        (c'.incarnation.state = c.incarnation.state ∧
         c'.incarnation.send.iss = c.incarnation.send.iss ∧
         c'.incarnation.send.una = c.incarnation.send.una ∧
         c'.incarnation.send.max = c.incarnation.send.max ∧
         c'.incarnation.send.window = c.incarnation.send.window ∧
         c'.incarnation.send.max_window = c.incarnation.send.max_window ∧
         c'.send_buffer = c.send_buffer ∧
         c'.incarnation.send.fin = c.incarnation.send.fin ∧
         c'.incarnation.recv = c.incarnation.recv ∧
         c'.recv_buffer = c.recv_buffer ∧
         c'.early = c.early ∧
         c'.incarnation.agreed = c.incarnation.agreed ∧
         c'.owes = c.owes ∧
         c'.incarnation.ack_owed = c.incarnation.ack_owed ∧
         c'.reset = c.reset ∧
         (c'.incarnation.resend = .No ∨
          (c'.incarnation.resend = .First ∧ c.incarnation.send.una ≠ c.incarnation.send.iss ∧
            c.incarnation.send.window = 0#u64)) ∧
         c'.incarnation.idle = c.incarnation.idle ∧
         c'.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
         (c'.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             c'.incarnation.keep_alive_at.val = keepAliveDeadline c')) ∧
         (c'.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             ((c.incarnation.probe_answered = .Yes →
                c.incarnation.send.iss.val ≤ c.incarnation.send.una.val) →
               c'.incarnation.user_timeout_at.val = userTimeoutDeadline c'))) ∧
         c'.incarnation.probe_answered = c.incarnation.probe_answered ∧
         c'.incarnation.tx_base_sum = c.incarnation.tx_base_sum ∧
         c'.incarnation.tx_max_len = c.incarnation.tx_max_len ∧
         (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
           (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
         (c.reports.pending = true → c'.reports.pending = true) ∧
         c'.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
         (c'.incarnation.congestion.recover = c.incarnation.congestion.recover ∨
           c'.incarnation.congestion.recover.val = c.incarnation.send.max.val - 1) ∧
         (c'.incarnation.congestion.cwnd = c.incarnation.congestion.mss ∨
           c'.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd) ∧
         (0 < c.incarnation.congestion.mss.val → 0 < c.incarnation.congestion.cwnd.val →
           0 < c.incarnation.congestion.ssthresh.val →
           0 < c'.incarnation.congestion.cwnd.val ∧ 0 < c'.incarnation.congestion.ssthresh.val) ∧
         c'.incarnation.timers.ack = c.incarnation.timers.ack ∧
         c'.incarnation.timers.time_wait = c.incarnation.timers.time_wait ∧
         (c'.incarnation.timers.idle = c.incarnation.timers.idle ∨
           (c.incarnation.send.max = c.incarnation.send.una ∧ c.incarnation.idle = .On ∧
             c'.incarnation.timers.idle.val =
               min c'.incarnation.keep_alive_at.val c'.incarnation.user_timeout_at.val)) ∧
         c'.incarnation.send.next = c.incarnation.send.una)) := by
  obtain ⟨c', hc', htx, hrx, htxst, hrxst, hest, hsst, hsack, -, hcfg, hb, hgen, hends, hnow, hdisj, -⟩ :=
    output_retransmit_timeout_guarded_spec lwB lwE c now hne_synr hwf_tx hwf_rx hmss hrtt_cfg hrtt_b
  refine ⟨c', hc', htx, hrx, htxst, hrxst, hest, hsst, hsack hflight, hcfg, hb, hgen, hends, hnow, ?_⟩
  rcases hdisj with ⟨hcl, hpend, -⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩
  · exact Or.inl ⟨hcl, hpend⟩
  · exact Or.inr ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      (h14.kept_of (fun h => hflight h.2)).1, h15, h16 hflight,
      h17, h18.resolve_right hflight, h19, h20, h21, h22, h23, h24, h25, h26, (h27.resolve_right (fun h => hflight h.1)).imp_right (fun h => h.2), h28, h29, h30 hflight, h31, h32, h33.1 hflight⟩

#print axioms output_retransmit_timeout_spec
end TcpLayerTopDataTick
