module

public import FictionetLayerTcp.Groups.conn_Incarnation_EMPTY
import all FictionetLayerTcp.Groups.conn_Incarnation_EMPTY

/-! # `Incarnation::EMPTY`, the one place proofs read it

`EMPTY_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.Incarnation.EMPTY`; every other proof rewrites with
it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Incarnation::EMPTY`. -/
theorem conn.Incarnation.EMPTY_eq
   :
  conn.Incarnation.EMPTY = (do
  let c ← congestion.Congestion.new conn.DEFAULT_MSS_V4
  let t ← fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT
  ok
    {
      state := conn.State.Closed,
      ack_owed := false,
      idle := conn.Idle.Off,
      resend := conn.Resend.No,
      keep_alive_owed := conn.KeepAlive.No,
      ts_recent := 0#u32,
      cold_mask := 0#u8,
      has_rx_ack_window := false,
      last_rx_ack_window := 0#u16,
      last_ack_sent := seq.CYCLE,
      last_send := 0#u64,
      ends := conn.NO_ENDS,
      tx_base_sum := 0#u64,
      tx_max_len := 0#usize,
      agreed :=
        {
          send_mss := conn.DEFAULT_MSS_V4,
          receive_mss := conn.MSS_V4,
          send_shift := 0#u8,
          receive_shift := 0#u8,
          stamps := conn.Stamps.Off,
          scaling := conn.Scaling.Off,
          sack := conn.Sack.Off,
          ecn := conn.Ecn.Off
        },
      timers := conn.Timers.NONE,
      send := conn.Sending.EMPTY,
      recv := conn.Receiving.EMPTY,
      congestion := c,
      rtt := t,
      min_rtt_sample := none,
      rtt_config := fictionet_core.rtt.TcpConfig.DEFAULT,
      opened := conn.Opened.Active,
      isn := conn.Isn.Seated,
      probes_unanswered := 0#u8,
      probe_answered := conn.Answered.No,
      tw_at_far := false,
      last_heard := 0#u64,
      keep_alive_from := 0#u64,
      last_keep_alive := seq.FAR,
      outstanding_since := 0#u64,
      keep_alive_at := seq.FAR,
      user_timeout_at := seq.FAR,
      ended := none,
      soft_error := none,
      wait_v6 := 0#u128,
      retrans := conn.RetransLimits.DEFAULT,
      karn := conn.KarnRtt.OFF,
      challenge := conn.ChallengeLimit.DEFAULT,
      ecn := conn.EcnState.OFF,
      send_cold := conn.SendCold.EMPTY,
      recv_cold := conn.RecvCold.EMPTY,
      cc := conn.Cc.DEFAULT,
      isn_chosen_at := 0#u64
    }) := by
  unfold conn.Incarnation.EMPTY; rfl

end fictionet_layer_tcp

end
