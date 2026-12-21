import FictionetLayerTcp.Groups.arrive_Conn_finish_fast_recovery
import TcpLayer.Effect.Seq.Max64

/-! # `Conn::finish_fast_recovery`, the one place proofs read it

`Conn::finish_fast_recovery self ack` closes out a fast-recovery episode once
`ack` passes `recover`: it sets `congestion.round_end` to `SND.MAX`, sets
`send_cold.prev_loss_start` to `ack`, clears `sack_resent`, `ep_seg_budget`,
and `ep_seg_sent` to `0`, and sets `send_cold.prev_loss_end` to
`max64 (ack.saturating_add (max64 loss_flight 1)) SND.MAX` when `ack < SND.MAX`,
or `0` when `SND.MAX ≤ ack`.

`finish_fast_recovery_eq` is the effect lemma and the only proof that unfolds
`arrive.Conn.finish_fast_recovery`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The `prev_loss_end` written by `Conn::finish_fast_recovery`: when `ack`
has not reached `SND.MAX`, at least `max loss_flight 1` beyond `ack` and at
least `SND.MAX`; otherwise `0` (no open previous loss window). -/
def finishFastRecoveryEnd (self : conn.Conn B E) (ack : U64) : U64 :=
  if ack < self.incarnation.send.max then
    greater
      (core.num.U64.saturating_add ack (greater self.incarnation.send_cold.loss_flight 1#u64))
      self.incarnation.send.max
  else
    0#u64

/-- The connection after `Conn::finish_fast_recovery`. -/
def finishFastRecovery (self : conn.Conn B E) (ack : U64) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        congestion :=
          { self.incarnation.congestion with
            round_end := self.incarnation.send.max },
        send_cold :=
          { self.incarnation.send_cold with
            prev_loss_start := ack,
            prev_loss_end := finishFastRecoveryEnd self ack,
            sack_resent := 0#u64,
            ep_seg_budget := 0#u64,
            ep_seg_sent := 0#u64,
            sack_dups := 0#u8 } } }

/-- The effect lemma of `Conn::finish_fast_recovery`, the only proof that
unfolds it. -/
theorem finish_fast_recovery_eq (self : conn.Conn B E) (ack : U64) :
    arrive.Conn.finish_fast_recovery iR iM eR eM self ack =
      ok (finishFastRecovery self ack) := by
  unfold arrive.Conn.finish_fast_recovery finishFastRecovery finishFastRecoveryEnd
  by_cases hlt : ack < self.incarnation.send.max
  · simp only [hlt, ↓reduceIte, max64_eq, lift, bind_ok]
  · simp only [hlt, ↓reduceIte]

/-- When `ack < SND.MAX`, `finish_fast_recovery` opens a previous loss window
from `ack` to `max64 (ack.saturating_add (max64 loss_flight 1)) SND.MAX`. -/
theorem finish_fast_recovery_open_eq {self : conn.Conn B E} {ack : U64}
    (hlt : ack < self.incarnation.send.max) :
    arrive.Conn.finish_fast_recovery iR iM eR eM self ack =
      ok
        { self with
          incarnation :=
            { self.incarnation with
              congestion :=
                { self.incarnation.congestion with
                  round_end := self.incarnation.send.max },
              send_cold :=
                { self.incarnation.send_cold with
                  prev_loss_start := ack,
                  prev_loss_end :=
                    greater
                      (core.num.U64.saturating_add ack
                        (greater self.incarnation.send_cold.loss_flight 1#u64))
                      self.incarnation.send.max,
                  sack_resent := 0#u64,
                  ep_seg_budget := 0#u64,
                  ep_seg_sent := 0#u64,
                  sack_dups := 0#u8 } } } := by
  rw [finish_fast_recovery_eq]
  unfold finishFastRecovery finishFastRecoveryEnd
  simp only [hlt, ↓reduceIte]

/-- When `SND.MAX ≤ ack`, `finish_fast_recovery` clears `prev_loss_end` to `0`. -/
theorem finish_fast_recovery_drained_eq {self : conn.Conn B E} {ack : U64}
    (hle : self.incarnation.send.max ≤ ack) :
    arrive.Conn.finish_fast_recovery iR iM eR eM self ack =
      ok
        { self with
          incarnation :=
            { self.incarnation with
              congestion :=
                { self.incarnation.congestion with
                  round_end := self.incarnation.send.max },
              send_cold :=
                { self.incarnation.send_cold with
                  prev_loss_start := ack,
                  prev_loss_end := 0#u64,
                  sack_resent := 0#u64,
                  ep_seg_budget := 0#u64,
                  ep_seg_sent := 0#u64,
                  sack_dups := 0#u8 } } } := by
  rw [finish_fast_recovery_eq]
  unfold finishFastRecovery finishFastRecoveryEnd
  have hnot : ¬ ack < self.incarnation.send.max := Nat.not_lt_of_le hle
  simp only [hnot, ↓reduceIte]

end TcpEffect
