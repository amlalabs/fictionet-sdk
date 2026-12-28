import TcpLayer.Effect.Output.TickTailNoProbe
import TcpLayer.Lemmas.Handshake.Tick.Specs.SynR1RowSound

/-! # The end of `tick` on a row whose SYN is not acknowledged -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeSynSentSpecs

set_option autoImplicit false

namespace TcpLayerTopHandshakeTickSpecs

open TcpLayerScoreboard (ok_inj)

/-- The end of `tick` (delayed ACK, persist stop, wake settle) on a row whose persist timer is
off or whose SYN is not acknowledged keeps its state, generation, retry fields, RTT,
retransmission deadline and reports. -/
theorem tick_tail_exists {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (r : conn.Conn B E) (now : U64)
    (quiet : r.timers.persist = seq.FAR ∨ r.send.una = r.send.iss) :
    ∃ c', TcpEffect.TickTailRun bR bM eR eM r now c' ∧
      c'.state = r.state ∧ c'.generation = r.generation ∧ c'.retrans = r.retrans ∧
      c'.rtt = r.rtt ∧ c'.timers.retransmit = r.timers.retransmit ∧ c'.reports = r.reports := by
  let b3 : Bool := (r.incarnation.timers.ack != seq.FAR) && (r.incarnation.timers.ack <= now)
  let b5 : Bool := (r.incarnation.timers.persist != seq.FAR) && (r.incarnation.timers.persist <= now)
  have hb3 : seq.reached r.incarnation.timers.ack now = ok b3 := TcpLayerTier1.reached_eq_ne_far _ _
  have hb5 : seq.reached r.incarnation.timers.persist now = ok b5 := TcpLayerTier1.reached_eq_ne_far _ _
  have noProbe : b5 = true → TcpEffect.probing r = false := by
    intro due
    rcases quiet with far | unacked
    · rw [show r.incarnation.timers.persist = seq.FAR from far, TcpLayerTier1.reached_far] at hb5
      exact absurd ((ok_inj hb5).trans due) Bool.false_ne_true
    · exact TcpEffect.probing_of_una_le_iss (congrArg UScalar.val unacked).le
  obtain ⟨u, hu⟩ := unsent_exists bR bM eR eM (TcpEffect.tickAcked r b3)
  obtain ⟨w, hw, _⟩ := TcpEffect.settle_exists
    { r.incarnation.timers with
      persist := TcpEffect.tickPersistTimer r b5 u,
      ack := TcpEffect.tickAckTimer r b3 }
  exact ⟨TcpEffect.tickTailRow r b3
    { r.incarnation.timers with
      persist := TcpEffect.tickPersistTimer r b5 u,
      ack := TcpEffect.tickAckTimer r b3,
      wake := w },
    .of_no_probe hb3 hb5 noProbe hu hw, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The retry timeout of a SYN row with nothing outstanding stops the persist timer (R2) or keeps
the SYN unacknowledged. -/
theorem syn_timeout_quiet {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (now : U64)
    (syn : row.state = .SynSent ∨ row.state = .SynReceived)
    (unacked : row.send.una = row.send.iss)
    (noReset : row.reset = .None)
    (valid : (RttProofs.config row.rtt_config).Valid)
    (bounded : (RttProofs.tcp row.rtt).Bounded)
    (cong : CongestionWf row.congestion row.cc.cubic)
    (none_out : row.send.max = row.send.una) :
    ∃ out, output.Conn.retransmit_timeout bR bM eR eM row now = ok out ∧
      (out.timers.persist = seq.FAR ∨ out.send.una = out.send.iss) := by
  obtain ⟨out, run, ended, waited, _⟩ :=
    retransmit_timeout_syn_spec bR bM eR eM row now syn unacked noReset valid bounded cong
  refine ⟨out, run, ?_⟩
  by_cases over : SynR2Due row now
  · left
    have stopped : out.incarnation.timers = conn.Timers.NONE := by
      by_cases back : row.state = .SynReceived ∧ row.opened = .Passive ∧ row.send.fin = .None
      · obtain ⟨_, _, -, returned, same, -⟩ :=
          TcpLayerTopTimersTickRto.passive_back_to_listen_spec bR bM eR eM (synR1Row row)
        rw [ok_inj (((ended over).1 back.1 back.2).symm.trans returned), same]
      · have closes : row.state = .SynSent ∨ ¬ (row.opened = .Passive ∧ row.send.fin = .None) :=
          syn.imp_right fun received passive => back ⟨received, passive⟩
        obtain ⟨_, -, -, closed⟩ := (ended over).2 closes
        rw [closed]
    change out.incarnation.timers.persist = seq.FAR
    rw [stopped, conn.Timers.NONE_eq]
  · right
    obtain ⟨_, _, _, _, _, _, _, _, _, _, live⟩ := waited over none_out
    rw [live]
    exact unacked

/-- `TickTailRun` on a SYN row `s2` with delayed-ACK/persist tail parameters. -/
theorem tick_tail_syn {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (s2 : conn.Conn B E) (now : U64)
    (hsyn : s2.incarnation.state = .SynSent ∨ s2.incarnation.state = .SynReceived)
    (unacked : s2.send.una = s2.send.iss)
    (u w_out : U64)
    (hu : conn.Conn.unsent bR bM eR eM
      { s2 with
        incarnation.ack_owed := if ((s2.incarnation.timers.ack != seq.FAR) && (s2.incarnation.timers.ack <= now))
          then true else s2.incarnation.ack_owed,
        incarnation.timers := { s2.incarnation.timers with
          ack := if ((s2.incarnation.timers.ack != seq.FAR) && (s2.incarnation.timers.ack <= now))
            then seq.FAR else s2.incarnation.timers.ack } } = ok u)
    (hw_out : conn.Timers.settle
      { s2.incarnation.timers with
        persist := if ((s2.incarnation.timers.persist != seq.FAR) && (s2.incarnation.timers.persist <= now))
          then seq.FAR else s2.incarnation.timers.persist,
        ack := if ((s2.incarnation.timers.ack != seq.FAR) && (s2.incarnation.timers.ack <= now))
          then seq.FAR else s2.incarnation.timers.ack } =
      ok { s2.incarnation.timers with
        persist := if ((s2.incarnation.timers.persist != seq.FAR) && (s2.incarnation.timers.persist <= now))
          then seq.FAR else s2.incarnation.timers.persist,
        ack := if ((s2.incarnation.timers.ack != seq.FAR) && (s2.incarnation.timers.ack <= now))
          then seq.FAR else s2.incarnation.timers.ack,
        wake := w_out }) :
    TcpEffect.TickTailRun bR bM eR eM s2 now
      { s2 with
        incarnation.ack_owed := if ((s2.incarnation.timers.ack != seq.FAR) && (s2.incarnation.timers.ack <= now))
          then true else s2.incarnation.ack_owed,
        incarnation.timers := { s2.incarnation.timers with
          persist := if ((s2.incarnation.timers.persist != seq.FAR) && (s2.incarnation.timers.persist <= now))
            then seq.FAR else s2.incarnation.timers.persist,
          ack := if ((s2.incarnation.timers.ack != seq.FAR) && (s2.incarnation.timers.ack <= now))
            then seq.FAR else s2.incarnation.timers.ack,
          wake := w_out } } := by
  have hsyn_t : TcpEffect.tickSynState s2.incarnation.state = true := by
    rcases hsyn with h | h <;> simp [TcpEffect.tickSynState, h]
  have hper_eq : TcpEffect.tickPersistTimer s2
      ((s2.incarnation.timers.persist != seq.FAR) && (s2.incarnation.timers.persist <= now)) u =
      if ((s2.incarnation.timers.persist != seq.FAR) && (s2.incarnation.timers.persist <= now))
      then seq.FAR else s2.incarnation.timers.persist := by
    simp [TcpEffect.tickPersistTimer, hsyn_t]
  rw [← hper_eq] at hw_out ⊢
  exact .of_no_probe (TcpLayerTier1.reached_eq_ne_far _ _) (TcpLayerTier1.reached_eq_ne_far _ _)
    (fun _ => TcpEffect.probing_of_una_le_iss (congrArg UScalar.val unacked).le)
    hu hw_out

end TcpLayerTopHandshakeTickSpecs
