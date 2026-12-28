import FictionetLayerTcp.Groups.output_Conn_sent_probe
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Seq.Min64

/-! # `Conn::sent_probe`, the one place proofs read it

`sent_probe` records that the probe of a closed window went at `now`
(RFC 9293 §3.8.6.1):
- The next probe waits `sentProbeMs`: the RTO when none went since the window
  closed (`probe_ms = 0`), and from then on twice the last
  (`saturating_add`), at most the RTT config's `maximum` when it has one.
- On the first probe since the window closed, `first_handoff` becomes `.None`
  and the retransmission timer stops (`FAR`) unless the ECN hold has it.
- When no probe went or was put off since the last answer (`probe_since = FAR`),
  `probe_since` becomes `now` and the count of timeouts and its R1 advice start
  again. `probe_owed` becomes `.No`.
- The persist timer is set to `now + sentProbeMs`, saturating.

`sent_probe_eq` states this equation as `sentProbeRow`. This is the only file
that unfolds `output.Conn.sent_probe`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The wait before the next probe, after one went: the RTO for the first since
the window closed, else twice the last, at most the RTT config's `maximum`. -/
def sentProbeMs (self : conn.Conn B E) : U64 :=
  if self.incarnation.retrans.probe_ms = 0#u64 then rtoMs self
  else
    match self.incarnation.rtt_config.maximum with
    | none => core.num.U64.saturating_add self.incarnation.retrans.probe_ms
        self.incarnation.retrans.probe_ms
    | some ceiling => lesser (core.num.U64.saturating_add self.incarnation.retrans.probe_ms
        self.incarnation.retrans.probe_ms) ceiling

/-- The timers after `sent_probe`, before the persist timer is set: the
retransmission timer stops on the first probe unless the ECN hold has it. -/
def sentProbeTimers (self : conn.Conn B E) : conn.Timers :=
  if self.incarnation.retrans.probe_ms = 0#u64 ∧ ¬ self.incarnation.ecn.timer_hold = true then
    { self.incarnation.timers with retransmit := seq.FAR }
  else self.incarnation.timers

/-- The row returned by `sent_probe`. -/
def sentProbeRow (self : conn.Conn B E) (now : U64) : conn.Conn B E :=
  { self with
    incarnation :=
      { self.incarnation with
        timers := { sentProbeTimers self with
          persist := core.num.U64.saturating_add now (sentProbeMs self) },
        retrans :=
          { self.incarnation.retrans with
            probe_since := if self.incarnation.retrans.probe_since = seq.FAR then now
              else self.incarnation.retrans.probe_since,
            retransmissions := if self.incarnation.retrans.probe_since = seq.FAR then 0#u8
              else self.incarnation.retrans.retransmissions,
            r1_advised := if self.incarnation.retrans.probe_since = seq.FAR then false
              else self.incarnation.retrans.r1_advised,
            first_handoff := if self.incarnation.retrans.probe_ms = 0#u64 then conn.FirstHandoff.None
              else self.incarnation.retrans.first_handoff,
            probe_ms := sentProbeMs self,
            probe_owed := conn.Probe.No } } }

/-- The effect lemma of `sent_probe`, the only proof that unfolds it. -/
theorem sent_probe_eq (self : conn.Conn B E) (now : U64) :
    output.Conn.sent_probe iR iM eR eM self now = ok (sentProbeRow self now) := by
  unfold output.Conn.sent_probe sentProbeRow sentProbeMs sentProbeTimers
  simp only [rto_ms_eq, bind_ok, lift, fictionet_core.rtt.TcpConfig.parameters]
  by_cases hps : self.incarnation.retrans.probe_since = seq.FAR <;>
  by_cases hfirst : self.incarnation.retrans.probe_ms = 0#u64 <;>
  by_cases hhold : self.incarnation.ecn.timer_hold = true <;>
  cases hmax : self.incarnation.rtt_config.maximum <;>
  simp [hps, hfirst, hhold, min64_eq]

end TcpEffect
