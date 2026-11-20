import TcpEngineRefines.Events.Keeps

/-! # An RTT sample (RFC 6298 section 2)

`sample_rtt_mid`: the translated `sample_rtt` is the spec's `sampleRtt`
on the TCB's estimator in the middle of an event (rules 2.2 and 2.3 of
RFC 6298 through core's estimator, `sample_rtt_rel`). Nothing else
changes. The ACK cores of fork C (`take_sample`, `take_timestamp_sample`)
call it.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- RFC 6298 sections 2.2 and 2.3: one RTT measurement updates the
estimator and the RTO. -/
theorem sample_rtt_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx) (sample : U64) :
    ∃ s', rules.TcpConnection.sample_rtt W.asRef W.asMut W.clone W.services s sample = ok s' ∧
      Mid W s' a { t with rtt := TcpSpec.sampleRtt t.rtt sample.val } rel fx := by
  have r := mid.body.tcb
  obtain ⟨n, hn, -⟩ := TableProofs.ok_of_spec
    (RttProofs.tcp_new_spec s.tcb.rtt_config r.rtt.valid)
  obtain ⟨o, ho, rel'⟩ := sample_rtt_rel r.rtt sample
  have r' : TcbRel { s.tcb with rtt := o } { t with rtt := TcpSpec.sampleRtt t.rtt sample.val } :=
    { r with rtt := rel' }
  have k : Keeps t { t with rtt := TcpSpec.sampleRtt t.rtt sample.val } := by
    constructor <;> rfl
  refine ⟨{ s with tcb := { s.tcb with rtt := o } }, ?_,
    mid_tcb mid r' k (SendShape.keep k rfl)⟩
  unfold rules.TcpConnection.sample_rtt
  simp [hn, ho, core.mem.replace]

#print axioms sample_rtt_mid

end TcpEngineRefines
