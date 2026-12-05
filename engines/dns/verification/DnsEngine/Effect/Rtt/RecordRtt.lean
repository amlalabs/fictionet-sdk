import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Rtt.Remember

/-! # `Dns::record_rtt`, the one place proofs read it

`record_rtt` (`recordRtt`) keeps the RTT estimate a reply gives: a reply on
TCP changes nothing; a reply on UDP with an estimate (`rtt_mean`) has it
remembered for the route's pair (`remember`); without one nothing changes.
`record_rtt_effect` states a run as `RecordRttRun`; it is the only proof
that unfolds `rtt.Dns.record_rtt`. A run changes the RTT cache only
(`RecordRttRun.same`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Rtt

variable {L S A C Q P X : Usize}

/-- What a run of `record_rtt` on slot `slot` for a reply on a route did. -/
inductive RecordRttRun (s : Dns L S A C Q P X) (slot : Usize) :
    Route → Dns L S A C Q P X → Prop
  | tcp (key : U64) :
      RecordRttRun s slot (Route.Tcp key) s
  | noMean {loc rem : Endpoint}
      (mean : rtt.Dns.rtt_mean s slot (Route.Udp loc rem) loc rem = ok none) :
      RecordRttRun s slot (Route.Udp loc rem) s
  | remembered {loc rem : Endpoint} {m : U64} {s' : Dns L S A C Q P X}
      (mean : rtt.Dns.rtt_mean s slot (Route.Udp loc rem) loc rem = ok (some m))
      (remember : rtt.Dns.remember s loc rem m = ok s') :
      RecordRttRun s slot (Route.Udp loc rem) s'

private theorem record_rtt_of_run {s s' : Dns L S A C Q P X} {slot : Usize} {route : Route}
    (run : RecordRttRun s slot route s') : rtt.Dns.record_rtt s slot route = ok s' := by
  cases run with
  | tcp key => unfold rtt.Dns.record_rtt; rfl
  | noMean mean =>
    unfold rtt.Dns.record_rtt
    simp only [mean, bind_ok, bind_tc_ok]
  | remembered mean remember =>
    unfold rtt.Dns.record_rtt
    simp only [mean, bind_ok, bind_tc_ok, remember]

private theorem run_of_record_rtt {s s' : Dns L S A C Q P X} {slot : Usize} {route : Route}
    (h : rtt.Dns.record_rtt s slot route = ok s') : RecordRttRun s slot route s' := by
  unfold rtt.Dns.record_rtt at h
  cases route with
  | Tcp key =>
    simp only at h
    rw [← ok_inj h]
    exact .tcp key
  | Udp loc rem =>
    simp only at h
    obtain ⟨o, mean, h⟩ := bind_ok_inv h
    cases o with
    | none =>
      simp only at h
      rw [← ok_inj h]
      exact .noMean mean
    | some m =>
      simp only at h
      exact .remembered mean h

/-- The effect lemma of `Dns::record_rtt`. -/
theorem record_rtt_effect (s s' : Dns L S A C Q P X) (slot : Usize) (route : Route) :
    rtt.Dns.record_rtt s slot route = ok s' ↔ RecordRttRun s slot route s' :=
  ⟨run_of_record_rtt, record_rtt_of_run⟩

/-- `record_rtt` changes the RTT cache only. -/
theorem RecordRttRun.same {s s' : Dns L S A C Q P X} {slot : Usize} {route : Route}
    (run : RecordRttRun s slot route s') :
    ∀ p, p ∉ [DnsPart.rtts] → p.Same s s' := by
  cases run with
  | tcp => intro p _; exact DnsPart.Same.refl p s
  | noMean => intro p _; exact DnsPart.Same.refl p s
  | remembered _ remember => exact ((remember_effect _ _ _ _ _).mp remember).same

end DnsEffect.Rtt
