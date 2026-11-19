import IpAnsweredHoles
import IpProbeRuns

/-!
# A full route cache, on a run from the start state

Spec-only. `RfcExamples.config` with a route cache of one row (`config1`,
valid: `config1_valid`). The host 198.51.100.2 sends a UDP datagram to
192.0.2.1 through its default gateway (`step_send0`, the send of
`IpProbeRuns`); the send builds the route cache entry for 192.0.2.1, which
fills the cache (`IpProbeRuns.sent0`, reached from the start state:
`sent0_run`).

From then on a datagram to 192.0.2.9, another remote destination, is never
sent, whatever the link, the transport and the clock do
(`other_never_sent`): after every run of their work, the only step the
request can have is a refusal. Nothing removes the entry, so the host can
send to no remote destination but 192.0.2.1 for good. In the reached state
itself the request, which the host may send (`other_sendable`), has no
admitted step at all (`other_no_step`).
-/

namespace IpAnsweredRuns

open IpSpec IpSpec.RfcExamples FictionetSpec.Ip IpProbeRuns

/-- `RfcExamples.config` with a route cache of one row. -/
def config1 : Config := { config with routeRows := 1 }

theorem config1_valid : config1.Valid :=
  { config_valid with routes := ⟨by decide, by decide⟩ }

theorem send0_sendable : Sendable4 config1 start (small 0 payload0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun v h => by cases h), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, Or.inr (Or.inr (by decide))⟩ <;> first
  | decide +kernel
  | simp [SendOptions4, wireOptions4, originOptions4, small, Send.source, Send.options,
      stampArea, FictionetSpec.Ip.Ipv4OptionsError, FictionetSpec.Ip.frameIpv4Options]

theorem step_send0 : Admitted config1 start (.send (small 0 payload0)) sent0 := by
  refine .accept (.send4 _ _ _ _ _ send0_sendable
    ?_ (Or.inl (by decide +kernel)) (.default gateway (by decide +kernel) rfl ?_)) ?_
  · unfold Emits4 ChecksumVerifies
    decide +kernel
  · exact ⟨by simp [gateways, config1, config, gateway], Or.inl rfl⟩
  · decide +kernel

/-- The state with the full cache is reached from the start state. -/
theorem sent0_run : Admission.Steps (Admitted config1) start sent0 :=
  .step _ .refl step_send0

theorem sent0_calm : Calm sent0 := ⟨rfl, rfl, rfl, rfl⟩

/-- A UDP datagram to 192.0.2.9, a remote destination with no entry. -/
def other : Send := { small 0 payload0 with destination := [192, 0, 2, 9] }

theorem other_asks (s : Machine) : Asks s (.send other) := trivial

/-- The datagram to 192.0.2.9 is never sent. -/
theorem other_never_sent {s' after : Machine} (run : Served config1 sent0 s')
    (h : Admitted config1 s' (.send other) after) : after = s'.emit (.refused other) :=
  send_cache_full_served sent0_calm (by decide +kernel) (by decide +kernel)
    (by decide +kernel) run h

/-- The datagram to 192.0.2.9 is one the host may send (`Sendable4`). -/
theorem other_sendable : Sendable4 config1 sent0 other := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun v h => by cases h), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, Or.inr (Or.inr (by decide))⟩ <;> first
  | decide +kernel
  | simp [SendOptions4, wireOptions4, originOptions4, other, small, Send.source, Send.options,
      stampArea, FictionetSpec.Ip.Ipv4OptionsError, FictionetSpec.Ip.frameIpv4Options]

/-- In the reached state the request has no admitted step at all. -/
theorem other_no_step : ¬ ∃ after, Admitted config1 sent0 (.send other) after :=
  fun ⟨_, h⟩ =>
    (send_cache_full_unsendable h (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).1 other_sendable

end IpAnsweredRuns

#print axioms IpAnsweredRuns.sent0_run
#print axioms IpAnsweredRuns.other_never_sent
#print axioms IpAnsweredRuns.other_no_step
