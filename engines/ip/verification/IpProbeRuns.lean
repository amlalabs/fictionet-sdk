import IpEngineSpec

/-! # A Path MTU probe confirmed and refused, on runs from the start state

Spec-only. Every state below is reached from `RfcExamples.start` by
`Admitted` steps under `RfcExamples.config` (`probed_run`, `crowded_run`),
so the confirmation and its refusal are shown on states the engine reaches,
not on hand-built ones (RFC 1191 3, RFC 8201 4).

The run, host 198.51.100.2 sending to 192.0.2.1 through the default gateway
198.51.100.254:

1. at 0, a UDP datagram with Don't Fragment, TOS 0 (`send`);
2. at 0, the gateway's Destination Unreachable, Fragmentation Needed, with a
   next-hop MTU of 1400, quoting it: the path's estimate falls from 1500 to
   1400 (`packet4`);
3. the clock moves to 300000, five minutes later (`tick`);
4. a 1500-octet probe for that path (`probe`, through `Transition.probe4`:
   `ProbeSendable` holds, `waited_sendable`). This is `probed`.

From `probed` the confirmation holds (`probed_succeeds`) and the spec admits
`probeSucceeded` to the raised path (`probed_admitted`, `probed_raised`).

From `probed` the run goes on, at the same instant:

5. a UDP datagram to the same destination with TOS 1 (`send`);
6. the gateway's Fragmentation Needed for it: a second Path MTU row, same
   destination, TOS 1, last error at 300000 (`packet4`). This is `crowded`.

At `crowded` the same confirmation fails (`crowded_not_succeeds`): for IPv4,
`ProbeAllowed` ranges over every row with the destination, and the TOS 1 row's
error is younger than five minutes. The only admitted step is the refusal
(`crowded_refused`). The probe row itself is as it was at `probed`
(`crowded_paths`), where the confirmation holds, so the refusal comes from the
second row alone. -/

namespace IpProbeRuns

open IpSpec IpSpec.RfcExamples FictionetSpec.Ip

def src : List UInt8 := [198, 51, 100, 2]
def dst : List UInt8 := [192, 0, 2, 1]
def gateway : List UInt8 := [198, 51, 100, 254]

/-! ## The datagrams -/

/-- A UDP datagram with Don't Fragment set, eight payload octets. -/
def small (tos : Nat) (payload : List UInt8) : Send :=
  { ipv6 := false, source := src, destination := dst, protocol := 17, tos := tos,
    hopLimit := none, dontFragment := true, options := [], payload := payload }

def payload0 : List UInt8 := [0, 7, 0, 9, 0, 8, 0, 0]
def payload1 : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8]

def smallBytes (tos : Nat) (payload : List UInt8) : List UInt8 :=
  withChecksum [0x45, UInt8.ofNat tos, 0, 28, 0, 0, 0x40, 0, 64, 17, 0, 0,
    198, 51, 100, 2, 192, 0, 2, 1] 10 ++ payload

/-- The probe: 1500 octets with Don't Fragment, the receiver's assurance at
1500 (RFC 1191 3.1). -/
def probeReq : Send :=
  { ipv6 := false, source := src, destination := dst, protocol := 17, tos := 0,
    hopLimit := none, dontFragment := true, options := [], payload := List.replicate 1480 0,
    receiverLimit := some 1500 }

def probeBytes : List UInt8 :=
  withChecksum [0x45, 0, 0x05, 0xdc, 0, 0, 0x40, 0, 64, 17, 0, 0,
    198, 51, 100, 2, 192, 0, 2, 1] 10 ++ List.replicate 1480 0

/-- The gateway's Destination Unreachable, Fragmentation Needed and DF set
(RFC 792; RFC 1191 4: next-hop MTU 1400), quoting `quote`. -/
def tooBig (quote : List UInt8) : List UInt8 :=
  withChecksum [0x45, 0, 0, UInt8.ofNat (20 + 8 + quote.length), 0, 0, 0, 0, 64, 1, 0, 0,
    198, 51, 100, 254, 198, 51, 100, 2] 10 ++
  withChecksum ([3, 4, 0, 0, 0, 0, 0x05, 0x78] ++ quote) 2

/-- The ICMP control `Dispatch4.icmp` hands the responder for `p` at `now`. -/
def controlOf (now : Nat) (p : List UInt8) : Control :=
  control4 (stampHeader4 now (some src) (header4 p)) (payload4 p) false (some src)

/-! ## The states -/

/-- 1. After the first send. -/
def sent0 : Machine :=
  { start with transmitted := start.transmitted ++ [⟨gateway, smallBytes 0 payload0⟩],
               recent := remember config start (small 0 payload0) (smallBytes 0 payload0),
               routes := start.routes ++ [⟨false, dst, routeTos false 0, gateway⟩],
               sent := start.record config false [smallBytes 0 payload0] }

def heard0 : Machine :=
  { sent0 with controls := sent0.controls ++ [controlOf 0 (tooBig (smallBytes 0 payload0))] }

/-- 2. After the Fragmentation Needed for it. -/
def reported : Machine :=
  (reportReceived config heard0 (controlOf 0 (tooBig (smallBytes 0 payload0)))).apply
    { heard0 with controls := [] }

/-- 3. Five minutes later. -/
def waited : Machine := reported.tick config 300000

/-- 4. After the probe. -/
def probed : Machine :=
  { waited with
    transmitted := waited.transmitted ++ [⟨gateway, probeBytes⟩], routes := waited.routes
    recent := remember config waited probeReq probeBytes
    sent := waited.record config false [probeBytes]
    pathMtu := waited.putPath (probeEntry config waited probeReq 1500) }

/-- 5. After the TOS 1 send. -/
def sent1 : Machine :=
  { probed with transmitted := probed.transmitted ++ [⟨gateway, smallBytes 1 payload1⟩],
                recent := remember config probed (small 1 payload1) (smallBytes 1 payload1),
                routes := probed.routes ++ [⟨false, dst, routeTos false 1, gateway⟩],
                sent := probed.record config false [smallBytes 1 payload1] }

def heard1 : Machine :=
  { sent1 with
    controls := sent1.controls ++ [controlOf 300000 (tooBig (smallBytes 1 payload1))] }

/-- 6. After the Fragmentation Needed for the TOS 1 datagram. -/
def crowded : Machine :=
  (reportReceived config heard1 (controlOf 300000 (tooBig (smallBytes 1 payload1)))).apply
    { heard1 with controls := [] }

/-- The probe's row: estimate 1400 since the error at 0, probe for 1500 sent at
300000. -/
def probeRow : PathMtu :=
  { ipv6 := false, source := src, destination := dst, tos := 0, mtu := 1400,
    lastError := some 0, lastProbe := some 300000, probeMtu := some 1500 }

/-- The TOS 1 row: estimate 1400 since the error at 300000. -/
def tos1Row : PathMtu :=
  { ipv6 := false, source := src, destination := dst, tos := 1, mtu := 1400,
    lastError := some 300000 }

/-! ## The steps -/

theorem send0_sendable : Sendable4 config start (small 0 payload0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun v h => by cases h), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, Or.inr (Or.inr (by decide))⟩ <;> first
  | decide +kernel
  | simp [SendOptions4, wireOptions4, originOptions4, small, Send.source, Send.options,
      stampArea, Ipv4OptionsError, frameIpv4Options]

theorem step_send0 : Admitted config start (.send (small 0 payload0)) sent0 := by
  refine .accept (.send4 _ _ _ _ _ send0_sendable
    ?_ (Or.inl (by decide +kernel)) (.default gateway (by decide +kernel) rfl ?_)) ?_
  · unfold Emits4 ChecksumVerifies
    decide +kernel
  · exact ⟨by simp [gateways, config, gateway], Or.inl rfl⟩
  · decide +kernel

theorem step_reported : Admitted config sent0 (.packet4 (tooBig (smallBytes 0 payload0)) .unicast)
    reported := by
  refine .accept (.packet4 _ heard0 _ _ _ ?_ ?_) ?_
  · apply Receive4.whole _ sent0 heard0
    · unfold WellFormed4 ChecksumVerifies; decide +kernel
    · unfold Addressed4; decide +kernel
    · unfold Clean4; decide +kernel
    · decide +kernel
    · exact Or.inl rfl
    · exact Dispatch4.icmp _ (some src) (by decide +kernel)
        (by
          unfold SpecDest
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i group
            exact absurd group (by decide +kernel)
          · decide +kernel)
        (by unfold ValidIcmp ValidChecksum ChecksumVerifies; decide +kernel)
  · apply IcmpDrain.control heard0 reported _ [] _ rfl
    · exact IcmpAction.error4 rfl (Or.inl (by decide +kernel))
    · apply IcmpDrain.done <;> rfl
  · decide +kernel

deriving instance DecidableEq for PathMtu

/-- The row the Too Big at 0 left: estimate 1400, error at 0. -/
def lowRow : PathMtu :=
  { ipv6 := false, source := src, destination := dst, tos := 0, mtu := 1400, lastError := some 0 }

theorem waited_paths : waited.pathMtu = [lowRow] := by decide +kernel
theorem waited_now : waited.now = 300000 := rfl
theorem probe_ipv6 : probeReq.ipv6 = false := rfl
theorem probe_source : probeReq.source = src := rfl
theorem probe_destination : probeReq.destination = dst := rfl
theorem probe_tos : probeReq.tos = 0 := rfl
theorem probe_options : probeReq.options = [] := rfl

theorem step_waited : Admitted config reported (.tick 300000) waited :=
  .accept (.tick _ _ _ (by decide +kernel) (.done _ rfl (by decide +kernel))) (by decide +kernel)

/-- The probe is sendable five minutes after the Too Big: `ProbeSendable`,
the only writer of `probeMtu`, holds on a reached state. -/
theorem waited_sendable : ProbeSendable config waited probeReq 1500 := by
  refine ⟨?_, by decide, by decide +kernel, ?_, rfl, by decide +kernel⟩
  · refine ⟨rfl, ?_⟩
    rw [waited_paths, waited_now, probe_ipv6, probe_destination]
    simp [lowRow, dst]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun v h => by cases h), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, Or.inr (Or.inl (by decide +kernel))⟩ <;> first
    | decide +kernel
    | simp [SendOptions4, wireOptions4, originOptions4, probe_source, probe_options,
        stampArea, Ipv4OptionsError, frameIpv4Options]

theorem step_probed : Admitted config waited (.probe probeReq 1500) probed := by
  refine .accept (.probe4 _ _ _ _ _ _ rfl waited_sendable ?_ (Or.inl (by decide +kernel))
    (.cached gateway (by decide +kernel) (by decide +kernel))) (by decide +kernel)
  unfold Emits4 ChecksumVerifies
  decide +kernel

theorem probed_run : Admission.Steps (Admitted config) start probed :=
  .step _ (.step _ (.step _ (.step _ .refl step_send0) step_reported) step_waited) step_probed

theorem probed_paths : probed.pathMtu = [probeRow] := by decide +kernel
theorem probed_now : probed.now = 300000 := rfl

/-- The Fragmentation Needed at 0, as the ICMP responder took it. -/
def tooBig0 : Control := controlOf 0 (tooBig (smallBytes 0 payload0))

/-- What the Fragmentation Needed at 0 queued for the upper layer, still
there at `probed`: the estimate's fall to 1400 (RFC 1191 6.2) and the whole
error for the UDP transport, its quote split after the 20-octet quoted header
(RFC 1122 3.2.2.1, 3.4). -/
theorem probed_received : probed.received =
    [.pathMtuChanged false src dst 0 1400,
     .transportError ⟨tooBig0, 17, (errorQuote tooBig0).take 20, (errorQuote tooBig0).drop 20,
       .v4 (icmp4Message tooBig0.bytes)⟩] := rfl

/-! ## The confirmation, taken -/

theorem probed_succeeds : ProbeSucceeded config probed false src dst 0 1500 := by
  refine ⟨by unfold PathMtuValid; decide, probeRow, by rw [probed_paths]; simp, by decide, rfl,
    by decide, ?_⟩
  refine ⟨rfl, ?_⟩
  simp only [probed_paths, probed_now]
  simp [probeRow, PathMtu.on, routeTos, src, dst]

theorem probed_admitted : Admitted config probed (.probeSucceeded false src dst 0 1500)
    (probed.probeSucceeded false src dst 0 1500) :=
  .accept (.probeSucceeded _ _ _ _ _ _ probed_succeeds) (by decide +kernel)

/-- The confirmation raises the row to 1500, stamps the increase now, clears
the pending probe, and queues one notice, after the two outputs of the
Fragmentation Needed (`probed_received`). -/
theorem probed_raised :
    (probed.probeSucceeded false src dst 0 1500).pathMtu =
      [{ probeRow with mtu := 1500, lastIncrease := some 300000, probeMtu := none }] ∧
    (probed.probeSucceeded false src dst 0 1500).received =
      [.pathMtuChanged false src dst 0 1400,
       .transportError ⟨tooBig0, 17, (errorQuote tooBig0).take 20,
         (errorQuote tooBig0).drop 20, .v4 (icmp4Message tooBig0.bytes)⟩,
       .pathMtuChanged false src dst 0 1500] := by
  refine ⟨?_, ?_⟩
  swap
  · show probed.received ++ [.pathMtuChanged false src dst 0 1500] = _
    rw [probed_received]
    rfl
  simp only [Machine.probeSucceeded, probed_paths, probed_now]
  simp [probeRow, PathMtu.on, routeTos, src, dst]

/-- The whole run, confirmation included, from the start state. -/
theorem raised_run :
    Admission.Steps (Admitted config) start (probed.probeSucceeded false src dst 0 1500) :=
  .step _ probed_run probed_admitted

/-! ## A second row for the destination: the confirmation refused -/

theorem sent1_sendable : Sendable4 config probed (small 1 payload1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun v h => by cases h), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, Or.inr (Or.inr (by decide))⟩ <;> first
  | decide +kernel
  | simp [SendOptions4, wireOptions4, originOptions4, small, Send.source, Send.options,
      stampArea, Ipv4OptionsError, frameIpv4Options]

theorem step_sent1 : Admitted config probed (.send (small 1 payload1)) sent1 := by
  refine .accept (.send4 _ _ _ _ _ sent1_sendable
    ?_ (Or.inl (by decide +kernel)) (.default gateway (by decide +kernel) (by decide +kernel) ?_))
    (by decide +kernel)
  · unfold Emits4 ChecksumVerifies
    decide +kernel
  · exact ⟨by simp [gateways, config, gateway], Or.inl rfl⟩

theorem step_crowded :
    Admitted config sent1 (.packet4 (tooBig (smallBytes 1 payload1)) .unicast) crowded := by
  refine .accept (.packet4 _ heard1 _ _ _ ?_ ?_) ?_
  · apply Receive4.whole _ sent1 heard1
    · unfold WellFormed4 ChecksumVerifies; decide +kernel
    · unfold Addressed4; decide +kernel
    · unfold Clean4; decide +kernel
    · decide +kernel
    · exact Or.inl rfl
    · exact Dispatch4.icmp _ (some src) (by decide +kernel)
        (by
          unfold SpecDest
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i group
            exact absurd group (by decide +kernel)
          · decide +kernel)
        (by unfold ValidIcmp ValidChecksum ChecksumVerifies; decide +kernel)
  · apply IcmpDrain.control heard1 crowded _ [] _ rfl
    · exact IcmpAction.error4 rfl (Or.inl (by decide +kernel))
    · apply IcmpDrain.done <;> rfl
  · decide +kernel

theorem crowded_run : Admission.Steps (Admitted config) start crowded :=
  .step _ (.step _ probed_run step_sent1) step_crowded

/-- At `crowded` the probe's row is as it was at `probed`, where the
confirmation holds, the clock has not moved, and a second row for the same
destination, TOS 1, holds an error from now. -/
theorem crowded_paths : crowded.pathMtu = [probeRow, tos1Row] ∧ crowded.now = probed.now := by
  refine ⟨by decide +kernel, rfl⟩

theorem crowded_not_succeeds : ¬ ProbeSucceeded config crowded false src dst 0 1500 := by
  rintro ⟨-, -, -, -, -, -, -, allowed⟩
  have now : crowded.now = 300000 := rfl
  rw [crowded_paths.1] at allowed
  have early := (allowed tos1Row
    (by simp [probeRow, tos1Row, PathMtu.on, routeTos, src, dst])
    (by simp [tos1Row])).1 300000 rfl
  simp [now] at early

/-- Inside the TOS 1 row's five-minute window the only admitted confirmation
step is the refusal. -/
theorem crowded_refused (m' : Machine) :
    Admitted config crowded (.probeSucceeded false src dst 0 1500) m' ↔
      m' = crowded.emit (.refusedSetting 1500) := by
  constructor
  · intro h
    cases h with
    | accept t _ =>
      cases t with
      | probeSucceeded _ _ _ _ _ ok => exact absurd ok crowded_not_succeeds
      | probeSucceededRefused _ _ _ _ _ _ => rfl
    | congested lower => exact lower.elim
  · rintro rfl
    exact .accept (.probeSucceededRefused _ _ _ _ _ _ crowded_not_succeeds) (by decide +kernel)

end IpProbeRuns

#print axioms IpProbeRuns.probed_run
#print axioms IpProbeRuns.waited_sendable
#print axioms IpProbeRuns.probed_admitted
#print axioms IpProbeRuns.probed_received
#print axioms IpProbeRuns.probed_raised
#print axioms IpProbeRuns.raised_run
#print axioms IpProbeRuns.crowded_run
#print axioms IpProbeRuns.crowded_paths
#print axioms IpProbeRuns.crowded_refused
