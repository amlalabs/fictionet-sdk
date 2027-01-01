import Ip.Witnesses.Fixtures

section

set_option autoImplicit false
namespace FictionetSpec.Ip.AuditClaudeWitnesses
open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.AuditR3Witnesses
open FictionetSpec.Ip.Witness
/-- Negative witness 2 (refuting `loopback_destination_leaves_host`):
no `Ipv4Send` transition may emit `loopReq` onto the link. -/
theorem c_ip_1_neg_loopback_leaves_host_rejected (hop : List UInt8)
    (ds : List Ipv4Datagram) (st' : HostPaths) :
    ¬ Ipv4Send gwCfg emptyPaths 0 0 loopReq (.sent hop ds) st' := by
  rintro ⟨d, ⟨hbuilt, -⟩, -⟩
  exact c_ip_1_neg_loopback_built_rejected d hbuilt

/-- Positive witness 1: sending to `127.0.0.1` is cleanly refused with
`.refused .arguments` (no deadlock). -/
theorem c_ip_1_pos_loopback_refused_arguments :
    Ipv4Send gwCfg emptyPaths 0 0 loopReq .refused emptyPaths ∧
    SendResultUp4 gwCfg emptyPaths 0 loopReq .refused (.refused .arguments) := by
  have hno : ¬ ∃ d, Ipv4Built gwCfg 0 loopReq d := by
    rintro ⟨d, hd⟩; exact c_ip_1_neg_loopback_built_rejected d hd
  refine ⟨⟨rfl, ?_⟩, Or.inl ⟨rfl, hno⟩⟩
  rintro ⟨hop, d, st', ⟨hbuilt, -⟩, -⟩
  exact c_ip_1_neg_loopback_built_rejected d hbuilt

/-- Positive witness 2: a valid non-loopback off-link destination
(`198.51.100.1`) still routes via the default gateway `192.0.2.1`. -/
theorem c_ip_1_pos_nonloopback_routed_via_gateway :
    Ipv4Send gwCfg emptyPaths 0 0 nonLoopReq (.sent peerIp4 [nonLoopDatagram]) afterNonLoopPaths := by
  have hmay : Ipv4HostMaySend (hostAddresses gwCfg) false true false nonLoopDatagram := by
    unfold Ipv4HostMaySend hostAddresses v4IsThisNetwork v4IsLimitedBroadcast v4IsMulticast
      v4IsLoopback
    decide +kernel
  have hbuilt : Ipv4Built gwCfg 0 nonLoopReq nonLoopDatagram := by
    refine ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, ⟨[], none, by decide +kernel, ?_⟩,
      by decide +kernel, ⟨nonLoopWire, nonLoopWire_encodes⟩, hmay⟩
    rw [nonLoopDatagram_options]
    unfold Ipv4OriginatedOptions StandardTime
    refine ⟨?_, rfl, ?_⟩
    · intro ms h; cases h
    · intro i op op' h; simp at h
  have hhop : FirstHop gwCfg emptyPaths (sendKey nonLoopReq) peerIp4 := by
    refine FirstHop.byDefault peerIp4 (by decide +kernel) ?_ (by decide +kernel) ?_ (by decide +kernel)
    · intro e he; simp [HostPaths.route, emptyPaths] at he
    · rintro ⟨-, h, -⟩; simp [emptyPaths] at h
  have hcache : CacheAfterSend gwCfg emptyPaths (sendKey nonLoopReq) peerIp4 afterNonLoopPaths := by
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro e he; simp [afterNonLoopPaths] at he; exact Or.inr he
    · intro _; simp [HostPaths.route, afterNonLoopPaths, emptyPaths]
  exact ⟨nonLoopDatagram, ⟨hbuilt, hhop, hcache, fun _ => by decide +kernel⟩,
    Or.inl ⟨by decide +kernel, rfl⟩⟩

end FictionetSpec.Ip.AuditClaudeWitnesses

end

section

namespace FictionetSpec.Ip.Host
namespace Witness
/-- Positive witness (RFC 8201 4, 5.2): a Packet Too Big reporting 1400 about
`k6` meets the rule, and lowers the estimate of `k6` and of `k6b`, which shares
its destination, from the link's 1500 to 1400, while `k6c` stays at 1500. -/
theorem perDestination_lowers :
    TooBigReceived6 cfgDest st0 7 k6 1400 true stDest ∧
      st0.estimate cfgDest k6 = 1500 ∧ stDest.estimate cfgDest k6 = 1400 ∧
      stDest.estimate cfgDest k6b = 1400 ∧ stDest.estimate cfgDest k6c = 1500 := by
  refine ⟨tooBig6Step_ok cfgDest st0 7 k6 1400 true, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Negative witness (same rule): lowering the estimate on a report of 1000 is
not allowed. -/
theorem perDestination_below1280_lowered_rejected :
    ¬ TooBigReceived6 cfgDest st0 7 k6 1000 true stDest := by
  unfold TooBigReceived6
  rw [ite_eq_right (by decide)]
  intro h
  have := congrArg (fun st : HostPaths => st.estimate cfgDest k6) h
  revert this
  decide +kernel

/-- Negative witness (RFC 8201 4: "A node must not increase its estimate of the
Path MTU in response to the contents of a Packet Too Big message"): a report of
1450 at an estimate of 1400 does not raise it to 1450. -/
theorem perDestination_raise_rejected : ¬ TooBigReceived6 cfgDest stDest 9 k6 1450 true stRaised := by
  intro h
  have := tooBigReceived6_not_raised h
  revert this
  decide +kernel

end Witness
end FictionetSpec.Ip.Host

end
