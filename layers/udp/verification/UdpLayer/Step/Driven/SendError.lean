import UdpLayer.Top.CallForm

/-! # Bridge U1: a pull with a SEND error owed clears it

The stack's `drain_udp_pulls` (`stack/src/tx.rs`) reads `Udp::send_error` and pulls while one is
owed; its other UDP reads (`deferred_at`, `chosen`) are field reads that change nothing. That loop
ends after at most one pull: from a state UDP's relation holds of (`Sim`, so `CallRel`), a pull with
an error owed hands it up (`deliverError`, RFC 1122 3.4, 4.1.4) and leaves the state with none owed
and nothing else changed. The relation is kept by `udp_meets_rfc`'s `pull` clause
(`UdpLayerSim.pull_sim`).

The relation is needed: an error owed at `UNFIT` (only `Udp::set_sizes` makes one, which `net`
calls on its own UDP, outside the stack's calls) is answered by `drop_unfit`, which may owe the
next one. Native run on d658cdf29b+ (`layers/udp/tests/udp.rs` probe, server 3): after `unsent`,
`pull` answers `IpResult` and leaves `send_error = None`; after `set_sizes` drops a datagram, `pull`
leaves `send_error = Some(TooLarge)`. `Sim` excludes `UNFIT` (`SimConfig.send_error`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim UdpLayerTop
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerDriven

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- A pull with a SEND error `f` owed hands it up for its socket and leaves the state with no
error owed, nothing else changed. -/
theorem pull_send_error_clears {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) {f : fictionet_interface_datagrams.SendRefusal}
    (hse : s.send_error = some f) :
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem).pull s now =
      ok (.Up (.IpResult (some s.send_error_at) (.Refused f)), { s with send_error := none }) := by
  have hU : s.send_error_at ≠ UNFIT := by
    rcases hs.config.send_error with h | h
    · rw [hse] at h; cases h
    · exact h
  simp [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
    hse, hU]

/-- **Bridge U1.** From a state related by `udp_meets_rfc`'s relation (`CallRel`), a pull with a
SEND error owed hands it up and leaves no error owed, nothing else changed: the stack's
`drain_udp_pulls` ends after that one pull. -/
theorem udp_pull_send_error_clears {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {s : Udp X M P R AD} {l : List (Udp.Host.Ev Msg)}
    {h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr)} {q : Udp.Host.Run}
    (hrel : CallRel mem c facts n s l h q) (now : U64)
    {f : fictionet_interface_datagrams.SendRefusal} (hse : s.send_error = some f) :
    ∃ s', (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem).pull s now = ok (.Up (.IpResult (some s.send_error_at) (.Refused f)), s') ∧
      s'.send_error = none ∧ s' = { s with send_error := none } :=
  ⟨_, pull_send_error_clears mem hrel.sim now hse, rfl, rfl⟩

end UdpLayerDriven
