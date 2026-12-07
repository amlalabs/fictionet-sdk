import UdpLayer.Effect.Arrive
import UdpLayer.Lemmas.Sim.Report

/-! # UDP ICMP error arrival and socket matching

Connects `Takes.arrive` on `Up.Upward (Upward.Error _ e)` to `Udp.report` and
`UdpLayerSim.report_sim`: UDP passes up `Arrival.Up (.Icmp _ rp e')` if and
only if the quoted UDP datagram matches an existing socket (`Udp.Host.Step`
yields `.passedUp`), and returns `Arrival.Done` (`.discarded false`) otherwise. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim

set_option autoImplicit false

namespace UdpLayerHandoff

/-- An ICMP error arriving at UDP through `Takes.arrive` keeps `Udp` unchanged
and passes `Arrival.Up (.Icmp _ rp e')` up if and only if the quoted datagram
matches a socket under `Udp.Host.Step` (`.icmp`); otherwise it returns
`Arrival.Done` (`.discarded false`). -/
theorem udp_arrive_error_socket_match {X M P R AD : Type}
    (mem : memory.Memory X M P R AD)
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n)
    (now : U64) (proto : U8)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ a r,
      Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
        mem s now (.Upward (.Error proto e)) = ok (a, s) ∧
      Udp.Host.Step (Message := Msg) q.host
        (.icmp (hostAddressesOf c) Udp.noTunnelPorts (erroredOf e)) (.icmp r) q.host ∧
      match a with
      | .Done => r = .discarded false
      | .Up (.Icmp _ rp e') => icmpOf e' = erroredOf e ∧ r = .passedUp (portOfRec rp) (erroredOf e)
      | _ => False := by
  obtain ⟨a, hrep⟩ := report_sim mem hRows hcfg hs e
  obtain ⟨r, hrun⟩ := hrep.run
  exact ⟨a, r, UdpEffect.arrive_of_run (.error hrep.report), hrun.step, hrun.answer⟩

end UdpLayerHandoff
