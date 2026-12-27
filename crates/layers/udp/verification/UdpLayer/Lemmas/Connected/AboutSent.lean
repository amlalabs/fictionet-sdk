import UdpLayer.Effect.Connected.PathError
import UdpLayer.Lemmas.Rfc.Verdict
import UdpLayer.Lemmas.Sim.ErrorReads
import UdpLayer.Lemmas.Sim.Readings
import UdpLayer.Record.Clause.Host
import UdpLayer.Top.Connected.Made

/-! # The errors about what `ConnectedUdp` sent, in `rfc/udp`'s terms -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp.connected fictionet_interface_datagrams
open UdpEffect UdpLayerSim

set_option autoImplicit false

namespace UdpLayerRfc

variable {binding : ConnectedUdp} {error : Errored (Slice U8)} {quoted : Slice U8}
  {source destination : fictionet_core.addresses.Address} {sent : Udp.IpAddrs}

private theorem ports_read (reads : ErrorReads error quoted source destination sent)
    {b0 b1 b2 b3 : U8} {rest : List U8} (list : quoted.val = b0 :: b1 :: b2 :: b3 :: rest) :
    (erroredOf error).ports =
      some ((core.num.U16.from_be_bytes (Array.make 2#usize [b0, b1])).val,
        (core.num.U16.from_be_bytes (Array.make 2#usize [b2, b3])).val) := by
  simp [Udp.Host.IcmpError.ports, reads.quoted_octets, list, be16_val, Pz.be16_val]

/-- The binding's port sent what an error it takes for its own is about. -/
theorem sent_of_about (reads : ErrorReads error quoted source destination sent)
    (udp : error.protocol = 17#u8) (about : AboutSent binding error quoted) :
    (receivePortOf binding).Sent [toAddress binding.local.address] (erroredOf error) := by
  cases Library.ok_inj (reads.endpoints.symm.trans about.addressed)
  obtain ⟨_, _, _, _, _, list, from_port, to_port⟩ := about.ports
  have from_local := reads.source_octets.trans (toAddress_octets' _).symm
  exact UdpClause.sent_iff.mpr ⟨_, _, sent, {
    protocol := congrArg UScalar.val udp
    ports := ports_read reads list
    port := congrArg UScalar.val from_port
    original := reads.original
    src_held := by simp [from_local]
    address := .inr (congrArg some from_local.symm)
    remote := ⟨(toAddress_octets' _).trans reads.destination_octets.symm,
      congrArg UScalar.val to_port⟩ }⟩

/-- An error about what the binding's port sent is one it takes for its own. -/
theorem about_of_sent (reads : ErrorReads error quoted source destination sent)
    (told : untold error = ok false)
    (by_port : (receivePortOf binding).Sent [toAddress binding.local.address] (erroredOf error)) :
    AboutSent binding error quoted := by
  obtain ⟨_, _, _, by_port⟩ := UdpClause.sent_iff.mp by_port
  cases Option.some.inj (reads.original.symm.trans by_port.original)
  have long : 4 ≤ quoted.length := by
    have ports := by_port.ports
    simp only [Udp.Host.IcmpError.ports, reads.quoted_octets] at ports
    split at ports
    · rename_i list
      have := congrArg List.length list
      simp at this
      scalar_tac
    · cases ports
  obtain ⟨b0, b1, b2, b3, rest, list⟩ := four_octets long
  obtain ⟨from_port, to_port⟩ :=
    Prod.mk.inj (Option.some.inj ((ports_read reads list).symm.trans by_port.ports))
  obtain rfl : source = binding.local.address := by
    have octets := by_port.address
    simp [receivePortOf, reads.source_octets, toAddress_octets'] at octets
    exact addrOcts_inj octets.symm
  obtain ⟨to_remote, port⟩ := by_port.remote
  obtain rfl : destination = binding.remote.address := addrOcts_inj (by
    rw [← reads.destination_octets, ← to_remote, toAddress_octets'])
  exact {
    addressed := reads.endpoints
    one_family := by
      have family := reads.family
      have between := reads.endpoints
      rw [DatagramsEffect.endpoints_addresses_eq] at between
      cases control : error.control_endpoints <;> cases ends : error.quoted_endpoints <;>
        simp_all [DatagramsEffect.erroredIsIpv6, Udp.Host.udpEndpointIsV6] <;>
        rw [← between.1]
    told
    ports := ⟨b0, b1, b2, b3, rest, list,
      UScalar.eq_of_val_eq (by_port.port.trans from_port.symm),
      UScalar.eq_of_val_eq (port.trans to_port.symm)⟩ }

private theorem version : DatagramsEffect.erroredIsIpv6 error =
    Udp.Host.udpEndpointIsV6 error.control_endpoints := by
  unfold DatagramsEffect.erroredIsIpv6
  cases error.control_endpoints <;> rfl

private theorem untold_read (reads : ErrorReads error quoted source destination sent)
    {quiet : Bool} (judged : untold error = ok quiet) :
    quiet = if Udp.Host.udpEndpointIsV6 error.control_endpoints then
      (erroredOf error).zeroChecksum else decide (error.icmp.kind = 4#u8) := by
  rw [← version]
  exact Library.ok_inj (judged.symm.trans (untold_effect reads.octets reads.zero))

/-- An error UDP tells of is no Source Quench. -/
theorem not_quench (reads : ErrorReads error quoted source destination sent)
    (told : untold error = ok false) :
    Udp.Host.sourceQuench (erroredOf error).isV4 (erroredOf error).type = false := by
  have told := untold_read reads told
  rw [reads.quench]
  cases v6 : Udp.Host.udpEndpointIsV6 error.control_endpoints with
  | false => rw [v6] at told; exact told.symm
  | true => rfl

/-- UDP may act on an error it tells of (RFC 6936 4 item 10). -/
theorem act_ok (reads : ErrorReads error quoted source destination sent)
    (told : untold error = ok false) {port : Udp.Host.ReceivePort}
    {hosts : List Udp.Host.Address} (by_port : port.Sent hosts (erroredOf error)) :
    Udp.Host.IcmpActOk [port] hosts Udp.noTunnelPorts (erroredOf error) := by
  obtain ⟨_, _, _, by_port⟩ := UdpClause.sent_iff.mp by_port
  have told := untold_read reads told
  simp only [Udp.Host.IcmpActOk, reads.original, by_port.ports, Udp.IcmpActAllowed,
    reads.version]
  intro v6 zero _
  simp [v6, zero] at told

/-- One it does not tell of is a Source Quench, or one it may not act on. -/
theorem untold_refused (reads : ErrorReads error quoted source destination sent)
    (quiet : untold error = ok true) (ports : List Udp.Host.ReceivePort)
    (hosts : List Udp.Host.Address) :
    Udp.Host.sourceQuench (erroredOf error).isV4 (erroredOf error).type = true ∨
      ¬ Udp.Host.IcmpActOk ports hosts Udp.noTunnelPorts (erroredOf error) := by
  have quiet := untold_read reads quiet
  cases v6 : Udp.Host.udpEndpointIsV6 error.control_endpoints with
  | false => rw [v6] at quiet; exact .inl (by rw [reads.quench, v6]; exact quiet.symm)
  | true =>
    refine .inr fun act => ?_
    rw [v6] at quiet
    cases named : (erroredOf error).ports with
    | none => simp [Udp.Host.IcmpActOk, reads.original, named] at act
    | some pair =>
      simp only [Udp.Host.IcmpActOk, reads.original, named, Udp.IcmpActAllowed,
        Udp.IcmpQuote.Originated] at act
      obtain ⟨-, sender⟩ := act (reads.version.trans v6) quiet.symm trivial
      obtain ⟨_, sender⟩ := UdpClause.tunnelSender_iff.mp sender
      exact sender.tunnel.elim (no_tunnel _) (no_tunnel _)

end UdpLayerRfc
