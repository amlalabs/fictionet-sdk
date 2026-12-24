import StackProofs.Top.Glue.PollEntryUdpSizeReplay
import StackProofs.Top.Glue.PollUdpColdWildcardManyCheckRows

/-! # A sync keeps the bootstrap permission

`Udp.check_sources` keeps each socket's bootstrap, port, address and remote, and every queued send
whose source check is `Unspecified` or `Revoked`. `sync_sockets_slow` keeps the layer's bootstrap. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Storage
open StackDriven.Prepare (transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section BootstrapAndRevokedPreservation

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

private abbrev uMemOf' (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst

private abbrev uRowsOf' (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `UdpQueue.SameBut` leaves every `SourceCheck.Unspecified` (active bootstrap)
and `SourceCheck.Revoked` (ended bootstrap permit) queued entry byte-for-byte
identical. -/
theorem sameBut_preserves_unspecified_and_revoked
    {s4 : U32} {s6 : U128} {a : UdpEffect.AddressLists} {m m' : Meta}
    (h : SameBut s4 s6 a m m') :
    (∀ sp tos ttl df, m.entry = .Outbound sp .Unspecified tos ttl df → m' = m) ∧
    (∀ sp tos ttl df, m.entry = .Outbound sp .Revoked tos ttl df → m' = m) := by
  refine ⟨fun sp tos ttl df hm => ?_, fun sp tos ttl df hm => ?_⟩
  · rcases h.entry with heq | ⟨o, sc', hr⟩
    · rw [h.rest, heq]
    · have ho := hr.outbound; rw [hm] at ho; cases o; cases ho; exact (hr.specified rfl).elim
  · rcases h.entry with heq | ⟨o, sc', hr⟩
    · rw [h.rest, heq]
    · have ho := hr.outbound; rw [hm] at ho; cases o; cases ho; exact (hr.not_revoked rfl).elim

/-- `Udp.check_sources` preserves `BootstrapMode`, row count, per-row
bootstrap/port/address/remote/receive-queue/resolution state, and every queued
`SourceCheck.Unspecified` and `SourceCheck.Revoked` send entry verbatim. -/
theorem udp_check_sources_preserves_bootstrap_and_revoked
    (mem : memory.Memory UM U P Rows Addr)
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsOf' mem))
    {u u' : Udp UM U P Rows Addr} {n : Usize} {a : UdpEffect.AddressLists}
    (hcount : (uRowsOf' mem).count u.rows = ok n)
    (reads : UdpEffect.ReadsAs mem.AddressListInst u.addresses a)
    (run : Udp.check_sources mem u = ok u') :
    u'.bootstrap = u.bootstrap ∧
    u'.source4 = UdpEffect.source4Of u.source4 a ∧
    (uRowsOf' mem).count u'.rows = ok n ∧
    ∀ j : Usize, j.val < n.val →
      ((uRowsOf' mem).row u.rows j = ok none → (uRowsOf' mem).row u'.rows j = ok none) ∧
      (∀ sock, (uRowsOf' mem).row u.rows j = ok (some sock) →
        ∃ sock', (uRowsOf' mem).row u'.rows j = ok (some sock') ∧
          sock'.bootstrap = sock.bootstrap ∧ sock'.port = sock.port ∧
          sock'.address = sock.address ∧ sock'.remote = sock.remote ∧
          sock'.rx = sock.rx ∧ sock'.wait_v6 = sock.wait_v6 ∧
          sock'.tx.len = sock.tx.len ∧
          ∀ es met pay,
            View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
              sock.tx es met pay →
            ∃ es' met',
              View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
                sock'.tx es' met' pay ∧
              List.Forall₂ (SameBut u'.source4 u.source6 a) es es') := by
  have table := udpCheckSources_table (UdpLayerRfc.Lawful.of_chain hM) hRows reads run
  have source : u'.source4 = UdpEffect.source4Of u.source4 a := by rw [table.fields]
  refine ⟨by rw [table.fields], source, table.count.trans hcount, fun j _ => ⟨table.empty j, fun sock hrow => ?_⟩⟩
  obtain ⟨sock', _, hrow', checked⟩ := table.row j sock hrow
  refine ⟨sock', hrow', checked.same.bootstrap, checked.same.port, checked.same.address,
    checked.same.remote, by rw [checked.fields], by rw [checked.fields], by rw [checked.fields],
    fun es met pay view => ?_⟩
  obtain ⟨es', met', view', each⟩ := checked.entries es met pay view
  rw [source]
  exact ⟨es', met', view', each.imp fun _ _ h => h.sameBut⟩

private theorem unblocked_keeps_bootstrap
    (mem : memory.Memory UM U P Rows Addr) {u u' : Udp UM U P Rows Addr}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem u = ok u') :
    u'.bootstrap = u.bootstrap := by
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at run
  split at run
  · unfold Udp.clear_deferred at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl
  · cases Library.ok_inj run; rfl

/-- `InterfaceOf.sync_sockets_slow` always preserves the UDP layer's
`BootstrapMode` (whether bootstrap acquisition is active or ended). -/
theorem sync_sockets_slow_preserves_bootstrap_mode
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ss'.udp.udp.bootstrap = ss.udp.udp.bootstrap := by
  obtain ⟨addrs', uChecked, tMtu, steps⟩ := sync_sockets_slow_factor run
  have hChk : uChecked.bootstrap = ss.udp.udp.bootstrap := by
    have hck := steps.checkSources; unfold Udp.check_sources at hck
    obtain ⟨_, _, hck⟩ := Library.bind_ok_inv hck
    obtain ⟨_, _, hck⟩ := Library.bind_ok_inv hck
    obtain ⟨_, _, hck⟩ := Library.bind_ok_inv hck
    cases Library.ok_inj hck; rfl
  have hPair := steps.unblocked s.stack.turn .First
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer (uMemOf' udp)).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, .First⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at hPair
  obtain ⟨_, _, hPair⟩ := Library.bind_ok_inv hPair
  obtain ⟨uFin, hUnb, hPair⟩ := Library.bind_ok_inv hPair
  have hFinEq : uFin = ss'.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj hPair)
  rw [hFinEq] at hUnb
  exact (unblocked_keeps_bootstrap (uMemOf' udp) hUnb).trans hChk

end BootstrapAndRevokedPreservation

#print axioms sameBut_preserves_unspecified_and_revoked
#print axioms udp_check_sources_preserves_bootstrap_and_revoked
#print axioms sync_sockets_slow_preserves_bootstrap_mode

end StackGlue.Poll
