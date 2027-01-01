import NetProofs.Acceptance.RoutesPut
import StackProofs.Effect.Sockets.Unblocked
import StackProofs.Top.Glue.DatagramsWait
import StackProofs.Top.Glue.PollPublicUdpCheckedBindSync
import StackProofs.Top.Glue.SocketSync
import UdpLayer.Effect.CheckSource
import UdpLayer.Effect.Unblocked
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Top.CheckSources

/-! # `sync_sockets` tells the sockets and changes nothing else -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue StackGlue.Poll UdpLayerSim UdpQueue
open UdpLayerRfc (Lawful)

set_option autoImplicit false

namespace NetAccept

theorem EachHeld.refl {Rows Row : Type} {rows : layer.Rows Rows Row} {E : Row → Row → Prop} (same : ∀ row, E row row)
    (table : Rows) : EachHeld rows E table table :=
  ⟨rfl, fun _ read => read, fun _ old read => ⟨old, read, same old⟩⟩

section Udp

variable {X M P R A : Type} {mem : fictionet_layer_udp.memory.Memory X M P R A}
  {a b c : fictionet_layer_udp.Socket M P}

private theorem UdpTold.refl (sock : fictionet_layer_udp.Socket M P) : UdpTold mem sock sock :=
  ⟨rfl, fun view => ⟨_, _, view, rfl, fun _ m here => ⟨m, here, .kept⟩⟩⟩

private theorem UdpTold.trans (first : UdpTold mem a b) (second : UdpTold mem b c) : UdpTold mem a c where
  rest := by
    have before := first.rest
    have after := second.rest
    rw [before] at after
    exact after
  queued view := by
    obtain ⟨_, _, view, size, each⟩ := first.queued view
    obtain ⟨_, _, view, size', each'⟩ := second.queued view
    refine ⟨_, _, view, size'.trans size, fun k m here => ?_⟩
    obtain ⟨_, there, one⟩ := each k m here
    obtain ⟨m', there, two⟩ := each' k _ there
    exact ⟨m', there, one.trans two⟩

variable (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
  (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)

include metas in
private theorem source_told {s4 s6 ad}
    (run : fictionet_layer_udp.Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst a s4 s6 ad = ok b) : UdpTold mem a b := by
  obtain ⟨checked4, checked6, _, checks, rfl⟩ := socket_check_source_writes run
  refine ⟨congrArg (fun tx => { a with checked4, checked6, tx }) (check_sources_rest _ _ _ _ _ checks), fun view => ?_⟩
  obtain ⟨_, _, view, _, runs, each⟩ := check_sources_run _ _ _ _ _ metas view checks
  exact ⟨_, _, view, by simpa using congrArg List.length runs, each⟩

include laws in
private theorem may_go {s s' : fictionet_layer_udp.Udp X M P R A}
    (run : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem s = ok s') :
    ∃ rows deferred_at, s' = { s with rows, deferred_at } ∧ EachRow mem (UdpTold mem) s.rows rows := by
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · obtain rfl := Library.ok_inj ((UdpEffect.unblocked_quiet mem quiet).symm.trans run)
    exact ⟨_, _, rfl, .refl .refl _⟩
  · replace run := (UdpEffect.unblocked_held mem quiet).symm.trans run
    have each := clear_deferred_each laws run
    obtain ⟨_, rfl⟩ := clear_deferred_writes run
    refine ⟨_, _, rfl, each.mono fun _ _ is => ?_⟩
    rw [is]
    exact ⟨rfl, (UdpTold.refl (mem := mem) _).queued⟩

end Udp

variable {p : PublicProfile} {s : p.Iface} {before after : p.Sockets}

theorem sockets_told (ran : iface.InterfaceOf.sync_sockets_slow p.link.mem p.ip.mem p.tcp p.udp s before = ok after) :
    SocketsTold s before after := by
  have laws := udpRowsOkOfLawful p.storage.udpLayer.rows
  obtain ⟨_, _, _, _, parts⟩ := sync_sockets_slow_iff.1 ran
  obtain ⟨_, _, clears, unblocks, rfl⟩ := StackEffect.socket_unblocked_ran parts.unblocked
  obtain ⟨_, _, rfl, checked⟩ := UdpLayerTop.check_sources_each laws .refl .trans
    (source_told (.of_chain p.storage.udpLayer.metas)) parts.checks
  rcases StackEffect.udp_unblock_ran unblocks with rfl | ⟨_, tells, rfl⟩
  · exact ⟨⟨_, TcpDeviceMtu.tcp_set_device_mtu_eq.mpr rfl, clears⟩, rfl, checked.count, checked.none_, checked.some_⟩
  · obtain ⟨_, _, rfl, each⟩ := may_go laws tells
    have each := checked.trans .trans each
    exact ⟨⟨_, TcpDeviceMtu.tcp_set_device_mtu_eq.mpr rfl, clears⟩, rfl, each.count, each.none_, each.some_⟩

#print axioms sockets_told

end NetAccept
