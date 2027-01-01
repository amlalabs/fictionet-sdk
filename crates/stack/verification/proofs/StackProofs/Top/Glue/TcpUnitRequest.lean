import DatagramsInterface.Effect.LeadingNone
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.SendOfOwed
import TcpLayer.Effect.Tcp.SendOfWith
import StackProofs.Top.Glue.TcpPrepare

/-! # What TCP asks of IP for a segment: its length, TCP's number, and no IP options -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_interface_datagrams
open StackGlue (tcpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {T B G C O : Type}

private theorem send_of_with_request {net : fictionet_proto_tcp.segment.Network} {len : Usize} {tos : U8}
    {hop : Option U8} {request : IpSend U32 fictionet_interface_datagrams.Leading}
    (sent : fictionet_layer_tcp.send_of_with net len tos hop = ok request) :
    fictionet_interface_datagrams.length len = ok request.payload ∧ request.protocol = fictionet_layer_tcp.PROTOCOL ∧
      request.options.len = 0#u8 := by
  rw [TcpEffect.send_of_with_eq] at sent
  obtain ⟨⟨_, _⟩, _, sent⟩ := Library.bind_ok_inv sent
  obtain ⟨_, length, sent⟩ := Library.bind_ok_inv sent
  cases Library.ok_inj sent
  exact ⟨length, rfl, DatagramsEffect.none_len⟩

/-- TCP's request carries the native length of what it prepared, TCP's number, and no options. -/
theorem tcp_unit_request {mem : fictionet_layer_tcp.memory.Memory T B G C O}
    {host next : fictionet_layer_tcp.Tcp T B G C O} {now : U64} {unit : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)}
    (prepared : (tcpLayer mem).prepare host now = ok (some unit, next)) :
    fictionet_interface_datagrams.length unit.len = ok unit.requested.payload ∧
      unit.requested.protocol = fictionet_layer_tcp.PROTOCOL ∧ unit.requested.options.len = 0#u8 := by
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
    mem host now = _ at prepared
  rw [TcpEffect.Tcp.layer_prepare_eq] at prepared
  obtain ⟨⟨answer, staged⟩, _, prepared⟩ := Library.bind_ok_inv prepared
  cases answer with
  | none => cases (Library.ok_pair_inj prepared).1
  | some length =>
    simp only [uncurry_apply_pair] at prepared
    cases selection : staged.prepared with
    | Nothing =>
      simp only [selection] at prepared
      cases (Library.ok_pair_inj prepared).1
    | Reset =>
      rw [selection] at prepared
      iterate 2 obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
      obtain ⟨_, sent, prepared⟩ := Library.bind_ok_inv prepared
      cases Option.some.inj (Library.ok_pair_inj prepared).1
      rw [TcpEffect.send_of_owed_eq] at sent
      exact send_of_with_request sent
    | Row index =>
      rw [selection] at prepared
      obtain ⟨row, _, prepared⟩ := Library.bind_ok_inv prepared
      cases row with
      | none => cases (Library.ok_pair_inj prepared).1
      | some row =>
        obtain ⟨_, _, prepared⟩ := Library.bind_ok_inv prepared
        obtain ⟨⟨_, ⟨_, _⟩⟩, _, prepared⟩ := Library.bind_ok_inv prepared
        obtain ⟨_, sent, prepared⟩ := Library.bind_ok_inv prepared
        cases Option.some.inj (Library.ok_pair_inj prepared).1
        exact send_of_with_request sent

end StackGlue.Poll
