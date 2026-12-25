import StackProofs.Top.Glue.PollTcpPayload
import StackProofs.Top.Glue.PollTransportMatch
import IpLayer.Top.Pads
import IpLayer.Top.NotOwnAnswer6

/-! # The length TCP asks of IP, read from a ready IP header

TCP prepares a length and asks IP for that many payload octets. IP answers
`.Now` only when its header and the payload fit the packet length field, so
the two numbers agree without a separate bound on the segment. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip fictionet_interface_datagrams fictionet_interface_packets
open StackGlue (tcpLayer)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {T B G C O : Type}

private theorem header_to_len {send : IpSend U32 Unit} {len : Usize} {most : U32}
    {hop : Option addresses.Address} {hd : layer.Header (Frame U32)}
    (header : header_to send len most hop = ok (.Now hd)) : hd.len = len := by
  cases (IpEffect.header_to_effect _ _ _ _ _).mp header with
  | now _ _ _ => rfl

private theorem header4_len {host : _} {rq : IpSend U32 Unit} {src dst : U32}
    {hop : Option addresses.Address} {hd : layer.Header (Frame U32)}
    (run : Host.header4 (ipMem R MB) host rq src dst hop = ok (.Now hd)) : hd.len = v4.HEADER := by
  have ready := IpEffect.header4_ready (ipMem R MB) run
  unfold Host.header4 at run
  obtain ⟨_, cap, run⟩ := Library.bind_ok_inv run
  obtain ⟨header, read, run⟩ := Library.bind_ok_inv run
  cases header with
  | Now candidate =>
    have same := IpEffect.header4_now (ipMem R MB) cap read ready
    unfold Host.header4 at same
    rw [cap, bind_ok, read, bind_ok] at same
    rw [run, ok.injEq] at same
    cases same
    exact header_to_len read
  | Later | Never _ => simp [bind_ok] at run

/-- A ready IP header is at least the 20 octets of a plain IPv4 header. -/
theorem ip_ready_header_least_length {host : _} {rq : IpSend U32 Unit} {hd : layer.Header (Frame U32)}
    (ready : Host.header_for (ipMem R MB) host rq = ok (.Now hd)) : 20 ≤ hd.len.val := by
  have four : 20 ≤ (v4.HEADER : Usize).val := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; scalar_tac
  have six : 20 ≤ (v6.HEADER : Usize).val := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; scalar_tac
  cases (IpEffect.header_for_effect (ipMem R MB) _ _ _).mp ready with
  | unspecified _ _ _ _ _ _ route | held _ _ _ _ _ _ route =>
    cases route with
    | routed _ _ _ _ _ header => rw [header4_len header]; exact four
  | anyIp _ _ _ _ _ _ _ header =>
    cases (IpEffect.header_any_ip4_effect (ipMem R MB) _ _ _ _ _).mp header with
    | routed _ _ _ _ _ header => rw [header4_len header]; exact four
  | v6 _ _ header => rw [header_to_len header]; exact six
  | v6Refused _ found =>
    cases (IpEffect.hop6_for_effect (ipMem R MB) _ _ _ _).mp found with
    | refused route =>
      cases (IpEffect.route6_for_effect (ipMem R MB) _ _ _ _).mp route with
      | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | lookup _ _ lookup => cases lookup with | later _ _ turned => exact absurd turned IpLayerTop.notOwnAnswer6_ne_now

private theorem send_of_with_request {net : fictionet_proto_tcp.segment.Network} {len : Usize} {tos : U8}
    {hop : Option U8} {request : IpSend U32 Unit}
    (sent : fictionet_layer_tcp.send_of_with net len tos hop = ok request) :
    fictionet_interface_datagrams.length len = ok request.payload ∧ request.protocol = fictionet_layer_tcp.PROTOCOL := by
  rw [TcpEffect.send_of_with_eq] at sent
  obtain ⟨⟨_, _⟩, _, sent⟩ := Library.bind_ok_inv sent
  obtain ⟨_, length, sent⟩ := Library.bind_ok_inv sent
  cases Library.ok_inj sent
  exact ⟨length, rfl⟩

/-- TCP's request carries the native length of what it prepared, and TCP's number. -/
theorem tcp_unit_request {mem : fictionet_layer_tcp.memory.Memory T B G C O}
    {host next : fictionet_layer_tcp.Tcp T B G C O} {now : U64} {unit : layer.Header (IpSend U32 Unit)}
    (prepared : (tcpLayer mem).prepare host now = ok (some unit, next)) :
    fictionet_interface_datagrams.length unit.len = ok unit.requested.payload ∧
      unit.requested.protocol = fictionet_layer_tcp.PROTOCOL := by
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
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

/-- TCP's request names exactly the length it prepared. -/
theorem tcp_unit_payload_of_ready {mem : fictionet_layer_tcp.memory.Memory T B G C O}
    {host next : fictionet_layer_tcp.Tcp T B G C O} {now : U64} {unit : layer.Header (IpSend U32 Unit)}
    {ip : StackDriven.IpState R MB} {hd : layer.Header (Frame U32)}
    (prepared : (tcpLayer mem).prepare host now = ok (some unit, next))
    (ready : Host.header_for (ipMem R MB) ip.host unit.requested = ok (.Now hd)) :
    unit.requested.payload.val = unit.len.val := by
  have length := (tcp_unit_request prepared).1
  have least := ip_ready_header_least_length ready
  obtain ⟨_, _, bytes⟩ := IpLayerPads.header_shape (ipMem R MB) ip _ _ ready
  have cap : hd.requested.bytes.val ≤ 4294967295 := by scalar_tac
  have top : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
    rw [U32.cast_Usize_val_eq]; rfl
  unfold fictionet_interface_datagrams.length at length
  simp only [lift, bind_ok] at length
  by_cases big : unit.len > UScalar.cast .Usize core.num.U32.MAX
  · rw [ite_eq_left big] at length
    have full := congrArg UScalar.val (Library.ok_inj length)
    have : (core.num.U32.MAX : U32).val = 4294967295 := rfl
    omega
  · rw [ite_eq_right big] at length
    have small : ¬ (UScalar.cast .Usize core.num.U32.MAX).val < unit.len.val := big
    rw [← Library.ok_inj length, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by change _ < 2 ^ 32; omega)

#print axioms ip_ready_header_least_length
#print axioms tcp_unit_payload_of_ready

end StackGlue.Poll
