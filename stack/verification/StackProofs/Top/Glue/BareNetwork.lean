import StackProofs.Top.Driven.IfaceChain
import LinkLayer.Lemmas.Arp.Hint.Header
import FictionetStack.Groups.tx_Stack_tx_ip_header
import FictionetStack.Groups.tx_transport_refusal
import LinkLayer.Effect.Decide
import IpLayer.Top.Rfc.PreparedRefusal
import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth
import FictionetStack.Groups.tx_TcpIpStep
import FictionetStack.Groups.tx_UdpEthStep
import FictionetStack.Groups.tx_TcpIpStep_Insts_CoreCloneClone_clone
import FictionetStack.Groups.tx_UdpEthStep_Insts_CoreCloneClone_clone

/-! # The Link/IP chain adds no header on a bare IP device -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (ipLayer ipTakes ipLearns linkTakes linkTold networkTakes)
open StackEffect.Tx (linkMem ipMem)

variable {R MB : Usize}

/-- An IP wait or refusal is also the fast path's answer on either medium. -/
theorem tx_ip_header_nonready_eq (s : Stack R MB) (nextTurn : layer.Turn)
    (request : fictionet_interface_datagrams.IpSend U32 Unit)
    (answer : layer.Sending (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal)
    (header : (ipLayer R MB).header s.ip request = ok (answer, s.ip))
    (blocked : ∀ hd, answer ≠ .Now hd) :
    tx.Stack.tx_ip_header { s with turn := nextTurn } request = ok answer := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem R MB) s.ip request = _ at header
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    at header
  obtain ⟨actual, read, returned⟩ := Library.bind_ok_inv header
  have same : actual = answer := by simpa using returned
  subst actual
  have unitOptions : { request with options := () } = request := by
    cases request with
    | mk source destination protocol tos hopLimit dfMode options payload receiverLimit initializing =>
      cases options
      rfl
  unfold ipMem at read
  unfold tx.Stack.tx_ip_header
  simp only [LinkEffect.supports_family_eq, bind_ok, unitOptions, read]
  split <;> cases answer with
  | Now hd => exact (blocked hd rfl).elim
  | Later => simp
  | Never why => simp

/-- A ready fast header witnesses both the family check and the IP offer. -/
theorem tx_ip_header_now_inv {s : Stack R MB}
    {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {header : layer.Header (fictionet_interface_packets.Frame U32)}
    (ran : tx.Stack.tx_ip_header s request = ok (.Now header)) :
    Link.supports_family linkMem s.link request.destination = ok true ∧
      (ipLayer R MB).header s.ip request = ok (.Now header, s.ip) := by
  have unitOptions : { request with options := () } = request := by
    cases request with
    | mk source destination protocol tos hopLimit dfMode options payload receiverLimit initializing =>
      cases options
      rfl
  unfold tx.Stack.tx_ip_header at ran
  rw [unitOptions] at ran
  obtain ⟨carried, family, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨answer, offered, ran⟩ := Library.bind_ok_inv ran
  cases carried with
  | false => cases answer <;> simp [bind_ok] at ran
  | true =>
    simp only [↓reduceIte, ok.injEq] at ran
    subst answer
    refine ⟨family, ?_⟩
    change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
      (ipMem R MB) s.ip request = _
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    unfold ipMem
    rw [offered, bind_ok]

/-- With a representable IP header length, the fused and joined conversions
of a Link refusal give the same transport limit. -/
theorem ip_prepared_refusal_eq (ip : _)
    (why : fictionet_interface_datagrams.SendRefusal) (len : Usize) (fits : len.val ≤ U32.max) :
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.forward_prepared_refusal
      (ipMem R MB) ip why len = tx.transport_refusal why len := by
  cases why with
  | Arguments | NoRoute | LocalNetwork | AddressUnreachable6 => rfl
  | TooLarge _ =>
    obtain ⟨len32, lenCall, lenValue⟩ := IpLayerDatagramLength.length_val len
    have lenCast : len32 = UScalar.cast .U32 len := by
      apply UScalar.eq_of_val_eq
      have maxValue : U32.max = 4294967295 := U32.max_eq
      have inRange : len.val < 2 ^ UScalarTy.U32.numBits := by
        simp only [UScalarTy.U32_numBits_eq]
        omega
      rw [lenValue, Nat.min_eq_left (maxValue ▸ fits), UScalar.cast_val_eq,
        Nat.mod_eq_of_lt inRange]
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.forward_prepared_refusal
      tx.transport_refusal
    simp only [lenCall, bind_ok, lift, lenCast]

private theorem bare_link_header (s : Stack R MB) (frame : fictionet_interface_packets.Frame U32)
    (medium : s.link.medium = .Ip)
    (enabled : ¬ LinkEffect.v6DisabledHop s.link frame.next_hop)
    (fits : ¬ frame.bytes > LinkEffect.sendMtu s.link frame.next_hop) :
    linkTakes.LayerInst.header s.link frame = ok (.Now ⟨0#usize, (), 0#usize⟩, s.link) :=
  LinkLayerArp.header_bare_state s.link frame medium _
    (.bare enabled fits medium)

private theorem zero_add_usize (n : Usize) : 0#usize + n = ok n := by
  obtain ⟨sum, added, value⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := 0#usize) (y := n) (by scalar_tac))
  have same : sum = n := by scalar_tac
  simpa only [same] using added

/-- A ready IP header determines the joined header exactly when the bare
link supports the next hop and the packet fits its MTU. -/
theorem bare_network_header (s : Stack R MB)
    (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    (request : fictionet_interface_datagrams.IpSend U32 Unit)
    (header : layer.Header (fictionet_interface_packets.Frame U32))
    (medium : s.link.medium = .Ip)
    (ipHeader : (ipLayer R MB).header s.ip request = ok (.Now header, s.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu s.link header.requested.next_hop) :
    (networkTakes R MB).LayerInst.header ⟨s.link, s.ip, pending⟩ request =
      ok (.Now ⟨header.len, (), header.least⟩, ⟨s.link, s.ip, pending⟩) := by
  change layer.Chain.Insts.Fictionet_coreLayerLayer.header (ipTakes R MB) (ipLayer R MB) linkTakes linkTold (ipLearns R MB)
    ⟨s.link, s.ip, pending⟩ request = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.header layer.header_through
  rw [ipHeader, bind_ok]
  have bare := bare_link_header s header.requested medium enabled fits
  simp only [uncurry_apply_pair]
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem s.link header.requested = _ at bare
  simp only [bare, zero_add_usize, bind_ok, uncurry_apply_pair]
  split
  · simp only [bind_ok, uncurry_apply_pair]
  · rename_i noMin
    have minZero : header.least = 0#usize := by scalar_tac
    simp only [minZero, bind_ok, uncurry_apply_pair]

private theorem whole_slice_from_zero (slice next : Slice U8) (len : next.length = slice.length) :
    ∃ put, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) slice
      { start := 0#usize } = ok (slice, put) ∧ put next = next := by
  let put := fun bytes : Slice U8 => slice.setSlice! 0 bytes.val
  refine ⟨put, ?_, ?_⟩
  · rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst]
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
    rw [ite_eq_left (by simp)]
    have drop : slice.drop 0#usize = slice := by
      apply Slice.ext
      simp [Slice.drop]
    change ok (slice.drop 0#usize, put) = ok (slice, put)
    rw [drop]
  · apply Slice.ext
    change next.val.length = slice.val.length at len
    simp [put, Slice.setSlice!, List.setSlice!, len]

/-- On a bare link, wrapping the joined packet is exactly the IP write,
including the updated IP state and all bytes. -/
theorem bare_network_wrap (s : Stack R MB)
    (pending : layer.Pending (fictionet_interface_packets.Frame U32))
    (request : fictionet_interface_datagrams.IpSend U32 Unit)
    (header : layer.Header (fictionet_interface_packets.Frame U32))
    (packet wire : Slice U8) (ip : _)
    (medium : s.link.medium = .Ip)
    (ipHeader : (ipLayer R MB).header s.ip request = ok (.Now header, s.ip))
    (enabled : ¬ LinkEffect.v6DisabledHop s.link header.requested.next_hop)
    (fits : ¬ header.requested.bytes > LinkEffect.sendMtu s.link header.requested.next_hop)
    (wrapped : (ipLayer R MB).wrap s.ip s.last_now request packet = ok (ip, wire))
    (sameLength : wire.length = packet.length) :
    (networkTakes R MB).LayerInst.wrap ⟨s.link, s.ip, pending⟩ s.last_now request packet =
      ok (⟨s.link, ip, pending⟩, wire) := by
  obtain ⟨put, whole, back⟩ := whole_slice_from_zero packet wire sameLength
  change layer.Chain.Insts.Fictionet_coreLayerLayer.wrap (ipTakes R MB) (ipLayer R MB) linkTakes linkTold (ipLearns R MB)
    ⟨s.link, s.ip, pending⟩ s.last_now request packet = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.wrap layer.wrap_through
  rw [ipHeader, bind_ok]
  have bare := bare_link_header s header.requested medium enabled fits
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header linkMem s.link header.requested = _ at bare
  have linkWrap : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap linkMem s.link
      s.last_now header.requested wire = ok (s.link, wire) := by
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
    simp only [medium, bind_ok, uncurry_apply_pair, ↓reduceIte]
    rw [← medium]
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    (ipMem R MB) s.ip s.last_now request packet = _ at wrapped
  simp only [bare, whole, wrapped, back, linkWrap, bind_ok, uncurry_apply_pair]

#print axioms bare_network_header
#print axioms bare_network_wrap
#print axioms tx_ip_header_now_inv

end StackGlue
