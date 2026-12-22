module

public import StackProofs.Effect.Tx.DeferUdpEth
public import FictionetStack.Groups.tx_UdpEthStep
public import Library
public import FictionetStack.Groups.tx_Stack_prepare_udp_eth
import all FictionetStack.Groups.tx_UdpEthStep
import all FictionetStack.Groups.tx_Stack_prepare_udp_eth

@[expose] public section

/-! # `prepare_udp_eth`: the next UDP datagram over Ethernet -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize} {M Meta Payload Rows Addresses : Type}

/-- What a turn of UDP's does over Ethernet. UDP offers nothing (`idle`), or IP
has a header for the datagram and the link has the next hop's
address: the frame is planned, padded to the least frame (`emit`). The link must first resolve
the next hop (`unresolved`), or it can never carry the datagram (`refused`), and UDP is told.
IP itself must wait for a way to the destination (`later`), or has none (`never`).
The turn passes to TCP when nothing is sent now. -/
inductive PrepareUdpEth (mem : fictionet_layer_udp.memory.Memory M Meta Payload Rows Addresses) (s : Stack R MB)
    (host : fictionet_layer_udp.Udp M Meta Payload Rows Addresses) :
    tx.UdpEthStep → Stack R MB → fictionet_layer_udp.Udp M Meta Payload Rows Addresses → Prop
  | idle {host' : fictionet_layer_udp.Udp M Meta Payload Rows Addresses}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (none, host')) :
      PrepareUdpEth mem s host .None s host'
  | emit {host' : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit header ip mac link} {ahead total : Usize}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip unit.requested = ok (.Now header, ip))
      (hop : fictionet_layer_link.Link.send_to fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link header.requested = ok (.Now mac, link))
      (headers : fictionet_layer_link.HEADER + header.len = ok ahead)
      (size : ahead + unit.len = ok total) :
      PrepareUdpEth mem s host
        (.Emit ⟨ahead, total, if total < fictionet_layer_link.MIN_FRAME then fictionet_layer_link.MIN_FRAME else total,
          mac, unit.requested, header.requested⟩)
        { s with link := link, ip := ip, turn := .Second } host'
  | unresolved {host' kept : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit header ip link s'}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip unit.requested = ok (.Now header, ip))
      (hop : fictionet_layer_link.Link.send_to fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link header.requested = ok (.Later, link))
      (waits : DeferUdpEth mem { s with link := link, ip := ip, turn := .Second } host' s.last_now header.requested s' kept) :
      PrepareUdpEth mem s host .Retry s' kept
  | refused {host' told : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit header ip link why said}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip unit.requested = ok (.Now header, ip))
      (hop : fictionet_layer_link.Link.send_to fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link header.requested = ok (.Never why, link))
      (converted : tx.transport_refusal why header.len = ok said)
      (unsent : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem host' s.last_now said = ok told) :
      PrepareUdpEth mem s host .Retry { s with link := link, ip := ip, turn := .First } told
  | later {host' kept : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit ip ip'}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (wait : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip unit.requested = ok (.Later, ip))
      (asked : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        ip s.last_now unit.requested = ok ip')
      (deferred : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem host' s.last_now = ok kept) :
      PrepareUdpEth mem s host .Retry { s with ip := ip', turn := .First } kept
  | never {host' told : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit ip why}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (denied : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip unit.requested = ok (.Never why, ip))
      (unsent : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem host' s.last_now why = ok told) :
      PrepareUdpEth mem s host .Retry { s with ip := ip, turn := .First } told

variable {mem : fictionet_layer_udp.memory.Memory M Meta Payload Rows Addresses} {s s' : Stack R MB}
  {host host' : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {step : tx.UdpEthStep}

theorem prepare_udp_eth_iff :
    tx.Stack.prepare_udp_eth mem s host = ok (step, s', host') ↔ PrepareUdpEth mem s host step s' host' := by
  unfold tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit
  constructor
  · intro run
    obtain ⟨⟨offer, next⟩, offered, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases offer with
    | none => cases Library.ok_inj run; exact .idle offered
    | some unit =>
      obtain ⟨⟨answer, ip⟩, header, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases answer with
      | Now =>
        obtain ⟨⟨way, link⟩, hop, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        cases way with
        | Now =>
          obtain ⟨_, headers, run⟩ := Library.bind_ok_inv run
          obtain ⟨total, size, run⟩ := Library.bind_ok_inv run
          have planned := PrepareUdpEth.emit offered header hop headers size
          split at run <;> rename_i short <;> cases Library.ok_inj run
          · rw [ite_eq_left short] at planned; exact planned
          · rw [ite_eq_right short] at planned; exact planned
        | Later =>
          obtain ⟨⟨_, _⟩, waits, run⟩ := Library.bind_ok_inv run
          cases Library.ok_inj run; exact .unresolved offered header hop (.of_run waits)
        | Never =>
          obtain ⟨_, converted, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, unsent, run⟩ := Library.bind_ok_inv run
          cases Library.ok_inj run; exact .refused offered header hop converted unsent
      | Later =>
        obtain ⟨_, asked, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, deferred, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; exact .later offered header asked deferred
      | Never =>
        obtain ⟨_, unsent, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; exact .never offered header unsent
  · rintro (offered | ⟨offered, now, hop, headers, size⟩ | ⟨offered, now, hop, waits⟩ |
      ⟨offered, now, hop, converted, unsent⟩ | ⟨offered, wait, asked, deferred⟩ | ⟨offered, denied, unsent⟩)
    · simp only [offered, bind_ok, uncurry_apply_pair]
    · simp only [offered, now, hop, headers, size, bind_ok, uncurry_apply_pair]; split <;> rfl
    · simp only [offered, now, hop, waits.run, bind_ok, uncurry_apply_pair]
    · simp only [offered, now, hop, converted, unsent, bind_ok, uncurry_apply_pair]
    · simp only [offered, wait, asked, deferred, bind_ok, uncurry_apply_pair]
    · simp only [offered, denied, unsent, bind_ok, uncurry_apply_pair]

/-- The case that ran. -/
theorem PrepareUdpEth.of_run (run : tx.Stack.prepare_udp_eth mem s host = ok (step, s', host')) :
    PrepareUdpEth mem s host step s' host' := prepare_udp_eth_iff.mp run

/-- Each case is what the call answers. -/
theorem PrepareUdpEth.run (case_ : PrepareUdpEth mem s host step s' host') :
    tx.Stack.prepare_udp_eth mem s host = ok (step, s', host') := prepare_udp_eth_iff.mpr case_

/-- The call reads the link only through the calls below, and carries the generation along:
a change of them that those calls carry goes through the call. -/
theorem prepare_udp_eth_link (change : _ → _) (gen)
    (hop : ∀ request, fictionet_layer_link.Link.send_to fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        (change s.link) request =
      (fictionet_layer_link.Link.send_to fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link request >>= fun r => ok (r.1, change r.2)))
    (waits : ∀ link (ip : type_of% s.ip) host request,
      tx.Stack.prepare_udp_unresolved_eth mem
          { s with link := change link, config_gen := gen, ip := ip, turn := .Second } host s.last_now request =
        (tx.Stack.prepare_udp_unresolved_eth mem { s with link := link, ip := ip, turn := .Second } host s.last_now
          request >>= fun r => ok ({ r.1 with link := change r.1.link, config_gen := gen }, r.2))) :
    tx.Stack.prepare_udp_eth mem { s with link := change s.link, config_gen := gen } host =
      (tx.Stack.prepare_udp_eth mem s host >>= fun r =>
        ok (r.1, { r.2.1 with link := change r.2.1.link, config_gen := gen }, r.2.2)) := by
  unfold tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit
  simp only [bind_tc_eq, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun ⟨offer, next⟩ => ?_)
  cases offer with
  | none => simp only [uncurry_apply_pair, bind_ok]
  | some unit =>
    simp only [uncurry_apply_pair, Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun ⟨answer, ip⟩ => ?_)
    cases answer with
    | Later | Never => simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok]
    | Now =>
      simp only [uncurry_apply_pair, hop, bind_tc_eq, Std.bind_assoc, bind_ok]
      refine congrArg (Std.bind _) (funext fun ⟨way, link⟩ => ?_)
      cases way with
      | Now =>
        simp only [uncurry_apply_pair, Std.bind_assoc]
        refine congrArg (Std.bind _) (funext fun _ => congrArg (Std.bind _) (funext fun _ => ?_))
        split <;> simp only [bind_ok]
      | Later =>
        simp only [uncurry_apply_pair, waits, bind_tc_eq, Std.bind_assoc, bind_ok]
        refine congrArg (Std.bind _) (funext fun ⟨_, _⟩ => ?_)
        simp only [uncurry_apply_pair, bind_ok]
      | Never => simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok]

end StackEffect.Tx
