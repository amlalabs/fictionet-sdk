module

public import StackProofs.Effect.Tx.TxIpHeader
public import StackProofs.Effect.Tx.DeferTcpEth
public import FictionetStack.Groups.tx_transport_refusal
public import Library
public import FictionetStack.Groups.tx_Stack_prepare_tcp_eth
import all FictionetStack.Groups.tx_transport_refusal
import all FictionetStack.Groups.tx_Stack_prepare_tcp_eth

@[expose] public section

/-! # `prepare_tcp_eth`: the next TCP datagram over Ethernet -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackEffect.Tx

variable {R MB : Usize} {M Buffer Runs Rows Owed : Type}

/-- What a turn of TCP's does over Ethernet. TCP offers nothing (`idle`), or IP
has a header for the datagram and the link has the next hop's
address: the frame is planned, padded to the least frame (`emit`). The link must first resolve
the next hop (`unresolved`), or it can never carry the datagram (`refused`), and TCP is told.
IP itself must wait for a way to the destination (`later`), or has none (`never`).
The turn passes to UDP when nothing is sent now. -/
inductive PrepareTcpEth (mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed) (s : Stack R MB)
    (host : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed) :
    tx.TcpEthStep → Stack R MB → fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed → Prop
  | idle {host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (none, host')) :
      PrepareTcpEth mem s host .None s host'
  | emit {host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit header mac link} {ahead total : Usize}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : tx.Stack.tx_ip_header s unit.requested = ok (.Now header))
      (hop : fictionet_layer_link.Link.send_to fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link header.requested = ok (.Now mac, link))
      (headers : fictionet_layer_link.HEADER + header.len = ok ahead)
      (size : ahead + unit.len = ok total) :
      PrepareTcpEth mem s host
        (.Emit ⟨ahead, total, if total < fictionet_layer_link.MIN_FRAME then fictionet_layer_link.MIN_FRAME else total,
          mac, unit.requested, header.requested⟩)
        { s with link := link, turn := .First } host'
  | unresolved {host' kept : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit header link s'}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : tx.Stack.tx_ip_header s unit.requested = ok (.Now header))
      (hop : fictionet_layer_link.Link.send_to fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link header.requested = ok (.Later, link))
      (waits : DeferTcpEth mem { s with link := link, turn := .First } host' s.last_now header.requested s' kept) :
      PrepareTcpEth mem s host .Retry s' kept
  | refused {host' told : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit header link why said}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : tx.Stack.tx_ip_header s unit.requested = ok (.Now header))
      (hop : fictionet_layer_link.Link.send_to fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link header.requested = ok (.Never why, link))
      (converted : tx.transport_refusal why header.len = ok said)
      (unsent : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem host' s.last_now said = ok told) :
      PrepareTcpEth mem s host .Retry { s with link := link, turn := .Second } told
  | later {host' kept : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit ip'}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (wait : tx.Stack.tx_ip_header s unit.requested = ok .Later)
      (asked : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip s.last_now unit.requested = ok ip')
      (deferred : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem host' s.last_now = ok kept) :
      PrepareTcpEth mem s host .Retry { s with ip := ip', turn := .Second } kept
  | never {host' told : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit why}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (denied : tx.Stack.tx_ip_header s unit.requested = ok (.Never why))
      (unsent : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem host' s.last_now why = ok told) :
      PrepareTcpEth mem s host .Retry { s with turn := .Second } told

variable {mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed} {s s' : Stack R MB}
  {host host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {step : tx.TcpEthStep}

theorem prepare_tcp_eth_iff :
    tx.Stack.prepare_tcp_eth mem s host = ok (step, s', host') ↔ PrepareTcpEth mem s host step s' host' := by
  unfold tx.Stack.prepare_tcp_eth
  simp only [tx_ip_header_turn]
  constructor
  · intro run
    obtain ⟨⟨offer, next⟩, offered, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases offer with
    | none => cases Library.ok_inj run; exact .idle offered
    | some unit =>
      obtain ⟨answer, header, run⟩ := Library.bind_ok_inv run
      cases answer with
      | Now =>
        obtain ⟨⟨way, link⟩, hop, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        cases way with
        | Now =>
          obtain ⟨_, headers, run⟩ := Library.bind_ok_inv run
          obtain ⟨total, size, run⟩ := Library.bind_ok_inv run
          have planned := PrepareTcpEth.emit offered header hop headers size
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
theorem PrepareTcpEth.of_run (run : tx.Stack.prepare_tcp_eth mem s host = ok (step, s', host')) :
    PrepareTcpEth mem s host step s' host' := prepare_tcp_eth_iff.mp run

/-- Each case is what the call answers. -/
theorem PrepareTcpEth.run (case_ : PrepareTcpEth mem s host step s' host') :
    tx.Stack.prepare_tcp_eth mem s host = ok (step, s', host') := prepare_tcp_eth_iff.mpr case_

/-- With a datagram to send, the call does not read whose turn it is. -/
theorem prepare_tcp_eth_turn (turn : fictionet_core.layer.Turn) {unit}
    (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host')) :
    tx.Stack.prepare_tcp_eth mem { s with turn := turn } host = tx.Stack.prepare_tcp_eth mem s host := by
  unfold tx.Stack.prepare_tcp_eth
  simp only [offered, bind_ok, uncurry_apply_pair]

/-- When the link must first resolve the next hop, the case that ran is that wait. -/
theorem PrepareTcpEth.unresolved_of_run {unit header link} {after : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed}
    (run : tx.Stack.prepare_tcp_eth mem s host = ok (step, s', after))
    (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
    (now : tx.Stack.tx_ip_header s unit.requested = ok (.Now header))
    (hop : fictionet_layer_link.Link.send_to fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      s.link header.requested = ok (.Later, link)) :
    step = .Retry ∧
      DeferTcpEth mem { s with link := link, turn := .First } host' s.last_now header.requested s' after := by
  cases PrepareTcpEth.of_run run with
  | idle offered' => cases Library.ok_inj (offered.symm.trans offered')
  | emit offered' now' hop' | refused offered' now' hop' =>
    cases Library.ok_inj (offered.symm.trans offered'); cases Library.ok_inj (now.symm.trans now'); cases Library.ok_inj (hop.symm.trans hop')
  | unresolved offered' now' hop' waits =>
    cases Library.ok_inj (offered.symm.trans offered'); cases Library.ok_inj (now.symm.trans now'); cases Library.ok_inj (hop.symm.trans hop')
    exact ⟨rfl, waits⟩
  | later offered' now' | never offered' now' =>
    cases Library.ok_inj (offered.symm.trans offered'); cases Library.ok_inj (now.symm.trans now')

/-- The call reads the link only through the calls below, and carries the generation along:
a change of them that those calls carry goes through the call. -/
theorem prepare_tcp_eth_link (change : _ → _) (gen)
    (same : ∀ request, tx.Stack.tx_ip_header { s with link := change s.link, config_gen := gen } request =
      tx.Stack.tx_ip_header s request)
    (hop : ∀ request, fictionet_layer_link.Link.send_to fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        (change s.link) request =
      (fictionet_layer_link.Link.send_to fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link request >>= fun r => ok (r.1, change r.2)))
    (waits : ∀ link host request,
      tx.Stack.defer_tcp_eth mem { s with link := change link, config_gen := gen, turn := .First } host s.last_now request =
        (tx.Stack.defer_tcp_eth mem { s with link := link, turn := .First } host s.last_now request >>= fun r =>
          ok ({ r.1 with link := change r.1.link, config_gen := gen }, r.2))) :
    tx.Stack.prepare_tcp_eth mem { s with link := change s.link, config_gen := gen } host =
      (tx.Stack.prepare_tcp_eth mem s host >>= fun r =>
        ok (r.1, { r.2.1 with link := change r.2.1.link, config_gen := gen }, r.2.2)) := by
  have header := fun request => (tx_ip_header_turn _ .First request).trans (same request)
  unfold tx.Stack.prepare_tcp_eth
  simp only [tx_ip_header_turn] at header ⊢
  simp only [header, bind_tc_eq, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun ⟨offer, next⟩ => ?_)
  cases offer with
  | none => simp only [uncurry_apply_pair, bind_ok]
  | some unit =>
    simp only [uncurry_apply_pair, Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun answer => ?_)
    cases answer with
    | Later | Never => simp only [Std.bind_assoc, bind_ok]
    | Now =>
      simp only [hop, bind_tc_eq, Std.bind_assoc, bind_ok]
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
