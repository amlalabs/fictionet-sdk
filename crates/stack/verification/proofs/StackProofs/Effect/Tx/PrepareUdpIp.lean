import StackProofs.Effect.Tx.TxIpHeader
import FictionetStack.Groups.tx_UdpIpStep
import Library
import StackProofs.Acceptance.OnMemory

/-! # `prepare_udp_ip`: the next UDP datagram over bare IP -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {R MB : Usize} {M Meta Payload Rows Addresses : Type}

/-- What a turn of UDP's does over bare IP. UDP offers nothing (`idle`), or IP has a header
for the datagram and it can be sent (`emit`), or IP must wait for a way to the
destination: it is asked for one and UDP keeps the datagram (`later`), or the
datagram can never leave and UDP is told why (`never`). The turn passes to TCP
when nothing is sent now. -/
inductive PrepareUdpIp (mem : fictionet_layer_udp.memory.Memory M Meta Payload Rows Addresses) (s : stackOn! lm R MB)
    (host : fictionet_layer_udp.Udp M Meta Payload Rows Addresses) :
    tx.UdpIpStep → stackOn! lm R MB → fictionet_layer_udp.Udp M Meta Payload Rows Addresses → Prop
  | idle {host' : fictionet_layer_udp.Udp M Meta Payload Rows Addresses}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (none, host')) :
      PrepareUdpIp mem s host .None s host'
  | emit {host' : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit header} {total : Usize}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : tx.Stack.tx_ip_header lm.mem s unit.requested = ok (.Now header))
      (size : header.len + unit.len = ok total) :
      PrepareUdpIp mem s host (.Emit ⟨header.len, total, unit.requested⟩) { s with turn := .Second } host'
  | later {host' kept : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit ip}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (wait : tx.Stack.tx_ip_header lm.mem s unit.requested = ok .Later)
      (asked : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage16ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
        s.ip s.last_now unit.requested = ok ip)
      (deferred : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem host' s.last_now = ok kept) :
      PrepareUdpIp mem s host .Retry { s with ip := ip, turn := .First } kept
  | never {host' told : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit why}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (refused : tx.Stack.tx_ip_header lm.mem s unit.requested = ok (.Never why))
      (unsent : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem host' s.last_now why = ok told) :
      PrepareUdpIp mem s host .Retry { s with turn := .First } told

variable {mem : fictionet_layer_udp.memory.Memory M Meta Payload Rows Addresses} {s s' : stackOn! lm R MB}
  {host host' : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {step : tx.UdpIpStep}

theorem prepare_udp_ip_iff :
    tx.Stack.prepare_udp_ip lm.mem mem s host = ok (step, s', host') ↔ PrepareUdpIp mem s host step s' host' := by
  unfold tx.Stack.prepare_udp_ip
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
        obtain ⟨_, size, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; exact .emit offered header size
      | Later =>
        obtain ⟨_, asked, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, deferred, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; exact .later offered header asked deferred
      | Never =>
        obtain ⟨_, unsent, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run; exact .never offered header unsent
  · rintro (offered | ⟨offered, now, size⟩ | ⟨offered, wait, asked, deferred⟩ | ⟨offered, refused, unsent⟩)
    · simp only [offered, bind_ok, uncurry_apply_pair]
    · simp only [offered, now, size, bind_ok, uncurry_apply_pair]
    · simp only [offered, wait, asked, deferred, bind_ok, uncurry_apply_pair]
    · simp only [offered, refused, unsent, bind_ok, uncurry_apply_pair]

/-- The case that ran. -/
theorem PrepareUdpIp.of_run (run : tx.Stack.prepare_udp_ip lm.mem mem s host = ok (step, s', host')) :
    PrepareUdpIp mem s host step s' host' := prepare_udp_ip_iff.mp run

/-- Each case is what the call answers. -/
theorem PrepareUdpIp.run (case_ : PrepareUdpIp mem s host step s' host') :
    tx.Stack.prepare_udp_ip lm.mem mem s host = ok (step, s', host') := prepare_udp_ip_iff.mpr case_

/-- The call reads the link only for the header, and returns it and the generation as they were:
a change of them that the header does not see goes through the call. -/
theorem prepare_udp_ip_link (change : _ → _) (gen)
    (same : ∀ request, tx.Stack.tx_ip_header lm.mem { s with link := change s.link, config_gen := gen } request =
      tx.Stack.tx_ip_header lm.mem s request) :
    tx.Stack.prepare_udp_ip lm.mem mem { s with link := change s.link, config_gen := gen } host =
      (tx.Stack.prepare_udp_ip lm.mem mem s host >>= fun r =>
        ok (r.1, { r.2.1 with link := change r.2.1.link, config_gen := gen }, r.2.2)) := by
  have header := fun request => (tx_ip_header_turn _ .Second request).trans (same request)
  unfold tx.Stack.prepare_udp_ip
  simp only [tx_ip_header_turn] at header ⊢
  simp only [header, bind_tc_eq, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun ⟨offer, next⟩ => ?_)
  cases offer with
  | none => simp only [uncurry_apply_pair, bind_ok]
  | some unit =>
    simp only [uncurry_apply_pair, Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun answer => ?_)
    cases answer <;> simp only [Std.bind_assoc, bind_ok]

end StackEffect.Tx
