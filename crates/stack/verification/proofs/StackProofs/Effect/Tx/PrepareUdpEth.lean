import FictionetStack.Groups.tx_Stack_prepare_udp_eth
import FictionetStack.Groups.tx_UdpEthStep
import FictionetStack.Groups.tx_plan_ip
import IpLayer.Top.HeaderReady
import Library
import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Tx.DeferUdpEth
import StackProofs.Effect.Tx.PrepareInside
import StackProofs.Effect.Tx.TxIpHeader

/-! # `prepare_udp_eth`: the next UDP datagram over Ethernet -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {im : IpMemory} {M Meta Payload Rows Addresses : Type}

/-- What a turn of UDP's does over Ethernet. UDP offers nothing (`idle`), or IP
has a header for the datagram and the link has the next hop's
address: the frame is planned, padded to the least frame (`emit`). The link must first resolve
the next hop (`unresolved`), or it can never carry the datagram (`refused`), and UDP is told.
IP itself must wait for a way to the destination (`later`), or has none (`never`).
The turn passes to TCP when nothing is sent now.
A datagram to an address of this host stays inside (`inside`), with a header of its own. -/
inductive PrepareUdpEth (mem : fictionet_layer_udp.memory.Memory M Meta Payload Rows Addresses) (s : stackOn! lm im)
    (host : fictionet_layer_udp.Udp M Meta Payload Rows Addresses) :
    tx.UdpEthStep → stackOn! lm im → fictionet_layer_udp.Udp M Meta Payload Rows Addresses → Prop
  | idle {host' : fictionet_layer_udp.Udp M Meta Payload Rows Addresses}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (none, host')) :
      PrepareUdpEth mem s host .None s host'
  | emit {host' : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit header ip mac link} {ahead total : Usize}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header (im.mem)
        s.ip unit.requested = ok (.Now header, ip))
      (hop : fictionet_layer_link.Link.send_to lm.mem
        s.link header.requested = ok (.Now mac, link))
      (headers : fictionet_layer_link.HEADER + header.len = ok ahead)
      (size : ahead + unit.len = ok total)
      (away : tx.Stack.turns_back lm.mem im.mem s unit.requested.destination = ok false) :
      PrepareUdpEth mem s host
        (.Emit ⟨ahead, total, if total < fictionet_layer_link.MIN_FRAME then fictionet_layer_link.MIN_FRAME else total,
          mac, unit.requested, header.requested⟩)
        { s with link := link, ip := ip, turn := .Second } host'
  | unresolved {host' kept : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit header ip link s'}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header (im.mem)
        s.ip unit.requested = ok (.Now header, ip))
      (hop : fictionet_layer_link.Link.send_to lm.mem
        s.link header.requested = ok (.Later, link))
      (waits : DeferUdpEth mem { s with link := link, ip := ip, turn := .Second } host' s.last_now header.requested s' kept)
      (away : tx.Stack.turns_back lm.mem im.mem s unit.requested.destination = ok false) :
      PrepareUdpEth mem s host .Retry s' kept
  | refused {host' told : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit header ip link why said}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header (im.mem)
        s.ip unit.requested = ok (.Now header, ip))
      (hop : fictionet_layer_link.Link.send_to lm.mem
        s.link header.requested = ok (.Never why, link))
      (converted : tx.transport_refusal why header.len = ok said)
      (unsent : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem host' s.last_now
          said = ok told)
      (away : tx.Stack.turns_back lm.mem im.mem s unit.requested.destination = ok false) :
      PrepareUdpEth mem s host .Retry { s with link := link, ip := ip, turn := .First } told
  | inside {host' : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit header} {total : Usize}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (found : HeaderFound s unit.requested
        (fictionet_layer_ip.Host.header_for (im.mem)
        s.ip.host unit.requested) true (.Now header))
      (size : header.len + unit.len = ok total) :
      PrepareUdpEth mem s host (.Local ⟨header.len, total, unit.requested⟩) { s with turn := .Second } host'
  | later {host' kept : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit ip' home}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now =
          ok (some unit, host'))
      (wait : HeaderFound s unit.requested
        (fictionet_layer_ip.Host.header_for im.mem
        s.ip.host unit.requested) home .Later)
      (asked : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want (im.mem)
        s.ip s.last_now unit.requested = ok ip')
      (deferred : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem host' s.last_now = ok kept) :
      PrepareUdpEth mem s host .Retry { s with ip := ip', turn := .First } kept
  | never {host' told : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {unit why home}
      (offered : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (denied : HeaderFound s unit.requested
        (fictionet_layer_ip.Host.header_for (im.mem)
        s.ip.host unit.requested) home (.Never why))
      (unsent : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem host' s.last_now why = ok told) :
      PrepareUdpEth mem s host .Retry { s with turn := .First } told

variable {mem : fictionet_layer_udp.memory.Memory M Meta Payload Rows Addresses} {s s' : stackOn! lm im}
  {host host' : fictionet_layer_udp.Udp M Meta Payload Rows Addresses} {step : tx.UdpEthStep}

theorem prepare_udp_eth_iff :
    tx.Stack.prepare_udp_eth lm.mem im.mem mem s host = ok (step, s', host') ↔ PrepareUdpEth mem s host step s' host' := by
  unfold tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit
  simp only [IpLayerTop.header_run, turns_back_turn, request_options, uncurry_apply_pair,
    Std.bind_assoc, bind_ok]
  constructor
  · intro run
    obtain ⟨⟨offer, next⟩, offered, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases offer with
    | none => cases Library.ok_inj run; exact .idle offered
    | some unit =>
      obtain ⟨home, turned, run⟩ := Library.bind_ok_inv run
      cases home with
      | true =>
        obtain ⟨⟨_, _, _⟩, inside, run⟩ := Library.bind_ok_inv run
        rcases prepare_inside_udp_iff.mp inside with ⟨header, size⟩ | ⟨header, asked, deferred⟩ | ⟨header, unsent⟩ <;>
          cases Library.ok_inj run
        · exact .inside offered (.stays header turned) size
        · exact .later offered (.stays header turned) asked deferred
        · exact .never offered (.stays header turned) unsent
      | false =>
        obtain ⟨answer, header, run⟩ := Library.bind_ok_inv run
        cases answer with
        | Now =>
          have now := (IpLayerTop.header_ready (ip := s.ip)).mpr ⟨header, rfl⟩
          obtain ⟨⟨way, link⟩, hop, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          cases way with
          | Now =>
            obtain ⟨_, headers, run⟩ := Library.bind_ok_inv run
            obtain ⟨total, size, run⟩ := Library.bind_ok_inv run
            have planned := PrepareUdpEth.emit offered now hop headers size turned
            split at run <;> rename_i short <;> cases Library.ok_inj run
            · rw [ite_eq_left short] at planned; exact planned
            · rw [ite_eq_right short] at planned; exact planned
          | Later =>
            obtain ⟨⟨_, _⟩, waits, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run; exact .unresolved offered now hop (.of_run waits) turned
          | Never =>
            obtain ⟨_, converted, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, unsent, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run; exact .refused offered now hop converted unsent turned
        | Later =>
          obtain ⟨_, asked, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, deferred, run⟩ := Library.bind_ok_inv run
          cases Library.ok_inj run; exact .later offered (.leaves header turned) asked deferred
        | Never =>
          obtain ⟨_, unsent, run⟩ := Library.bind_ok_inv run
          cases Library.ok_inj run; exact .never offered (.leaves header turned) unsent
  · rintro (offered | ⟨offered, now, hop, headers, size, away⟩ | ⟨offered, now, hop, waits, away⟩ |
      ⟨offered, now, hop, converted, unsent, away⟩ | ⟨offered, found, size⟩ |
      ⟨offered, wait, asked, deferred⟩ | ⟨offered, denied, unsent⟩)
    · simp only [offered, bind_ok, uncurry_apply_pair]
    · obtain ⟨answers, rfl⟩ := IpLayerTop.header_ready.mp now
      simp only [offered, away, answers, hop, headers, size,
        Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]; split <;> rfl
    · obtain ⟨answers, rfl⟩ := IpLayerTop.header_ready.mp now
      simp only [offered, away, answers, hop, waits.run,
        Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    · obtain ⟨answers, rfl⟩ := IpLayerTop.header_ready.mp now
      simp only [offered, away, answers, hop, converted, unsent,
        Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    · cases found with
      | stays header home =>
        simp only [offered, home, ↓reduceIte, bind_ok, uncurry_apply_pair]
        rw [(prepare_inside_udp_iff (s := { s with turn := .Second })).mpr (.now header size)]; simp only [bind_ok, uncurry_apply_pair]
    · cases wait with
      | leaves header away =>
        simp only [offered, away, header, asked, deferred, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
      | stays header home =>
        simp only [offered, home, ↓reduceIte, bind_ok, uncurry_apply_pair]
        rw [(prepare_inside_udp_iff (s := { s with turn := .Second })).mpr (.later header asked deferred)]; simp only [bind_ok, uncurry_apply_pair]
    · cases denied with
      | leaves header away =>
        simp only [offered, away, header, unsent, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
      | stays header home =>
        simp only [offered, home, ↓reduceIte, bind_ok, uncurry_apply_pair]
        rw [(prepare_inside_udp_iff (s := { s with turn := .Second })).mpr (.never header unsent)]; simp only [bind_ok, uncurry_apply_pair]

/-- The case that ran. -/
theorem PrepareUdpEth.of_run (run : tx.Stack.prepare_udp_eth lm.mem im.mem mem s host = ok (step, s', host')) :
    PrepareUdpEth mem s host step s' host' := prepare_udp_eth_iff.mp run

/-- Each case is what the call answers. -/
theorem PrepareUdpEth.run (case_ : PrepareUdpEth mem s host step s' host') :
    tx.Stack.prepare_udp_eth lm.mem im.mem mem s host = ok (step, s', host') := prepare_udp_eth_iff.mpr case_

/-- The call reads the link only through the calls below, and carries the generation along:
a change of them that those calls carry goes through the call. -/
theorem prepare_udp_eth_link (change : _ → _) (gen) (medium : (change s.link).medium = s.link.medium)
    (hop : ∀ request, fictionet_layer_link.Link.send_to lm.mem
        (change s.link) request =
      (fictionet_layer_link.Link.send_to lm.mem
        s.link request >>= fun r => ok (r.1, change r.2)))
    (waits : ∀ link (ip : type_of% s.ip) host request,
      tx.Stack.prepare_udp_unresolved_eth lm.mem im.mem mem
          { s with link := change link, config_gen := gen, ip := ip, turn := .Second } host s.last_now request =
        (tx.Stack.prepare_udp_unresolved_eth lm.mem im.mem mem { s with link := link, ip := ip, turn := .Second } host s.last_now
          request >>= fun r => ok ({ r.1 with link := change r.1.link, config_gen := gen }, r.2))) :
    tx.Stack.prepare_udp_eth lm.mem im.mem mem { s with link := change s.link, config_gen := gen } host =
      (tx.Stack.prepare_udp_eth lm.mem im.mem mem s host >>= fun r =>
        ok (r.1, { r.2.1 with link := change r.2.1.link, config_gen := gen }, r.2.2)) := by
  have turned := turns_back_reads (s := s)
    (t := { s with link := change s.link, config_gen := gen, turn := .Second }) rfl medium
  unfold tx.Stack.prepare_udp_eth tx.Stack.prepare_udp_eth_unit
  simp only [IpLayerTop.header_run, turns_back_turn, request_options, bind_tc_eq, uncurry_apply_pair,
    Std.bind_assoc, bind_ok]
  simp only [turned]
  refine congrArg (Std.bind _) (funext fun ⟨offer, next⟩ => ?_)
  cases offer with
  | none => simp only [uncurry_apply_pair, bind_ok]
  | some unit =>
    simp only [uncurry_apply_pair, Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun home => ?_)
    cases home with
    | true =>
      refine (congrArg (Std.bind · _) (prepare_inside_udp_link (s := { s with turn := .Second }) change gen)).trans ?_
      simp only [↓reduceIte, bind_tc_eq, Std.bind_assoc]
      refine congrArg (Std.bind _) (funext fun ⟨plan, _, _⟩ => ?_)
      cases plan <;> simp only [uncurry_apply_pair, bind_ok]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
      refine congrArg (Std.bind _) (funext fun answer => ?_)
      cases answer with
      | Later | Never => simp only [Std.bind_assoc, bind_ok]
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
