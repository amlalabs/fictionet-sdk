import FictionetStack.Groups.tx_Stack_prepare_tcp_eth
import FictionetStack.Groups.tx_plan_ip
import FictionetStack.Groups.tx_transport_refusal
import Library
import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Tx.DeferTcpEth
import StackProofs.Effect.Tx.PrepareInside
import StackProofs.Effect.Tx.TxIpHeader

/-! # `prepare_tcp_eth`: the next TCP datagram over Ethernet -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {im : IpMemory} {M Buffer Runs Rows Owed : Type}

/-- What a turn of TCP's does over Ethernet. TCP offers nothing (`idle`), or IP
has a header for the datagram and the link has the next hop's
address: the frame is planned, padded to the least frame (`emit`). The link must first resolve
the next hop (`unresolved`), or it can never carry the datagram (`refused`), and TCP is told.
IP itself must wait for a way to the destination (`later`), or has none (`never`).
The turn passes to UDP when nothing is sent now.
A datagram to an address of this host stays inside (`inside`), with a header of its own. -/
inductive PrepareTcpEth (mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed) (s : stackOn! lm im)
    (host : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed) :
    tx.TcpEthStep → stackOn! lm im → fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed → Prop
  | idle {host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (none, host')) :
      PrepareTcpEth mem s host .None s host'
  | emit {host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit header mac link} {ahead total : Usize}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : tx.Stack.tx_ip_header lm.mem im.mem s unit.requested = ok (.Now header))
      (hop : fictionet_layer_link.Link.send_to lm.mem
        s.link header.requested = ok (.Now mac, link))
      (headers : fictionet_layer_link.HEADER + header.len = ok ahead)
      (size : ahead + unit.len = ok total)
      (away : tx.Stack.turns_back lm.mem im.mem s unit.requested.destination = ok false) :
      PrepareTcpEth mem s host
        (.Emit ⟨ahead, total, if total < fictionet_layer_link.MIN_FRAME then fictionet_layer_link.MIN_FRAME else total,
          mac, unit.requested, header.requested⟩)
        { s with link := link, turn := .First } host'
  | unresolved {host' kept : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit header link s'}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : tx.Stack.tx_ip_header lm.mem im.mem s unit.requested = ok (.Now header))
      (hop : fictionet_layer_link.Link.send_to lm.mem
        s.link header.requested = ok (.Later, link))
      (waits : DeferTcpEth mem { s with link := link, turn := .First } host' s.last_now header.requested s' kept)
      (away : tx.Stack.turns_back lm.mem im.mem s unit.requested.destination = ok false) :
      PrepareTcpEth mem s host .Retry s' kept
  | refused {host' told : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit header link why said}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : tx.Stack.tx_ip_header lm.mem im.mem s unit.requested = ok (.Now header))
      (hop : fictionet_layer_link.Link.send_to lm.mem
        s.link header.requested = ok (.Never why, link))
      (converted : tx.transport_refusal why header.len = ok said)
      (unsent : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem host' s.last_now
          said = ok told)
      (away : tx.Stack.turns_back lm.mem im.mem s unit.requested.destination = ok false) :
      PrepareTcpEth mem s host .Retry { s with link := link, turn := .Second } told
  | inside {host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit header} {total : Usize}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now =
          ok (some unit, host'))
      (found : HeaderFound s unit.requested
        (tx.Stack.tx_ip_header lm.mem im.mem s unit.requested) true (.Now header))
      (size : header.len + unit.len = ok total) :
      PrepareTcpEth mem s host (.Local ⟨header.len, total, unit.requested⟩) { s with turn := .First } host'
  | later {host' kept : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit ip' home}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (wait : HeaderFound s unit.requested
        (tx.Stack.tx_ip_header lm.mem im.mem s unit.requested) home .Later)
      (asked : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want (im.mem)
        s.ip s.last_now unit.requested = ok ip')
      (deferred : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem host' s.last_now = ok kept) :
      PrepareTcpEth mem s host .Retry { s with ip := ip', turn := .Second } kept
  | never {host' told : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit why home}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (denied : HeaderFound s unit.requested
        (tx.Stack.tx_ip_header lm.mem im.mem s unit.requested) home (.Never why))
      (unsent : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem host' s.last_now why = ok told) :
      PrepareTcpEth mem s host .Retry { s with turn := .Second } told

variable {mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed} {s s' : stackOn! lm im}
  {host host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {step : tx.TcpEthStep}

theorem prepare_tcp_eth_iff :
    tx.Stack.prepare_tcp_eth lm.mem im.mem mem s host = ok (step, s', host') ↔ PrepareTcpEth mem s host step s' host' := by
  unfold tx.Stack.prepare_tcp_eth
  simp only [tx_ip_header_turn, turns_back_turn, request_options]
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
        rcases prepare_inside_tcp_iff.mp inside with ⟨header, size⟩ | ⟨header, asked, deferred⟩ | ⟨header, unsent⟩ <;>
          cases Library.ok_inj run
        · exact .inside offered (.stays header turned) size
        · exact .later offered (.stays header turned) asked deferred
        · exact .never offered (.stays header turned) unsent
      | false =>
        obtain ⟨answer, header, run⟩ := Library.bind_ok_inv run
        cases answer with
        | Now =>
          obtain ⟨⟨way, link⟩, hop, run⟩ := Library.bind_ok_inv run
          simp only [uncurry_apply_pair] at run
          cases way with
          | Now =>
            obtain ⟨_, headers, run⟩ := Library.bind_ok_inv run
            obtain ⟨total, size, run⟩ := Library.bind_ok_inv run
            have planned := PrepareTcpEth.emit offered header hop headers size turned
            split at run <;> rename_i short <;> cases Library.ok_inj run
            · rw [ite_eq_left short] at planned; exact planned
            · rw [ite_eq_right short] at planned; exact planned
          | Later =>
            obtain ⟨⟨_, _⟩, waits, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run; exact .unresolved offered header hop (.of_run waits) turned
          | Never =>
            obtain ⟨_, converted, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, unsent, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run; exact .refused offered header hop converted unsent turned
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
    · simp only [offered, away, now, hop, headers, size,
        Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]; split <;> rfl
    · simp only [offered, away, now, hop, waits.run,
        Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    · simp only [offered, away, now, hop, converted, unsent,
        Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    · cases found with
      | stays header home =>
        simp only [offered, home, ↓reduceIte, bind_ok, uncurry_apply_pair]
        rw [(prepare_inside_tcp_iff (s := { s with turn := .First })).mpr (.now header size)]; simp only [bind_ok, uncurry_apply_pair]
    · cases wait with
      | leaves header away =>
        simp only [offered, away, header, asked, deferred, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
      | stays header home =>
        simp only [offered, home, ↓reduceIte, bind_ok, uncurry_apply_pair]
        rw [(prepare_inside_tcp_iff (s := { s with turn := .First })).mpr (.later header asked deferred)]; simp only [bind_ok, uncurry_apply_pair]
    · cases denied with
      | leaves header away =>
        simp only [offered, away, header, unsent, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
      | stays header home =>
        simp only [offered, home, ↓reduceIte, bind_ok, uncurry_apply_pair]
        rw [(prepare_inside_tcp_iff (s := { s with turn := .First })).mpr (.never header unsent)]; simp only [bind_ok, uncurry_apply_pair]

/-- The case that ran. -/
theorem PrepareTcpEth.of_run (run : tx.Stack.prepare_tcp_eth lm.mem im.mem mem s host = ok (step, s', host')) :
    PrepareTcpEth mem s host step s' host' := prepare_tcp_eth_iff.mp run

/-- Each case is what the call answers. -/
theorem PrepareTcpEth.run (case_ : PrepareTcpEth mem s host step s' host') :
    tx.Stack.prepare_tcp_eth lm.mem im.mem mem s host = ok (step, s', host') := prepare_tcp_eth_iff.mpr case_

/-- With a datagram to send, the call does not read whose turn it is. -/
theorem prepare_tcp_eth_turn (turn : fictionet_core.layer.Turn) {unit}
    (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host')) :
    tx.Stack.prepare_tcp_eth lm.mem im.mem mem { s with turn := turn } host = tx.Stack.prepare_tcp_eth lm.mem im.mem mem s host := by
  unfold tx.Stack.prepare_tcp_eth
  simp only [offered, bind_ok, uncurry_apply_pair]

/-- When the link must first resolve the next hop, the case that ran is that wait. -/
theorem PrepareTcpEth.unresolved_of_run {unit header link} {after : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed}
    (run : tx.Stack.prepare_tcp_eth lm.mem im.mem mem s host = ok (step, s', after))
    (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
    (now : tx.Stack.tx_ip_header lm.mem im.mem s unit.requested = ok (.Now header))
    (hop : fictionet_layer_link.Link.send_to lm.mem
      s.link header.requested = ok (.Later, link))
    (away : tx.Stack.turns_back lm.mem im.mem s unit.requested.destination = ok false) :
    step = .Retry ∧
      DeferTcpEth mem { s with link := link, turn := .First } host' s.last_now header.requested s' after := by
  cases PrepareTcpEth.of_run run with
  | idle offered' => cases Library.ok_inj (offered.symm.trans offered')
  | emit offered' now' hop' | refused offered' now' hop' =>
    cases Library.ok_inj (offered.symm.trans offered'); cases Library.ok_inj (now.symm.trans now'); cases Library.ok_inj (hop.symm.trans hop')
  | unresolved offered' now' hop' waits =>
    cases Library.ok_inj (offered.symm.trans offered'); cases Library.ok_inj (now.symm.trans now'); cases Library.ok_inj (hop.symm.trans hop')
    exact ⟨rfl, waits⟩
  | inside offered' found =>
    cases Library.ok_inj (offered.symm.trans offered')
    cases found with
    | stays _ home => cases Library.ok_inj (away.symm.trans home)
  | later offered' found | never offered' found =>
    cases Library.ok_inj (offered.symm.trans offered')
    cases found with
    | leaves now' => cases Library.ok_inj (now.symm.trans now')
    | stays _ home => cases Library.ok_inj (away.symm.trans home)

/-- The call reads the link only through the calls below, and carries the generation along:
a change of them that those calls carry goes through the call. -/
theorem prepare_tcp_eth_link (change : _ → _) (gen) (medium : (change s.link).medium = s.link.medium)
    (same : ∀ request, tx.Stack.tx_ip_header lm.mem im.mem { s with link := change s.link, config_gen := gen } request =
      tx.Stack.tx_ip_header lm.mem im.mem s request)
    (hop : ∀ request, fictionet_layer_link.Link.send_to lm.mem
        (change s.link) request =
      (fictionet_layer_link.Link.send_to lm.mem
        s.link request >>= fun r => ok (r.1, change r.2)))
    (waits : ∀ link host request,
      tx.Stack.defer_tcp_eth lm.mem im.mem mem { s with link := change link, config_gen := gen, turn := .First } host s.last_now request =
        (tx.Stack.defer_tcp_eth lm.mem im.mem mem { s with link := link, turn := .First } host s.last_now request >>= fun r =>
          ok ({ r.1 with link := change r.1.link, config_gen := gen }, r.2))) :
    tx.Stack.prepare_tcp_eth lm.mem im.mem mem { s with link := change s.link, config_gen := gen } host =
      (tx.Stack.prepare_tcp_eth lm.mem im.mem mem s host >>= fun r =>
        ok (r.1, { r.2.1 with link := change r.2.1.link, config_gen := gen }, r.2.2)) := by
  have header (request) : tx.Stack.tx_ip_header lm.mem im.mem
      { s with link := change s.link, config_gen := gen, turn := .First } request = tx.Stack.tx_ip_header lm.mem im.mem s request :=
    (tx_ip_header_turn _ .First request).trans (same request)
  have turned := turns_back_reads (s := s)
    (t := { s with link := change s.link, config_gen := gen, turn := .First }) rfl medium
  unfold tx.Stack.prepare_tcp_eth
  simp only [tx_ip_header_turn, turns_back_turn, request_options, bind_tc_eq, Std.bind_assoc]
  simp only [header, turned]
  refine congrArg (Std.bind _) (funext fun ⟨offer, next⟩ => ?_)
  cases offer with
  | none => simp only [uncurry_apply_pair, bind_ok]
  | some unit =>
    simp only [uncurry_apply_pair, Std.bind_assoc]
    refine congrArg (Std.bind _) (funext fun home => ?_)
    cases home with
    | true =>
      refine (congrArg (Std.bind · _) (prepare_inside_tcp_link (s := { s with turn := .First }) change gen)).trans ?_
      simp only [↓reduceIte, bind_tc_eq, Std.bind_assoc]
      refine congrArg (Std.bind _) (funext fun ⟨plan, _, _⟩ => ?_)
      cases plan <;> simp only [uncurry_apply_pair, bind_ok]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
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
