import FictionetStack.Groups.tx_TcpIpStep
import FictionetStack.Groups.tx_plan_ip
import Library
import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Tx.PrepareInside
import StackProofs.Effect.Tx.TxIpHeader

/-! # `prepare_tcp_ip`: the next TCP datagram over bare IP -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {im : IpMemory} {M Buffer Runs Rows Owed : Type}

/-- What a turn of TCP's does over bare IP. TCP offers nothing (`idle`), or IP has a header
for the datagram and it can be sent (`emit`), or IP must wait for a way to the
destination: it is asked for one and TCP keeps the datagram (`later`), or the
datagram can never leave and TCP is told why (`never`). The turn passes to UDP
when nothing is sent now.
A datagram to an address of this host stays inside (`inside`), with a header of its own. -/
inductive PrepareTcpIp (mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed) (s : stackOn! lm im)
    (host : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed) :
    tx.TcpIpStep → stackOn! lm im → fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed → Prop
  | idle {host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (none, host')) :
      PrepareTcpIp mem s host .None s host'
  | emit {host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit header} {total : Usize}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (now : tx.Stack.tx_ip_header lm.mem im.mem s unit.requested = ok (.Now header))
      (size : header.len + unit.len = ok total)
      (away : tx.Stack.turns_back lm.mem im.mem s unit.requested.destination = ok false) :
      PrepareTcpIp mem s host (.Emit ⟨header.len, total, unit.requested⟩) { s with turn := .First } host'
  | inside {host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit header} {total : Usize}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (found : HeaderFound s unit.requested
        (tx.Stack.tx_ip_header lm.mem im.mem s unit.requested) true (.Now header))
      (size : header.len + unit.len = ok total) :
      PrepareTcpIp mem s host (.Local ⟨header.len, total, unit.requested⟩) { s with turn := .First } host'
  | later {host' kept : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit ip home}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now =
          ok (some unit, host'))
      (wait : HeaderFound s unit.requested
        (tx.Stack.tx_ip_header lm.mem im.mem s unit.requested) home .Later)
      (asked : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want (im.mem)
        s.ip s.last_now unit.requested = ok ip)
      (deferred : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem host' s.last_now = ok kept) :
      PrepareTcpIp mem s host .Retry { s with ip := ip, turn := .Second } kept
  | never {host' told : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {unit why home}
      (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host'))
      (refused : HeaderFound s unit.requested
        (tx.Stack.tx_ip_header lm.mem im.mem s unit.requested) home (.Never why))
      (unsent : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem host' s.last_now why = ok told) :
      PrepareTcpIp mem s host .Retry { s with turn := .Second } told

variable {mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed} {s s' : stackOn! lm im}
  {host host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed} {step : tx.TcpIpStep}

theorem prepare_tcp_ip_iff :
    tx.Stack.prepare_tcp_ip lm.mem im.mem mem s host = ok (step, s', host') ↔ PrepareTcpIp mem s host step s' host' := by
  unfold tx.Stack.prepare_tcp_ip tx.plan_ip
  simp only [tx_ip_header_turn, turns_back_turn, request_options, Std.bind_assoc, bind_ok]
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
          obtain ⟨_, size, run⟩ := Library.bind_ok_inv run
          cases Library.ok_inj run; exact .emit offered header size turned
        | Later =>
          obtain ⟨_, asked, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, deferred, run⟩ := Library.bind_ok_inv run
          cases Library.ok_inj run; exact .later offered (.leaves header turned) asked deferred
        | Never =>
          obtain ⟨_, unsent, run⟩ := Library.bind_ok_inv run
          cases Library.ok_inj run; exact .never offered (.leaves header turned) unsent
  · rintro (offered | ⟨offered, now, size, away⟩ | ⟨offered, found, size⟩ | ⟨offered, wait, asked, deferred⟩ |
      ⟨offered, refused, unsent⟩)
    · simp only [offered, bind_ok, uncurry_apply_pair]
    · simp only [offered, away, now, size, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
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
    · cases refused with
      | leaves header away =>
        simp only [offered, away, header, unsent, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
      | stays header home =>
        simp only [offered, home, ↓reduceIte, bind_ok, uncurry_apply_pair]
        rw [(prepare_inside_tcp_iff (s := { s with turn := .First })).mpr (.never header unsent)]; simp only [bind_ok, uncurry_apply_pair]

/-- The case that ran. -/
theorem PrepareTcpIp.of_run (run : tx.Stack.prepare_tcp_ip lm.mem im.mem mem s host = ok (step, s', host')) :
    PrepareTcpIp mem s host step s' host' := prepare_tcp_ip_iff.mp run

/-- Each case is what the call answers. -/
theorem PrepareTcpIp.run (case_ : PrepareTcpIp mem s host step s' host') :
    tx.Stack.prepare_tcp_ip lm.mem im.mem mem s host = ok (step, s', host') := prepare_tcp_ip_iff.mpr case_

/-- With a datagram to send, the call does not read whose turn it is. -/
theorem prepare_tcp_ip_turn (turn : fictionet_core.layer.Turn) {unit}
    (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem host s.last_now = ok (some unit, host')) :
    tx.Stack.prepare_tcp_ip lm.mem im.mem mem { s with turn := turn } host = tx.Stack.prepare_tcp_ip lm.mem im.mem mem s host := by
  unfold tx.Stack.prepare_tcp_ip
  simp only [offered, bind_ok, uncurry_apply_pair]

/-- The call reads the link only for the header, and returns it and the generation as they were:
a change of them that the header does not see goes through the call. -/
theorem prepare_tcp_ip_link (change : _ → _) (gen) (medium : (change s.link).medium = s.link.medium)
    (same : ∀ request, tx.Stack.tx_ip_header lm.mem im.mem { s with link := change s.link, config_gen := gen } request =
      tx.Stack.tx_ip_header lm.mem im.mem s request) :
    tx.Stack.prepare_tcp_ip lm.mem im.mem mem { s with link := change s.link, config_gen := gen } host =
      (tx.Stack.prepare_tcp_ip lm.mem im.mem mem s host >>= fun r =>
        ok (r.1, { r.2.1 with link := change r.2.1.link, config_gen := gen }, r.2.2)) := by
  have header (request) : tx.Stack.tx_ip_header lm.mem im.mem
      { s with link := change s.link, config_gen := gen, turn := .First } request = tx.Stack.tx_ip_header lm.mem im.mem s request :=
    (tx_ip_header_turn _ .First request).trans (same request)
  have turned := turns_back_reads (s := s)
    (t := { s with link := change s.link, config_gen := gen, turn := .First }) rfl medium
  unfold tx.Stack.prepare_tcp_ip tx.plan_ip
  simp only [tx_ip_header_turn, turns_back_turn, request_options, bind_tc_eq, Std.bind_assoc, bind_ok]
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
      cases answer <;> simp only [Std.bind_assoc, bind_ok]

end StackEffect.Tx
