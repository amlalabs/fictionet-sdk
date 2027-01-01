import FictionetStack.Groups.tx_Stack_prepare_inside_tcp
import FictionetStack.Groups.tx_Stack_prepare_inside_udp
import Library
import StackProofs.Acceptance.OnMemory

/-! # `prepare_inside_tcp` and `prepare_inside_udp`: the next datagram of a transport, for the host itself -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect.Tx

variable {im : IpMemory}

variable {M Buffer Runs Rows Owed Meta Payload Addresses : Type}

/-- What TCP hears of its datagram for the host itself. IP has a header for it (`now`), or IP must wait: it is asked for it and TCP
keeps the datagram (`later`), or the datagram can never go and TCP is told why (`never`). -/
inductive PrepareInsideTcp (mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed) (s : stackOn! lm im)
    (host : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed) (now : U64)
    (unit : fictionet_core.layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)) :
    Option tx.IpPlan → stackOn! lm im → fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed → Prop
  | now {found} {total : Usize} (header : fictionet_layer_ip.Ip.header_inside im.mem s.ip unit.requested = ok (.Now found))
      (size : found.len + unit.len = ok total) :
      PrepareInsideTcp mem s host now unit (some ⟨found.len, total, unit.requested⟩) s host
  | later {ip kept} (header : fictionet_layer_ip.Ip.header_inside im.mem s.ip unit.requested = ok .Later)
      (asked : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want im.mem
        s.ip now unit.requested = ok ip)
      (deferred : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred
        mem host now = ok kept) :
      PrepareInsideTcp mem s host now unit none { s with ip := ip, turn := .Second } kept
  | never {why told} (header : fictionet_layer_ip.Ip.header_inside im.mem s.ip unit.requested = ok (.Never why))
      (unsent : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent
        mem host now why = ok told) :
      PrepareInsideTcp mem s host now unit none { s with turn := .Second } told

section Tcp

variable {mem : fictionet_layer_tcp.memory.Memory M Buffer Runs Rows Owed} {s s' : stackOn! lm im}
  {host host' : fictionet_layer_tcp.Tcp M Buffer Runs Rows Owed}
  {now : U64} {unit : fictionet_core.layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)} {plan : Option tx.IpPlan}

theorem prepare_inside_tcp_iff : tx.Stack.prepare_inside_tcp lm.mem im.mem mem s host now unit = ok (plan, s', host') ↔
    PrepareInsideTcp mem s host now unit plan s' host' := by
  unfold tx.Stack.prepare_inside_tcp tx.plan_ip
  constructor
  · intro run
    obtain ⟨answer, header, run⟩ := Library.bind_ok_inv run
    cases answer with
    | Now =>
      simp only [Std.bind_assoc, bind_ok] at run
      obtain ⟨_, size, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact .now header size
    | Later =>
      obtain ⟨_, asked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, deferred, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact .later header asked deferred
    | Never =>
      obtain ⟨_, unsent, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact .never header unsent
  · rintro (⟨header, size⟩ | ⟨header, asked, deferred⟩ | ⟨header, unsent⟩)
    · simp only [header, size, bind_ok]
    · simp only [header, asked, deferred, bind_ok]
    · simp only [header, unsent, bind_ok]

/-- The call does not read the link or the generation: a change of them goes through the call. -/
theorem prepare_inside_tcp_link (change : _ → _) (gen) :
    tx.Stack.prepare_inside_tcp lm.mem im.mem mem { s with link := change s.link, config_gen := gen } host now unit =
      (tx.Stack.prepare_inside_tcp lm.mem im.mem mem s host now unit >>= fun r =>
        ok (r.1, { r.2.1 with link := change r.2.1.link, config_gen := gen }, r.2.2)) := by
  unfold tx.Stack.prepare_inside_tcp tx.plan_ip
  simp only [bind_tc_eq, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun answer => ?_)
  cases answer <;> simp only [Std.bind_assoc, bind_ok]

end Tcp

/-- What UDP hears of its datagram for the host itself. IP has a header for it (`now`), or IP must wait: it is asked for it and UDP
keeps the datagram (`later`), or the datagram can never go and UDP is told why (`never`). -/
inductive PrepareInsideUdp (mem : fictionet_layer_udp.memory.Memory M Meta Payload Rows Addresses) (s : stackOn! lm im)
    (host : fictionet_layer_udp.Udp M Meta Payload Rows Addresses) (now : U64)
    (unit : fictionet_core.layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)) :
    Option tx.IpPlan → stackOn! lm im → fictionet_layer_udp.Udp M Meta Payload Rows Addresses → Prop
  | now {found} {total : Usize} (header : fictionet_layer_ip.Ip.header_inside im.mem s.ip unit.requested = ok (.Now found))
      (size : found.len + unit.len = ok total) :
      PrepareInsideUdp mem s host now unit (some ⟨found.len, total, unit.requested⟩) s host
  | later {ip kept} (header : fictionet_layer_ip.Ip.header_inside im.mem s.ip unit.requested = ok .Later)
      (asked : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want im.mem
        s.ip now unit.requested = ok ip)
      (deferred : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred
        mem host now = ok kept) :
      PrepareInsideUdp mem s host now unit none { s with ip := ip, turn := .First } kept
  | never {why told} (header : fictionet_layer_ip.Ip.header_inside im.mem s.ip unit.requested = ok (.Never why))
      (unsent : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unsent
        mem host now why = ok told) :
      PrepareInsideUdp mem s host now unit none { s with turn := .First } told

section Udp

variable {mem : fictionet_layer_udp.memory.Memory M Meta Payload Rows Addresses} {s s' : stackOn! lm im}
  {host host' : fictionet_layer_udp.Udp M Meta Payload Rows Addresses}
  {now : U64} {unit : fictionet_core.layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)} {plan : Option tx.IpPlan}

theorem prepare_inside_udp_iff : tx.Stack.prepare_inside_udp lm.mem im.mem mem s host now unit = ok (plan, s', host') ↔
    PrepareInsideUdp mem s host now unit plan s' host' := by
  unfold tx.Stack.prepare_inside_udp tx.plan_ip
  constructor
  · intro run
    obtain ⟨answer, header, run⟩ := Library.bind_ok_inv run
    cases answer with
    | Now =>
      simp only [Std.bind_assoc, bind_ok] at run
      obtain ⟨_, size, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact .now header size
    | Later =>
      obtain ⟨_, asked, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, deferred, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact .later header asked deferred
    | Never =>
      obtain ⟨_, unsent, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run; exact .never header unsent
  · rintro (⟨header, size⟩ | ⟨header, asked, deferred⟩ | ⟨header, unsent⟩)
    · simp only [header, size, bind_ok]
    · simp only [header, asked, deferred, bind_ok]
    · simp only [header, unsent, bind_ok]

/-- The call does not read the link or the generation: a change of them goes through the call. -/
theorem prepare_inside_udp_link (change : _ → _) (gen) :
    tx.Stack.prepare_inside_udp lm.mem im.mem mem { s with link := change s.link, config_gen := gen } host now unit =
      (tx.Stack.prepare_inside_udp lm.mem im.mem mem s host now unit >>= fun r =>
        ok (r.1, { r.2.1 with link := change r.2.1.link, config_gen := gen }, r.2.2)) := by
  unfold tx.Stack.prepare_inside_udp tx.plan_ip
  simp only [bind_tc_eq, Std.bind_assoc]
  refine congrArg (Std.bind _) (funext fun answer => ?_)
  cases answer <;> simp only [Std.bind_assoc, bind_ok]

end Udp

end StackEffect.Tx
