import DnsEngine.Effect.Responder.Names.NameMax
import DnsWork.Reply.Octets
import FictionetEngineDnsCounted.responder_read_expand_loop

/-! # The work to write out a compressed name

A name in a message may follow pointers. The server gives up after as many labels and pointers as the message has octets, and one more. The labels it
copies are at most 255 octets in all. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.read.expand_loop.short (m out : Slice U8) («to» here len hops : Usize) (fits : len.val ≤ 255) :
    Bounded (responder.read.expand_loop m out «to» here len hops) (4 * (m.len.val + 1 - hops.val) + (255 - len.val)) := by
  generalize left : m.len.val + 1 - hops.val = n
  induction n using Nat.strongRecOn generalizing out here len hops with
  | ind n ih =>
  have most := DnsEffect.Responder.Names.NAME_MAX_val
  rw [responder.read.expand_loop]
  bound_done

theorem responder.read.expand.short (m : Slice U8) («at» : Usize) (out : Slice U8) («to» : Usize) :
    Bounded (responder.read.expand m «at» out «to») (4 * m.len.val + 260) := by
  have loop := responder.read.expand_loop.short m out «to» «at» 0#usize 0#usize (by decide)
  unfold responder.read.expand
  bound_done

end fictionet_engine_dns.Counted
