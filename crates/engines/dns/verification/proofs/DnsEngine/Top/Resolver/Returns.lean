import DnsEngine.Lemmas.Resolver.Built
import DnsEngine.Lemmas.Resolver.Gives
import DnsEngine.Lemmas.Resolver.Read
import DnsEngine.Lemmas.Resolver.Replied
import DnsEngine.Lemmas.Resolver.Takes
import DnsEngine.Lemmas.Resolver.Wakes

/-! # The calls of a resolver return

A resolver that `build_in` gives is `Shaped`. Of a `Shaped` resolver every public call returns
and leaves it `Shaped`, so no sequence of these calls panics. Two inputs must be what the
public functions give: a reply is one that `Message::read` read, and the name that a lookup
asks for is valid, as every `Name` a program can have is (`Top/Responder/Names.lean`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {A M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P}

/-- A slice of server rows is shorter than `usize::MAX`, since Rust has none of more than
`isize::MAX` octets. -/
theorem build_in_shaped (lawful : MemoryLawful mem)
    (b : builder.Builder A) (now : fictionet_core.Time) (arenas : resolver.Arenas M L S T C R D P)
    (short : ∀ rows, mem.coreconvertAsRefSelf_ServersSliceServerRowInst.as_ref arenas.servers =
      ok rows → rows.length < Usize.max)
    (run : builder.Builder.build_in mem b now arenas = ok (.Ok r)) : Shaped mem r :=
  built_shape lawful short run

theorem step_returns (lawful : MemoryLawful mem) (shaped : Shaped mem r)
    (now : fictionet_core.Time) :
    ∃ answer r', resolver.Resolver.step mem r now = ok (answer, r') ∧ Shaped mem r' :=
  let ⟨(answer, r'), run, shaped'⟩ := ok_of_spec (step_shape lawful shaped now)
  ⟨answer, r', run, shaped'⟩

theorem take_below_returns (lawful : MemoryLawful mem) (shaped : Shaped mem r)
    (now : fictionet_core.Time) (route : fictionet_engine_dns.Route) {octets : Slice U8}
    {rows left : Slice message.RecordAt} {reply : message.Message}
    (read : message.Message.read octets rows = ok (.Ok reply, left)) :
    ∃ taken r', resolver.Resolver.take_below mem r now route reply = ok (taken, r') ∧
      Shaped mem r' :=
  let ⟨_, _, run, meets⟩ := read_meets octets rows
  have same := Prod.mk.inj (ok_inj (read.symm.trans run))
  let ⟨_, isM, _⟩ := same.1 ▸ meets
  let ⟨(taken, r'), run, shaped'⟩ :=
    ok_of_spec (take_below_shape lawful shaped now route ⟨⟨rows, left, read⟩, isM⟩)
  ⟨taken, r', run, shaped'⟩

theorem take_above_returns (lawful : MemoryLawful mem) (shaped : Shaped mem r)
    (input : Application)
    (named : ∀ asked, input = .Lookup asked → DnsResponderRun.NameOk asked.question.name) :
    ∃ answer r', resolver.Resolver.take_above mem r input = ok (answer, r') ∧ Shaped mem r' :=
  let ⟨(answer, r'), run, shaped'⟩ := ok_of_spec (take_above_shape lawful shaped input
    fun asked is_ => (named asked is_).imp fun _ is_ => ⟨is_.valid, DnsQueryWire.nameOf_eq is_⟩)
  ⟨answer, r', run, shaped'⟩

theorem give_returns (lawful : MemoryLawful mem) (shaped : Shaped mem r) :
    ∃ out r', resolver.Resolver.give mem r = ok (out, r') ∧ Shaped mem r' :=
  let ⟨(out, r'), run, shaped'⟩ := ok_of_spec (give_shape lawful shaped)
  ⟨out, r', run, shaped'⟩

theorem wake_returns (shaped : Shaped mem r) :
    ∃ time, resolver.Resolver.wake mem r = ok time :=
  let ⟨time, run, _⟩ := ok_of_spec (wake_total shaped)
  ⟨time, run⟩

theorem now_returns (shaped : Shaped mem r) :
    ∃ time, resolver.Resolver.impl.now mem r = ok time :=
  let ⟨time, run, _⟩ := ok_of_spec (now_total shaped)
  ⟨time, run⟩

end DnsResolver
