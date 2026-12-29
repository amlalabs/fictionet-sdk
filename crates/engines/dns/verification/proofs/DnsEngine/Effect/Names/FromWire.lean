import FictionetEngineDns
import Library

/-! # `names::Name::from_wire`, the one place proofs read it

A name comes from octets that `zones::valid_name` accepts and that end where
the name does; it is their copy. `from_wire_name` is the only proof that
unfolds `names.Name.from_wire`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Names

/-- What `from_wire` checked when it answered the name `nm`. -/
structure FromWire (wire : Slice U8) (nm : names.Name) : Prop where
  named : zones.valid_name wire 0#usize = ok true
  ends : zones.name_end wire 0#usize = ok (Slice.len wire)
  copied : names.Name.copied wire 0#usize (Slice.len wire) = ok nm

theorem from_wire_name {wire : Slice U8} {nm : names.Name}
    (run : names.Name.from_wire wire = ok (.Ok nm)) : FromWire wire nm := by
  unfold names.Name.from_wire at run
  obtain ⟨valid, named, run⟩ := Library.bind_eq_ok.mp run
  cases valid with
  | false => simp at run
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨stop, ends, run⟩ := Library.bind_eq_ok.mp run
    by_cases whole : stop = Slice.len wire
    · subst whole
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨copy, copied, run⟩ := Library.bind_eq_ok.mp run
      simp only [ok.injEq, core.result.Result.Ok.injEq] at run
      subst run
      exact ⟨named, ends, copied⟩
    · simp [whole] at run

end DnsEffect.Names
