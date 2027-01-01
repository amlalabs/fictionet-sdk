import FictionetProtoDnsCounted.dns_message_field_end_loop

/-! # The work to find where a name's field ends

Each round goes on by an octet at least. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace Counted

/-- A sum that is refused when it runs over. -/
theorem checked_add_ok {a b : Usize} {sum : Option Usize} {E : Type} {err : E} {r : core.result.Result Usize E} {v : Usize}
    (add : Std.lift (Usize.checked_add a b) = ok sum) (or : core.option.Option.ok_or sum err = ok r)
    (goes : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v)) : v.val = a.val + b.val := by
  simp only [Std.lift, ok.injEq] at add
  subst add
  have := Usize.checked_add_bv_spec a b
  cases sum : Usize.checked_add a b <;> simp only [sum, core.option.Option.ok_or, ok.injEq] at or this <;> subst or <;>
    simp_all [core.result.Result.Insts.CoreOpsTry.branch]

end Counted

open Counted

namespace fictionet_proto_dns.Counted

theorem dns_message.field_end_loop_rounds_le (bytes : Slice U8) (limit start : Usize) :
    Bounded (dns_message.field_end_loop bytes limit start) (limit.val - start.val + 2) := by
  generalize left : limit.val - start.val = n
  induction n using Nat.strongRecOn generalizing start with
  | ind n ih =>
  have on {length : Usize} {o o' r r' v v'} (goes' : core.result.Result.Insts.CoreOpsTry.branch r' = ok (.Continue v'))
      (or' : core.option.Option.ok_or o' dns_message.Error.Length = ok r') (sum : Std.lift (Usize.checked_add v length) = ok o')
      (goes : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue v))
      (or : core.option.Option.ok_or o dns_message.Error.Length = ok r) (one : Std.lift (Usize.checked_add start 1#usize) = ok o)
      (before : ¬start ≥ limit) : Bounded (dns_message.field_end_loop bytes limit v') (n + 1) := by
    have := checked_add_ok one or goes
    have := checked_add_ok sum or' goes'
    exact (ih _ (by scalar_tac) v' rfl).mono (by scalar_tac)
  rw [dns_message.field_end_loop]
  bound_done

/-- The steps to find the end of a name's field. -/
theorem dns_message.field_end.work (bytes : Slice U8) (start limit : Usize) :
    Bounded (dns_message.field_end bytes start limit) (limit.val - start.val + 3) := by
  unfold dns_message.field_end
  bound_done

end fictionet_proto_dns.Counted
