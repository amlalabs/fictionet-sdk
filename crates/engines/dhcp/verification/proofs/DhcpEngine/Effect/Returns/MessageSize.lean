import DhcpEngine.Effect.Builder.Checks
import DhcpEngine.Effect.Dhcp.Limits
import Library

/-! # The builder can count every option, even one it will refuse -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

private theorem option_bytes (n : Usize) :
    ∃ m, builder.option_octets n = ok m ∧ m.val ≤ 70000 := by
  apply Library.ok_of_spec
  have bound := max_message_val
  unfold builder.option_octets
  step*

private theorem list_bytes (x : Option (Slice U8)) :
    ∃ m, builder.list_octets x = ok m ∧ m.val ≤ 70000 := by
  cases x with
  | none => exact ⟨_, rfl, by simp⟩
  | some x => exact option_bytes x.len

private theorem id_bytes (id : ClientId) (n : Usize) (small : n.val ≤ 16) :
    ∃ m, builder.id_octets id n = ok m ∧ m.val ≤ 70000 := by
  cases id with
  | Absent => exact ⟨_, rfl, by simp⟩
  | Octets x => exact option_bytes x.len
  | Hardware =>
    obtain ⟨k, add, -⟩ := Library.ok_of_spec
      (Usize.add_spec (x := 1#usize) (y := n) (by scalar_tac))
    simp only [builder.id_octets, add, bind_ok]
    exact option_bytes k

theorem sends_fit_returns (s : setup.Settings) (small : (octetsOf s.hardware).length ≤ 16) :
    ∃ out, builder.sends_fit s = ok out := by
  obtain ⟨n, hn, nv⟩ := hardware_length_ok s.hardware
  obtain ⟨id, hi, iv⟩ := id_bytes s.client_id n (by omega)
  obtain ⟨p, hp, pv⟩ := list_bytes s.request_list
  obtain ⟨v, hv, vv⟩ := list_bytes s.vendor_class
  obtain ⟨l, hl, lv⟩ : ∃ l, builder.lease_octets s.requested_lease = ok l ∧ l.val ≤ 6 := by
    cases s.requested_lease <;> exact ⟨_, rfl, by simp⟩
  have run : builder.sends_fit s ⦃ fun _ => True ⦄ := by
    have bound := min_message_val
    simp only [builder.sends_fit, hn, hi, hp, hv, hl, bind_ok]
    step*
  obtain ⟨out, result, -⟩ := Library.ok_of_spec run
  exact ⟨out, result⟩

end DhcpReturns
