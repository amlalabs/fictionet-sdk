import Millis
import DhcpEngine.Effect.Returns.Lists
import DhcpEngine.Effect.Builder.Checks

/-! # The settings fit the two slices the builder actually writes -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

private theorem address_returns (h : Hardware) (fits : (DhcpEffect.octetsOf h).length ≤ 16) :
    ∃ out, setup.address h = ok out := by
  have run : setup.address h ⦃ fun _ => True ⦄ := by
    cases h <;> simp only [DhcpEffect.octetsOf, setup.address] at * <;> step*
  obtain ⟨out, ok, -⟩ := Library.ok_of_spec run
  exact ⟨out, ok⟩

theorem store_returns (s : setup.Settings) (now : fictionet_core.Time) (waits : setup.Waits)
    (v : Slice U8) (rows : Slice server.config.Span) (checked : DhcpEffect.Checked s waits)
    (size : valueBytes s = v.val.length) (count : s.recognized_vendors.val.length = rows.val.length) :
    ∃ out, s.store now waits v rows = ok out := by
  unfold valueBytes at size
  obtain ⟨addr, ha⟩ := address_returns s.hardware checked.hardware
  rcases addr with ⟨ht, hl, hw⟩
  obtain ⟨first, h₀, start, size₀⟩ := identifier_returns s.client_id v (by omega)
  obtain ⟨lists, h₁, p, size₁⟩ := maybe_returns s.request_list first.bytes first.next (by omega)
  obtain ⟨vc, h₂, q, size₂⟩ := maybe_returns s.vendor_class lists.bytes lists.next (by omega)
  obtain ⟨servers, h₃, r, size₃⟩ := addresses_returns s.accept_servers vc.bytes vc.next (by omega)
  obtain ⟨required, h₄, t, size₄⟩ := write_returns s.require_options servers.bytes servers.next (by omega)
  obtain ⟨codes, h₅, u, size₅⟩ := codes_returns s.defaults required.bytes required.next (by omega)
  obtain ⟨⟨w, v₆⟩, h₆⟩ := vendor_loop s.recognized_vendors rows codes.bytes codes.next 0#usize count
    (by simp only [show (0#usize).val = 0 by rfl, List.drop_zero]; omega)
  simp only [setup.Settings.store, ha, h₀, h₁, h₂, h₃, h₄, h₅, bind_ok, uncurry_apply_pair]
  obtain ⟨ms, read, -⟩ := Machines.as_millis_spec now
  rw [setup.write_each, h₆, bind_ok]
  simp only [read, bind_ok]
  exact ⟨_, rfl⟩

end DhcpReturns
