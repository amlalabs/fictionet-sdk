import DhcpEngine.Effect.Returns.Copy
import DhcpEngine.Effect.Builder.Checks
import DhcpEngine.Effect.Values.Decode

/-! # The builder can inspect every address, request and fallback list -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEngineValues DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

theorem identity_returns (s : setup.Settings) :
    ∃ out, builder.identity s = ok out := by
  obtain ⟨n, hn, -⟩ := hardware_octets_ok s
  simp only [builder.identity, hn, bind_ok]
  split
  · exact ⟨_, rfl⟩
  cases s.client_id <;> dsimp only <;> split <;> first | exact ⟨_, rfl⟩ | split <;> exact ⟨_, rfl⟩

private theorem choose {T : Type} (p : Prop) [Decidable p] {a b : Result T}
    (yes : ∃ v, a = ok v) (no : ∃ v, b = ok v) :
    ∃ v, (if p then a else b) = ok v := by
  split <;> assumption

theorem requests_returns (s : setup.Settings) :
    ∃ out, builder.requests s = ok out := by
  have dec : (core.num.U32.MAX - 1#u32 : Result U32) = ok 4294967294#u32 := rfl
  simp only [builder.requests, dec, host_address_spec, request_list_sound_eq, bind_ok]
  repeat' first | exact ⟨_, rfl⟩ | apply choose | split

private theorem codes_loop (x : Slice Parameter) (i : Usize) :
    ∃ r, builder.other_code_loop Parameter.Insts.Fictionet_engine_dhcpSetupCoded x i = ok r := by
  rw [builder.other_code_loop]
  split
  · next h =>
    obtain ⟨item, get, -⟩ := Library.ok_of_spec (Slice.index_usize_spec x i (by scalar_tac))
    have access : Parameter.Insts.Fictionet_engine_dhcpSetupCoded.code item = ok item.code := rfl
    obtain ⟨j, inc, jv⟩ := index_next x i h
    simp only [get, bind_ok, access, configuration_code_spec, inc]
    split
    · exact codes_loop x j
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
termination_by x.val.length - i.val
decreasing_by scalar_tac

theorem fallback_returns (s : setup.Settings) :
    ∃ out, builder.fallback s = ok out := by
  obtain ⟨r, run⟩ := codes_loop s.defaults 0#usize
  rw [builder.fallback]
  split
  · exact ⟨_, rfl⟩
  rw [builder.other_code, run, bind_ok]
  cases r <;> exact ⟨_, rfl⟩

end DhcpReturns
