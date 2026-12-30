import FictionetEngineDhcp.Groups.Client_fallback_loop
import DhcpEngine.Effect.Client.CatalogRows
import DhcpEngine.Effect.Client.CodesHas
import DhcpEngine.Effect.Returns.Copy

/-! # Asking for any fallback row returns, even past the end -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

private theorem fallback_loop (h : HostContext) (cs : Codes) (left i : Usize) :
    ∃ out, Client.fallback_loop h cs left i = ok out := by
  rw [Client.fallback_loop, DhcpEffect.catalog_lift, bind_ok]
  dsimp only
  split
  · next more =>
    have sz := DhcpEffect.catalog_slice_len
    obtain ⟨code, get, -⟩ := Library.ok_of_spec (Array.index_usize_spec CATALOG i (by scalar_tac))
    obtain ⟨j, inc, jv⟩ := index_next CATALOG.to_slice i more
    rw [get, bind_ok, DhcpServerHostReq.codes_has_spec, bind_ok]
    split
    · split
      · obtain ⟨x, ret⟩ := DhcpEffect.client_default_ok h code
        rw [ret, bind_ok]
        cases x <;> exact ⟨_, rfl⟩
      · obtain ⟨k, sub, -⟩ := Library.ok_of_spec
          (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
        rw [sub, bind_ok, inc, bind_ok]
        exact fallback_loop h cs k j
    · rw [inc, bind_ok]
      exact fallback_loop h cs left j
  · exact ⟨_, rfl⟩
termination_by 8 - i.val
decreasing_by all_goals scalar_tac

theorem fallback_row {B M O Q V W S : Type} (read : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (c : Client B M O Q V W S) (row : Usize) :
    ∃ out, Client.fallback read cl inst c row = ok out := by
  rw [Client.fallback]
  split
  · exact ⟨_, rfl⟩
  obtain ⟨left, sub, -⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := row) (y := c.config.defaults.length) (by scalar_tac))
  rw [sub, bind_ok]
  exact fallback_loop _ _ _ _

end DhcpReturns
