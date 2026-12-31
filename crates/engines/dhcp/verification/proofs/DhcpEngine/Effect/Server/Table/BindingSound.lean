import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Effect.Server.Top.KeyBytesMax
import DhcpEngine.Effect.Server.Table.RemainingS

/-! # `table::binding_sound`, the one place proofs read it

`binding_sound config b now_s`: a restored binding row is one the server
writes: its pool row exists, its key fits `KEY_BYTES_MAX` (and a hardware
address 16 octets), its address is on its pool (`config::on_pool`), a
finite expiry ahead of `now_s` is less than `REMAINING_S` ahead, and its
parameters pass `stored_sound`.

Form: `binding_sound_passes`, what a row it passes meets. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `binding_sound` checks of a row. -/
structure BindingSoundRun (config : server.config.Config) (b : server.Binding) (now : U64) :
    Prop where
  pool : b.pool.val < config.pools.val.length
  key : b.key.length.val ≤ 255
  hardware : b.key.kind = .Hardware → b.key.length.val ≤ 16
  hw_len : b.hardware.length.val ≤ 16
  on_pool : server.config.on_pool (config.pools.val[b.pool.val]'pool) (num b.address) = ok true
  expiry : ∀ t, b.expires_s = some t → now.val < t.val → t.val - now.val < 4294967295
  stored : server.table.stored_sound config.rules.several_vendor_items b.params = ok true

/-- The last check. -/
private theorem stored_passes {m : Result Bool}
    (h : (do
      let b ← m
      if b then ok (core.result.Result.Ok ())
      else ok (core.result.Result.Err server.builder.BindingError.Parameters)) = ok (.Ok ())) :
    m = ok true := by
  obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
  cases b
  · simp at h
  · exact hb

theorem binding_sound_passes {config : server.config.Config} {b : server.Binding} {now : U64}
    (h : server.table.binding_sound config b now = ok (.Ok ())) :
    BindingSoundRun config b now := by
  unfold server.table.binding_sound at h
  simp only [DhcpAddress.to_bits_eq, bind_ok, KEY_BYTES_MAX_eq, REMAINING_S_eq] at h
  split at h
  · simp at h
  next pool =>
  have pool : b.pool.val < config.pools.val.length := (len_lt _ _).1 (by scalar_tac)
  split at h
  · simp at h
  next key =>
  obtain ⟨hw, hhw, h⟩ := bind_ok_iff.1 h
  split at h
  · simp at h
  next short =>
  split at h
  · simp at h
  next hw_len =>
  rw [index_ok _ _ pool, bind_ok] at h
  obtain ⟨on, on_pool, h⟩ := bind_ok_iff.1 h
  split at h
  case isFalse => simp at h
  next on_ =>
  have rest : (∀ t, b.expires_s = some t → now.val < t.val → t.val - now.val < 4294967295) ∧
      server.table.stored_sound config.rules.several_vendor_items b.params = ok true := by
    cases expires : b.expires_s with
    | none =>
      rw [expires] at h
      exact ⟨nofun, stored_passes h⟩
    | some t =>
      rw [expires] at h
      dsimp only at h
      split at h
      · obtain ⟨left, sub, h⟩ := bind_ok_iff.1 h
        split at h
        · simp at h
        next small =>
        have := (Library.ok_of_spec (U64.sub_spec (x := t) (y := now) (by scalar_tac)))
        obtain ⟨left', sub', value⟩ := this
        cases ok_inj (sub.symm.trans sub')
        refine ⟨?_, stored_passes h⟩
        rintro _ ⟨⟩ _
        scalar_tac
      next past =>
      refine ⟨?_, stored_passes h⟩
      rintro _ ⟨⟩ ahead
      exact absurd ahead past
  refine ⟨pool, by scalar_tac, fun kind => ?_, by scalar_tac, by rw [on_pool, on_], rest.1, rest.2⟩
  rw [kind] at hhw
  cases ok_inj hhw
  simp only [Bool.true_and, decide_eq_true_eq] at short
  scalar_tac

end DhcpServerEffect
