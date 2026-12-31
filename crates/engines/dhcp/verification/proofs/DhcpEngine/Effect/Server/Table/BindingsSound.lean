import DhcpEngine.Lemmas.Server.Lib
import Library

/-! # `table::bindings_sound`, the one place proofs read it

`bindings_sound config rows now`: the binding rows a restart restores are
rows the server writes: every row sound (`binding_sound`), the first of its
client (`binding_for`) and the only live holder of its address
(`other_holder`).

Form: `bindings_sound_scans`, over the answers of `restored_sound`, and
`restored_passes`, what a row it passes meets. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `restored_sound` checks of binding row `k`. -/
structure RestoredRun (config : server.config.Config) (rows : Slice server.Binding)
    (now : U64) (k : Usize) (hk : k.val < rows.val.length) : Prop where
  sound : server.table.binding_sound config rows.val[k.val] now = ok (.Ok ())
  first : server.table.binding_for rows k rows.val[k.val].pool rows.val[k.val].key = ok none
  sole : server.table.other_holder rows k now = ok none

theorem restored_passes {config : server.config.Config} {rows : Slice server.Binding} {now : U64}
    {k : Usize} (hk : k.val < rows.val.length)
    (h : server.table.restored_sound config rows k now = ok (.Ok ())) :
    RestoredRun config rows now k hk := by
  unfold server.table.restored_sound at h
  rw [index_ok rows k hk, bind_ok] at h
  obtain ⟨r, sound, h⟩ := bind_ok_iff.1 h
  cases r with
  | Err e => simp [Library.result_branch_err, Library.result_residual_same] at h
  | Ok u =>
    simp only [Library.result_branch_ok, bind_ok] at h
    obtain ⟨_ | row, first, h⟩ := bind_ok_iff.1 h
    · obtain ⟨_ | row, sole, h⟩ := bind_ok_iff.1 h
      · exact ⟨sound, first, sole⟩
      · simp at h
    · simp at h

/-- The effect lemma of `table::bindings_sound`. -/
theorem bindings_sound_scans (config : server.config.Config) (rows : Slice server.Binding)
    (now : U64) :
    Scans rows.val.length
      (fun i _ => refusal (fun e => .Err (.Binding i e)) (server.table.restored_sound config rows i
        now)) (.Ok ()) (server.table.bindings_sound config rows now) :=
  scans rows.property
    (server.table.bindings_sound_loop config.pools config.values config.explicit
      config.clients config.classes config.subnets config.rules rows now)
    (fun i z hi hz => by
      rw [server.table.bindings_sound_loop]
      simp only [(len_lt rows i).2 hi, ↓reduceIte, hz, bind_ok, refusal, Std.bind_assoc]
      refine bind_same _ fun r => ?_
      cases r <;> simp)
    (fun i hi => by
      rw [server.table.bindings_sound_loop, ite_eq_right]
      rw [len_lt]
      omega)

end DhcpServerEffect
