import DhcpEngine.Lemmas.Server.Select.Pick

/-! # `select::is_default`, the one place proofs read it

`is_default ctx pick default`: for a Host Requirements default, whether the
pick holds its octets (`pick_is`); `false` for any other pick.

Form: branching (two outcomes). `IsDefaultRun` has one constructor per
outcome and `is_default_effect` is the iff; `is_default_other` builds a
run, and `is_default_default` states the second outcome as an equation with
`pick_is`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerSelect

/-- A run of `is_default`, one constructor per outcome. -/
inductive IsDefaultRun (ctx : server.select.Context) (pk : server.select.Pick) :
    server.select.Pick → Bool → Prop
  /-- Not a default: `false`. -/
  | other {d : server.select.Pick} (notDefault : ∀ ln b, d ≠ .Default ln b) :
      IsDefaultRun ctx pk d false
  /-- A default: whether the pick holds its octets. -/
  | default_ {ln : Usize} {b : Array U8 4#usize} {s : Slice U8} {v : Bool}
      (octets : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) b { «end» := ln } = ok s)
      (holds : server.select.pick_is ctx pk s = ok v) :
      IsDefaultRun ctx pk (.Default ln b) v

/-- The effect lemma of `select::is_default`. -/
theorem is_default_effect (ctx : server.select.Context) (pk d : server.select.Pick) (v : Bool) :
    server.select.is_default ctx pk d = ok v ↔ IsDefaultRun ctx pk d v := by
  unfold server.select.is_default
  constructor
  · intro h
    cases d with
    | Default ln b =>
      obtain ⟨s, hs, h⟩ := bind_ok_iff.1 h
      exact .default_ hs h
    | _ => cases ok_inj h; exact .other (by intro ln b h'; cases h')
  · intro hr
    cases hr with
    | other hd =>
      cases ‹server.select.Pick› with
      | Default ln b => exact absurd rfl (hd ln b)
      | _ => rfl
    | default_ hs hp => simp only [hs, bind_ok, hp]

/-- `is_default` against a pick that is no default: `false`. -/
theorem is_default_other (ctx : server.select.Context) (pk d : server.select.Pick)
    (hd : ∀ ln b, d ≠ .Default ln b) :
    server.select.is_default ctx pk d = ok false :=
  (is_default_effect ctx pk d false).mpr (.other hd)

/-- `is_default` against a default of at most four octets: `pick_is` of its
octets. -/
theorem is_default_default (ctx : server.select.Context) (pk : server.select.Pick) (ln : Usize)
    (b : Array U8 4#usize) (hln : ln.val ≤ 4) :
    ∃ s : Slice U8, s.val = b.val.take ln.val ∧
      server.select.is_default ctx pk (.Default ln b) = server.select.pick_is ctx pk s := by
  obtain ⟨s, hs, hsv⟩ := default_slice b ln hln
  refine ⟨s, hsv, ?_⟩
  unfold server.select.is_default
  simp only [hs, bind_ok]

end DhcpServerSelect
