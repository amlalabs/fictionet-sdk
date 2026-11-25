import TcpLayerTopFrameLog

/-! # The frame theorem for `RowMatchesInc` (`TcpLayerTopFrame`)

A step takes a row `row` matched against its record's last log `inc` and the
call log `l` to a row `row'`, the log `inc.appendOwn sfx` (its own events
with `sfx` appended) and a call log `l'`. It states:

* `changed`: the row parts it may change; every other part is kept
  (`Part.Same`: equal, or for `now` grown);
* `kept`: the groups of log observers its events keep (`Obs.Kept`).

`rowMatchesInc_frame` then gives the new match from the old one, the row's
send bounds, and a proof of only the touched fields: those that read a
changed part or a group not in `kept` (`Fld.Touched`). Every other field is
carried by `Fld.row_frame` and `Fld.log_frame`, each proved once per field.

Use: `refine rowMatchesInc_frame hm hb [parts] hparts [groups] hgroups ?_`,
then `frame_rest`, which leaves one goal per touched field, named by the
field (`case owed_sync => ...`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopFrame

/-- Field `f` reads a part in `changed` or a group of log observers not in `kept`. -/
def Fld.Touched (f : Fld) (changed : List Part) (kept : List Obs) : Bool :=
  f.rowReads.any (fun p => decide (p ∈ changed)) || f.logReads.any (fun o => decide (o ∉ kept))

theorem Fld.untouched_row {f : Fld} {changed : List Part} {kept : List Obs}
    (h : f.Touched changed kept = false) : ∀ p ∈ f.rowReads, p ∉ changed := by
  intro p hp hc
  simp only [Fld.Touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at h
  exact h.1 p hp hc

theorem Fld.untouched_log {f : Fld} {changed : List Part} {kept : List Obs}
    (h : f.Touched changed kept = false) : ∀ o ∈ f.logReads, o ∈ kept := by
  intro o ho
  simp only [Fld.Touched, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at h
  exact Classical.byContradiction fun hn => h.2 o ho hn

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The frame theorem: a step that changes only the row parts in `changed`
and keeps the groups of log observers in `kept` keeps every field of the
match that reads neither; the step proves the touched fields. -/
theorem rowMatchesInc_frame {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sfx : List (Ev Msg)}
    (hm : RowMatchesInc lwB lwE l nm row inc) (hb : RowBounds row)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (kept : List Obs) (hlog : ∀ o ∈ kept, o.Kept nm l inc l' sfx)
    (hrest : ∀ f : Fld, f.Touched changed kept = true →
      f.holds lwB lwE l' nm row' (Inc.appendOwn inc sfx)) :
    RowMatchesInc lwB lwE l' nm row' (Inc.appendOwn inc sfx) := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases ht : f.Touched changed kept with
  | true => exact hrest f ht
  | false =>
    have hlog' : ∀ o ∈ f.logReads, o.Kept nm l inc l' sfx :=
      fun o ho => hlog o (Fld.untouched_log ht o ho)
    have hrow' : RowAgree f.rowReads row row' :=
      fun p hp => hrow p (Fld.untouched_row ht p hp)
    exact f.row_frame hrow' (f.log_frame hm hb hlog' (rowMatchesInc_field hm f))

/-- The row-only frame: a step that changes only the parts in `changed` and
leaves the logs as they were keeps every field that reads no changed part. -/
theorem rowMatchesInc_row_step {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (changed : List Part) (hrow : ∀ p, p ∉ changed → p.Same row row')
    (hrest : ∀ f : Fld, f.rowReads.any (fun p => decide (p ∈ changed)) = true →
      f.holds lwB lwE l nm row' inc) :
    RowMatchesInc lwB lwE l nm row' inc := by
  refine rowMatchesInc_ofFields fun f => ?_
  cases ht : f.rowReads.any (fun p => decide (p ∈ changed)) with
  | true => exact hrest f ht
  | false =>
    have hrow' : RowAgree f.rowReads row row' := fun p hp => hrow p (by
      intro hc
      simp only [List.any_eq_false, decide_eq_true_eq] at ht
      exact ht p hp hc)
    exact f.row_frame hrow' (rowMatchesInc_field hm f)

end

/-- After `refine rowMatchesInc_frame ... ?_` (or `rowMatchesInc_row_step`):
one goal per touched field, the untouched ones closed by evaluation. -/
macro "frame_rest" : tactic =>
  `(tactic| (intro f hf; cases f <;> first | exact absurd hf (by decide) | clear hf))

end TcpLayerTopFrame
