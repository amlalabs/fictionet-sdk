import TcpLayer.Top.Calls.AbortShuts
import TcpLayer.Top.Calls.NamesBelow
import TcpLayer.Top.Calls.RanHolders
import TcpLayer.Top.Calls.RanNames
import TcpLayer.Top.Calls.SetRefused

/-! # What a run of calls says of one connection

* `CallsRan.closed_after_abort`: after an ABORT, taken or refused, it is over.
* `CallsRan.shut_after_release`: after a RELEASE, taken or refused, it is over or its user ended it.
* `CallsRan.closed_after_refused_set`: after a SET that was refused, it is over, if the program still holds its row.
* `CallsRan.not_reported`: no report before an OPEN is on the name the OPEN gives. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpName TcpHostCall TcpSetting TcpError)

set_option autoImplicit false

namespace TcpTop

local notation "Ran" => List (TcpSettleCall × TcpSettleAnswer)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host last : Tcp M Bf Rn Rw Ow} {calls : Ran} {log : List TcpSettleEv} {events : List LayerEvSettle} {nm : TcpName}
  {data : Slice U8} {answer : TcpSettleAnswer} {pre post rest : Ran}

/-- A run that begins with an ABORT, taken or refused, of a connection the program holds. -/
theorem CallsRan.closed_after_abort
    (ran : CallsRan mem deviceMtu opens now host ((.inl (.Abort nm, data), answer) :: rest) last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (owns : RowOwnsName mem host nm) : NameClosed mem last nm := by
  obtain ⟨numbered, _, read, same, owned⟩ := owns
  have named := row_named live read same numbered
  obtain ⟨_, _, _, _, first, there, step, onward, more⟩ := ran.split (pre := []) live
  obtain ⟨_, seen, kept⟩ := first.held live (place := nm.row) (List.forall_mem_nil _) read
  have owned := kept.orphaned.trans owned
  refine (more.nameKept onward.after (named_append (named_append named))).closed ?_
  cases step with
  | call _ _ abort => exact .of_abort laws seen owned abort
  | @refused _ who _ _ asks gone kept =>
    obtain rfl : nm = who := by rcases asks with is | is <;> cases is; rfl
    have closed := (TcpRan.row_gone there gone seen).resolve_right (by simp [owned])
    refine (NameKept.of_holders (RowsKept.of_rowsHeld kept).holders).closed fun _ at_ _ => ?_
    exact SlotSome.unique (slotSome_of_read laws (rows_counted there) seen) at_ ▸ closed

/-- A run that begins with a RELEASE, taken or refused, of a name of the log. -/
theorem CallsRan.shut_after_release
    (ran : CallsRan mem deviceMtu opens now host ((.inl (.Release nm, data), answer) :: rest) last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (named : tcpNameId nm ∈ names (toHostLog (project log))) : NameShut mem last nm := by
  obtain ⟨_, _, _, _, -, there, step, onward, more⟩ := ran.split (pre := []) live
  refine (more.nameKept onward.after (named_append (named_append named))).shut ?_
  cases step with
  | call _ _ release => exact .of_release there onward.after release
  | refused asks => rcases asks with is | is <;> cases is

/-- A run in which a SET was refused, with only SETs after it: the connection is over, if the program still holds it
then. -/
theorem CallsRan.closed_after_refused_set {setting : TcpSetting} {why : TcpError} {out : List U8}
    (ran : CallsRan mem deviceMtu opens now host (pre ++ (.inl (.Set nm setting, data), .inl (.Refused why, out)) :: rest) last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (sets : ∀ c ∈ rest, ∃ nm setting data, c.1 = .inl (.Set nm setting, data))
    (owns : RowOwnsName mem last nm) : NameClosed mem last nm := by
  obtain ⟨-, row, read, same, owned⟩ := owns
  obtain ⟨_, after⟩ := ran.related live
  have slot := slotSome_of_read laws (rows_counted after) read
  obtain ⟨_, _, _, _, -, there, step, onward, more⟩ := ran.split live
  cases step with
  | refused asks => rcases asks with is | is <;> cases is
  | call _ _ refused =>
  have quiet : ∀ c ∈ rest, NumbersWithin (fun _ => False) c.1 c.2 := by
    rintro ⟨question, answer⟩ member
    obtain ⟨_, _, _, rfl⟩ := sets _ member
    exact OpensWithin.numbers (by exact nofun) _
  obtain ⟨old, prior, held⟩ := ((RowsHeldBut.of_call laws (rows_counted there) refused trivial).trans
    (more.heldBut onward.after quiet)) _ row slot id
  have closed := held.closed (closed_of_set_refused laws refused prior (held.generation.symm.trans same)
    (held.orphaned.symm.trans owned))
  exact fun _ at_ _ => SlotSome.unique slot at_ ▸ closed

/-- The name an OPEN of the run gave is above the names of the log before the run. -/
theorem CallsRan.opened_above {call : TcpHostCall} {out : List U8}
    (ran : CallsRan mem deviceMtu opens now host (pre ++ (.inl (call, data), .inl (.Named nm, out)) :: post) last)
    (opening : opensCall call = true) (live : TcpRel mem laws config key cookieKey deviceMtu host log events) :
    nm.generation ≠ 0#u64 ∧ ∀ was : TcpName, tcpNameId was ∈ names (toHostLog (project log)) →
      was.generation.val < nm.generation.val := by
  obtain ⟨_, _, _, _, -, there, step, -, -⟩ := ran.split live
  cases step with
  | call _ _ run => exact (TcpTop.opened_above there opening run).imp_right fun above was named => above was (named_append named)

/-- No report before an OPEN of the run is on the name the OPEN gave. -/
theorem CallsRan.not_reported {call : TcpHostCall} {out : List U8} (ran : CallsRan mem deviceMtu opens now host calls last)
    (split : calls = pre ++ (.inl (call, data), .inl (.Named nm, out)) :: post) (opening : opensCall call = true)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) :
    ∀ question report, (question, .inr (.inr (.Up (.Report report)))) ∈ pre → report.name ≠ nm := by
  rintro question report member rfl
  obtain ⟨_, _, rfl⟩ := List.append_of_mem member
  subst split
  rw [List.append_assoc, List.cons_append] at ran
  obtain ⟨_, _, _, _, -, there, step, onward, rest⟩ := ran.split live
  obtain ⟨numbered, above⟩ := rest.opened_above opening onward.after
  cases step with
  | call _ _ pulled =>
  rcases pulled_named there pulled with zero | named
  · exact numbered zero
  · exact lt_irrefl _ (above _ (named_append named))

#print axioms CallsRan.closed_after_abort
#print axioms CallsRan.shut_after_release
#print axioms CallsRan.closed_after_refused_set
#print axioms CallsRan.not_reported

end TcpTop
