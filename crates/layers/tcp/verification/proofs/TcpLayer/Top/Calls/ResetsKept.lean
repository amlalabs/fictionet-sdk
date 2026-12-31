import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Effect.Tcp.HostSet
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Top.Answers.InPlace
import TcpLayer.Top.Calls.OpenKeeps

/-! # Calls that queue no reset

A refused OPEN, a passive OPEN of a row that owes none, a setting and an ABORT leave the queue of the resets the host
owes as long as it was. An ABORT owes its reset on the row. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin TcpLayerAnswers
open TcpLayerStepClock
open fictionet_interface_streams.tcp (TcpError TcpHostCall TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s next : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle} {now : U64} {data : Slice U8}
  {read : List U8}

theorem open_refused_owed_len (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {call : TcpHostCall}
    {e : TcpError} (opens : opensCall call = true)
    (run : inPlaceCall mem s now (call, data) = ok ((.Refused e, read), next)) : next.owed_len = s.owed_len := by
  cases call <;> cases opens <;>
  · obtain ⟨⟨_, _⟩, host, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rw [open_refused_clock rel rfl host]

theorem abort_owed_len {nm : TcpName} {answer}
    (run : inPlaceCall mem s now (.Abort nm, data) = ok ((answer, read), next)) : next.owed_len = s.owed_len := by
  obtain ⟨_, _, rfl⟩ := TcpLayerGeneration.host_abort_only (in_place_call run)
  rw [stepped_eq]

/-- A passive OPEN moves the reset that the row owes to the queue, and this row owes none. -/
theorem open_passive_owed_len {at_ : Usize} {port : U16} {bound} {answer} (laws : TcpStorageLaws mem)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (none_ : ∀ row, SlotSome mem s at_ row → row.reset = .None)
    (run : inPlaceCall mem s now (.OpenPassive at_ port bound, data) = ok ((answer, read), next)) :
    next.owed_len = s.owed_len := by
  have run := in_place_call run
  rw [stepped_eq] at run
  have kept {last} (flush : Tcp.flush_row_reset mem { s with clock := effNow s now } at_ = ok last) :
      last.owed_len = s.owed_len := by
    cases (TcpLayerFlushRowReset.flush_row_reset_effect mem _ at_ last).mp flush with
    | vacant | quiet => rfl
    | owed lent owes =>
      obtain ⟨_, _, seen, again⟩ := laws.rows.1 s.rows at_
      cases congrArg Prod.fst (Library.ok_inj (again.symm.trans lent))
      cases owes.symm.trans (none_ _ (slotSome_of_read laws counted seen))
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem _ at_ port bound _ _).mp run with
  | unfilled | refused | busy => rfl
  | gone _ _ _ _ flush | opened _ _ _ _ flush | failed _ _ _ _ flush => exact (kept flush :)

theorem set_owed_len {nm : TcpName} {setting} {answer}
    (run : inPlaceCall mem s now (.Set nm setting, data) = ok ((answer, read), next)) : next.owed_len = s.owed_len := by
  obtain ⟨_, rfl⟩ := TcpLayerGeneration.host_set_only (in_place_call run)
  rw [stepped_eq]

end TcpTop
