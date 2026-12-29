import TcpLayer.Top.Calls.NameOver
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.TimedOut

/-! # A dial that heard only the answer to its SYN, and has no time limit, lasts three minutes

`AnsweredOnly record`: since before the answer came the program set no time limit and no keep-alives, and after it the record
heard nothing. `AnsweredOnly.waited`: when such a connection is over, a millisecond over three minutes passed since one of its
segments. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

section Record

variable {Message : Type} {a b : List (Tagged Message)}

/-- All that the record was given is octets to send. -/
def OnlySends (record : List (Tagged Message)) : Prop := ∀ given ∈ givenOn record, ∃ octets, given = .octets octets

theorem OnlySends.limits (sends : OnlySends a) : limitsOf a = [] :=
  List.filterMap_eq_nil_iff.mpr fun _ inside => by obtain ⟨_, rfl⟩ := sends _ inside; rfl

theorem OnlySends.probes (sends : OnlySends a) : probesOf a = [] :=
  List.filterMap_eq_nil_iff.mpr fun _ inside => by obtain ⟨_, rfl⟩ := sends _ inside; rfl

theorem OnlySends.left (sends : OnlySends (a ++ b)) : OnlySends a := fun given inside =>
  sends given (by rw [givenOn_append]; exact List.mem_append_left _ inside)

/-- When the record had heard nothing and was not over, no time limit was set and keep-alives were off. After that it was
given nothing but octets to send, and it heard no more than the answer to its SYN. -/
structure AnsweredOnly (record : List (Tagged Message)) : Prop where
  settings : ∃ before after, record = before ++ after ∧ (∀ x ∈ before, ¬ Heard x.ev ∧ ¬ Closes x.ev) ∧
    (limitsOf before).getLast?.getD none = none ∧ (probesOf before).getLast?.getD false = false ∧ OnlySends after
  answers : AnswersHeard record
  finless : Finless record

/-- It stays so when the record goes on with SENDs and the answer. -/
theorem AnsweredOnly.append (alone : AnsweredOnly a) (sends : OnlySends b) (answers : AnswersHeard (a ++ b))
    (finless : Finless (a ++ b)) : AnsweredOnly (a ++ b) := by
  obtain ⟨before, after, rfl, quiet, limits, probes, sent⟩ := alone.settings
  refine ⟨⟨before, after ++ b, List.append_assoc .., quiet, limits, probes, fun given inside => ?_⟩, answers, finless⟩
  rw [givenOn_append] at inside
  exact (List.mem_append.mp inside).elim (sent given) (sends given)

/-- Keep-alives are off from the answer on. -/
theorem AnsweredOnly.keepsOff (alone : AnsweredOnly a) (whole : ∀ x ∈ a, ∀ e, x.ev ≠ .rebuilt e) : KeepsOff a := by
  obtain ⟨before, after, rfl, quiet, -, probes, sent⟩ := alone.settings
  rintro cut ⟨rest, is⟩ ⟨x, there, heard⟩
  rw [keepAliveNow_record fun y inside => whole y (is ▸ List.mem_append_left _ inside)]
  rcases List.append_eq_append_iff.mp is with ⟨more, rfl, -⟩ | ⟨more, rfl, rfl⟩
  · exact ((quiet x (List.mem_append_left _ there)).1 heard).elim
  · rw [probesOf_append, sent.left.probes, List.append_nil, probes]

end Record

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}

theorem AnsweredOnly.waited (alone : AnsweredOnly (subLog (tcpNameId nm) (toHostLog (project l))))
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (named : tcpNameId nm ∈ names (toHostLog (project l)))
    (stays : ∀ x ∈ subLog (tcpNameId nm) (toHostLog (project l)), ¬ UserLeft x.ev) (closed : NameClosed mem s nm) :
    ∃ x ∈ subLog (tcpNameId nm) (toHostLog (project l)), ∃ e, x.ev = .entry e ∧ StartsWait e ∧
      e.time + 180001 ≤ s.clock.val := by
  obtain ⟨_, _, _, _, reads, now, -, over⟩ := unheld_connectionLog rel named closed
  obtain ⟨last, rfl⟩ := last_now reads named now
  obtain ⟨cut, x, rest, t, split, is, opens, y, there, e, read, starts, late⟩ := timed_out reads named alone.answers
    alone.finless stays (alone.keepsOff (no_rebuilt reads alone.answers)) last over
  have passed : t ≤ s.clock.val := rel.record_time_le (by rw [split]; simp) is
  refine ⟨y, split ▸ List.mem_append_left _ there, e, read, starts, ?_⟩
  rcases late with late | ⟨ms, limit, -⟩
  · exact late.trans passed
  obtain ⟨before, after, whole, quiet, limits, -, sent⟩ := alone.settings
  rcases List.append_eq_append_iff.mp (split.symm.trans whole) with ⟨more, rfl, tail⟩ | ⟨more, rfl, rfl⟩
  · cases more with
    | nil => rw [List.append_nil] at limits; cases limits.symm.trans limit
    | cons z more =>
      obtain ⟨rfl, -⟩ := List.cons.inj tail
      exact ((quiet x (by simp)).2 (is ▸ trivial)).elim
  · rw [limitsOf_append, sent.left.limits, List.append_nil] at limit
    cases limits.symm.trans limit

end TcpTop
