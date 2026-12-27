import TcpLayer.Lemmas.RouteFree
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.ProjectCrossed

/-! # The CLOSE, ABORT or RELEASE behind an entry

A CLOSE, ABORT or RELEASE of the user, or a new R2, that a step puts on the record of a connection is there because
a call of the step asked just that of the connection, and TCP took it (`left_entry`). -/

open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin
open Aeneas.Std (U8 U32 Slice)
open fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpHostCall TcpHostAnswer TcpName)

set_option autoImplicit false

namespace TcpTop

/-- The user lets the connection go, or sets when TCP gives it up. -/
def Leaves : UserAsk → Prop
  | .close | .release | .abort | .setR2 _ => True
  | _ => False

/-- The call asks this of the connection `n`. -/
def LeavesCall (n : TcpName) : TcpHostCall → Prop
  | .Close m | .Release m | .Abort m | .Set m (.R2Ms _) => m = n
  | _ => False

private theorem leaves_setting {setting : fictionet_interface_streams.tcp.TcpSetting}
    (leaves : Leaves (tcpSettingAsk setting)) (n : TcpName) : LeavesCall n (.Set n setting) := by
  unfold tcpSettingAsk at leaves
  (repeat' split at leaves) <;> first | exact leaves.elim | rfl

/-- The event of the log behind such an entry took the call and told the user so. -/
private theorem crossed_of_entry {Message : Type} {log : List (CallsEv Message)} {nm t : Nat} {x : Tagged Message}
    {user : UserCall}
    (entry : .conn nm x ∈ toHostLog log) (is : x.ev = .entry (.user t user)) (leaves : Leaves user.toAsk) :
    (∃ ask, Leaves ask ∧ (.call nm ask ∈ log.flatMap CallsEv.above ∨ ∃ o, .opens o ask ∈ log.flatMap CallsEv.above)) ∧
      .user nm .taken ∈ log.flatMap CallsEv.up := by
  obtain ⟨pair, opens, _⟩ := x
  obtain rfl := is
  induction log with
  | nil => cases entry
  | cons e rest ih =>
    simp only [List.flatMap_cons, List.mem_append]
    by_cases later : .conn nm ⟨pair, opens, .entry (.user t user)⟩ ∈ toHostLog rest
    · grind
    cases e with
    | host e =>
      obtain rfl := (List.mem_cons.mp entry).resolve_right later
      cases opens <;> cases user <;> first | exact leaves.elim | grind [CallsEv.above, CallsEv.up, HostEv.above, HostEv.up,
        Tagged.above, Tagged.up, TcpProtoSpec.Ev.above, TcpProtoSpec.Ev.up, TcpProtoSpec.Ev.isOpen, Leaves, UserCall.toAsk]
    | _ =>
      simp only [toHostLog, List.mem_cons, List.mem_append, later, or_false, HostEv.conn.injEq, reduceCtorEq] at entry
      all_goals grind [CallsEv.above, CallsEv.up, Leaves]

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h xs : List LayerEvSettle}

/-- **Behind the entry is a call** of the step that asked it of the connection, and an answer that TCP took it. -/
theorem left_entry (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    {nm t : Nat} {x : Tagged fictionet_interface_datagrams.IcmpMessage} {user : UserCall}
    (entry : .conn nm x ∈ toHostLog (project es)) (is : x.ev = .entry (.user t user)) (leaves : Leaves user.toAsk) :
    ∃ n call data out, .above (.call (.inl (call, data))) ∈ xs ∧ .up (.answer (.inl (.Taken, out))) ∈ xs ∧
      tcpNameId n = nm ∧ LeavesCall n call := by
  obtain ⟨⟨ask, left, asked⟩, told⟩ := crossed_of_entry entry is leaves
  obtain ⟨a, asked, crossed⟩ : ∃ a, (a = .call nm ask ∨ ∃ o, a = .opens o ask) ∧
      a ∈ (project es).flatMap CallsEv.above :=
    asked.elim (fun mem => ⟨_, .inl rfl, mem⟩) fun ⟨o, mem⟩ => ⟨_, .inr ⟨o, rfl⟩, mem⟩
  obtain ⟨-, above, up, -⟩ := rel.1.step rel'.1
  obtain ⟨out, taken⟩ : ∃ out, .answer (.inl (.Taken, out)) ∈ ups xs := by
    obtain ⟨i, inside, at_⟩ := List.getElem_of_mem (base_up.mpr told)
    have reads := up.get (up.length_eq ▸ inside) inside
    have mem := List.get_mem (ups xs) ⟨i, up.length_eq ▸ inside⟩
    rw [List.get_eq_getElem (l := es.flatMap _), at_] at reads
    generalize (ups xs).get _ = u at reads mem
    match u with
    | .answer (.inl (answer, out)) =>
      cases answer <;> first | exact ⟨out, mem⟩ | simp [tcpReadingWithSettle, tcpReading] at reads
    | .answer (.inr (.inr (.Up notice))) | .record notice =>
      cases notice <;> simp [tcpReadingWithSettle, tcpReading] at reads
    | .answer (.inr (.inl _)) | .answer (.inr (.inr .Nothing)) | .answer (.inr (.inr .Taken)) | .never _ => cases reads
  obtain ⟨_, w, inside, reads⟩ | none_ := TcpLayerTopRouteFree.mem_tookAbove _ _ _ (above ▸ base_above.mpr crossed)
  · match w with
    | .unit rq _ | .request rq => exact nomatch rq
    | .call (.inr (.inl _)) | .call (.inr (.inr _)) => cases reads
    | .refusal _ =>
      -- A refused report reads as an ABORT of the name 0, which no connection has.
      obtain rfl := TcpSettleAbove.base.inj reads
      obtain ⟨-, _, base, -⟩ := rel'
      obtain ⟨_, -, ⟨rows, -⟩, -⟩ := base.witness
      have onLog : HostEv.conn nm x ∈ toHostLog (project (l ++ es)) := by
        rw [project_append, toHostLog_append]; exact List.mem_append_right _ entry
      obtain ⟨who, rfl, given, -⟩ := rows.names_given nm (mem_names_of_conn_mem onLog)
      simp only [tcpReading, Above.call.injEq, reduceCtorEq, exists_false, or_false, tcpNameId] at asked
      omega
    | .call (.inl (call, data)) =>
      obtain rfl := TcpSettleAbove.base.inj reads
      suffices ∃ n, tcpNameId n = nm ∧ LeavesCall n call from
        this.imp fun n is => ⟨call, data, out, inside,
          (List.mem_filterMap.mp taken).elim fun e ⟨mem, up⟩ => by cases e <;> cases up; exact mem, is⟩
      cases call <;> simp only [tcpReading, Above.call.injEq, Above.opens.injEq, reduceCtorEq,
        false_or, exists_false, or_false] at asked
      case Set n _ => exact ⟨n, asked.1, leaves_setting (asked.2 ▸ left) n⟩
      all_goals grind [Leaves, LeavesCall]
  · cases none_

#print axioms left_entry

end TcpTop
