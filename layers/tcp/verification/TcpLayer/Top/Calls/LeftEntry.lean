import TcpLayer.Lemmas.RouteFree
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.ProjectCrossed

/-! # The CLOSE, ABORT or RELEASE behind an entry

A CLOSE, ABORT or RELEASE of the user, or a new R2, that a host call puts on the record of a connection is there because
the call asked just that of the connection, and TCP took it (`left_entry`). -/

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
private theorem crossed_of_entry {Message : Type} {log : List (CallsEv Message)} {nm t : Nat} {x : Tagged Message} {user : UserCall}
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
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h : List LayerEvSettle}

/-- **The call behind the entry** asked it of the connection, and TCP took it. -/
theorem left_entry {call : TcpHostCall} {data : Slice U8} {answer : TcpHostAnswer} {out : List U8}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.inl (call, data))), .up (.answer (.inl (answer, out)))]))
    {nm t : Nat} {x : Tagged fictionet_interface_datagrams.IcmpMessage} {user : UserCall}
    (entry : .conn nm x ∈ toHostLog (project es)) (is : x.ev = .entry (.user t user)) (leaves : Leaves user.toAsk) :
    answer = .Taken ∧ ∃ n, tcpNameId n = nm ∧ LeavesCall n call := by
  obtain ⟨⟨ask, left, asked⟩, told⟩ := crossed_of_entry entry is leaves
  obtain ⟨-, above, up, -⟩ := rel.1.step rel'.1
  constructor
  · have taken := base_up (config := config) (deviceMtu := deviceMtu) (key := key) (cookieKey := cookieKey).mpr told
    obtain ⟨_, _, reads, none_, is⟩ := List.forall₂_cons_left_iff.mp up
    rw [is, List.forall₂_nil_left_iff.mp none_, List.mem_singleton] at taken
    subst taken
    cases answer <;> first | rfl | simp [tcpReadingWithSettle, tcpReading] at reads
  · have read (a : Above) (mem : a ∈ (project es).flatMap CallsEv.above) : a = tcpReading.above [] (.call (call, data)) := by
      have mem := above ▸ base_above.mpr mem
      simpa [tookAbove, tcpReadingWithSettle] using mem
    obtain mem | ⟨_, mem⟩ := asked <;> have is := read _ mem <;> cases call <;>
      simp only [tcpReading, Above.call.injEq, Above.opens.injEq, reduceCtorEq] at is
    case inl.Set n _ => exact ⟨n, is.1.symm, leaves_setting (is.2 ▸ left) n⟩
    all_goals grind [Leaves, LeavesCall]

#print axioms left_entry

end TcpTop
