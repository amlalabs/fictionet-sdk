import TcpLayer.Lemmas.Data.User.Helpers.TcpTopRelSnocHostRefusedWith
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.InPlace.Step

/-! # A call refused before the row is written

CLOSE and ABORT by place answer "does not exist" on a CLOSED row before they write the time to it: the
host's clock steps to the time of the call, and every row stays. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopRowsInvPlus TcpLayerTopDataUserHelpers
open TcpLayerStepClock (stepped effNow stepped_eq stepped_clock effNow_val)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- The calls that the host makes for it send nothing but the reset of an ABORT. -/
theorem TcpRel.refused_steps (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) (now : U64)
    {q : HostQ} {who : Nat} {asked : UserAsk} {err : fictionet_interface_streams.tcp.TcpError} {why : CallError}
    (asks : ∀ us, tcpReading.above us (.call q) = .call who asked) (other : asked ≠ .receive)
    (unread : ∀ nm count, q.1 ≠ .ReceiveRead nm count) (told : tcpErrorMatches err why) (out : List U8) :
    let r := tcpForm config key cookieKey deviceMtu
    ∃ es, TcpRel mem laws config key cookieKey deviceMtu (stepped s now) (log ++ es)
        (h ++ [.above (.call (.inl q)), .up (.answer (.inl (.Refused err, out)))]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) ∧ OnlyAborts (project es) := by
  have dials : ¬ MayOpen (.above (.call q)) := by
    obtain ⟨call, _⟩ := q
    cases call with
    | OpenActive => exact nomatch asks []
    | _ => exact id
  have rows : (stepped s now).rows = s.rows := by rw [stepped_eq]
  refine OpenResolutionRelWithSettle.of_in_place now rel dials
    (by rw [stepped_eq]; exact .of_same rfl rfl rfl) (.of_rows rows) ((RowsKept.of_rows rows).taken (taken := 0))
    (.of_rows (fun _ _ => rfl) rows)
    fun lasting base names => ?_
  obtain ⟨cs, reads, inv, notBefore, due, records⟩ := base.witness_records
  obtain ⟨after, timed, onTime, reads1, inv1, notBefore1, due1⟩ :=
    tcpTopRel_snoc_hostRefused_with (s' := stepped s now) base.toRel reads inv notBefore due now
      (effNow s now) q err why out who (effNow_val s now) told ⟨asked, asks _⟩
      (fun same => (other (Above.call.inj ((asks _).symm.trans same)).2).elim)
      (stepped_clock s now) (by rw [stepped_eq]) (by rw [stepped_eq]) (by rw [stepped_eq]) (by rw [stepped_eq])
      (by rw [stepped_eq]) (by rw [stepped_eq]) (by rw [stepped_eq]) (by rw [stepped_eq]) (by rw [stepped_eq])
      (by rw [rows]) (.inl fun i => by rw [rows])
      (by rw [stepped_eq]) (by rw [stepped_eq]) (by rw [stepped_eq])
  exact ⟨_, .of_step after ⟨cs, reads1, inv1, notBefore1, due1, fun old =>
      recordsInv_of_rows old (by rw [rows]) fun i => by rw [rows]⟩ records, timed, onTime,
    names.of_call lasting base.toRel after
      (.of_rowsKept (.of_rows rows) (fun _ _ is => nomatch is) fun _ _ is => nomatch is)
      (fun nm count is => (unread nm count is).elim) (names.opened.of_hostless rfl), .one rfl⟩

theorem TcpRel.of_refused (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) (now : U64)
    {q : HostQ} {who : Nat} {asked : UserAsk} {err : fictionet_interface_streams.tcp.TcpError} {why : CallError}
    (asks : ∀ us, tcpReading.above us (.call q) = .call who asked) (other : asked ≠ .receive)
    (unread : ∀ nm count, q.1 ≠ .ReceiveRead nm count) (told : tcpErrorMatches err why) (out : List U8) :
    let r := tcpForm config key cookieKey deviceMtu
    ∃ es, TcpRel mem laws config key cookieKey deviceMtu (stepped s now) (log ++ es)
        (h ++ [.above (.call (.inl q)), .up (.answer (.inl (.Refused err, out)))]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) :=
  (rel.refused_steps now asks other unread told out).imp fun _ ⟨after, timed, onTime, _⟩ => ⟨after, timed, onTime⟩

end TcpTop
