import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostSet
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Spec.HostCloseSpec

/-! # What the host's calls answer, from the row they name

ABORT, CLOSE, RELEASE and SET on the place `who.row`, which holds `row`. The name holds a connection
when it is the row's name, the row is not released, and it is not CLOSED (`namesLiveRow`). Any other
name is refused with "connection does not exist". -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpEffect TcpLayerTopCloseSpec
open fictionet_interface_streams.tcp (TcpHostAnswer TcpName TcpSetting)

set_option autoImplicit false

namespace TcpLayerAnswers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {who : TcpName} {row : conn.Conn Bf Rn}
  {answer : TcpHostAnswer} {back : Option (conn.Conn Bf Rn) → Rw}

/-- ABORT (RFC 9293 3.10.5) is taken in every state but CLOSED, unless it finds that the time of a
TIME-WAIT is over. -/
theorem abort_answer
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (holds : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows who.row = ok (some row))
    (run : Tcp.host_abort mem s now who = ok (answer, s')) :
    (¬ namesLiveRow who row → answer = .Refused .ConnectionDoesNotExist) ∧
    (namesLiveRow who row → isTimeWaitDue row now = false → answer = .Taken) ∧
    (namesLiveRow who row → isTimeWaitDue row now = true →
      answer = .Refused .ConnectionDoesNotExist) := by
  obtain ⟨given, rows', owed, ran, found, read, -, stale, owned⟩ := host_abort_spec mem rows s now who
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (run.symm.trans ran)
  obtain rfl := Library.ok_inj (read.symm.trans holds)
  by_cases is_ : ownsName row who.generation
  · obtain ⟨over, ongoing⟩ := owned row rfl is_
    cases due : isTimeWaitDue row now with
    | true =>
      exact ⟨fun _ => (over due).1, fun _ no => (Bool.noConfusion no), fun _ _ => (over due).1⟩
    | false =>
      obtain ⟨result, next, aborted, -, -, taken, refused⟩ := ongoing due
      obtain ⟨result', next', aborted', closed, live⟩ := abort_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if row.now.val < now.val then now else row.now }
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (aborted'.symm.trans aborted)
      refine ⟨fun dead => ?_, fun alive _ => taken (live alive.1).1, fun _ no => Bool.noConfusion no⟩
      have state : row.incarnation.state = .Closed := by
        by_contra open_
        exact dead ⟨open_, is_⟩
      obtain ⟨told, same, is⟩ := refused _ (closed state).1
      rw [tcp_error_of_eq] at same
      obtain rfl := Library.ok_inj same
      exact is
  · exact ⟨fun _ => (stale row rfl is_).1, fun alive => absurd alive.2 is_,
      fun alive => absurd alive.2 is_⟩

/-- CLOSE (RFC 9293 3.10.4) on a connection: "connection closing" once our FIN is queued or sent. -/
theorem close_answer
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (holds : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows who.row = ok (some row))
    (run : Tcp.host_close mem s now who = ok (answer, s')) :
    (¬ ownsName row who.generation → answer = .Refused .ConnectionDoesNotExist) ∧
    (ownsName row who.generation → row.send.fin ≠ .None → answer = .Refused .ConnectionClosing) ∧
    (ownsName row who.generation → row.send.fin = .None → row.incarnation.state = .Closed →
      answer = .Refused .ConnectionDoesNotExist) ∧
    (ownsName row who.generation → row.send.fin = .None → row.incarnation.state ≠ .Closed →
      ¬ ClosingState row.incarnation.state → answer = .Taken) := by
  obtain ⟨given, rows', owed, ran, found, read, -, stale, owned⟩ := host_close_spec mem rows s now who
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (run.symm.trans ran)
  obtain rfl := Library.ok_inj (read.symm.trans holds)
  by_cases is_ : ownsName row who.generation
  swap
  · exact ⟨fun _ => (stale row rfl is_).1, fun is => absurd is is_, fun is => absurd is is_,
      fun is => absurd is is_⟩
  obtain ⟨result, next, closed, -, -, taken, refused⟩ := owned row rfl is_
  obtain ⟨result', next', closed', fin, gone, -, listen, synSent, half, established⟩ := close_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := if row.now.val < now.val then now else row.now }
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (closed'.symm.trans closed)
  refine ⟨fun no => absurd is_ no, fun _ sent => ?_, fun _ none_ state => ?_,
    fun _ none_ open_ notClosing => taken ?_⟩
  · obtain ⟨told, same, is⟩ := refused _ (fin sent).1
    rw [tcp_error_of_eq] at same
    obtain rfl := Library.ok_inj same
    exact is
  · obtain ⟨told, same, is⟩ := refused _ (gone none_ state).1
    rw [tcp_error_of_eq] at same
    obtain rfl := Library.ok_inj same
    exact is
  · cases state : row.incarnation.state with
    | Closed => exact absurd state open_
    | Listen => exact (listen none_ state).1
    | SynSent => exact (synSent none_ state).1
    | SynReceived => exact (half none_ (.inl state)).1
    | CloseWait => exact (half none_ (.inr state)).1
    | Established => exact (established none_ state).1
    | FinWait1 | FinWait2 | Closing | LastAck | TimeWait =>
      rw [state] at notClosing
      exact absurd trivial notClosing

/-- RELEASE is taken on every connection the name holds. -/
theorem release_answer
    (holds : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows who.row = ok (some row, back))
    (run : Tcp.host_release mem s now who = ok (answer, s')) :
    (¬ namesLiveRow who row → answer = .Refused .ConnectionDoesNotExist) ∧
    (namesLiveRow who row → answer = .Taken) := by
  rw [Tcp.host_release_eq] at run
  obtain ⟨⟨found, restore⟩, named, run⟩ := Library.bind_ok_inv run
  rw [uncurry_apply_pair] at run
  cases (named_mut_effect mem s who found restore).mp named with
  | missing lookup =>
    obtain ⟨none_, -⟩ := Library.ok_pair_inj (lookup.symm.trans holds)
    cases none_
  | stale lookup expired =>
    obtain ⟨same, -⟩ := Library.ok_pair_inj (lookup.symm.trans holds)
    obtain rfl := Option.some.inj same
    exact ⟨fun _ => (Library.ok_pair_inj run).1.symm, fun alive => absurd alive expired⟩
  | live lookup current =>
    obtain ⟨same, -⟩ := Library.ok_pair_inj (lookup.symm.trans holds)
    obtain rfl := Option.some.inj same
    obtain ⟨closed, -, run⟩ := Library.bind_ok_inv run
    exact ⟨fun dead => absurd current dead, fun _ => (Library.ok_pair_inj run).1.symm⟩

/-- SET is taken on every connection the name holds. -/
theorem set_answer {setting : TcpSetting}
    (holds : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows who.row = ok (some row, back))
    (run : Tcp.host_set mem s now who setting = ok (answer, s')) :
    (¬ namesLiveRow who row → answer = .Refused .ConnectionDoesNotExist) ∧
    (namesLiveRow who row → answer = .Taken) := by
  refine ⟨fun dead => ?_, fun alive => ?_⟩
  · have refused := TcpLayerHostSet.host_set_refused mem s now who setting holds
      (by by_contra both; push Not at both; exact dead ⟨both.2, both.1⟩)
    exact (Library.ok_pair_inj (run.symm.trans refused)).1
  · have named := (matchesName_iff row who.generation).mpr alive.2
    rw [TcpEffect.Tcp.host_set_eq, holds, bind_ok] at run
    simp only [uncurry_apply_pair, conn.Conn.matches_name_eq, named] at run
    have open_ := alive.1
    cases state : row.incarnation.state
    case Closed => exact absurd state open_
    all_goals
      simp only [state, bind_ok] at run
      obtain ⟨clock, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨stamps, -, run⟩ := Library.bind_ok_inv run
      cases stamps
      · exact (Library.ok_pair_inj run).1.symm
      · obtain ⟨offset, -, run⟩ := Library.bind_ok_inv run
        exact (Library.ok_pair_inj run).1.symm

end TcpLayerAnswers
