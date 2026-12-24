import StackProofs.Top.Glue.PollTcpTableRanConnect
import TcpLayer.Top.Join.OpensWithin

/-! # The host calls of a refused `listen` or `connect`

They are pulled reports, refused OPENs and ABORTs of the handle's own row (`TcpUnopened`). So such a call numbers
no row, and sets no option. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open fictionet_interface_streams.tcp (TcpHostCall)
open TcpLayerTopJoin (NumbersWithin OpensWithin TcpSettleCall TcpSettleAnswer opensCall)

set_option autoImplicit false

namespace StackGlue.Poll

/-- A host call of `listen` or `connect` that opened nothing: a pull, an OPEN that was refused, or an ABORT of the row
`slot`. -/
inductive TcpUnopened (slot : Usize) : TcpSettleCall × TcpSettleAnswer → Prop where
  | pull (pulled) : TcpUnopened slot (.inr (.inr ()), .inr (.inr pulled))
  | refused {call : TcpHostCall} (opens : opensCall call = true) (error) :
    TcpUnopened slot (.inl (call, tcpNoOctets), .inl (.Refused error, []))
  | abort (number) {answer} (said : answer = .Taken ∨ ∃ error, answer = .Refused error) :
    TcpUnopened slot (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (answer, []))

/-- What `listen` and `connect` say of a call before their OPEN. -/
theorem TcpUnopened.of_before {slot : Usize} {c : TcpSettleCall × TcpSettleAnswer} {again : Prop}
    (before : (∃ pulled, c = (.inr (.inr ()), .inr (.inr pulled))) ∨ again ∨
      ∃ number answer, (answer = .Taken ∨ ∃ error, answer = .Refused error) ∧
        c = (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (answer, [])))
    (opens : again → ∃ call error, opensCall call = true ∧ c = (.inl (call, tcpNoOctets), .inl (.Refused error, []))) :
    TcpUnopened slot c := by
  rcases before with ⟨_, rfl⟩ | again | ⟨_, _, said, rfl⟩
  · exact .pull _
  · obtain ⟨_, _, isOpen, rfl⟩ := opens again
    exact .refused isOpen _
  · exact .abort _ said

theorem TcpUnopened.numbers {slot : Usize} {c : TcpSettleCall × TcpSettleAnswer} (unopened : TcpUnopened slot c)
    {opens : Usize → Prop} : NumbersWithin opens c.1 c.2 := by
  cases unopened with
  | pull | refused => trivial
  | abort => exact OpensWithin.numbers (by exact nofun) _

theorem TcpUnopened.not_set {slot : Usize} {c : TcpSettleCall × TcpSettleAnswer} (unopened : TcpUnopened slot c)
    (nm setting data) : c.1 ≠ .inl (.Set nm setting, data) := by
  rintro is
  cases unopened with
  | pull | abort => cases is
  | refused opens => cases is; cases opens

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {ts ts' : sockets.tcp.TcpSockets TM TE B G C O} {handle : sockets.TcpHandle}
  {calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)}
  (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
  (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
include tcpEntries

theorem public_tcp_listen_err_calls {endpoint : sockets.ListenEndpoint} {error}
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts handle endpoint = ok (.Err error, ts'))
    (named : tcpListenCalls tcp ts handle endpoint = ok calls) :
    ∀ c ∈ calls, ∃ slot, sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok slot) ∧ TcpUnopened slot c := by
  obtain ⟨es, _, read, _⟩ := tcpEntries ts.entries
  unfold sockets.tcp_calls.TcpSockets.listen at run
  unfold tcpListenCalls at named
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  rw [row, Std.bind_ok] at named
  cases found with
  | Err _ => cases Library.ok_inj named; exact List.forall_mem_nil _
  | Ok slot =>
    dsimp only at run named
    split at run
    next zero => rw [ite_eq_left zero] at named; cases Library.ok_inj named; exact List.forall_mem_nil _
    next port =>
      rw [ite_eq_right port] at named
      obtain ⟨bound, bound_, run⟩ := Library.bind_ok_inv run
      rw [bound_, Std.bind_ok] at named
      obtain ⟨⟨opened, ts1⟩, open_, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨first, firstNamed, named⟩ := Library.bind_ok_inv named
      rw [open_, Std.bind_ok] at named
      obtain ⟨-, -, -, -, ⟨es1, read1, -, -⟩, calls1⟩ := tcp_open_passive_entries tcpEntries open_ firstNamed read
      cases opened with
      | Ok nm =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).1
      | Err _ =>
        obtain ⟨⟨again, ts2⟩, waited, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨second, secondNamed, named⟩ := Library.bind_ok_inv named
        rw [waited, Std.bind_ok] at named
        have calls2 := (tcp_listen_after_time_wait_entries tcpEntries waited secondNamed read1).2.2.2.2.2
        cases again with
        | Ok nm =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).1
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at named
          cases Library.ok_inj named
          refine fun c mem => ⟨slot, row, ?_⟩
          rcases List.mem_append.mp mem with mem | mem
          · rcases calls1 c mem with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact .pull _
            · exact .refused rfl _
          · rcases calls2 c mem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, said, rfl⟩
            · exact .pull _
            · exact .refused rfl _
            · exact .abort _ said

include laws in
theorem public_tcp_connect_err_calls {cx cx' : iface.context.Context} {remote : sockets.Endpoint}
    {endpoint : sockets.ListenEndpoint} {error}
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts handle cx remote endpoint = ok (.Err error, ts', cx'))
    (named : tcpConnectCalls tcp ts handle cx remote endpoint = ok calls) :
    ∀ c ∈ calls, ∃ slot, sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok slot) ∧ TcpUnopened slot c := by
  obtain ⟨es, _, read, _⟩ := tcpEntries ts.entries
  unfold sockets.tcp_calls.TcpSockets.connect at run
  unfold tcpConnectCalls at named
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  rw [row, Std.bind_ok] at named
  cases found with
  | Err _ => cases Library.ok_inj named; exact List.forall_mem_nil _
  | Ok slot =>
    obtain ⟨state, stateRead, run⟩ := Library.bind_ok_inv run
    obtain ⟨b, flag, run⟩ := Library.bind_ok_inv run
    have from_ : b = tcpConnectFrom state := by cases state <;> exact (Library.ok_inj flag).symm
    subst b
    rw [stateRead, Std.bind_ok] at named
    split at run
    next no => rw [ite_eq_right no] at named; cases Library.ok_inj named; exact List.forall_mem_nil _
    next yes =>
      rw [ite_eq_left yes] at named
      obtain ⟨ends, picked, run⟩ := Library.bind_ok_inv run
      obtain ⟨chosen, branch, run⟩ := Library.bind_ok_inv run
      rw [picked, Std.bind_ok, branch, Std.bind_ok] at named
      cases chosen with
      | Break _ => cases Library.ok_inj named; exact List.forall_mem_nil _
      | Continue val =>
        obtain ⟨source, drawn⟩ := val
        obtain ⟨⟨cx1, port⟩, draw, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have drew : tcpConnectPort cx endpoint drawn = ok (cx1, port) := by
          unfold tcpConnectPort
          split at draw
          next yes =>
            obtain ⟨⟨_, _⟩, drew, draw⟩ := Library.bind_ok_inv draw
            simp only [Std.uncurry_apply_pair] at draw
            rw [ite_eq_left yes, drew, Std.bind_ok]
            exact draw
          next no => rw [ite_eq_right no]; exact draw
        rw [drew, Std.bind_ok] at named
        obtain ⟨b1, flag1, run⟩ := Library.bind_ok_inv run
        have aborts : b1 = tcpConnectAborts state := by cases state <;> exact (Library.ok_inj flag1).symm
        subst b1
        obtain ⟨ts1, aborted, run⟩ := Library.bind_ok_inv run
        obtain ⟨first, firstNamed, named⟩ := Library.bind_ok_inv named
        rw [aborted, Std.bind_ok] at named
        have before : ts1.entries = ts.entries ∧ ∀ c ∈ first, TcpUnopened slot c := by
          split at aborted
          next yes =>
            rw [ite_eq_left yes] at firstNamed
            obtain ⟨same, -, -, -, -, _, _, rfl, said⟩ := tcp_abort_before_open_entries aborted firstNamed
            refine ⟨same, fun c mem => ?_⟩
            cases List.mem_singleton.mp mem
            exact .abort _ said
          next no =>
            rw [ite_eq_right no] at firstNamed
            cases Library.ok_inj aborted
            cases Library.ok_inj firstNamed
            exact ⟨rfl, List.forall_mem_nil _⟩
        obtain ⟨width, reads, run⟩ := Library.bind_ok_inv run
        obtain ⟨host, sets, run⟩ := Library.bind_ok_inv run
        rw [reads, Std.bind_ok, sets, Std.bind_ok] at named
        obtain ⟨⟨opened, ts2⟩, open_, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨second, secondNamed, named⟩ := Library.bind_ok_inv named
        rw [open_, Std.bind_ok] at named
        have calls2 := (tcp_open_active_entries tcpEntries laws open_ secondNamed (by rw [before.1]; exact read)).2.2.2.2.2
        cases opened with
        | Ok nm =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).1
        | Err _ =>
          cases Library.ok_inj named
          refine fun c mem => ⟨slot, row, ?_⟩
          rcases List.mem_append.mp mem with mem | mem
          · exact before.2 c mem
          · rcases calls2 c mem with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
            · exact .pull _
            · exact .refused rfl _

end StackGlue.Poll
