import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Accept.TcpHandleRow
import StackProofs.Top.Glue.PollTcpTableRanCloseEntries
import StackProofs.Top.Glue.PollTcpTableRanSettings

/-! # The step law for `set_options`, `remove_tcp` and `release_tcp` answering `Ok ()`

A socket without a connection leaves no row behind: the settlement in `free_if_settled` lets it go
(`ProgramOf.settled_unopened`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostAnswer)
open TcpLayerTopJoin (NumbersKept OpensWithin TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings} {handle : sockets.TcpHandle}

/-- `setTcpOptions` answering `Ok ()`. -/
theorem keepsProgram_setTcpOptions_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (asked : sockets.tcp.TcpOptions) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.set_options p.tcp before.sockets.tcp handle asked = ok (.Ok (), next)) :
    KeepsProgram codeOffsets s
      (PublicCall.setTcpOptions (p := p) (before := before) handle minted asked (.Ok ()) next ran) := by
  rw [StackEffect.tcp_view_set_options] at ran
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, named, made⟩ := public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) ran
  obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
  rw [seen_] at tells ⊢
  obtain ⟨old, settings, written, taken, sets⟩ := tcp_options_written minted ran named
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨held, rfl, -, -, runs⟩ := told_
  have onRow : ∀ c ∈ calls, OnRow (UScalar.cast .Usize handle.row) c := fun c mem => by
    have within := (made.1.within c mem).mono (more := (· = UScalar.cast .Usize handle.row)) fun _ => False.elim
    obtain ⟨_, _, _, -, rfl⟩ := sets c mem
    exact ⟨fun _ _ _ is => by cases is; rfl, nofun, within⟩
  refine stands.keeps_written reached (by exact named) made.grew stands.tableFrom made onRow shown tells clock rfl
    { Program.SameUdp.refl g with } stands.program.tcpTable (.refl _ _) written ?_ rfl stands.program.tcpOnce
    { kept := fun _ => ⟨written.was.2.2, (stands.program.tcp handle old written.was).with_options written.epoch taken⟩
      gone := fun not_ => (not_ held).elim
      unreported := fun _ _ => reportsOn_nil fun _ _ mem => by obtain ⟨_, _, _, -, is⟩ := sets _ mem; cases is
      over := stands.over_after reached made.grew rfl rfl
      shown := stands.shown_after reached made.grew rfl rfl (k := handle) (taken := [])
        (fun _ _ c mem => (made.1.within c mem).mono fun _ => False.elim)
        fun _ _ => gave_nothing fun _ _ _ _ mem => by obtain ⟨_, _, _, -, is⟩ := sets _ mem; cases is
      ahead := fun nm has => (stands.program.ahead handle old nm written.was has).ran stands.tableFrom stands.holds
        made (List.prefix_append _ _) fun _ _ _ _ mem => by obtain ⟨_, _, _, -, is⟩ := sets _ mem; cases is
      runs := fun nm has => by simpa [put] using runs nm has }
  constructor <;> intro k ne <;> simp_all [put]

/-! ## The socket given up -/

private theorem _root_.StackGlue.Poll.TcpClearCall.onRow {slot : Usize} {c : TcpSettleCall × TcpSettleAnswer}
    (is : TcpClearCall p.tcp slot c) : OnRow slot c := by
  cases is with
  | pull => exact ⟨nofun, nofun, trivial⟩
  | back => exact ⟨nofun, nofun, OpensWithin.numbers (by exact rfl) _⟩

/-- The calls of `remove`. -/
private theorem remove_onRow {who : TcpName} {answer : TcpHostAnswer} {slot : Usize} {settled : Bool}
    {clears : List (TcpSettleCall × TcpSettleAnswer)} (cleared : ∀ c ∈ clears, TcpClearCall p.tcp slot c) :
    ∀ c ∈ (.inl (.Abort who, tcpNoOctets), .inl (answer, [])) ::
      (clears ++ [(.inr (.inl (slot, none)), .inr (.inl settled))]), OnRow slot c :=
  List.forall_mem_cons.mpr ⟨⟨nofun, nofun, OpensWithin.numbers (by exact nofun) _⟩, List.forall_mem_append.mpr
    ⟨fun c mem => (cleared c mem).onRow, List.forall_mem_singleton.mpr
      ⟨nofun, nofun, OpensWithin.numbers (by exact rfl) _⟩⟩⟩

/-- None before the settlement gives a name. -/
private theorem remove_unnamed {slot : Usize} {number : U64} {answer : TcpHostAnswer}
    {clears : List (TcpSettleCall × TcpSettleAnswer)} (said : answer = .Taken ∨ ∃ e, answer = .Refused e)
    (cleared : ∀ c ∈ clears, TcpClearCall p.tcp slot c) :
    ∀ c ∈ (.inl (.Abort ⟨slot, number⟩, tcpNoOctets), .inl (answer, [])) :: clears,
      ∀ who octets, c.2 ≠ .inl (.Named who, octets) :=
  List.forall_mem_cons.mpr ⟨(TcpUnopened.abort (asks := fun _ => True) trivial number said).unnamed,
    fun c mem => (cleared c mem).unnamed⟩

/-- A settlement that let nothing go, after calls that gave no name: the socket had a connection, and each row has the
generation it had, or was cleared. -/
private theorem StandsWith.left_by_settlement {o : Offsets} {n : Nat} {m : PublicModel p} {g : Program} {r : Records}
    (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64) {slot : Usize}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot)) {opens : Usize → Prop}
    {next : p.TcpTable} {pre : List (TcpSettleCall × TcpSettleAnswer)}
    (made : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp
      (pre ++ [(.inr (.inl (slot, none)), .inr (.inl false))]) next)
    (unnamed : ∀ c ∈ pre, ∀ who octets, c.2 ≠ .inl (.Named who, octets)) :
    g.nm handle ≠ none ∧ NumbersKept p.tcp.fictionet_layer_tcpmemoryMemoryInst (fun _ => False) before.sockets.tcp.host
      next.host := by
  refine ⟨fun unopened => ?_, stands.reached.tcpLive.numbers made
    (List.forall_mem_append.mpr ⟨unnamed, List.forall_mem_singleton.mpr nofun⟩)⟩
  cases stands.program.settled_unopened stands.reached.tcpLive stands.table minted row made unnamed unopened

/-- The ledger after `removeTcp` and `releaseTcp`: the entry `new` is of no handle, and it is in state Leaving only
when the socket had a connection. -/
private theorem keeps_withoutTcp {next : p.Sockets} {call : PublicCall p before { before with sockets := next }}
    {opens : Usize → Prop} {n : Nat} {m : PublicModel p} {g told : Program} {r : Records} {step : Step} {tcpNow : Nat}
    {steps : List TcpLayerTopJoin.TcpSettleEv} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    {old new : sockets.TcpEntry} (stands : StandsWith codeOffsets s n before m g r)
    (reached : PublicReached p { before with sockets := next } (m.tcpRan steps calls)) (named : call.TcpCallsOf calls)
    (made : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp calls next.tcp)
    (onRow : ∀ c ∈ calls, OnRow (UScalar.cast .Usize handle.row) c) (shown : StepOf call step)
    (tells : TellsOne codeOffsets s r
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } g told step)
    (clock : TcpClock g step tcpNow) (udp : next.udp = before.sockets.udp)
    (written : TcpRowWritten before.sockets next handle calls old new) (freed : new.tag = 0#u64)
    (left : new.state = .Leaving → g.nm handle ≠ none ∧ NumbersKept p.tcp.fictionet_layer_tcpmemoryMemoryInst
      (fun _ => False) before.sockets.tcp.host next.tcp.host)
    (toldIs : told = g.withoutTcp handle) :
    ProgramOf codeOffsets s { before with sockets := next }
      (told.after codeOffsets s step (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
        { tcpLog := steps, tcpEvents := tcpHostEvents calls } tcpNow)
      (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) := by
  subst toldIs
  have unnamed : (g.withoutTcp handle).nm handle = none := by simp [Program.withoutTcp, put]
  refine stands.keeps_written reached (by exact named) made.grew stands.tableFrom made onRow shown tells clock udp
    { Program.SameUdp.refl g with } stands.program.tcpTable (.refl _ _) written ?_ rfl (stands.program.tcpOnce.filter _)
    { kept := fun held => by simp [Program.withoutTcp] at held
      gone := fun _ => ⟨freed, unnamed, fun leaves => ?_⟩
      unreported := fun _ has => nomatch unnamed.symm.trans has
      over := fun _ has => nomatch unnamed.symm.trans has
      shown := fun some_ => by simp [Program.withoutTcp, put] at some_
      ahead := fun _ has => nomatch unnamed.symm.trans has
      runs := fun _ has => nomatch unnamed.symm.trans has }
  · constructor <;> intro k ne <;> simp_all [Program.withoutTcp, put]
  · obtain ⟨some_, same⟩ := left leaves
    obtain ⟨nm, has⟩ := Option.ne_none_iff_exists'.mp some_
    exact ⟨(handle.row, nm), by simp [Program.withoutTcp, has], rfl, (stands.program.left_row stands.table has).step same id⟩

/-- `removeTcp` answering `Ok ()`. -/
theorem keepsProgram_removeTcp_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (next : p.Sockets)
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (.Ok (), next)) :
    KeepsProgram codeOffsets s
      (PublicCall.removeTcp (p := p) (before := before) handle minted (.Ok ()) next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, named, made⟩ := public_tcp_remove_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    p.storage.tcpLayer.rows p.storage.tcpMemory ran
  obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
  rw [seen_] at tells ⊢
  obtain ⟨es, _, entries, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
  obtain ⟨same_, -, -, epoch, slot, es', number, _, clears, settled, row, shape, said, cleared, entries', length, here,
    others⟩ := public_tcp_remove_ok_entries p.storage.tcpEntries ran named entries
  obtain ⟨old, was, written⟩ := TcpRowWritten.of_entries minted row entries entries' length others epoch
  obtain ⟨new, now, freed, -, -, generation, state⟩ := here old was
  have told_ := tells.1
  rw [shown.said] at told_
  refine keeps_withoutTcp stands reached (by exact named) made ?_ shown tells clock (congrArg (·.udp) same_)
    (written new now generation) freed (fun left => ?_) told_.2.2
  · rw [shape, ← tcp_row_of_slot row]; exact remove_onRow cleared
  · rw [shape] at made
    cases settled with
    | true => cases left.symm.trans state
    | false => exact stands.left_by_settlement minted row (pre := _ :: clears) made (remove_unnamed said cleared)

/-- `releaseTcp` answering `Ok ()`. -/
theorem keepsProgram_releaseTcp_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (next : p.Sockets)
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (.Ok (), next)) :
    KeepsProgram codeOffsets s
      (PublicCall.releaseTcp (p := p) (before := before) handle minted (.Ok ()) next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, named, made⟩ := public_tcp_release_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    p.storage.tcpLayer.rows p.storage.tcpMemory ran
  obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
  rw [seen_] at tells ⊢
  obtain ⟨es, _, entries, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
  obtain ⟨same_, -, -, epoch, slot, es', row, entries', length, here, others, ways⟩ :=
    public_tcp_release_ok_entries p.storage.tcpEntries ran named entries
  obtain ⟨old, was, written⟩ := TcpRowWritten.of_entries minted row entries entries' length others epoch
  obtain ⟨new, now, freed, -, -, generation, -⟩ := here old was
  have told_ := tells.1
  rw [shown.said] at told_
  refine keeps_withoutTcp stands reached (by exact named) made ?_ shown tells clock (congrArg (·.udp) same_)
    (written new now generation) freed (fun left => ?_) told_.2.1
  · rw [← tcp_row_of_slot row]
    rcases ways with ⟨nm, on, _, rfl, cleared⟩ | ⟨first, _, _, _, _, before_, rfl, -, cleared, -⟩
    · have has := Library.ok_inj ((stands.program.tcp_name_at minted row).symm.trans on)
      refine List.forall_mem_cons.mpr ⟨⟨nofun, nofun, fun _ is => ?_⟩, fun c mem => (cleared c mem).onRow⟩
      cases is
      rw [(stands.program.tcpTable.name_row has).2, tcp_row_of_slot row]
    · refine List.forall_mem_append.mpr ⟨?_, remove_onRow cleared⟩
      rcases before_ with ⟨rfl, -⟩ | ⟨_, -, rfl⟩
      · exact List.forall_mem_nil _
      · exact List.forall_mem_singleton.mpr ⟨nofun, nofun, trivial⟩
  · rcases ways with ⟨nm, on, _, rfl, cleared⟩ | ⟨first, _, _, _, settled, before_, shape, said, cleared, free⟩
    · have has := Library.ok_inj ((stands.program.tcp_name_at minted row).symm.trans on)
      exact ⟨fun unopened => (nomatch has.symm.trans unopened), stands.reached.tcpLive.numbers made
        (List.forall_mem_cons.mpr ⟨nofun, fun c mem => (cleared c mem).unnamed⟩)⟩
    · rw [shape, ← List.cons_append, ← List.append_assoc] at made
      obtain rfl : settled = false := by
        cases settled with
        | false => rfl
        | true =>
          obtain ⟨_, again, free⟩ := free rfl old was
          cases Option.some.inj (now.symm.trans again)
          cases left.symm.trans free
      refine stands.left_by_settlement minted row made (List.forall_mem_append.mpr ⟨?_, remove_unnamed said cleared⟩)
      rcases before_ with ⟨rfl, -⟩ | ⟨_, -, rfl⟩
      · exact List.forall_mem_nil _
      · exact List.forall_mem_singleton.mpr nofun

#print axioms keepsProgram_setTcpOptions_ok
#print axioms keepsProgram_removeTcp_ok
#print axioms keepsProgram_releaseTcp_ok

end StackAccept
