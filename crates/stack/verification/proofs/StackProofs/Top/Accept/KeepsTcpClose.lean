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
open TcpLayerTopInv (SlotSome)
open TcpLayerTopJoin (NumbersWithin OpensWithin TcpSettleCall TcpSettleAnswer)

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

/-- No call of `remove` before its settlement changes who holds a row. -/
private theorem quiet_abort_pulls {who : TcpName} {answer : TcpHostAnswer}
    {pulls : List (TcpSettleCall × TcpSettleAnswer)}
    (pulled : ∀ c ∈ pulls, ∃ report, c = (.inr (.inr ()), .inr (.inr report))) :
    ∀ c ∈ (.inl (.Abort who, tcpNoOctets), .inl (answer, [])) :: pulls, NumbersWithin (fun _ => False) c.1 c.2 := by
  intro c mem
  rcases List.mem_cons.mp mem with rfl | pull
  · exact OpensWithin.numbers (by exact nofun) _
  · obtain ⟨_, rfl⟩ := pulled c pull; trivial

/-- The calls of `remove`. -/
private theorem remove_onRow {who : TcpName} {answer : TcpHostAnswer} {slot : Usize} {sizes} {settled : Bool}
    {pulls : List (TcpSettleCall × TcpSettleAnswer)}
    (pulled : ∀ c ∈ pulls, ∃ report, c = (.inr (.inr ()), .inr (.inr report))) :
    ∀ c ∈ (.inl (.Abort who, tcpNoOctets), .inl (answer, [])) ::
      (pulls ++ [(.inr (.inl (slot, sizes)), .inr (.inl settled))]), OnRow slot c := by
  intro c mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨nofun, nofun, OpensWithin.numbers (by exact nofun) _⟩
  rcases List.mem_append.mp mem with pull | last
  · obtain ⟨_, rfl⟩ := pulled c pull
    exact ⟨nofun, nofun, trivial⟩
  · cases List.mem_singleton.mp last
    exact ⟨nofun, nofun, OpensWithin.numbers (by exact rfl) _⟩

/-- A settlement that let nothing go, after calls that opened and released nothing: the socket had a connection, and each
row has the generation it had. -/
private theorem StandsWith.left_by_settlement {o : Offsets} {n : Nat} {m : PublicModel p} {g : Program} {r : Records}
    (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64) {slot : Usize} {atOpen : Bool}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot)) {opens : Usize → Prop}
    {next : p.TcpTable} {pre : List (TcpSettleCall × TcpSettleAnswer)}
    (made : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens before.sockets.tcp
      (pre ++ [(.inr (.inl (slot, StackEffect.settleSizes atOpen)), .inr (.inl false))]) next)
    (quiet : ∀ c ∈ pre, NumbersWithin (fun _ => False) c.1 c.2) :
    g.nm handle ≠ none ∧ ∀ i row, SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst next.host i row →
      ∃ old, SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host i old ∧
        row.generation = old.generation := by
  refine ⟨fun unopened => ?_, ?_⟩
  · cases stands.program.settled_unopened stands.reached.tcpLive stands.table minted row made quiet unopened
  · obtain ⟨_, _, rel⟩ := stands.reached.tcpLive
    exact fun _ _ => made.1.keeps_generation ⟨by exact nofun, by exact nofun⟩ rel quiet (by trivial)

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
    (left : new.state = .Leaving → g.nm handle ≠ none ∧ ∀ i row,
      SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst next.tcp.host i row →
        ∃ old, SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst before.sockets.tcp.host i old ∧
          row.generation = old.generation)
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
    obtain ⟨here, owned⟩ := stands.program.left_row stands.table has
    refine ⟨(handle.row, nm), by simp [Program.withoutTcp, has], rfl, here, fun row slot => ?_⟩
    obtain ⟨old, was, number⟩ := same _ row slot
    exact number.trans (owned old was)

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
  obtain ⟨same_, -, -, epoch, slot, es', number, _, pulls, sizes, settled, row, shape, -, pulled, entries', length, here,
    others⟩ := public_tcp_remove_ok_entries p.storage.tcpEntries ran named entries
  obtain ⟨old, was, written⟩ := TcpRowWritten.of_entries minted row entries entries' length others epoch
  obtain ⟨new, now, freed, -, -, generation, state⟩ := here old was
  have told_ := tells.1
  rw [shown.said] at told_
  refine keeps_withoutTcp stands reached (by exact named) made ?_ shown tells clock (congrArg (·.udp) same_)
    (written new now generation) freed (fun left => ?_) told_.2.2
  · rw [shape, ← tcp_row_of_slot row]; exact remove_onRow pulled
  · rw [shape] at made
    cases settled with
    | true => cases left.symm.trans state
    | false => exact stands.left_by_settlement minted row (pre := _ :: pulls) made (quiet_abort_pulls pulled)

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
    rcases ways with ⟨nm, on, rfl⟩ | ⟨first, _, _, pulls, _, _, before_, rfl, -, pulled, -⟩ <;> intro c mem
    · cases List.mem_singleton.mp mem
      have has := Library.ok_inj ((stands.program.tcp_name_at minted row).symm.trans on)
      refine ⟨nofun, nofun, fun _ is => ?_⟩
      cases is
      rw [(stands.program.tcpTable.name_row has).2, tcp_row_of_slot row]
    · rcases List.mem_append.mp mem with early | late
      · rcases before_ with ⟨rfl, -⟩ | ⟨_, -, rfl⟩
        · cases early
        · cases List.mem_singleton.mp early
          exact ⟨nofun, nofun, trivial⟩
      · exact remove_onRow pulled c late
  · rcases ways with ⟨nm, on, rfl⟩ | ⟨first, _, _, pulls, sizes, settled, before_, shape, -, pulled, free⟩
    · obtain ⟨_, _, rel⟩ := stands.reached.tcpLive
      have has := Library.ok_inj ((stands.program.tcp_name_at minted row).symm.trans on)
      exact ⟨fun unopened => (nomatch has.symm.trans unopened),
        fun _ _ => made.1.keeps_generation (pre := []) ⟨by exact nofun, by exact nofun⟩ rel
          (List.forall_mem_nil _) (by trivial)⟩
    · rw [shape, ← List.cons_append, ← List.append_assoc] at made
      obtain rfl : settled = false := by
        cases settled with
        | false => rfl
        | true =>
          obtain ⟨_, again, free⟩ := free rfl old was
          cases Option.some.inj (now.symm.trans again)
          cases left.symm.trans free
      exact stands.left_by_settlement minted row made fun c mem => by
        rcases List.mem_append.mp mem with early | late
        · rcases before_ with ⟨rfl, -⟩ | ⟨_, -, rfl⟩
          · cases early
          · cases List.mem_singleton.mp early; trivial
        · exact quiet_abort_pulls pulled c late

#print axioms keepsProgram_setTcpOptions_ok
#print axioms keepsProgram_removeTcp_ok
#print axioms keepsProgram_releaseTcp_ok

end StackAccept
