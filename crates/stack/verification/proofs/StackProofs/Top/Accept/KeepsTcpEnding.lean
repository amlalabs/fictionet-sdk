import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Accept.KeepsTcpRefused
import StackProofs.Top.Accept.TcpCloseRecord
import StackProofs.Top.Accept.TcpHandleRow
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollTcpCloseAtRow
import StackProofs.Top.Glue.PollTcpTableRanCloseEntries

/-! # The step law for `abort` and `close`

Each makes one call of the host at the place of its socket, takes back the send room the socket had, and leaves every
other entry as it was (`keeps_ending`). They differ in the end the ledger notes for the connection: aborted, closing,
or, where CLOSE finds no connection, the one it had. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings} {handle : sockets.TcpHandle}

/-- The ledger after a call that made one ABORT or CLOSE at the place of a socket and took back its send room, given
what the record outcome of the end the ledger has for it (`over`). -/
private theorem keeps_ending {next : p.TcpTable} {call : PublicCall p before (before.withTcp next)} {how : Option Ending}
    (minted : handle.tag ≠ 0#u64) {n : Nat} {m : PublicModel p} {g told : Program} {r : Records} {step : Step}
    {tcpNow : Nat} {steps : List TcpLayerTopJoin.TcpSettleEv} {asked : TcpHostCall} {answer : TcpHostAnswer}
    {calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)}
    (one : calls = [(.inl (asked, tcpNoOctets), .inl (answer, []))]) (ends : ∃ who, asked = .Abort who ∨ asked = .Close who)
    (stands : StandsWith codeOffsets s n before m g r)
    (reached : PublicReached p (before.withTcp next) (m.tcpRan steps calls)) (named : call.TcpCallsOf calls)
    (made : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu (fun _ => False) before.sockets.tcp calls next)
    (shown : StepOf call step)
    (tells : Tells codeOffsets s (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } g told step)
    (clock : TcpClock g step tcpNow) (toldIs : told = g.ending handle how) (epoch : next.epoch = before.sockets.tcp.epoch)
    {slot : Usize} {es es' : Slice sockets.TcpEntry}
    (entries : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot))
    (entries' : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref next.entries = ok es')
    (length : es'.length = es.length) (here : ∀ e, es[slot]? = some e → es'[slot]? = some { e with room := 0#usize })
    (others : ∀ j, j ≠ slot → es'[j]? = es[j]?)
    (over : ∀ {last nm}, (how.orElse fun _ => g.over handle) = some last → g.nm handle = some nm →
      ConnectionNow codeOffsets s (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) nm
        fun _ log => OverAs last log) :
    ProgramOf codeOffsets s (before.withTcp next)
      (told.after codeOffsets s step (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls })
        { tcpLog := steps, tcpEvents := tcpHostEvents calls } tcpNow)
      (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) := by
  subst toldIs
  have ended {c} (mem : c ∈ calls) : ∃ who, c.1 = .inl (.Abort who, tcpNoOctets) ∨ c.1 = .inl (.Close who, tcpNoOctets) := by
    obtain ⟨who, is⟩ := ends
    rw [one] at mem
    cases List.mem_singleton.mp mem
    exact ⟨who, is.imp (by rintro rfl; rfl) (by rintro rfl; rfl)⟩
  obtain ⟨old, was, written⟩ := TcpRowWritten.of_entries (set' := (before.withTcp next).sockets) minted row entries
    entries' length (fun j e ne at_ => by
      rw [others j ne, tcpEntryAfterCalls_of_no_reports j e (calls := calls) (fun c mem _ is => by
        rw [one] at mem; cases List.mem_singleton.mp mem; cases is)]
      exact at_) epoch
  have written := written _ (here old was) rfl
  have held := (stands.program.tcps handle).mpr ⟨_, written.was⟩
  have onRow : ∀ c ∈ calls, OnRow (UScalar.cast .Usize handle.row) c := by
    rintro ⟨question, answer⟩ mem
    have within := (made.1.within _ mem).mono (more := (· = UScalar.cast .Usize handle.row)) fun _ => False.elim
    obtain ⟨_, rfl | rfl⟩ := ended mem <;> exact ⟨nofun, nofun, within⟩
  refine stands.keeps_written reached named made stands.reached.tcpLive made onRow shown tells clock rfl
    { Program.SameUdp.refl g with } stands.program.tcpTable (.refl _ _) written ?_ rfl stands.program.tcpOnce
    { kept := fun _ => ⟨written.was.2.2,
        { stands.program.tcp handle old written.was with
          room := by simp [Program.ending, put]
          dated := fun some_ => (some_ rfl).elim }⟩
      gone := fun not_ => (not_ held).elim
      unreported := fun _ _ => by rw [one]; rfl
      over := fun is has => over (by simpa [Program.ending, put] using is) has
      shown := stands.shown_after reached made rfl rfl (k := handle) (taken := [])
        (fun _ _ c mem => (made.1.within c mem).mono fun _ => False.elim)
        fun _ _ => gave_nothing fun _ _ _ _ mem => by obtain ⟨_, is | is⟩ := ended mem <;> cases is
      ahead := fun nm has => (stands.program.ahead handle old nm written.was has).ran stands.reached.tcpLive stands.holds
        made (List.prefix_append _ _) fun _ _ _ _ mem => by obtain ⟨_, is | is⟩ := ended mem <;> cases is
      runs := fun nm has => ?_ }
  · constructor <;> intro k ne <;> simp_all [Program.ending, put]
  · change RunsWith (userCalls (r.tcpEvents ++ tcpHostEvents calls)) nm (g.options handle)
    rw [userCalls_append_tcpHostEvents]
    refine (stands.program.runs handle nm has).and_calls (noSetOn_hostCalls fun c mem _ _ _ is => ?_)
    obtain ⟨_, call | call⟩ := ended mem <;> cases is.symm.trans call

/-- `abort` answering `Ok ()`. -/
theorem keepsProgram_abortTcp_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.abort p.tcp before.sockets.tcp handle = ok (.Ok (), next)) :
    KeepsProgram codeOffsets s
      (PublicCall.abortTcp (p := p) (before := before) handle minted (.Ok ()) next ran) := by
  rw [StackEffect.tcp_view_abort] at ran
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, named, made⟩ := public_tcp_abort_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) p.storage.tcpLayer.rows ran
  obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
  rw [seen_] at tells ⊢
  obtain ⟨-, ⟨es, entries, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨-, -, -, epoch, slot, es', who, _, row, entries', length, here, others, one, -⟩ :=
    public_tcp_abort_ok_entries p.storage.tcpEntries ran named entries
  have told_ := tells.1
  rw [shown.said] at told_
  refine keeps_ending minted one ⟨_, .inl rfl⟩ stands reached (by exact named) made shown tells clock told_.2.2 epoch entries row
    entries' length here others fun over has => ?_
  obtain rfl := Option.some.inj over
  obtain ⟨_, first, asked⟩ := tcpAbortCalls_first named row
  rw [tcp_row_of_slot row, ← (stands.program.tcpTable.name_row has).2] at asked
  exact (stands.over_abort_at reached made rfl rfl has asked first).mono fun _ _ => Or.inl

/-- `close`, whatever it answers. -/
theorem keepsProgram_closeTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.tcp.CloseError) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.close p.tcp before.sockets.tcp handle = ok (answer, next)) :
    KeepsProgram codeOffsets s
      (PublicCall.closeTcp (p := p) (before := before) handle minted answer next ran) := by
  rw [StackEffect.tcp_view_close] at ran
  rcases tcp_close_row ran with ⟨rfl, rfl, row⟩ | ⟨slot, row⟩
  · exact keepsProgram_close_unknown row (StackEffect.tcp_view_close _ ▸ ran)
  intro n m nx seen g told r step items tcpNow stands saw _ reached ⟨shown, _⟩ read tells _ clock
  obtain ⟨calls, named, made⟩ := public_tcp_close_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) p.storage.tcpLayer.rows ran
  obtain ⟨steps, rfl, seen_⟩ := saw_tcp_records saw named read
  rw [seen_] at tells ⊢
  obtain ⟨-, ⟨es, entries, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨-, epoch, es', entries', length, here, others⟩ :=
    public_tcp_close_entries p.storage.tcpEntries ran row entries
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨who, said, one, outcome⟩ := stands.close_asked minted made ran named row
  have law := fun how => keeps_ending (told := told) (how := how) minted one ⟨_, .inr rfl⟩ stands reached (by exact named) made shown
    tells clock (epoch := epoch) (entries := entries) (row := row) (entries' := entries') (length := length)
    (here := here) (others := others)
  rcases outcome with ⟨rfl, _, over⟩ | ⟨rfl, has, _, after⟩
  · exact law none told_.2.1 fun _ is => (over reached rfl rfl is).mono fun _ _ => Or.inl
  · refine law (some .closing) told_.2.1 fun last is => ?_
    obtain rfl := Option.some.inj last
    obtain rfl := Option.some.inj (has.symm.trans is)
    exact (after reached rfl rfl).1.mono fun _ _ => Or.imp_right (⟨rfl, ·⟩)

#print axioms keepsProgram_abortTcp_ok
#print axioms keepsProgram_closeTcp

end StackAccept
