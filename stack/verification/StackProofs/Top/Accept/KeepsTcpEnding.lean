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
private theorem keeps_ending {next : p.TcpTable} {call : PublicCall p before (before.withTcp next)}
    (how : Option Ending)
    (is : (∃ a, shownBy call = .tcpAbort handle a) ∨ ∃ a, shownBy call = .tcpClose handle a)
    (minted : handle.tag ≠ 0#u64) {n : Nat} {m nx : PublicModel p} {seen : List (PublicObservation p)}
    {g told : Program} {r : Records} {step : Step} {items : List UdpItem} {tcpNow : Nat} {asked : TcpHostCall}
    {answer : TcpHostAnswer} (ends : (∃ who, asked = .Abort who) ∨ ∃ who, asked = .Close who)
    (stands : StandsWith codeOffsets s n before m g r) (saw : call.Saw m nx seen)
    (named0 : call.TcpCallsOf [(.inl (asked, tcpNoOctets), .inl (answer, []))])
    (ran0 : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu (fun _ => False) true before.sockets.tcp
      [(.inl (asked, tcpNoOctets), .inl (answer, []))] next)
    (reached : PublicReached p (before.withTcp next) nx) (shown : StepOf call step)
    (read : UdpItemsOf (PublicObservation.udps seen) items) (clock : TcpClock g step tcpNow)
    (toldEq : told = g.ending handle how)
    (hNow : next.now = before.sockets.tcp.now) (hEp : next.epoch = before.sockets.tcp.epoch) {slot : Usize}
    {es es' : Slice sockets.TcpEntry}
    (hRead : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
    (hRow : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot))
    (hRef' : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref next.entries = ok es')
    (hLen' : es'.length = es.length) (hAt' : ∀ e, es[slot]? = some e → es'[slot]? = some { e with room := 0#usize })
    (hOther' : ∀ j, j ≠ slot → es'[j]? = es[j]?)
    (hOver : ∀ {steps r'}, PublicReached p (before.withTcp next)
        (m.tcpRan steps [(.inl (asked, tcpNoOctets), .inl (answer, []))]) →
      r'.tcpLog = r.tcpLog ++ steps →
      r'.tcpEvents = r.tcpEvents ++ tcpHostEvents [(.inl (asked, tcpNoOctets), .inl (answer, []))] →
      ∀ {last nm}, (how.orElse fun _ => g.over handle) = some last → g.nm handle = some nm →
        ConnectionNow codeOffsets s r' nm fun _ log => OverAs last log) :
    ProgramOf codeOffsets s (before.withTcp next)
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨calls, steps, hCallsOf, _, _, rfl⟩ := saw_tcp_step saw named0
  have hCallsEq := hCallsOf.unique named0
  rw [← hCallsEq] at ran0 hOver
  obtain rfl := no_items read (udps_tcpRanSeen steps calls)
  have hMore : recordsSeen (tcpRanSeen (p := p) steps calls) [] =
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } := recordsSeen_tcpRanSeen steps calls
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  subst toldEq
  obtain rfl : tcpNow = g.tcpNow := by
    rcases is with ⟨_, is⟩ | ⟨_, is⟩ <;> simpa [TcpClock, said, is, polls] using clock
  obtain ⟨selSlot, entry, selected⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with
    | .inl refused => by rw [hRow] at refused; cases Library.ok_inj refused
    | .inr found => found
  obtain rfl : selSlot = slot := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans hRow))
  obtain rfl : selected.entries = es := Library.ok_inj (selected.read.symm.trans hRead)
  have hNoReceive : ∀ c ∈ calls, NoReceive c.1 := by
    rw [hCallsEq]; intro c hc; cases List.mem_singleton.mp hc
    rcases ends with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
  have hNoRep : ∀ c ∈ calls, ∀ t, c ≠ (.inr (.inr ()), .inr (.inr (.Up (.Report t)))) := by
    rw [hCallsEq]; intro c hc _ hEq; cases List.mem_singleton.mp hc; cases hEq
  have hPlaces' := tcpPlaces_of_ran stands.program.tcpPlaces ran0 hRead hRef' hLen'
  have hNoPoll : step.noPoll := by rcases is with ⟨_, is⟩ | ⟨_, is⟩ <;> simp [Step.noPoll, said, is]
  have hNothing : step.givesNothing := by rcases is with ⟨_, is⟩ | ⟨_, is⟩ <;> simp [Step.givesNothing, said, is]
  let g0 : Program := g.ending handle how
  have hAfter := Program.after_tcp_step codeOffsets s g0 step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
    (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow hNoPoll onDevice.1 (by rw [hMore])
  have hFields : (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
      (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow).limit = g.limit ∧
      (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
      (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow).anyIp = g.anyIp ∧
      (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
      (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow).settledAt = none := by
    rcases is with ⟨_, is⟩ | ⟨_, is⟩ <;> simp [Program.after, said, is, g0, Program.ending]
  have hSameRows : SameTcpRows before.sockets (before.withTcp next).sockets := by
    constructor
    · rintro row e' ⟨es1, hR1, hAt1⟩
      obtain rfl := Library.ok_inj (hRef'.symm.trans hR1)
      have hVal : (UScalar.cast .Usize row : Usize).val = row.val := by
        have hb := row.hBounds
        simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : row.val < 2 ^ System.Platform.numBits)]
      by_cases hEq : UScalar.cast .Usize row = slot
      · have hAt1' : es'[slot]? = some e' := by rw [← hEq]; simpa [hVal] using hAt1
        cases Option.some.inj ((hAt' entry selected.at_).symm.trans hAt1')
        exact ⟨entry, ⟨es, hRead, by rw [← hVal, hEq]; exact selected.at_⟩, rfl, rfl, rfl⟩
      · have hOth := hOther' (UScalar.cast .Usize row) hEq
        have hAt1' : es'[UScalar.cast .Usize row]? = some e' := by simpa [hVal] using hAt1
        rw [hOth] at hAt1'
        exact ⟨e', ⟨es, hRead, by simpa [hVal] using hAt1'⟩, rfl, rfl, rfl⟩
    · rintro row e ⟨es1, hR1, hAt1⟩
      obtain rfl := Library.ok_inj (hRead.symm.trans hR1)
      have hVal : (UScalar.cast .Usize row : Usize).val = row.val := by
        have hb := row.hBounds
        simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : row.val < 2 ^ System.Platform.numBits)]
      by_cases hEq : UScalar.cast .Usize row = slot
      · have hAt1' : es[slot]? = some e := by rw [← hEq]; simpa [hVal] using hAt1
        cases Option.some.inj (selected.at_.symm.trans hAt1')
        exact ⟨{ entry with room := 0#usize }, ⟨es', hRef', by rw [← hVal, hEq]; exact hAt' entry selected.at_⟩,
          rfl, rfl, rfl⟩
      · have hOth := hOther' (UScalar.cast .Usize row) hEq
        exact ⟨e, ⟨es', hRef', by rw [← hVal, hOth]; simpa [hVal] using hAt1⟩, rfl, rfl, rfl⟩
  have hTable : TcpTableOf codeOffsets s (before.withTcp next).sockets
      (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
        (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow)
      (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) [])) :=
    { tcps := fun h => by
        rw [hAfter.1]
        change h ∈ g.tcps ↔ _
        rw [stands.program.tcps h]
        constructor
        · rintro ⟨e, m1, a1, t1⟩; obtain ⟨e', a', t', -, -⟩ := hSameRows.forth _ e a1; exact ⟨e', m1, a', t'.trans t1⟩
        · rintro ⟨e', m1, a', t1⟩
          obtain ⟨e, a1, t', -, -⟩ := hSameRows.back _ e' a'
          exact ⟨e, m1, a1, t'.symm.trans t1⟩
      tcpOnce := by rw [hAfter.1]; exact stands.program.tcpOnce
      unheld := by rw [hAfter.1, hAfter.2.1]; exact stands.program.unheld
      tcpPlaces := hPlaces'
      tcp := by
        rintro h e' ⟨m1, ⟨es1, hR1, hAt1⟩, hTag1⟩
        obtain rfl := Library.ok_inj (hRef'.symm.trans hR1)
        have hVal : (UScalar.cast .Usize h.row : Usize).val = h.row.val := by
          have hb := h.row.hBounds
          simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : h.row.val < 2 ^ System.Platform.numBits)]
        by_cases hEq : UScalar.cast .Usize h.row = slot
        · have hAt1' : es'[slot]? = some e' := by rw [← hEq]; simpa [hVal] using hAt1
          cases Option.some.inj ((hAt' entry selected.at_).symm.trans hAt1')
          have hIs : h = handle := by
            have ht : h.tag = handle.tag := hTag1.symm.trans selected.tag
            have hr : h.row = handle.row := UScalar.eq_of_val_eq (by rw [← hVal, hEq]; exact selected.row)
            cases h; cases handle; simp_all
          subst hIs
          have was := stands.program.tcp handle entry (tcpNamed_of_selected minted selected)
          have hRep := tcpSocketOf_after_reports (before := before.sockets) (after := (before.withTcp next).sockets)
            (g := g0) (g' := g0.after codeOffsets s step _ _ g.tcpNow) (r := r)
            (more := recordsSeen (tcpRanSeen (p := p) steps calls) [])
            (h := handle) (e := entry) (calls := calls)
            ⟨was.named, was.nm, was.listens, was.icmp, was.abandoned, was.options,
              by simpa [g0, Program.ending, put] using (show ([] : List U8).length = 0 from rfl)⟩
            hEp (by rw [hMore]) hAfter.2.1 hAfter.2.2.1 hAfter.2.2.2.2.2.1 hAfter.2.2.2.1
            (hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 handle)
            (hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 handle)
          have hNoChange := tcpEntryAfterCalls_of_no_reports (UScalar.cast .Usize handle.row) entry hNoRep
          rw [hNoChange] at hRep
          exact
            { named := hRep.named
              nm := hRep.nm
              listens := hRep.listens
              icmp := hRep.icmp
              abandoned := hRep.abandoned
              options := hRep.options
              room := by rw [hAfter.2.2.2.1]; simp [g0, Program.ending, put] }
        · have hOth := hOther' (UScalar.cast .Usize h.row) hEq
          have hAtOld : es.val[h.row.val]? = some e' := by
            have : es'[UScalar.cast .Usize h.row]? = some e' := by simpa [hVal] using hAt1
            rw [hOth] at this; simpa [hVal] using this
          have hNe : h ≠ handle := by rintro rfl; exact hEq (handle_slot_eq selected.row)
          have was := stands.program.tcp h e' ⟨m1, ⟨es, hRead, hAtOld⟩, hTag1⟩
          have hRep := tcpSocketOf_after_reports (before := before.sockets) (after := (before.withTcp next).sockets)
            (g := g0) (g' := g0.after codeOffsets s step _ _ g.tcpNow) (r := r)
            (more := recordsSeen (tcpRanSeen (p := p) steps calls) [])
            (h := h) (e := e') (calls := calls)
            ⟨was.named, was.nm, was.listens, was.icmp, was.abandoned, was.options,
              by simpa [g0, Program.ending, put, hNe] using was.room⟩
            hEp (by rw [hMore]) hAfter.2.1 hAfter.2.2.1 hAfter.2.2.2.2.2.1 hAfter.2.2.2.1
            (hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h)
            (hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h)
          have hNoChange := tcpEntryAfterCalls_of_no_reports (UScalar.cast .Usize h.row) e' hNoRep
          rwa [hNoChange] at hRep
      leaving := fun row e' at' => by
        obtain ⟨e, a1, -, st', -⟩ := hSameRows.back row e' at'
        rw [hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.1, st']
        exact stands.program.leaving row e a1
      tcpRows := fun row e' at' => by
        obtain ⟨e, a1, -, -, gen'⟩ := hSameRows.back row e' at'
        rw [hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, gen']
        exact stands.program.tcpRows row e a1
      over := fun k nm over has => by
        rw [hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at over
        rw [hAfter.2.1] at has
        have has : g.nm k = some nm := has
        by_cases eq : k = handle
        · subst eq
          exact hOver reached (by simp [Records.and, hMore]) (by simp [Records.and, hMore])
            (by simpa [g0, Program.ending, put] using over) has
        · exact stands.over_after reached ran0
            (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) (h := k)
            (by simpa [g0, Program.ending, put, eq] using over) has
      shown := fun k => by
        rw [hAfter.2.1, hAfter.2.2.2.2.1]
        exact stands.shown_after reached ran0 (by simp [Records.and, hMore]) (by simp [Records.and, hMore])
          (fun _ _ c mem => (ran0.1.within c mem).mono fun _ => False.elim)
          fun _ _ => gave_nothing fun _ _ _ _ mem => (hNoReceive _ mem).elim
      runs := fun k nm has => by
        rw [hAfter.2.1] at has
        rw [hAfter.2.2.2.2.2.1, show (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) [])).tcpEvents =
          r.tcpEvents ++ tcpHostEvents calls by simp [Records.and, hMore], userCalls_append_tcpHostEvents]
        refine (stands.program.runs k nm has).and_calls (noSetOn_hostCalls ?_)
        rw [hCallsEq]
        intro c hc n setting data is
        cases List.mem_singleton.mp hc; rcases ends with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases is }
  exact stands.program.frame_tcp_records rfl
    (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) (by simp [Records.and, hMore])
    ⟨hAfter.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hTable (hFields.1.trans stands.program.limit) (hFields.2.1.trans stands.program.anyIp)
    ⟨now, nowRan, at_⟩ ⟨_, shown.addressing, rfl⟩
    ((stands.program.given.frame rfl rfl rfl : GivenOf before.ifaceState g0).after
      codeOffsets s step _ _ g.tcpNow hNothing)
    (stands.program.tcpNow.trans (congrArg UScalar.val hNow).symm)
    (by intro polled last; rw [hFields.2.2] at last; cases last)

/-- `abort` answering `Ok ()`. -/
theorem keepsProgram_abortTcp_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (.Ok (), next)) :
    KeepsProgram codeOffsets s
      (PublicCall.abortTcp (p := p) (before := before) handle minted (.Ok ()) next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw _ reached shown read tells _ clock
  obtain ⟨calls, named, made⟩ := public_tcp_abort_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) (timed := true) p.storage.tcpLayer.rows ran
  obtain ⟨-, ⟨es, entries, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨_, _, now, epoch, slot, es', who, _, row, entries', length, here, others, rfl, -⟩ :=
    public_tcp_abort_ok_entries p.storage.tcpEntries ran named entries
  have told_ := tells.1
  rw [shown.said] at told_
  refine keeps_ending (some .aborted) (.inl ⟨_, rfl⟩) minted (.inl ⟨_, rfl⟩) stands saw named made reached shown read
    clock told_.2.2 now epoch entries row entries' length here others fun reached log events last nm over has => ?_
  obtain rfl := Option.some.inj over
  obtain ⟨_, first, asked⟩ := tcpAbortCalls_first named row
  rw [tcp_row_of_slot row, ← (stands.program.tcpTable.name_row has).2] at asked
  exact (stands.over_abort_at reached made log events has asked first).mono fun _ _ => Or.inl

/-- `close`, whatever it answers. -/
theorem keepsProgram_closeTcp (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.tcp.CloseError) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.close p.tcp before.sockets.tcp handle = ok (answer, next)) :
    KeepsProgram codeOffsets s
      (PublicCall.closeTcp (p := p) (before := before) handle minted answer next ran) := by
  rcases tcp_close_row ran with ⟨rfl, rfl, row⟩ | ⟨slot, row⟩
  · exact keepsProgram_close_unknown row ran
  intro n m nx seen g told r step items tcpNow stands saw _ reached shown read tells _ clock
  obtain ⟨calls, named, made⟩ := public_tcp_close_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (opens := fun _ => False) (timed := true) p.storage.tcpLayer.rows ran
  obtain ⟨-, ⟨es, entries, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨now, epoch, es', entries', length, here, others⟩ :=
    public_tcp_close_entries p.storage.tcpEntries ran row entries
  have told_ := tells.1
  rw [shown.said] at told_
  obtain ⟨who, said, rfl, outcome⟩ := stands.close_asked minted made ran named row
  have law := fun how => keeps_ending (told := told) how (.inr ⟨_, rfl⟩) minted (.inr ⟨_, rfl⟩) stands saw named made
    reached shown read clock (hNow := now) (hEp := epoch) (hRead := entries) (hRow := row) (hRef' := entries')
    (hLen' := length) (hAt' := here) (hOther' := others)
  rcases outcome with ⟨rfl, _, over⟩ | ⟨rfl, has, _, after⟩
  · exact law none told_.2.1 fun reached log events _ _ _ is => (over reached log events is).mono fun _ _ => Or.inl
  · refine law (some .closing) told_.2.1 fun reached log events _ _ last is => ?_
    obtain rfl := Option.some.inj last
    obtain rfl := Option.some.inj (has.symm.trans is)
    exact (after reached log events).1.mono fun _ _ => Or.imp_right (⟨rfl, ·⟩)

#print axioms keepsProgram_abortTcp_ok
#print axioms keepsProgram_closeTcp

end StackAccept
