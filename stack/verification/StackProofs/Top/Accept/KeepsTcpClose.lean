import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Accept.TcpHandleRow
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollTcpTableRanSettings
import StackProofs.Top.Glue.PollTcpTableRanClose

/-! # The step law for `set_options`, `abort`, `remove_tcp` and `release_tcp` answering `Ok ()`

`ProgramOf` after `setTcpOptions`, `abortTcp`, `removeTcp` and `releaseTcp`, each answering `Ok ()`. All but
`setTcpOptions` on a handle with no connection take the clause `shown` after the call as a premise, `abortTcp` only for
the connections it did not abort.
A socket without a connection leaves no row behind: the settlement in `free_if_settled` lets it go
(`ProgramOf.settled`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (NumbersWithin TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- Core `ProgramOf` preservation for `setTcpOptions` answering `Ok ()`, given the two TCP-record clauses at the
records after the call. -/
private theorem keeps_setTcpOptions_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (asked : sockets.tcp.TcpOptions) (next : p.TcpTable)
    (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle asked = ok (.Ok (), next))
    {n : Nat} {m nx : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith o s n before m g r)
    (saw : (PublicCall.setTcpOptions (p := p) (before := before) handle minted asked (.Ok ()) next ran).Saw m nx seen)
    (shown : StepOf (PublicCall.setTcpOptions (p := p) (before := before) handle minted asked (.Ok ()) next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow)
    (over : ∀ k nm, g.over k ≠ none → g.nm k = some nm →
      ConnectionNow o s (r.and (recordsSeen seen items)) nm fun _ log =>
        ended (proj (entries log)) = true ∨ userEnded log = true)
    (shownKept : ShownReceivable o s
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items))) :
    ProgramOf o s (before.withTcp next)
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨calls0, named0, ran0⟩ :=
    public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (opens := fun _ => True) (timed := true) ran
  obtain ⟨calls, steps, hCallsOf, _, _, rfl⟩ := saw_tcp_step saw named0
  obtain rfl : calls = calls0 := Library.ok_inj (hCallsOf.symm.trans named0)
  obtain rfl := no_items read (udps_tcpRanSeen steps calls)
  have hMore : recordsSeen (tcpRanSeen (p := p) steps calls) [] =
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } := recordsSeen_tcpRanSeen steps calls
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have told_ := tells.1
  rw [said] at told_
  obtain ⟨_, rfl, _, _, runsTold⟩ := told_
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  obtain ⟨-, ⟨es, hRead, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨hSet, hCnt, hNow, hEp, _, slot, es', new, hRow, hRef', hLen',
    hAck, hTs, hNag, hHL, hTos, hAlg, hTo, hKa, hAt', hOther', hCallsShape⟩ :=
    public_tcp_set_options_ok_entries p.storage.tcpEntries ran named0 hRead
  obtain ⟨selSlot, entry, selected⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with
    | .inl refused => by rw [hRow] at refused; cases Library.ok_inj refused
    | .inr found => found
  obtain rfl : selSlot = slot := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans hRow))
  obtain rfl : selected.entries = es := Library.ok_inj (selected.read.symm.trans hRead)
  have hKeepCount : ∀ c ∈ calls, KeepCountCall c.1 := by
    have hShape := hCallsShape entry selected.at_
    cases hEo : entry.opened with
    | none => rw [hEo] at hShape; subst hShape; intro _ h; cases h
    | some gen =>
      rw [hEo] at hShape
      intro c hc
      obtain ⟨sv, ans, rfl⟩ := hShape.2 c hc
      trivial
  have hNoRep : ∀ c ∈ calls, ∀ told, c ≠ (.inr (.inr ()), .inr (.inr (.Up (.Report told)))) := by
    have hShape := hCallsShape entry selected.at_
    cases hEo : entry.opened with
    | none => rw [hEo] at hShape; subst hShape; intro _ h; cases h
    | some gen =>
      rw [hEo] at hShape
      intro c hc _ hEq
      obtain ⟨_, _, hSetC⟩ := hShape.2 c hc
      rw [hEq] at hSetC; cases hSetC
  have hPlaces' := tcpPlaces_of_ran stands.program.tcpPlaces ran0 hKeepCount hRead hRef' hLen'
  have hNoPoll : step.noPoll := by simp [Step.noPoll, said, shownBy]
  have hNothing : step.givesNothing := by simp [Step.givesNothing, said, shownBy]
  let g0 : Program := { g with options := put g.options handle asked, answered := put g.answered handle none }
  have hAfter := Program.after_tcp_step o s g0 step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
    (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow hNoPoll onDevice.1 (by rw [hMore])
  have hFields : (g0.after o s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
      (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow).limit = g.limit ∧
      (g0.after o s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
      (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow).anyIp = g.anyIp ∧
      (g0.after o s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
      (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow).settledAt = none := by
    simp [Program.after, said, shownBy, g0]
  have hSameRows : SameTcpRows before.sockets (before.withTcp next).sockets := by
    constructor
    · rintro row e' ⟨es1, hR1, hAt1⟩
      obtain rfl := Library.ok_inj (hRef'.symm.trans hR1)
      by_cases hEq : UScalar.cast .Usize row = slot
      · have hAt1' : es'[slot]? = some e' := by
          have : slot.val = row.val := by rw [← hEq]; exact (handle_slot_eq (row := row) (slot := UScalar.cast .Usize row) (by
            have hb := row.hBounds
            simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : row.val < 2 ^ System.Platform.numBits)])).symm ▸ by
              have hb := row.hBounds
              simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : row.val < 2 ^ System.Platform.numBits)]
          simpa [this] using hAt1
        have hOut := hAt' entry selected.at_
        cases Option.some.inj (hOut.symm.trans hAt1')
        refine ⟨entry, ⟨es, hRead, ?_⟩, rfl, rfl, rfl⟩
        have hVal : slot.val = row.val := by
          rw [← hEq]
          have hb := row.hBounds
          simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : row.val < 2 ^ System.Platform.numBits)]
        rw [← hVal]; exact selected.at_
      · have hVal : (UScalar.cast .Usize row : Usize).val = row.val := by
          have hb := row.hBounds
          simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : row.val < 2 ^ System.Platform.numBits)]
        have hOth := hOther' (UScalar.cast .Usize row) hEq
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
        have hOut := hAt' entry selected.at_
        exact ⟨{ entry with settings := new }, ⟨es', hRef', by rw [← hVal, hEq]; exact hOut⟩, rfl, rfl, rfl⟩
      · have hOth := hOther' (UScalar.cast .Usize row) hEq
        exact ⟨e, ⟨es', hRef', by rw [← hVal, hOth]; simpa [hVal] using hAt1⟩, rfl, rfl, rfl⟩
  have hNewSettings : SettingsOf asked new :=
    { ackDelay := hAck, timestamps := hTs, nagle := hNag, hopLimit := hHL, tos := hTos, algorithm := hAlg,
      userTimeout := by rw [hTo]; cases asked.timeout <;> rfl,
      keepAlive := by rw [hKa]; cases asked.keep_alive <;> rfl }
  have hTable : TcpTableOf o s (before.withTcp next).sockets
      (g0.after o s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
        (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow)
      (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) [])) :=
    { tcps := fun h => by
        rw [hAfter.1]
        change h ∈ g.tcps ↔ _
        rw [stands.program.tcps h]
        constructor
        · rintro ⟨e, m1, a1, t1⟩; obtain ⟨e', a', t', -, -⟩ := hSameRows.forth _ e a1; exact ⟨e', m1, a', t'.trans t1⟩
        · rintro ⟨e', m1, a', t1⟩; obtain ⟨e, a1, t', -, -⟩ := hSameRows.back _ e' a'; exact ⟨e, m1, a1, t'.symm.trans t1⟩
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
            (g := g0) (g' := g0.after o s step _ _ g.tcpNow) (r := r) (more := recordsSeen (tcpRanSeen (p := p) steps calls) [])
            (h := handle) (e := entry) (calls := calls)
            ⟨was.named, was.nm, was.listens, was.icmp, was.abandoned,
              by simpa [g0, put] using was.options, was.room⟩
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
              options := by rw [hAfter.2.2.2.2.2.1]; simpa [g0, put] using hNewSettings
              room := hRep.room }
        · have hOth := hOther' (UScalar.cast .Usize h.row) hEq
          have hAtOld : es.val[h.row.val]? = some e' := by
            have : es'[UScalar.cast .Usize h.row]? = some e' := by simpa [hVal] using hAt1
            rw [hOth] at this; simpa [hVal] using this
          have hNe : h ≠ handle := by
            rintro rfl
            exact hEq (handle_slot_eq selected.row)
          have was := stands.program.tcp h e' ⟨m1, ⟨es, hRead, hAtOld⟩, hTag1⟩
          have hRep := tcpSocketOf_after_reports (before := before.sockets) (after := (before.withTcp next).sockets)
            (g := g0) (g' := g0.after o s step _ _ g.tcpNow) (r := r) (more := recordsSeen (tcpRanSeen (p := p) steps calls) [])
            (h := h) (e := e') (calls := calls)
            ⟨was.named, was.nm, was.listens, was.icmp, was.abandoned,
              by simpa [g0, put, hNe] using was.options, was.room⟩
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
      over := by rw [hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.1]; exact over
      shown := shownKept
      runs := stands.program.tcpTable.runs_after
        ((stands.program.tcps handle).mpr ⟨entry, tcpNamed_of_selected minted selected⟩)
        (by simp [Records.and, hMore])
        (by
          have hShape := hCallsShape entry selected.at_
          cases hEo : entry.opened with
          | none => rw [hEo] at hShape; subst hShape; intro _ h; cases h
          | some gen =>
            rw [hEo] at hShape
            intro c hc n setting data is
            obtain ⟨_, _, rfl⟩ := hShape.2 c hc
            cases is
            exact (handle_slot_eq selected.row).symm)
        (fun k ne => by simp [hAfter.2.1, hAfter.2.2.2.2.2.1, g0, put, ne])
        (fun nm has => by
          rw [hAfter.2.1] at has
          rw [hAfter.2.2.2.2.2.1, show g0.options handle = asked by simp [g0, put]]
          exact runsTold nm has) }
  exact stands.program.frame_tcp_records rfl
    (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) (by simp [Records.and, hMore])
    ⟨hAfter.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hTable (hFields.1.trans stands.program.limit) (hFields.2.1.trans stands.program.anyIp)
    ⟨now, nowRan, at_⟩ ⟨_, shown.addressing, rfl⟩
    ((stands.program.given.frame rfl rfl rfl : GivenOf before.ifaceState g0).after o s step _ _ g.tcpNow hNothing)
    (stands.program.tcpNow.trans (congrArg UScalar.val hNow).symm)
    (by intro polled last; rw [hFields.2.2] at last; cases last)

/-- `ProgramOf` preservation for `setTcpOptions` answering `Ok ()`. -/
theorem keepsProgram_setTcpOptions_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (asked : sockets.tcp.TcpOptions) (next : p.TcpTable)
    (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle asked = ok (.Ok (), next))
    {n : Nat} {m nx : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith codeOffsets s n before m g r)
    (saw : (PublicCall.setTcpOptions (p := p) (before := before) handle minted asked (.Ok ()) next ran).Saw m nx seen)
    (shown : StepOf (PublicCall.setTcpOptions (p := p) (before := before) handle minted asked (.Ok ()) next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow)
    (base : BaseAsAsked s m) (reached : PublicReached p (before.withTcp next) nx)
    (shownKept : ShownReceivable codeOffsets s
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items))) :
    ProgramOf codeOffsets s (before.withTcp next)
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨calls0, named0, ran0⟩ :=
    public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (opens := fun _ => True) (timed := true) ran
  refine keeps_setTcpOptions_ok handle minted asked next ran stands saw shown read tells clock
    (fun k nm over has => ?_) shownKept
  obtain ⟨calls, steps, hCallsOf, _, _, rfl⟩ := saw_tcp_step saw named0
  obtain rfl : calls = calls0 := Library.ok_inj (hCallsOf.symm.trans named0)
  have hMore := recordsSeen_tcpRanSeen (p := p) steps calls
  obtain rfl := no_items read (udps_tcpRanSeen steps calls)
  exact stands.over_after base reached ran0 (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) over has

/-- Unconditional `KeepsProgram` for `setTcpOptions` answering `Ok ()` on a handle with no opened
connection (no host call is made, so `r'` equals `r`). -/
theorem keepsProgram_setTcpOptions_ok_unopened (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (asked : sockets.tcp.TcpOptions) (next : p.TcpTable)
    (ran : sockets.tcp.TcpSockets.set_options p.tcp before.sockets.tcp handle asked = ok (.Ok (), next))
    (hUnopened : ∀ e, TcpNamed before.sockets handle e → e.opened = none) :
    KeepsProgram o s (PublicCall.setTcpOptions (p := p) (before := before) handle minted asked (.Ok ()) next ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  obtain ⟨-, ⟨es, hRead, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨calls0, named0, _⟩ := public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (opens := fun _ => True) (timed := true) ran
  obtain ⟨_, _, _, _, _, slot, _, _, hRow, _, _, _, _, _, _, _, _, _, _, _, _, hCallsShape⟩ :=
    public_tcp_set_options_ok_entries p.storage.tcpEntries ran named0 hRead
  obtain ⟨selSlot, entry, selected⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with
    | .inl refused => by rw [hRow] at refused; cases Library.ok_inj refused
    | .inr found => found
  obtain rfl : selSlot = slot := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans hRow))
  obtain rfl : selected.entries = es := Library.ok_inj (selected.read.symm.trans hRead)
  have hEo : entry.opened = none := hUnopened entry (tcpNamed_of_selected minted selected)
  have hNil : calls0 = [] := by have := hCallsShape entry selected.at_; rwa [hEo] at this
  subst hNil
  obtain ⟨rfl, rfl⟩ := saw.of_no_call named0
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨_, _, _, onDevice⟩ := shown.device
  have told_ := tells.1
  rw [said] at told_
  obtain ⟨_, rfl, _, _, _⟩ := told_
  have hAfter := Program.after_tcp_step o s { g with options := put g.options handle asked,
      answered := put g.answered handle none } step (r.and {}) {} tcpNow
    (by simp [Step.noPoll, said, shownBy]) onDevice.1 rfl
  refine keeps_setTcpOptions_ok handle minted asked next ran stands saw shown read tells clock ?_ ?_
  · rw [Records.and_nothing]; exact stands.program.over
  · rw [Records.and_nothing]; exact stands.program.shown.same hAfter.2.2.2.2.1 hAfter.2.1

/-- `ProgramOf` preservation for `abortTcp` answering `Ok ()`. The connection it had is over, or
the ABORT is on record (`Ends`). -/
theorem keepsProgram_abortTcp_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.abort p.tcp before.sockets.tcp handle = ok (.Ok (), next))
    {n : Nat} {m nx : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith codeOffsets s n before m g r)
    (saw : (PublicCall.abortTcp (p := p) (before := before) handle minted (.Ok ()) next ran).Saw m nx seen)
    (shown : StepOf (PublicCall.abortTcp (p := p) (before := before) handle minted (.Ok ()) next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow)
    (base : BaseAsAsked s m) (reached : PublicReached p (before.withTcp next) nx)
    (shownKept : ∀ k, (k = handle → Refusals (userCalls (recordsSeen seen items).tcpEvents)) →
      ShownWaits codeOffsets s (r.and (recordsSeen seen items)) (g.nm k) (g.shown k)) :
    ProgramOf codeOffsets s (before.withTcp next)
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨calls0, named0, ran0⟩ :=
    public_tcp_abort_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (timed := true) p.storage.tcpLayer.rows ran
  obtain ⟨calls, steps, hCallsOf, _, _, rfl⟩ := saw_tcp_step saw named0
  obtain rfl : calls = calls0 := Library.ok_inj (hCallsOf.symm.trans named0)
  obtain rfl := no_items read (udps_tcpRanSeen steps calls)
  have hMore : recordsSeen (tcpRanSeen (p := p) steps calls) [] =
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } := recordsSeen_tcpRanSeen steps calls
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have told_ := tells.1
  rw [said] at told_
  obtain ⟨_, hEnds, rfl⟩ := told_
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  obtain ⟨-, ⟨es, hRead, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨_, _, hNow, hEp, slot, es', who, ans, hRow, hRef', hLen', hAt', hOther', hCallsEq, hAnswer⟩ :=
    public_tcp_abort_ok_entries p.storage.tcpEntries ran named0 hRead
  obtain ⟨selSlot, entry, selected⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with
    | .inl refused => by rw [hRow] at refused; cases Library.ok_inj refused
    | .inr found => found
  obtain rfl : selSlot = slot := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans hRow))
  obtain rfl : selected.entries = es := Library.ok_inj (selected.read.symm.trans hRead)
  have hKeepCount : ∀ c ∈ calls, KeepCountCall c.1 := by
    rw [hCallsEq]; intro c hc; cases List.mem_singleton.mp hc; trivial
  have hNoRep : ∀ c ∈ calls, ∀ t, c ≠ (.inr (.inr ()), .inr (.inr (.Up (.Report t)))) := by
    rw [hCallsEq]; intro c hc _ hEq; cases List.mem_singleton.mp hc; cases hEq
  have hPlaces' := tcpPlaces_of_ran stands.program.tcpPlaces ran0 hKeepCount hRead hRef' hLen'
  have hTaken : ∀ nm, userCalls (recordsSeen (tcpRanSeen (p := p) steps calls) []).tcpEvents = [.aborted nm] →
      NoneWaits codeOffsets s (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) [])) nm ∧
        Over codeOffsets s (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) [])) nm := by
    intro nm taken
    rw [hMore, hCallsEq, userCalls_single_inl] at taken
    have one := (List.cons.inj taken).1
    rcases hAnswer with rfl | ⟨_, rfl⟩
    · obtain rfl : who = nm := by simpa [userCallOf] using one
      exact stands.over_aborted base reached ran0 (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) hCallsEq
    · simp [userCallOf] at one
  have hNoPoll : step.noPoll := by simp [Step.noPoll, said, shownBy]
  have hNothing : step.givesNothing := by simp [Step.givesNothing, said, shownBy]
  let g0 : Program := g.ending handle (some .aborted)
  have hAfter := Program.after_tcp_step codeOffsets s g0 step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
    (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow hNoPoll onDevice.1 (by rw [hMore])
  have hFields : (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
      (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow).limit = g.limit ∧
      (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
      (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow).anyIp = g.anyIp ∧
      (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
      (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow).settledAt = none := by
    simp [Program.after, said, shownBy, g0, Program.ending]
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
        exact ⟨{ entry with room := 0#usize }, ⟨es', hRef', by rw [← hVal, hEq]; exact hAt' entry selected.at_⟩, rfl, rfl, rfl⟩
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
        · rintro ⟨e', m1, a', t1⟩; obtain ⟨e, a1, t', -, -⟩ := hSameRows.back _ e' a'; exact ⟨e, m1, a1, t'.symm.trans t1⟩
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
            (g := g0) (g' := g0.after codeOffsets s step _ _ g.tcpNow) (r := r) (more := recordsSeen (tcpRanSeen (p := p) steps calls) [])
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
            (g := g0) (g' := g0.after codeOffsets s step _ _ g.tcpNow) (r := r) (more := recordsSeen (tcpRanSeen (p := p) steps calls) [])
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
          rw [has] at hEnds
          rcases hEnds with taken | ⟨-, is⟩
          · obtain ⟨_, cs, c, log, named, reads, now, took, over⟩ := hTaken nm taken
            exact ⟨cs, c, log, named, reads, now, took, .inl over⟩
          · exact is
        · exact stands.over_after base reached ran0
            (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) (h := k)
            (by simpa [g0, Program.ending, put, eq] using over) has
      shown := fun k => by
        rw [hAfter.2.1, hAfter.2.2.2.2.1]
        intro some_
        obtain ⟨nm, has, -⟩ := stands.program.shown k some_
        by_cases eq : k = handle
        · subst eq
          rw [has] at hEnds
          rcases hEnds with taken | ⟨refused, -⟩
          · exact ⟨nm, has, .inr (hTaken nm taken)⟩
          · exact shownKept k (fun _ => refused) some_
        · exact shownKept k (fun is => absurd is eq) some_
      runs := fun k nm has => by
        rw [hAfter.2.1] at has
        rw [hAfter.2.2.2.2.2.1, show (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) [])).tcpEvents =
          r.tcpEvents ++ tcpHostEvents calls by simp [Records.and, hMore], userCalls_append_tcpHostEvents]
        refine (stands.program.runs k nm has).and_calls (noSetOn_hostCalls ?_)
        rw [hCallsEq]
        intro c hc n setting data is
        cases List.mem_singleton.mp hc; cases is }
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

/-- No call of `remove` before its settlement numbers a row. -/
private theorem quiet_abort_pulls {who : TcpName} {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    {pulls : List (TcpSettleCall × TcpSettleAnswer)} (said : ans = .Taken ∨ ∃ e, ans = .Refused e)
    (hPulls : ∀ c ∈ pulls, ∃ p, c = (.inr (.inr ()), .inr (.inr p))) :
    ∀ c ∈ (.inl (.Abort who, tcpNoOctets), .inl (ans, [])) :: pulls, NumbersWithin (fun _ => False) c.1 c.2 := by
  intro c mem
  rcases List.mem_cons.mp mem with rfl | pull
  · rcases said with rfl | ⟨_, rfl⟩ <;> trivial
  · obtain ⟨_, rfl⟩ := hPulls c pull; trivial

/-- Shared `ProgramOf` preservation for `removeTcp` and `releaseTcp` answering `Ok ()`, given
the clause `shown` after the call, and that a row the call left in state Leaving had a connection. -/
private theorem keeps_withoutTcp_ok {opens : Usize → Prop} {next : p.Sockets} {handle : sockets.TcpHandle}
    (minted : handle.tag ≠ 0#u64)
    {call : PublicCall p before { before with sockets := next }}
    {n : Nat} {m nx : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    {calls0 : List (TcpSettleCall × TcpSettleAnswer)}
    (stands : StandsWith codeOffsets s n before m g r)
    (saw : call.Saw m nx seen) (hasCalls : call.TcpCallsOf calls0)
    (ran0 : TcpTableRanCalls p.tcp p.storage.tcpLayer m.base.mtu opens true before.sockets.tcp calls0 next.tcp)
    (hKeepCount : ∀ c ∈ calls0, KeepCountCall c.1)
    (hNoSet : ∀ c ∈ calls0, ∀ n setting data, c.1 ≠ .inl (.Set n setting, data))
    (shown : StepOf call step) (read : UdpItemsOf (PublicObservation.udps seen) items)
    (hToldEq : told = g.withoutTcp handle)
    (hNoPoll : step.noPoll) (hNothing : step.givesNothing) (hUnpolled : polls step.call = false)
    (hFields : ∀ g0 R more t, (g0.after codeOffsets s step R more t).limit = g0.limit ∧
      (g0.after codeOffsets s step R more t).anyIp = g0.anyIp ∧ (g0.after codeOffsets s step R more t).settledAt = none)
    (clock : TcpClock g step tcpNow)
    (hOnly : next = { before.sockets with tcp := next.tcp })
    (hNow : next.tcp.now = before.sockets.tcp.now) (hEp : next.tcp.epoch = before.sockets.tcp.epoch)
    {slot : Usize} {es es' : Slice sockets.TcpEntry}
    (hRead : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.sockets.tcp.entries = ok es)
    (hRow : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok slot))
    (hRef' : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref next.tcp.entries = ok es')
    (hLen' : es'.length = es.length)
    (hAt' : ∀ e, es[slot]? = some e → ∃ e', es'[slot]? = some e' ∧ e'.tag = 0#u64 ∧ e'.generation = e.generation)
    (hOther' : ∀ (j : Usize) (e₀ : sockets.TcpEntry), j ≠ slot → es[j]? = some e₀ →
      es'[j]? = some (tcpEntryAfterCalls j e₀ calls0))
    (base : BaseAsAsked s m) (reached : PublicReached p { before with sockets := next } nx)
    (shownKept : ShownReceivable codeOffsets s
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)))
    (hLeft : ∀ e, es'[slot]? = some e → e.state = .Leaving → g.nm handle ≠ none) :
    ProgramOf codeOffsets s { before with sockets := next }
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨calls, steps, hCallsOf, _, _, rfl⟩ := saw_tcp_step saw hasCalls
  obtain rfl : calls = calls0 := hCallsOf.unique hasCalls
  obtain rfl := no_items read (udps_tcpRanSeen steps calls)
  have hMore : recordsSeen (tcpRanSeen (p := p) steps calls) [] =
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } := recordsSeen_tcpRanSeen steps calls
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, hUnpolled] using clock
  subst hToldEq
  obtain ⟨selSlot, entry, selected⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries before.sockets.tcp handle with
    | .inl refused => by rw [hRow] at refused; cases Library.ok_inj refused
    | .inr found => found
  obtain rfl : selSlot = slot := core.result.Result.Ok.inj (Library.ok_inj (selected.selected.symm.trans hRow))
  obtain rfl : selected.entries = es := Library.ok_inj (selected.read.symm.trans hRead)
  have hPlaces' := tcpPlaces_of_ran stands.program.tcpPlaces ran0 hKeepCount hRead hRef' hLen'
  have hBack (row : U32) (e' : sockets.TcpEntry) (hNe : UScalar.cast .Usize row ≠ slot)
      (hAt1 : es'.val[row.val]? = some e') :
      ∃ e0, es.val[row.val]? = some e0 ∧ tcpEntryAfterCalls (UScalar.cast .Usize row) e0 calls = e' := by
    have hInB : row.val < es.val.length := by
      have h1 := (List.getElem?_eq_some_iff.mp hAt1).1
      have : es'.val.length = es.val.length := hLen'
      omega
    have hE0 := List.getElem?_eq_getElem hInB
    exact ⟨_, hE0, Option.some.inj ((hOther' _ _ hNe (by simpa [handleRow_val] using hE0)).symm.trans
      (by simpa [handleRow_val] using hAt1))⟩
  let g0 : Program := g.withoutTcp handle
  have hAfter := Program.after_tcp_step codeOffsets s g0 step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
    (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow hNoPoll onDevice.1 (by rw [hMore])
  have hTable : TcpTableOf codeOffsets s next
      (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
        (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow)
      (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) [])) :=
    { tcps := fun h => by
        rw [hAfter.1]
        change h ∈ g.tcps.filter (· ≠ handle) ↔ _
        rw [List.mem_filter, stands.program.tcps h]
        constructor
        · rintro ⟨⟨e, m1, ⟨es1, hR1, hAt1⟩, hTag1⟩, hNeB⟩
          have hNe : h ≠ handle := of_decide_eq_true hNeB
          obtain rfl := Library.ok_inj (hRead.symm.trans hR1)
          have hVal : (UScalar.cast .Usize h.row : Usize).val = h.row.val := by
            have hb := h.row.hBounds
            simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : h.row.val < 2 ^ System.Platform.numBits)]
          have hNeSlot : UScalar.cast .Usize h.row ≠ slot := by
            intro eq
            have hSameRow : h.row = handle.row := UScalar.eq_of_val_eq (by rw [← hVal, eq]; exact selected.row)
            have hAt1' : es[slot]? = some e := by rw [← eq]; simpa [hVal] using hAt1
            cases Option.some.inj (selected.at_.symm.trans hAt1')
            have hSameTag : h.tag = handle.tag := hTag1.symm.trans selected.tag
            apply hNe; cases h; cases handle; simp_all
          have hOth := hOther' (UScalar.cast .Usize h.row) e hNeSlot (by simpa [hVal] using hAt1)
          have hK := tcpEntryAfterCalls_keeps (UScalar.cast .Usize h.row) e calls
          exact ⟨tcpEntryAfterCalls (UScalar.cast .Usize h.row) e calls, m1,
            ⟨es', hRef', by simpa [hVal] using hOth⟩, hK.2.1.trans hTag1⟩
        · rintro ⟨e', m1, ⟨es1, hR1, hAt1⟩, hTag1⟩
          obtain rfl := Library.ok_inj (hRef'.symm.trans hR1)
          have hVal : (UScalar.cast .Usize h.row : Usize).val = h.row.val := by
            have hb := h.row.hBounds
            simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : h.row.val < 2 ^ System.Platform.numBits)]
          by_cases hEq : UScalar.cast .Usize h.row = slot
          · obtain ⟨e0, hE0, hZero, _⟩ := hAt' entry selected.at_
            have hAt1' : es'[slot]? = some e' := by rw [← hEq]; simpa [hVal] using hAt1
            cases Option.some.inj (hE0.symm.trans hAt1')
            exact absurd (hTag1.symm.trans hZero) m1
          · obtain ⟨e0, hE0, rfl⟩ := hBack h.row e' hEq hAt1
            have hK := tcpEntryAfterCalls_keeps (UScalar.cast .Usize h.row) e0 calls
            have hNe : h ≠ handle := by rintro rfl; exact hEq (handle_slot_eq selected.row)
            exact ⟨⟨e0, m1, ⟨es, hRead, hE0⟩, hK.2.1.symm.trans hTag1⟩, decide_eq_true hNe⟩
      tcpOnce := by
        rw [hAfter.1]
        exact stands.program.tcpOnce.filter _
      unheld := by
        intro h hNot
        rw [hAfter.1] at hNot
        rw [hAfter.2.1]
        by_cases hEq : h = handle
        · subst hEq; simp [g0, Program.withoutTcp, put]
        · have hNotOld : h ∉ g.tcps := fun hIn => hNot (List.mem_filter.mpr ⟨hIn, decide_eq_true hEq⟩)
          simpa [g0, Program.withoutTcp, put, hEq] using stands.program.unheld h hNotOld
      tcpPlaces := hPlaces'
      tcp := by
        rintro h e' ⟨m1, ⟨es1, hR1, hAt1⟩, hTag1⟩
        obtain rfl := Library.ok_inj (hRef'.symm.trans hR1)
        have hVal : (UScalar.cast .Usize h.row : Usize).val = h.row.val := by
          have hb := h.row.hBounds
          simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : h.row.val < 2 ^ System.Platform.numBits)]
        by_cases hEq : UScalar.cast .Usize h.row = slot
        · obtain ⟨e0, hE0, hZero, _⟩ := hAt' entry selected.at_
          have hAt1' : es'[slot]? = some e' := by rw [← hEq]; simpa [hVal] using hAt1
          cases Option.some.inj (hE0.symm.trans hAt1')
          exact absurd (hTag1.symm.trans hZero) m1
        · obtain ⟨e0, hE0, rfl⟩ := hBack h.row e' hEq hAt1
          have hK := tcpEntryAfterCalls_keeps (UScalar.cast .Usize h.row) e0 calls
          have hNe : h ≠ handle := by rintro rfl; exact hEq (handle_slot_eq selected.row)
          have was := stands.program.tcp h e0 ⟨m1, ⟨es, hRead, hE0⟩, hK.2.1.symm.trans hTag1⟩
          exact tcpSocketOf_after_reports (before := before.sockets) (after := next)
            (g := g0) (g' := g0.after codeOffsets s step _ _ g.tcpNow) (r := r) (more := recordsSeen (tcpRanSeen (p := p) steps calls) [])
            (h := h) (e := e0) (calls := calls)
            ⟨was.named, by simpa [g0, Program.withoutTcp, put, hNe] using was.nm,
              by simpa [g0, Program.withoutTcp, put, hNe] using was.listens,
              by simpa [g0, Program.withoutTcp, put, hNe] using was.icmp,
              by simpa [g0, Program.withoutTcp, put, hNe] using was.abandoned,
              by simpa [g0, Program.withoutTcp, put, hNe] using was.options,
              by simpa [g0, Program.withoutTcp, put, hNe] using was.room⟩
            hEp (by rw [hMore]) hAfter.2.1 hAfter.2.2.1 hAfter.2.2.2.2.2.1 hAfter.2.2.2.1
            (hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h)
            (hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h)
      leaving := by
        rintro row e' ⟨es1, hR1, hAt1⟩ gone
        obtain rfl := Library.ok_inj (hRef'.symm.trans hR1)
        rw [hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        by_cases hEq : UScalar.cast .Usize row = slot
        · have hAt1' : es'[slot]? = some e' := by rw [← hEq]; simpa [handleRow_val] using hAt1
          obtain ⟨nm, on⟩ := Option.ne_none_iff_exists'.mp (hLeft e' hAt1' gone)
          exact ⟨(handle.row, nm), by simp [g0, Program.withoutTcp, on],
            UScalar.eq_of_val_eq (by rw [← handleRow_val row, hEq]; exact selected.row.symm)⟩
        · obtain ⟨e0, hE0, rfl⟩ := hBack row e' hEq hAt1
          have hK := tcpEntryAfterCalls_keeps (UScalar.cast .Usize row) e0 calls
          obtain ⟨x, mem, at_⟩ := stands.program.leaving row e0 ⟨es, hRead, hE0⟩ (hK.1.symm.trans gone)
          exact ⟨x, List.mem_append_left _ mem, at_⟩
      tcpRows := by
        rintro row e' ⟨es1, hR1, hAt1⟩
        obtain rfl := Library.ok_inj (hRef'.symm.trans hR1)
        rw [hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have hVal : (UScalar.cast .Usize row : Usize).val = row.val := by
          have hb := row.hBounds
          simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : row.val < 2 ^ System.Platform.numBits)]
        by_cases hEq : UScalar.cast .Usize row = slot
        · obtain ⟨e0, hE0, _, hGen⟩ := hAt' entry selected.at_
          have hAt1' : es'[slot]? = some e' := by rw [← hEq]; simpa [hVal] using hAt1
          cases Option.some.inj (hE0.symm.trans hAt1')
          rw [hGen]
          exact stands.program.tcpRows row entry ⟨es, hRead, by rw [← hVal, hEq]; exact selected.at_⟩
        · obtain ⟨e0, hE0, rfl⟩ := hBack row e' hEq hAt1
          have hK := tcpEntryAfterCalls_keeps (UScalar.cast .Usize row) e0 calls
          rw [hK.2.2.1]
          exact stands.program.tcpRows row e0 ⟨es, hRead, hE0⟩
      over := fun k nm over has => by
        rw [hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at over
        rw [hAfter.2.1] at has
        by_cases eq : k = handle
        · subst eq; simp [g0, Program.withoutTcp, put] at has
        · exact stands.over_after base reached ran0
            (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) (h := k)
            (by simpa [g0, Program.withoutTcp, put, eq] using over)
            (by simpa [g0, Program.withoutTcp, put, eq] using has)
      shown := shownKept
      runs := stands.program.tcpTable.runs_after
        ((stands.program.tcps handle).mpr ⟨entry, tcpNamed_of_selected minted selected⟩)
        (by simp [Records.and, hMore]) (fun c mem n setting data is => (hNoSet c mem n setting data is).elim)
        (fun k ne => by simp [hAfter.2.1, hAfter.2.2.2.2.2.1, g0, Program.withoutTcp, put, ne])
        (fun nm has => by rw [hAfter.2.1] at has; simp [g0, Program.withoutTcp, put] at has) }
  have hF := hFields g0 (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
    (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow
  exact stands.program.frame_tcp_records (by rw [hOnly])
    (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) (by simp [Records.and, hMore])
    ⟨hAfter.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hTable (hF.1.trans stands.program.limit) (hF.2.1.trans stands.program.anyIp)
    ⟨now, nowRan, at_⟩ ⟨_, shown.addressing, rfl⟩
    ((stands.program.given.frame rfl rfl rfl : GivenOf before.ifaceState g0).after
      codeOffsets s step _ _ g.tcpNow hNothing)
    (stands.program.tcpNow.trans (congrArg UScalar.val hNow).symm)
    (by intro polled last; rw [hF.2.2] at last; cases last)

/-- `ProgramOf` preservation for `removeTcp` answering `Ok ()`. -/
theorem keepsProgram_removeTcp_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (next : p.Sockets)
    (ran : sockets.SocketSet.remove_tcp p.tcp p.udp before.sockets handle = ok (.Ok (), next))
    {n : Nat} {m nx : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith codeOffsets s n before m g r)
    (saw : (PublicCall.removeTcp (p := p) (before := before) handle minted (.Ok ()) next ran).Saw m nx seen)
    (shown : StepOf (PublicCall.removeTcp (p := p) (before := before) handle minted (.Ok ()) next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow)
    (base : BaseAsAsked s m) (reached : PublicReached p { before with sockets := next } nx)
    (shownKept : ShownReceivable codeOffsets s
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items))) :
    ProgramOf codeOffsets s { before with sockets := next }
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨calls0, named0, ran0⟩ :=
    public_tcp_remove_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (timed := true) p.storage.tcpLayer.rows ran
  obtain ⟨-, ⟨es, hRead, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨hOnly, _, hNow, hEp, slot, es', number, ans, pulls, settled, hRow, hCallsEq, said, hPulls, hRef', hLen', hAt', hOther'⟩ :=
    public_tcp_remove_ok_entries p.storage.tcpEntries ran named0 hRead
  have hKeepCount : ∀ c ∈ calls0, KeepCountCall c.1 := by
    rw [hCallsEq]; intro c hc
    rcases List.mem_cons.mp hc with rfl | hTail
    · trivial
    · rcases List.mem_append.mp hTail with hP | hS
      · obtain ⟨_, rfl⟩ := hPulls c hP; trivial
      · cases List.mem_singleton.mp hS; trivial
  have hNoSet : ∀ c ∈ calls0, ∀ n setting data, c.1 ≠ .inl (.Set n setting, data) := by
    rw [hCallsEq]; intro c hc n setting data
    rcases List.mem_cons.mp hc with rfl | hTail
    · nofun
    · rcases List.mem_append.mp hTail with hP | hS
      · obtain ⟨_, rfl⟩ := hPulls c hP; nofun
      · cases List.mem_singleton.mp hS; nofun
  have said := shown.said
  have told_ := tells.1; rw [said] at told_
  exact keeps_withoutTcp_ok minted stands saw named0 ran0 hKeepCount hNoSet shown read told_.2.2
    (by simp [Step.noPoll, said, shownBy]) (by simp [Step.givesNothing, said, shownBy])
    (by simp [polls, said, shownBy]) (fun _ _ _ _ => by simp [Program.after, said, shownBy])
    clock hOnly hNow hEp hRead hRow hRef' hLen'
    (fun e hAt => by obtain ⟨e', h1, h2, _, _, h3, _⟩ := hAt' e hAt; exact ⟨e', h1, h2, h3⟩)
    hOther' base reached shownKept fun e' here gone unopened => by
      obtain ⟨_, e, read, was, -⟩ := stands.program.tcp_row minted hRow
      cases Library.ok_inj (read.symm.trans hRead)
      obtain ⟨_, now_, -, -, -, -, state⟩ := hAt' e was
      cases Option.some.inj (now_.symm.trans here)
      rw [hCallsEq] at ran0
      rw [stands.program.settled stands.reached.tcpLive stands.table minted hRow (pre := _ :: pulls) ran0
        (quiet_abort_pulls said hPulls) unopened, gone] at state
      cases state

/-- `ProgramOf` preservation for `releaseTcp` answering `Ok ()`. -/
theorem keepsProgram_releaseTcp_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (next : p.Sockets)
    (ran : sockets.SocketSet.release_tcp p.tcp p.udp before.sockets handle = ok (.Ok (), next))
    {n : Nat} {m nx : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith codeOffsets s n before m g r)
    (saw : (PublicCall.releaseTcp (p := p) (before := before) handle minted (.Ok ()) next ran).Saw m nx seen)
    (shown : StepOf (PublicCall.releaseTcp (p := p) (before := before) handle minted (.Ok ()) next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow)
    (base : BaseAsAsked s m) (reached : PublicReached p { before with sockets := next } nx)
    (shownKept : ShownReceivable codeOffsets s
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items))) :
    ProgramOf codeOffsets s { before with sockets := next }
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨calls0, named0, ran0⟩ :=
    public_tcp_release_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (timed := true) p.storage.tcpLayer.rows ran
  obtain ⟨-, ⟨es, hRead, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨hOnly, _, hNow, hEp, slot, es', hRow, hRef', hLen', hAt', hOther', hKind⟩ :=
    public_tcp_release_ok_entries p.storage.tcpEntries ran named0 hRead
  have hKeepCount : ∀ c ∈ calls0, KeepCountCall c.1 := by
    rcases hKind with ⟨_, _, hEq⟩ | ⟨pref, _, _, pulls, _, hPref, hEq, _, hPulls, -⟩
    · rw [hEq]; intro c hc; cases List.mem_singleton.mp hc; trivial
    · rw [hEq]; intro c hc
      rcases List.mem_append.mp hc with hP | hTail
      · rcases hPref with ⟨rfl, _⟩ | ⟨_, _, rfl⟩
        · cases hP
        · cases List.mem_singleton.mp hP; trivial
      · rcases List.mem_cons.mp hTail with rfl | hRest
        · trivial
        · rcases List.mem_append.mp hRest with hPl | hS
          · obtain ⟨_, rfl⟩ := hPulls c hPl; trivial
          · cases List.mem_singleton.mp hS; trivial
  have hNoSet : ∀ c ∈ calls0, ∀ n setting data, c.1 ≠ .inl (.Set n setting, data) := by
    rcases hKind with ⟨_, _, hEq⟩ | ⟨pref, _, _, pulls, _, hPref, hEq, _, hPulls, -⟩
    · rw [hEq]; intro c hc n setting data; cases List.mem_singleton.mp hc; nofun
    · rw [hEq]; intro c hc n setting data
      rcases List.mem_append.mp hc with hP | hTail
      · rcases hPref with ⟨rfl, _⟩ | ⟨_, _, rfl⟩
        · cases hP
        · cases List.mem_singleton.mp hP; nofun
      · rcases List.mem_cons.mp hTail with rfl | hRest
        · nofun
        · rcases List.mem_append.mp hRest with hPl | hS
          · obtain ⟨_, rfl⟩ := hPulls c hPl; nofun
          · cases List.mem_singleton.mp hS; nofun
  have said := shown.said
  have told_ := tells.1; rw [said] at told_
  exact keeps_withoutTcp_ok minted stands saw named0 ran0 hKeepCount hNoSet shown read told_.2.1
    (by simp [Step.noPoll, said, shownBy]) (by simp [Step.givesNothing, said, shownBy])
    (by simp [polls, said, shownBy]) (fun _ _ _ _ => by simp [Program.after, said, shownBy])
    clock hOnly hNow hEp hRead hRow hRef' hLen'
    (fun e hAt => by obtain ⟨e', h1, h2, _, _, h3, _⟩ := hAt' e hAt; exact ⟨e', h1, h2, h3⟩)
    hOther' base reached shownKept fun e' here gone unopened => by
      rcases hKind with ⟨nm, on, -⟩ | ⟨pref, _, _, pulls, settled, hPref, hEq, said, hPulls, freed⟩
      · cases (Library.ok_inj ((stands.program.tcp_name_at minted hRow).symm.trans on)).symm.trans unopened
      · obtain ⟨_, e, read, was, -⟩ := stands.program.tcp_row minted hRow
        cases Library.ok_inj (read.symm.trans hRead)
        rw [hEq, ← List.cons_append, ← List.append_assoc] at ran0
        have over := stands.program.settled stands.reached.tcpLive stands.table minted hRow ran0 (fun c mem => by
          rcases List.mem_append.mp mem with early | late
          · rcases hPref with ⟨rfl, _⟩ | ⟨_, _, rfl⟩
            · cases early
            · cases List.mem_singleton.mp early; trivial
          · exact quiet_abort_pulls said hPulls c late) unopened
        obtain ⟨_, now_, free⟩ := freed over e was
        cases Option.some.inj (now_.symm.trans here)
        cases gone.symm.trans free

#print axioms keepsProgram_setTcpOptions_ok
#print axioms keepsProgram_setTcpOptions_ok_unopened
#print axioms keepsProgram_abortTcp_ok
#print axioms keepsProgram_removeTcp_ok
#print axioms keepsProgram_releaseTcp_ok

end StackAccept
