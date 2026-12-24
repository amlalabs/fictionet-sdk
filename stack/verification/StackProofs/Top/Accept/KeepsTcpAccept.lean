import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Accept.TcpAdded
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Glue.PollTcpTableRanOpen
import StackProofs.Top.Glue.PollTcpTableRanAccept

/-! # The step law for `accept` answering `Ok`

One theorem for each way of `accept_run`. Where no row is opened the law holds without a premise; where one
is, `nm` is the name the OPEN in the calls gave. Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- Unconditional `KeepsProgram` for `accept` when `listener.row = none` and `add_tcp` finds no free
place (`unarmed` full). -/
theorem keepsProgram_accept_unarmed_full (listener kept : sockets.listener.Listening)
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64) (next : p.Sockets)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (.Ok none, next, kept))
    (hRow : listener.row = none)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Err (), next)) :
    KeepsProgram o s (PublicCall.accept (p := p) (before := before) listener minted (.Ok none) next kept ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  have hNoCall : (PublicCall.accept (p := p) (before := before) listener minted (.Ok none) next kept ran).TcpCallsOf [] := by
    simp [PublicCall.TcpCallsOf, tcpAcceptCalls, hRow, tcpListenFreshCalls, add]
  obtain ⟨rfl, rfl⟩ := saw.of_no_call hNoCall
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have told_ := tells.1
  rw [said] at told_
  obtain ⟨-, -, hNext⟩ := told_
  rw [hRow] at hNext
  have hKeptRow : kept.row = none := by
    cases accept_run ran with
    | unarmed _ arm =>
      cases arm with
      | full _ => rfl
      | listening add' _ _ => rw [add] at add'; cases Library.ok_inj add'
    | stale r _ | pending r _ _ | relisten r _ _ _ _ | handover r _ _ _ _ => rw [hRow] at r; cases r
  have rflTold : told = g := by
    rcases hNext with ⟨_, _, rfl, _⟩ | ⟨_, hSome, _⟩
    · rfl
    · rw [hKeptRow] at hSome; cases hSome
  subst rflTold
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  obtain ⟨-, ⟨es, hRead, -⟩, -⟩ := stands.program.tcpPlaces
  have rowsLe : ∀ r, sockets.tcp.TcpSockets.rows p.tcp before.sockets.tcp = ok r → r.val ≤ U32.max := by
    intro r' ran'
    obtain ⟨⟨n', rowsRan, count⟩, -, small⟩ := stands.program.tcpPlaces
    obtain rfl := Library.ok_inj (rowsRan.symm.trans ran')
    omega
  have shape := socketSet_add_tcp_shape add
  obtain ⟨udp, -, -, -, host, -, -, read', -⟩ := socketSet_add_tcp_full_spec p.storage.tcpEntries hRead rowsLe add
  have hTable := stands.program.tcpTable.same_table
    (fun es0 read0 => by obtain rfl := Library.ok_inj (hRead.symm.trans read0); exact read') host
    (congrArg (fun x => x.tcp.epoch) shape)
  have hNoPoll : step.noPoll := by simp [Step.noPoll, said, shownBy]
  have hNothing : step.givesNothing := by simp [Step.givesNothing, said, shownBy]
  have keptS := Program.after_sockets o s g step r {} g.tcpNow hNoPoll onDevice.1 rfl rfl
  rw [Records.and_nothing]
  exact stands.program.frame_tcp_table udp
    ((⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : Program.SameUdp g g).then keptS)
    (hTable.same keptS)
    (by simp [Program.after, said, shownBy]; exact stands.program.limit)
    (by simp [Program.after, said, shownBy]; exact stands.program.anyIp)
    ⟨now, nowRan, at_⟩ ⟨_, shown.addressing, rfl⟩
    (stands.program.given.after o s step r {} g.tcpNow hNothing)
    (stands.program.tcpNow.trans (congrArg (fun x => x.tcp.now.val) shape).symm)
    (by intro polled last; simp [Program.after, said, shownBy] at last)

/-- Unconditional `KeepsProgram` for `accept` when the listener's row is in `LISTEN` or
`SYN-RECEIVED` (`pending`: no host call, state unchanged). -/
theorem keepsProgram_accept_pending (listener kept : sockets.listener.Listening)
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64) (next : p.Sockets)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (.Ok none, next, kept))
    {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus}
    (hRow : listener.row = some h)
    (hStatus : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st))
    (hState : st.state = .Listen ∨ st.state = .SynReceived) :
    KeepsProgram o s (PublicCall.accept (p := p) (before := before) listener minted (.Ok none) next kept ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  have hNoCall : (PublicCall.accept (p := p) (before := before) listener minted (.Ok none) next kept ran).TcpCallsOf [] := by
    rcases hState with hs | hs <;> simp [PublicCall.TcpCallsOf, tcpAcceptCalls, hRow, hStatus, hs, tcpAcceptWay]
  obtain ⟨rfl, rfl⟩ := saw.of_no_call hNoCall
  obtain rfl := no_items read rfl
  have rflNext : next = before.sockets := by
    cases accept_run ran with
    | unarmed r _ => rw [hRow] at r; cases r
    | stale _ s' => rw [hStatus] at s'; cases Library.ok_inj s'
    | pending _ _ _ => rfl
    | relisten _ s' cl _ _ =>
      rw [hStatus] at s'; cases core.result.Result.Ok.inj (Library.ok_inj s')
      rcases hState with hs | hs <;> (rw [cl] at hs; cases hs)
    | handover _ s' ne _ _ =>
      rw [hStatus] at s'; cases core.result.Result.Ok.inj (Library.ok_inj s')
      rcases hState with hs | hs
      · exact absurd hs ne.1
      · exact absurd hs ne.2
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have told_ := tells.1
  rw [said] at told_
  obtain ⟨-, -, hBody⟩ := told_
  rw [hRow] at hBody
  have rflTold : told = g := by
    rcases hBody.2 with ⟨_, rfl, _⟩ | ⟨_, _, ⟨b, a, hEq, _⟩, _⟩
    · rfl
    · simp at hEq
  subst rflTold
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  have hSameState : ({ before with sockets := next } : p.State) = before := by rw [rflNext]
  rw [hSameState]
  obtain ⟨_, _, _, program, _⟩ := stands.standsAt.same_state ⟨now, nowRan, at_⟩ shown.addressing
    (by simp [Step.noPoll, said, shownBy]) onDevice.1 (by simp [said, shownBy]) (by simp [said, shownBy])
    (by simp [Step.givesNothing, said, shownBy])
  exact program

/-- `ProgramOf` preservation for `accept` when a CLOSED row with nothing to hand over relistens
(`relisten`), tying `nm` from `OpensOnce` to `tcpAcceptCalls` via `OpensOnce.eq_of_mem`. -/
theorem keepsProgram_accept_relisten (listener kept : sockets.listener.Listening)
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64) (next : p.Sockets)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (.Ok none, next, kept))
    {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus} {ts : p.TcpTable}
    (hRow : listener.row = some h)
    (hStatus : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st))
    (hClosed : st.state = .Closed)
    (hNothingHand : sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets h = ok true)
    (hListen : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp h listener.«local» = ok (.Ok (), ts))
    {n : Nat} {m nx : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith codeOffsets s n before m g r)
    (saw : (PublicCall.accept (p := p) (before := before) listener minted (.Ok none) next kept ran).Saw m nx seen)
    (shown : StepOf (PublicCall.accept (p := p) (before := before) listener minted (.Ok none) next kept ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow)
    (base : BaseAsAsked s m) (reached : PublicReached p { before with sockets := next } nx) :
    ProgramOf codeOffsets s { before with sockets := next }
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have rflNext : next = { before.sockets with tcp := ts } := by
    cases accept_run ran with
    | unarmed r _ => rw [hRow] at r; cases r
    | stale _ s' => rw [hStatus] at s'; cases Library.ok_inj s'
    | pending _ s' hs =>
      rw [hStatus] at s'; cases core.result.Result.Ok.inj (Library.ok_inj s')
      rcases hs with hs | hs <;> (rw [hClosed] at hs; cases hs)
    | relisten r _ _ _ l' =>
      cases Option.some.inj (hRow.symm.trans r)
      cases (Library.ok_pair_inj (hListen.symm.trans l')).2; rfl
    | handover r s' _ cl _ =>
      cases Option.some.inj (hRow.symm.trans r)
      rw [hStatus] at s'; cases core.result.Result.Ok.inj (Library.ok_inj s')
      have := cl hClosed; rw [hNothingHand] at this; cases Library.ok_inj this
  obtain ⟨calls0, named0, ran0⟩ :=
    public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (opens := (· = UScalar.cast .Usize h.row)) (timed := true) p.storage.tcpLayer.rows
      (fun _ => tcp_row_of_slot) hListen
  have hAccNamed : tcpAcceptCalls p.tcp p.udp before.sockets listener = ok calls0 := by
    simp [tcpAcceptCalls, hRow, hStatus, hClosed, tcpAcceptWay, hNothingHand, named0]
  obtain ⟨calls, steps, hCallsOf, _, _, rfl⟩ := saw_tcp_step saw hAccNamed
  obtain rfl : calls = calls0 := Library.ok_inj (hCallsOf.symm.trans hAccNamed)
  obtain rfl := no_items read (udps_tcpRanSeen steps calls)
  have hMore : recordsSeen (tcpRanSeen (p := p) steps calls) [] =
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } := recordsSeen_tcpRanSeen steps calls
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  obtain ⟨-, ⟨es, hRead, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨_, _, hNow, hEp, slot, nm, bound, es', pre, post, hRowOf, hNmRow, _, _, hRef', hLen',
    hAt', hOther', hCallsEq, hPre, hPost, _⟩ :=
    public_tcp_listen_ok_entries p.storage.tcpEntries p.storage.tcpLayer hListen named0 hRead
  have hMem : UserCall.opened (.OpenPassive slot listener.«local».port bound) nm ∈ userCalls (tcpHostEvents calls) := by
    rw [hCallsEq]; exact mem_userCalls_openPassive
  have told_ := tells.1
  rw [said, hMore] at told_
  obtain ⟨-, -, hBody⟩ := told_
  rw [hRow] at hBody
  have hRel : Relisted (userCalls (tcpHostEvents calls)) g told
      (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }) h listener := by
    rcases hBody.2 with ⟨hEmpty, _, _⟩ | hR
    · rw [hEmpty] at hMem; cases hMem
    · exact hR
  obtain ⟨callTold, nmTold, hOnce, _, rfl, runsTold⟩ := hRel
  obtain ⟨_, hNmEq⟩ := hOnce.eq_of_mem hMem
  subst hNmEq
  obtain ⟨_, _, _, _, held, -⟩ := stands.program.tcp_row (minted h hRow) hRowOf
  have hKeepCount : ∀ c ∈ calls, KeepCountCall c.1 := by
    rw [hCallsEq]; intro c hc
    rcases List.mem_append.mp hc with h1 | hP
    · rcases List.mem_append.mp h1 with hPreMem | hMid
      · rcases hPre c hPreMem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
      · cases List.mem_singleton.mp hMid; trivial
    · obtain ⟨_, _, rfl⟩ := hPost c hP; trivial
  have hSets : ∀ c ∈ calls, ∀ n setting data, c.1 = .inl (.Set n setting, data) → n.row = slot := by
    rw [hCallsEq]; intro c hc n setting data is
    rcases List.mem_append.mp hc with h1 | hP
    · rcases List.mem_append.mp h1 with hPreMem | hMid
      · rcases hPre c hPreMem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases is
      · cases List.mem_singleton.mp hMid; cases is
    · obtain ⟨_, _, rfl⟩ := hPost c hP; cases is; exact hNmRow
  have hPlaces' := tcpPlaces_of_ran stands.program.tcpPlaces ran0 hKeepCount hRead hRef' hLen'
  have hNoPoll : step.noPoll := by simp [Step.noPoll, said, shownBy]
  have hNothing : step.givesNothing := by simp [Step.givesNothing, said, shownBy]
  let g0 : Program := g.opened h nm (some listener.«local»)
  have hAfter := Program.after_tcp_step codeOffsets s g0 step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
    (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow hNoPoll onDevice.1 (by rw [hMore])
  have hFields : (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
      (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow).limit = g.limit ∧
      (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
      (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow).anyIp = g.anyIp ∧
      (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
      (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow).settledAt = none := by
    simp [Program.after, said, shownBy, g0, Program.opened]
  have hNoRep : reportsOn nm (tcpHostEvents calls) = [] := stands.not_reported ran0 hCallsEq rfl hPost
  have hTable := tcpTableOf_after_open (set := before.sockets) (set' := next)
    (g := g) (g0 := g0) (g' := g0.after codeOffsets s step _ _ g.tcpNow) (r := r)
    (r' := r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
    (more := recordsSeen (tcpRanSeen (p := p) steps calls) [])
    (minted h hRow) stands.program.tcpTable (by rw [rflNext]; exact hPlaces') (by rw [rflNext]; exact hEp)
    hRead hRowOf hNmRow (by rw [rflNext]; exact hRef') hLen' hAt' hOther'
    (by rw [hMore]) hNoRep
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨hAfter.1, hAfter.2.1, hAfter.2.2.1, hAfter.2.2.2.1, hAfter.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    (by simp [Records.and, hMore]) hSets
    (by rw [hAfter.2.2.2.2.2.1]; rw [← hMore] at runsTold; exact runsTold)
    (fun k n over has => by
      rw [hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at over
      rw [hAfter.2.1] at has
      by_cases eq : k = h
      · subst eq; simp [g0, Program.opened, put] at over
      · exact stands.over_after base reached (by rw [rflNext]; exact ran0)
          (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) (h := k)
          (by simpa [g0, Program.opened, put, eq] using over) (by simpa [g0, Program.opened, put, eq] using has))
    (stands.shown_after_others base reached (by rw [rflNext]; exact ran0)
      (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) ran0.1.within (fun _ _ _ _ mem => hKeepCount _ mem)
      (fun _ _ ne has => stands.program.tcpTable.others_apart held ne has)
      (fun k ne => by simp [hAfter.2.1, hAfter.2.2.2.2.1, g0, Program.opened, put, ne])
      (by simp [hAfter.2.2.2.2.1, g0, Program.opened, put]))
  exact stands.program.frame_tcp_records (by rw [rflNext])
    (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) (by simp [Records.and, hMore])
    ⟨hAfter.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hTable (hFields.1.trans stands.program.limit) (hFields.2.1.trans stands.program.anyIp)
    ⟨now, nowRan, at_⟩ ⟨_, shown.addressing, rfl⟩
    ((stands.program.given.frame rfl rfl rfl : GivenOf before.ifaceState g0).after
      codeOffsets s step _ _ g.tcpNow hNothing)
    (by rw [rflNext]; exact stands.program.tcpNow.trans (congrArg UScalar.val hNow).symm)
    (by intro polled last; rw [hFields.2.2] at last; cases last)

/-- Unconditional `KeepsProgram` for `accept` handover (`Ok (some h)`) when `listen_fresh` finds no
free TCP place (`ListenFreshRun.full`). -/
theorem keepsProgram_accept_handover_full (listener kept : sockets.listener.Listening)
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64) (h : sockets.TcpHandle) (next : p.Sockets)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (.Ok (some h), next, kept))
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Err (), next)) :
    KeepsProgram o s (PublicCall.accept (p := p) (before := before) listener minted (.Ok (some h)) next kept ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached shown read tells placed clock
  have hFreshFull : tcpAcceptCalls p.tcp p.udp before.sockets listener = ok [] := by
    cases accept_run ran with
    | @handover _ st fresh _ r status hs cl arm =>
      cases arm with
      | full add' =>
        have hWay : tcpAcceptWay st.state = .handsOver ∨ (st.state = .Closed ∧
            sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets h = ok false) := by
          cases hSt : st.state <;> simp [hSt] at hs cl ⊢
          · exact cl
        rcases hWay with hW | ⟨hCl, hNot⟩
        · simp [tcpAcceptCalls, r, status, hW, tcpListenFreshCalls, add']
        · simp [tcpAcceptCalls, r, status, hCl, tcpAcceptWay, hNot, tcpListenFreshCalls, add']
      | listening add' _ _ | listenRefused add' _ _ _ _ | optionsRefused add' _ _ _ =>
        rw [add] at add'; cases Library.ok_inj add'
  obtain ⟨rfl, rfl⟩ := saw.of_no_call hFreshFull
  obtain rfl := no_items read rfl
  have hKeptRow : kept.row = none := by
    cases accept_run ran with
    | handover _ _ _ _ arm =>
      cases arm with
      | full _ => rfl
      | listening add' _ _ | listenRefused add' _ _ _ _ | optionsRefused add' _ _ _ =>
        rw [add] at add'; cases Library.ok_inj add'
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have told_ := tells.1; rw [said] at told_
  have rflTold : told = g := by
    rcases told_.2.2.2.1 with ⟨_, _, rfl, _⟩ | ⟨_, hSome, _⟩
    · rfl
    · rw [hKeptRow] at hSome; cases hSome
  subst rflTold
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  obtain ⟨-, ⟨es, hRead, -⟩, -⟩ := stands.program.tcpPlaces
  have rowsLe : ∀ r, sockets.tcp.TcpSockets.rows p.tcp before.sockets.tcp = ok r → r.val ≤ U32.max := by
    intro r' ran'
    obtain ⟨⟨n', rowsRan, count⟩, -, small⟩ := stands.program.tcpPlaces
    obtain rfl := Library.ok_inj (rowsRan.symm.trans ran')
    omega
  have shape := socketSet_add_tcp_shape add
  obtain ⟨udp, -, -, -, host, -, -, read', -⟩ := socketSet_add_tcp_full_spec p.storage.tcpEntries hRead rowsLe add
  have hTable := stands.program.tcpTable.same_table
    (fun es0 read0 => by obtain rfl := Library.ok_inj (hRead.symm.trans read0); exact read') host
    (congrArg (fun x => x.tcp.epoch) shape)
  have hNoPoll : step.noPoll := by simp [Step.noPoll, said, shownBy]
  have hNothing : step.givesNothing := by simp [Step.givesNothing, said, shownBy]
  have keptS := Program.after_sockets o s g step r {} g.tcpNow hNoPoll onDevice.1 rfl rfl
  rw [Records.and_nothing]
  exact stands.program.frame_tcp_table udp
    ((⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : Program.SameUdp g g).then keptS)
    (hTable.same keptS)
    (by simp [Program.after, said, shownBy]; exact stands.program.limit)
    (by simp [Program.after, said, shownBy]; exact stands.program.anyIp)
    ⟨now, nowRan, at_⟩ ⟨_, shown.addressing, rfl⟩
    (stands.program.given.after o s step r {} g.tcpNow hNothing)
    (stands.program.tcpNow.trans (congrArg (fun x => x.tcp.now.val) shape).symm)
    (by intro polled last; simp [Program.after, said, shownBy] at last)

/-- Shared `ProgramOf` preservation for `accept` when `listen_fresh` adds a fresh row `fresh`, sets
`listener.options`, and listens on `listener.local` (covers both `unarmed` and `handover`). -/
private theorem keeps_accept_listenFresh_listening
    {listener kept : sockets.listener.Listening}
    {minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64}
    {answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError}
    {fresh : sockets.TcpHandle} {ss1 : p.Sockets} {ts ts1 : p.TcpTable}
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (answer, { ss1 with tcp := ts1 }, kept))
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Ok fresh, ss1))
    (set : sockets.tcp.TcpSockets.set_options p.tcp ss1.tcp fresh listener.options = ok (.Ok (), ts))
    (listen : sockets.tcp_calls.TcpSockets.listen p.tcp ts fresh listener.«local» = ok (.Ok (), ts1))
    (hKeptRow : kept.row = some fresh)
    (hCallsEqAcc : ∀ calls, tcpListenFreshCalls p.tcp p.udp before.sockets listener.«local» listener.options = ok calls →
      tcpAcceptCalls p.tcp p.udp before.sockets listener = ok calls)
    {n : Nat} {m nx : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith codeOffsets s n before m g r)
    (saw : (PublicCall.accept (p := p) (before := before) listener minted answer { ss1 with tcp := ts1 } kept ran).Saw m nx seen)
    (shown : StepOf (PublicCall.accept (p := p) (before := before) listener minted answer { ss1 with tcp := ts1 } kept ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (hNextRow : NextRow (userCalls (recordsSeen seen items).tcpEvents) g told s
      (r.and (recordsSeen seen items)) listener kept)
    (clock : TcpClock g step tcpNow)
    (base : BaseAsAsked s m) (reached : PublicReached p { before with sockets := { ss1 with tcp := ts1 } } nx) :
    ProgramOf codeOffsets s { before with sockets := { ss1 with tcp := ts1 } }
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨cSet, hSetNamed, ranSet⟩ := public_tcp_set_options_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (opens := fun _ => True) (timed := true) set
  obtain ⟨cLis, hLisNamed, ranLis⟩ :=
    public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (opens := (· = UScalar.cast .Usize fresh.row)) (timed := true) p.storage.tcpLayer.rows
      (fun _ => tcp_row_of_slot) listen
  have hFreshNamed : tcpListenFreshCalls p.tcp p.udp before.sockets listener.«local» listener.options = ok (cSet ++ cLis) := by
    simp [tcpListenFreshCalls, add, hSetNamed, set, hLisNamed, listen]
  have hAccNamed := hCallsEqAcc _ hFreshNamed
  obtain ⟨calls, steps, hCallsOf, _, _, rfl⟩ := saw_tcp_step saw hAccNamed
  obtain rfl : calls = cSet ++ cLis := Library.ok_inj (hCallsOf.symm.trans hAccNamed)
  obtain rfl := no_items read (udps_tcpRanSeen steps (cSet ++ cLis))
  have hMore : recordsSeen (tcpRanSeen (p := p) steps (cSet ++ cLis)) [] =
      { tcpLog := steps, tcpEvents := tcpHostEvents (cSet ++ cLis) } := recordsSeen_tcpRanSeen steps (cSet ++ cLis)
  -- Step 1: `add_tcp` yields `table1` on `ss1`.
  obtain ⟨hFreshNotIn, _, _, hUdp1, hNow1, table1⟩ := TcpTableOf.added stands.program add
  have hMinted : fresh.tag ≠ 0#u64 := by
    obtain ⟨_, m1, _, _⟩ := (table1.tcps fresh).mp (List.mem_cons_self ..)
    exact m1
  -- Step 2: `set_options` on the unopened `fresh` row emits `cSet = []` and writes `listener.options`.
  obtain ⟨-, ⟨es1, hRead1, -⟩, -⟩ := table1.tcpPlaces
  obtain ⟨_, _, hNowS, hEpS, _, slotS, esS, newS, hRowS, hRefS, hLenS,
    hAck, hTs, hNag, hHL, hTos, hAlg, hTo, hKa, hAtS, hOtherS, hCallsS⟩ :=
    public_tcp_set_options_ok_entries p.storage.tcpEntries set hSetNamed hRead1
  obtain ⟨selS, entry1, selected1⟩ :=
    match tcpEntryAt_or_refused p.storage.tcpEntries ss1.tcp fresh with
    | .inl refused => by rw [hRowS] at refused; cases Library.ok_inj refused
    | .inr found => found
  obtain rfl : selS = slotS := core.result.Result.Ok.inj (Library.ok_inj (selected1.selected.symm.trans hRowS))
  obtain rfl : selected1.entries = es1 := Library.ok_inj (selected1.read.symm.trans hRead1)
  have hSock1 := table1.tcp fresh entry1 (tcpNamed_of_selected hMinted selected1)
  have hUnopened : entry1.opened = none := by
    have hNm1 : ({ g.withoutTcp fresh with tcps := fresh :: g.tcps, tcpRows := fresh.row :: g.tcpRows } : Program).nm fresh = none := by
      simp [Program.withoutTcp, put]
    rw [hNm1] at hSock1
    cases ho : entry1.opened with
    | none => rfl
    | some _ => have := hSock1.nm; rw [ho] at this; cases this
  have hCSetNil : cSet = [] := by have := hCallsS entry1 selected1.at_; rwa [hUnopened] at this
  subst hCSetNil
  simp only [List.nil_append] at hMore hNextRow reached ⊢
  obtain ⟨cAll, hAllNamed, ranAll, -⟩ := public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
    (timed := true) p.storage.tcpLayer.rows ran
  obtain rfl : cLis = cAll := Library.ok_inj (hAccNamed.symm.trans hAllNamed)
  -- Step 3: `listen` on `ts` names `nm` and ties `nmTold` from `NextRow`/`OpensOnce` to `nm`.
  obtain ⟨_, _, hNowL, hEpL, slotL, nm, bound, esL, pre, post, hRowL, hNmRow, _, _, hRefL, hLenL,
    hAtL, hOtherL, hCallsEq, hPre, hPost, _⟩ :=
    public_tcp_listen_ok_entries p.storage.tcpEntries p.storage.tcpLayer listen hLisNamed hRefS
  have hMem : UserCall.opened (.OpenPassive slotL listener.«local».port bound) nm ∈ userCalls (tcpHostEvents cLis) := by
    rw [hCallsEq]; exact mem_userCalls_openPassive
  rw [hMore] at hNextRow
  rcases hNextRow with ⟨hNone, _⟩ | ⟨rowTold, hSome, _, _, callTold, nmTold, hOnce, _, rfl, runsTold⟩
  · rw [hKeptRow] at hNone; cases hNone
  · cases Option.some.inj (hKeptRow.symm.trans hSome)
    obtain ⟨_, hNmEq⟩ := hOnce.eq_of_mem hMem
    subst hNmEq
    -- Build intermediate `TcpTableOf` on `{ ss1 with tcp := ts }` for `g1` (using `g.withoutTcp fresh`
    -- so `fresh` matches `table1` identically on every field, while `g1.opened fresh ...` matches
    -- `told` on every field since `fresh ∉ g.tcps` and `g.nm fresh = none`).
    let g1 : Program := { g.withoutTcp fresh with tcps := fresh :: g.tcps, tcpRows := fresh.row :: g.tcpRows,
      options := put g.options fresh listener.options }
    let g1Raw : Program := { g with tcps := fresh :: g.tcps, tcpRows := fresh.row :: g.tcpRows,
      options := put g.options fresh listener.options }
    have hNoNmFresh : g.nm fresh = none := stands.program.unheld fresh hFreshNotIn
    have hNewSettings : SettingsOf listener.options newS :=
      { ackDelay := hAck, timestamps := hTs, nagle := hNag, hopLimit := hHL, tos := hTos, algorithm := hAlg,
        userTimeout := by rw [hTo]; cases listener.options.timeout <;> rfl,
        keepAlive := by rw [hKa]; cases listener.options.keep_alive <;> rfl }
    have hKeepSet : ∀ c ∈ ([] : List (TcpSettleCall × TcpSettleAnswer)), KeepCountCall c.1 := fun _ h => nomatch h
    have hPlacesS := tcpPlaces_of_ran table1.tcpPlaces ranSet hKeepSet hRead1 hRefS hLenS
    have hKeepLis : ∀ c ∈ cLis, KeepCountCall c.1 := by
      rw [hCallsEq]; intro c hc
      rcases List.mem_append.mp hc with h1 | hP
      · rcases List.mem_append.mp h1 with hPreMem | hMid
        · rcases hPre c hPreMem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
        · cases List.mem_singleton.mp hMid; trivial
      · obtain ⟨_, _, rfl⟩ := hPost c hP; trivial
    have hSetsL : ∀ c ∈ cLis, ∀ n setting data, c.1 = .inl (.Set n setting, data) → n.row = slotL := by
      rw [hCallsEq]; intro c hc n setting data is
      rcases List.mem_append.mp hc with h1 | hP
      · rcases List.mem_append.mp h1 with hPreMem | hMid
        · rcases hPre c hPreMem with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases is
        · cases List.mem_singleton.mp hMid; cases is
      · obtain ⟨_, _, rfl⟩ := hPost c hP; cases is; exact hNmRow
    have hPlacesL := tcpPlaces_of_ran hPlacesS ranLis hKeepLis hRefS hRefL hLenL
    have hG1Table : TcpTableOf codeOffsets s { ss1 with tcp := ts } g1 r := by
      have hSameRowsS : SameTcpRows ss1 { ss1 with tcp := ts } := by
        constructor
        · rintro row e' ⟨es0, hR0, hAt0⟩
          obtain rfl := Library.ok_inj (hRefS.symm.trans hR0)
          have hVal : (UScalar.cast .Usize row : Usize).val = row.val := by
            have hb := row.hBounds
            simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : row.val < 2 ^ System.Platform.numBits)]
          by_cases hEq : UScalar.cast .Usize row = slotS
          · have hAt0' : esS[slotS]? = some e' := by rw [← hEq]; simpa [hVal] using hAt0
            cases Option.some.inj ((hAtS entry1 selected1.at_).symm.trans hAt0')
            exact ⟨entry1, ⟨es1, hRead1, by rw [← hVal, hEq]; exact selected1.at_⟩, rfl, rfl, rfl⟩
          · have hOth := hOtherS (UScalar.cast .Usize row) hEq
            have hAt0' : esS[UScalar.cast .Usize row]? = some e' := by simpa [hVal] using hAt0
            rw [hOth] at hAt0'
            exact ⟨e', ⟨es1, hRead1, by simpa [hVal] using hAt0'⟩, rfl, rfl, rfl⟩
        · rintro row e ⟨es0, hR0, hAt0⟩
          obtain rfl := Library.ok_inj (hRead1.symm.trans hR0)
          have hVal : (UScalar.cast .Usize row : Usize).val = row.val := by
            have hb := row.hBounds
            simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : row.val < 2 ^ System.Platform.numBits)]
          by_cases hEq : UScalar.cast .Usize row = slotS
          · have hAt0' : es1[slotS]? = some e := by rw [← hEq]; simpa [hVal] using hAt0
            cases Option.some.inj (selected1.at_.symm.trans hAt0')
            exact ⟨_, ⟨esS, hRefS, by rw [← hVal, hEq]; exact hAtS entry1 selected1.at_⟩, rfl, rfl, rfl⟩
          · have hOth := hOtherS (UScalar.cast .Usize row) hEq
            exact ⟨e, ⟨esS, hRefS, by rw [← hVal, hOth]; simpa [hVal] using hAt0⟩, rfl, rfl, rfl⟩
      exact
        { tcps := fun k => by
            change k ∈ fresh :: g.tcps ↔ _
            have hT := table1.tcps k
            change k ∈ fresh :: g.tcps ↔ _ at hT
            rw [hT]
            constructor
            · rintro ⟨e, m1, a1, t1⟩; obtain ⟨e', a', t', -, -⟩ := hSameRowsS.forth _ e a1; exact ⟨e', m1, a', t'.trans t1⟩
            · rintro ⟨e', m1, a', t1⟩; obtain ⟨e, a1, t', -, -⟩ := hSameRowsS.back _ e' a'; exact ⟨e, m1, a1, t'.symm.trans t1⟩
          tcpOnce := table1.tcpOnce
          unheld := table1.unheld
          tcpPlaces := hPlacesS
          tcp := by
            rintro k e' ⟨m1, ⟨es0, hR0, hAt0⟩, hTag0⟩
            obtain rfl := Library.ok_inj (hRefS.symm.trans hR0)
            have hVal : (UScalar.cast .Usize k.row : Usize).val = k.row.val := by
              have hb := k.row.hBounds
              simp [UScalar.cast, UScalar.val, Nat.mod_eq_of_lt (by omega : k.row.val < 2 ^ System.Platform.numBits)]
            by_cases hEq : UScalar.cast .Usize k.row = slotS
            · have hAt0' : esS[slotS]? = some e' := by rw [← hEq]; simpa [hVal] using hAt0
              cases Option.some.inj ((hAtS entry1 selected1.at_).symm.trans hAt0')
              have hIs : k = fresh := by
                have ht : k.tag = fresh.tag := hTag0.symm.trans selected1.tag
                have hr : k.row = fresh.row := UScalar.eq_of_val_eq (by rw [← hVal, hEq]; exact selected1.row)
                cases k; cases fresh; simp_all
              subst hIs
              exact
                { named := hSock1.named
                  nm := hSock1.nm
                  listens := hSock1.listens
                  icmp := hSock1.icmp
                  abandoned := hSock1.abandoned
                  options := by simpa [g1, put] using hNewSettings
                  room := by
                    show (g1.room fresh).length = if entry1.room_epoch = ts.epoch then entry1.room.val else 0
                    rw [hEpS]; exact hSock1.room }
            · have hOth := hOtherS (UScalar.cast .Usize k.row) hEq
              have hAtOld : es1.val[k.row.val]? = some e' := by
                have : esS[UScalar.cast .Usize k.row]? = some e' := by simpa [hVal] using hAt0
                rw [hOth] at this; simpa [hVal] using this
              have hNe : k ≠ fresh := by rintro rfl; exact hEq (handle_slot_eq selected1.row)
              have was := table1.tcp k e' ⟨m1, ⟨es1, hRead1, hAtOld⟩, hTag0⟩
              exact
                { named := was.named
                  nm := was.nm
                  listens := was.listens
                  icmp := was.icmp
                  abandoned := was.abandoned
                  options := by simpa [g1, Program.withoutTcp, put, hNe] using was.options
                  room := by
                    show (g1.room k).length = if e'.room_epoch = ts.epoch then e'.room.val else 0
                    rw [hEpS]; exact was.room }
          leaving := fun row e' at' => by
            obtain ⟨e, a1, -, st', -⟩ := hSameRowsS.back row e' at'
            rw [st']; exact table1.leaving row e a1
          tcpRows := fun row e' at' => by
            obtain ⟨e, a1, -, -, gen'⟩ := hSameRowsS.back row e' at'
            rw [gen']; exact table1.tcpRows row e a1
          over := table1.over
          shown := table1.shown
          runs := fun k n has => by
            by_cases eq : k = fresh
            · subst eq; simp [g1, Program.withoutTcp, put] at has
            · simpa [g1, Program.withoutTcp, put, eq] using table1.runs k n has }
    have hPutOver : ∀ {A : Type} (f : sockets.TcpHandle → A) (a b : A),
        put (put f fresh a) fresh b = put f fresh b := by
      intro A f a b; funext x; unfold put; split <;> rfl
    have hG0Eq : g1Raw.opened fresh nm (some listener.«local») = g1.opened fresh nm (some listener.«local») := by
      have hLeav : g.leaving ++ ((g.nm fresh).map (fresh.row, ·)).toList = g.leaving := by rw [hNoNmFresh]; simp
      have hNm1 : g1.nm fresh = none := by simp [g1, Program.withoutTcp, put]
      have hNmRaw : g1Raw.nm fresh = none := hNoNmFresh
      dsimp only [g1, g1Raw, Program.opened, Program.withoutTcp]
      simp only [hPutOver, hLeav, hNoNmFresh]
    have said := shown.said
    obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
    obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
    have hNoPoll : step.noPoll := by simp [Step.noPoll, said, shownBy]
    have hNothing : step.givesNothing := by simp [Step.givesNothing, said, shownBy]
    rw [hG0Eq]
    let g0 : Program := g1.opened fresh nm (some listener.«local»)
    have hAfter := Program.after_tcp_step codeOffsets s g0 step
      (r.and (recordsSeen (tcpRanSeen (p := p) steps cLis) []))
      (recordsSeen (tcpRanSeen (p := p) steps cLis) []) g.tcpNow hNoPoll onDevice.1 (by rw [hMore])
    have hFields : (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps cLis) []))
        (recordsSeen (tcpRanSeen (p := p) steps cLis) []) g.tcpNow).limit = g.limit ∧
        (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps cLis) []))
        (recordsSeen (tcpRanSeen (p := p) steps cLis) []) g.tcpNow).anyIp = g.anyIp ∧
        (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps cLis) []))
        (recordsSeen (tcpRanSeen (p := p) steps cLis) []) g.tcpNow).settledAt = none := by
      simp [Program.after, said, shownBy, g0, g1, Program.opened]
    have hNoRep : reportsOn nm (tcpHostEvents cLis) = [] := stands.not_reported ranAll hCallsEq rfl hPost
    have hTable := tcpTableOf_after_open (set := { ss1 with tcp := ts }) (set' := { ss1 with tcp := ts1 })
      (g := g1) (g0 := g0) (g' := g0.after codeOffsets s step _ _ g.tcpNow) (r := r)
      (r' := r.and (recordsSeen (tcpRanSeen (p := p) steps cLis) []))
      (more := recordsSeen (tcpRanSeen (p := p) steps cLis) [])
      hMinted hG1Table hPlacesL hEpL hRefS hRowL hNmRow hRefL hLenL hAtL hOtherL
      (by rw [hMore]) hNoRep
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨hAfter.1, hAfter.2.1, hAfter.2.2.1, hAfter.2.2.2.1, hAfter.2.2.2.2.2.1,
        hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      (by simp [Records.and, hMore]) hSetsL
      (by rw [hAfter.2.2.2.2.2.1]; rw [← hMore] at runsTold; exact runsTold)
      (fun k n over has => by
        rw [hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at over
        rw [hAfter.2.1] at has
        by_cases eq : k = fresh
        · subst eq; simp [g0, g1, Program.opened, Program.withoutTcp, put] at over
        · exact stands.over_after base reached ranAll
            (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) (h := k)
            (by simpa [g0, g1, Program.opened, Program.withoutTcp, put, eq] using over)
            (by simpa [g0, g1, Program.opened, Program.withoutTcp, put, eq] using has))
      (stands.shown_after_others base reached ranAll (by simp [Records.and, hMore]) (by simp [Records.and, hMore])
        ranLis.1.within (fun _ _ _ _ mem => hKeepLis _ mem)
        (fun _ _ ne has => hG1Table.others_apart (List.mem_cons_self ..) ne
          (by simpa [g1, Program.withoutTcp, put, ne] using has))
        (fun k ne => by simp [hAfter.2.1, hAfter.2.2.2.2.1, g0, g1, Program.opened, Program.withoutTcp, put, ne])
        (by simp [hAfter.2.2.2.2.1, g0, g1, Program.opened, Program.withoutTcp, put]))
    exact stands.program.frame_tcp_records hUdp1
      (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) (by simp [Records.and, hMore])
      ⟨hAfter.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.1,
        hAfter.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      hTable (hFields.1.trans stands.program.limit) (hFields.2.1.trans stands.program.anyIp)
      ⟨now, nowRan, at_⟩ ⟨_, shown.addressing, rfl⟩
      ((stands.program.given.frame rfl rfl rfl : GivenOf before.ifaceState g0).after
        codeOffsets s step _ _ g.tcpNow hNothing)
      (stands.program.tcpNow.trans ((congrArg UScalar.val hNowL).trans ((congrArg UScalar.val hNowS).trans (congrArg UScalar.val hNow1))).symm)
      (by intro polled last; rw [hFields.2.2] at last; cases last)

/-- `ProgramOf` preservation for `accept` when `listener.row = none` and `listen_fresh` succeeds. -/
theorem keepsProgram_accept_unarmed_listening (listener kept : sockets.listener.Listening)
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64)
    {fresh : sockets.TcpHandle} {ss1 : p.Sockets} {ts ts1 : p.TcpTable}
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Ok none, { ss1 with tcp := ts1 }, kept))
    (hRow : listener.row = none)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Ok fresh, ss1))
    (set : sockets.tcp.TcpSockets.set_options p.tcp ss1.tcp fresh listener.options = ok (.Ok (), ts))
    (listen : sockets.tcp_calls.TcpSockets.listen p.tcp ts fresh listener.«local» = ok (.Ok (), ts1))
    {n : Nat} {m nx : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith codeOffsets s n before m g r)
    (saw : (PublicCall.accept (p := p) (before := before) listener minted (.Ok none) { ss1 with tcp := ts1 } kept ran).Saw m nx seen)
    (shown : StepOf (PublicCall.accept (p := p) (before := before) listener minted (.Ok none) { ss1 with tcp := ts1 } kept ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow)
    (base : BaseAsAsked s m) (reached : PublicReached p { before with sockets := { ss1 with tcp := ts1 } } nx) :
    ProgramOf codeOffsets s { before with sockets := { ss1 with tcp := ts1 } }
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have hKeptRow : kept.row = some fresh := by
    cases accept_run ran with
    | unarmed _ arm =>
      cases arm with
      | full add' => rw [add] at add'; cases Library.ok_inj add'
      | listening add' _ _ =>
        cases core.result.Result.Ok.inj (Library.ok_pair_inj (add.symm.trans add')).1; rfl
    | stale r _ | pending r _ _ | relisten r _ _ _ _ | handover r _ _ _ _ => rw [hRow] at r; cases r
  have said := shown.said
  have told_ := tells.1; rw [said] at told_
  obtain ⟨-, -, hNext⟩ := told_
  rw [hRow] at hNext
  exact keeps_accept_listenFresh_listening ran add set listen hKeptRow
    (fun calls hC => by simp [tcpAcceptCalls, hRow, hC])
    stands saw shown read hNext clock base reached

/-- `ProgramOf` preservation for `accept` handover (`Ok (some h)`) when `listen_fresh` succeeds. -/
theorem keepsProgram_accept_handover_listening (listener kept : sockets.listener.Listening)
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64) (h : sockets.TcpHandle)
    {fresh : sockets.TcpHandle} {ss1 : p.Sockets} {ts ts1 : p.TcpTable}
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Ok (some h), { ss1 with tcp := ts1 }, kept))
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets = ok (.Ok fresh, ss1))
    (set : sockets.tcp.TcpSockets.set_options p.tcp ss1.tcp fresh listener.options = ok (.Ok (), ts))
    (listen : sockets.tcp_calls.TcpSockets.listen p.tcp ts fresh listener.«local» = ok (.Ok (), ts1))
    {n : Nat} {m nx : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith codeOffsets s n before m g r)
    (saw : (PublicCall.accept (p := p) (before := before) listener minted (.Ok (some h)) { ss1 with tcp := ts1 } kept ran).Saw m nx seen)
    (shown : StepOf (PublicCall.accept (p := p) (before := before) listener minted (.Ok (some h)) { ss1 with tcp := ts1 } kept ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow)
    (base : BaseAsAsked s m) (reached : PublicReached p { before with sockets := { ss1 with tcp := ts1 } } nx) :
    ProgramOf codeOffsets s { before with sockets := { ss1 with tcp := ts1 } }
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have hKeptRow : kept.row = some fresh := by
    cases accept_run ran with
    | handover _ _ _ _ arm =>
      cases arm with
      | full add' => rw [add] at add'; cases Library.ok_inj add'
      | listening add' _ _ =>
        cases core.result.Result.Ok.inj (Library.ok_pair_inj (add.symm.trans add')).1; rfl
      | listenRefused add' set' listen' _ _ =>
        obtain ⟨h1, rfl⟩ := Library.ok_pair_inj (add.symm.trans add')
        cases core.result.Result.Ok.inj h1
        cases (Library.ok_pair_inj (set.symm.trans set')).2
        rw [listen] at listen'; cases Library.ok_inj listen'
      | optionsRefused add' set' _ _ =>
        obtain ⟨h1, rfl⟩ := Library.ok_pair_inj (add.symm.trans add')
        cases core.result.Result.Ok.inj h1
        rw [set] at set'; cases Library.ok_inj set'
  have hCallsEqAcc : ∀ calls, tcpListenFreshCalls p.tcp p.udp before.sockets listener.«local» listener.options = ok calls →
      tcpAcceptCalls p.tcp p.udp before.sockets listener = ok calls := by
    intro calls hC
    cases accept_run ran with
    | @handover _ st _ _ r status hs cl _ =>
      cases hSt : st.state <;> simp [hSt] at hs cl
      all_goals first
        | simp [tcpAcceptCalls, r, status, hSt, tcpAcceptWay, hC]
        | simp [tcpAcceptCalls, r, status, hSt, tcpAcceptWay, cl, hC]
  have said := shown.said
  have told_ := tells.1; rw [said] at told_
  exact keeps_accept_listenFresh_listening ran add set listen hKeptRow hCallsEqAcc
    stands saw shown read told_.2.2.2.1 clock base reached

#print axioms keepsProgram_accept_unarmed_full
#print axioms keepsProgram_accept_pending
#print axioms keepsProgram_accept_relisten
#print axioms keepsProgram_accept_unarmed_listening
#print axioms keepsProgram_accept_handover_full
#print axioms keepsProgram_accept_handover_listening

end StackAccept
