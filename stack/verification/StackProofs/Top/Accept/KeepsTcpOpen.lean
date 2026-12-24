import StackProofs.Top.Accept.KeepsTcpRan
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Accept.KeepsSetters
import StackProofs.Top.Glue.PollTcpTableRanOpen
import StackProofs.Top.Glue.PollTcpTableRanConnect
import StackProofs.Effect.GivenReads

/-! # The step law for `listen` and `connect` answering `Ok`

The connection of `OpensOnce` is the one the OPEN in the calls of `listen` or `connect` named
(`OpensOnce.eq_of_mem`). Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpHostCall)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- `ProgramOf` preservation for `listen` answering `Ok ()`, tying the `nm` of `OpensOnce` to the
host call in `tcpListenCalls` through `Saw.tcp`, `model.tcpRan` and `recordsSeen`. -/
theorem keepsProgram_listen_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (endpoint : sockets.ListenEndpoint) (next : p.TcpTable)
    (ran : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (.Ok (), next))
    {n : Nat} {m nx : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith codeOffsets s n before m g r)
    (saw : (PublicCall.listen (p := p) (before := before) handle minted endpoint (.Ok ()) next ran).Saw m nx seen)
    (shown : StepOf (PublicCall.listen (p := p) (before := before) handle minted endpoint (.Ok ()) next ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow)
    (base : BaseAsAsked s m) (reached : PublicReached p (before.withTcp next) nx) :
    ProgramOf codeOffsets s (before.withTcp next)
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨calls0, named0, ran0⟩ :=
    public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (opens := (· = UScalar.cast .Usize handle.row)) (timed := true) p.storage.tcpLayer.rows
      (fun _ => tcp_row_of_slot) ran
  obtain ⟨calls, steps, hCallsOf, _, _, rfl⟩ := saw_tcp_step saw named0
  obtain rfl : calls = calls0 := Library.ok_inj (hCallsOf.symm.trans named0)
  obtain rfl := no_items read (udps_tcpRanSeen steps calls)
  have hMore : recordsSeen (tcpRanSeen (p := p) steps calls) [] =
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } := recordsSeen_tcpRanSeen steps calls
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have told_ := tells.1
  rw [said, hMore] at told_
  obtain ⟨_, callTold, nmTold, hOnce, _, rfl, runsTold⟩ := told_
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  obtain ⟨-, ⟨es, hRead, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨_, _, hNow, hEp, slot, nm, bound, es', pre, post, hRow, hNmRow, _, _, hRef', hLen',
    hAt', hOther', hCallsEq, hPre, hPost, _⟩ :=
    public_tcp_listen_ok_entries p.storage.tcpEntries p.storage.tcpLayer ran named0 hRead
  -- Tie `nmTold` from `OpensOnce` to `nm` from `tcpListenCalls` via `OpensOnce.eq_of_mem`.
  have hMem : UserCall.opened (.OpenPassive slot endpoint.port bound) nm ∈ userCalls (tcpHostEvents calls) := by
    rw [hCallsEq]; exact mem_userCalls_openPassive
  obtain ⟨_, hNmEq⟩ := hOnce.eq_of_mem hMem
  subst hNmEq
  obtain ⟨_, _, _, _, held, -⟩ := stands.program.tcp_row minted hRow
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
  let g0 : Program := g.opened handle nm (some endpoint)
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
  have hTable := tcpTableOf_after_open (set := before.sockets) (set' := (before.withTcp next).sockets)
    (g := g) (g0 := g0) (g' := g0.after codeOffsets s step _ _ g.tcpNow) (r := r)
    (r' := r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
    (more := recordsSeen (tcpRanSeen (p := p) steps calls) [])
    minted stands.program.tcpTable hPlaces' hEp hRead hRow hNmRow hRef' hLen' hAt' hOther'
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
      by_cases eq : k = handle
      · subst eq; simp [g0, Program.opened, put] at over
      · exact stands.over_after base reached ran0 (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) (h := k)
          (by simpa [g0, Program.opened, put, eq] using over) (by simpa [g0, Program.opened, put, eq] using has))
    (stands.shown_after_others base reached ran0 (by simp [Records.and, hMore]) (by simp [Records.and, hMore])
      ran0.1.within (fun _ _ _ _ mem => hKeepCount _ mem)
      (fun _ _ ne has => stands.program.tcpTable.others_apart held ne has)
      (fun k ne => by simp [hAfter.2.1, hAfter.2.2.2.2.1, g0, Program.opened, put, ne])
      (by simp [hAfter.2.2.2.2.1, g0, Program.opened, put]))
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

/-- `ProgramOf` preservation for `connect` answering `Ok ()`, tying the `nm` of `OpensOnce` to the
host call in `tcpConnectCalls` through `Saw.tcp`, `model.tcpRan` and `recordsSeen`. -/
theorem keepsProgram_connect_ok (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (remote : sockets.Endpoint) (from_ : sockets.ListenEndpoint)
    (next : p.TcpTable) (cx' : iface.context.Context)
    (ran : sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx
      remote from_ = ok (.Ok (), next, cx'))
    {n : Nat} {m nx : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat}
    (stands : StandsWith codeOffsets s n before m g r)
    (saw : (PublicCall.connect (p := p) (before := before) handle minted remote from_ (.Ok ()) next cx' ran).Saw m nx seen)
    (shown : StepOf (PublicCall.connect (p := p) (before := before) handle minted remote from_ (.Ok ()) next cx' ran) step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells codeOffsets s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow)
    (base : BaseAsAsked s m) (reached : PublicReached p (before.withTcp next) nx) :
    ProgramOf codeOffsets s { before.withTcp next with ifaceState := { before.ifaceState with cx := cx' } }
      (told.after codeOffsets s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have hMtu : before.ifaceState.cx.device_ip_mtu = m.base.mtu := stands.reached.lower.deviceMtu
  obtain ⟨calls0, named0, ran0⟩ :=
    public_tcp_connect_calls (laws := p.storage.tcpLayer) (mtu := m.base.mtu)
      (opens := (· = UScalar.cast .Usize handle.row)) (timed := true) p.storage.tcpLayer.rows hMtu
      (fun _ => tcp_row_of_slot) ran
  obtain ⟨calls, steps, hCallsOf, _, _, rfl⟩ := saw_tcp_step saw named0
  obtain rfl : calls = calls0 := Library.ok_inj (hCallsOf.symm.trans named0)
  obtain rfl := no_items read (udps_tcpRanSeen steps calls)
  have hMore : recordsSeen (tcpRanSeen (p := p) steps calls) [] =
      { tcpLog := steps, tcpEvents := tcpHostEvents calls } := recordsSeen_tcpRanSeen steps calls
  have said := shown.said
  obtain ⟨now, nowRan, at_, onDevice⟩ := shown.device
  have told_ := tells.1
  rw [said, hMore] at told_
  obtain ⟨_, callTold, nmTold, srcTold, portTold, hOnce, _, _, rfl, runsTold⟩ := told_
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  obtain ⟨-, ⟨es, hRead, -⟩, -⟩ := stands.program.tcpPlaces
  obtain ⟨hCxFrame, _, _, hNow, hEp, slot, nm, source, drawn, port, es', pre, post, hRow, hNmRow,
    _, _, _, hRef', hLen', hAt', hOther', hCallsEq, hPre, hPost, _⟩ :=
    public_tcp_connect_ok_entries p.storage.tcpEntries p.storage.tcpLayer ran named0 hRead
  -- Tie `nmTold` from `OpensOnce` to `nm` from `tcpConnectCalls` via `OpensOnce.eq_of_mem`.
  have hMem : UserCall.opened (.OpenActive slot source port remote.address remote.port) nm ∈
      userCalls (tcpHostEvents calls) := by
    rw [hCallsEq]; exact mem_userCalls_openActive
  obtain ⟨_, hNmEq⟩ := hOnce.eq_of_mem hMem
  subst hNmEq
  obtain ⟨_, _, _, _, held, -⟩ := stands.program.tcp_row minted hRow
  have hKeepCount : ∀ c ∈ calls, KeepCountCall c.1 := by
    rw [hCallsEq]; intro c hc
    rcases List.mem_append.mp hc with h1 | hP
    · rcases List.mem_append.mp h1 with hPreMem | hMid
      · rcases hPre c hPreMem with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
      · cases List.mem_singleton.mp hMid; trivial
    · obtain ⟨_, _, rfl⟩ := hPost c hP; trivial
  have hSets : ∀ c ∈ calls, ∀ n setting data, c.1 = .inl (.Set n setting, data) → n.row = slot := by
    rw [hCallsEq]; intro c hc n setting data is
    rcases List.mem_append.mp hc with h1 | hP
    · rcases List.mem_append.mp h1 with hPreMem | hMid
      · rcases hPre c hPreMem with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases is
      · cases List.mem_singleton.mp hMid; cases is
    · obtain ⟨_, _, rfl⟩ := hPost c hP; cases is; exact hNmRow
  have hPlaces' := tcpPlaces_of_ran stands.program.tcpPlaces ran0 hKeepCount hRead hRef' hLen'
  have hNoPoll : step.noPoll := by simp [Step.noPoll, said, shownBy]
  have hNothing : step.givesNothing := by simp [Step.givesNothing, said, shownBy]
  let g0 : Program := { g.opened handle nm none with
    dials := (g.opened handle nm none).dials ++
      [⟨⟨srcTold, portTold, remote⟩, handle, nm, step.now, g.sent.length, g.got.length,
        (r.and { tcpLog := steps, tcpEvents := tcpHostEvents calls }).linkLog.length⟩] }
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
  have hTable := tcpTableOf_after_open (set := before.sockets) (set' := (before.withTcp next).sockets)
    (g := g) (g0 := g0) (g' := g0.after codeOffsets s step _ _ g.tcpNow) (r := r)
    (r' := r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
    (more := recordsSeen (tcpRanSeen (p := p) steps calls) [])
    minted stands.program.tcpTable hPlaces' hEp hRead hRow hNmRow hRef' hLen' hAt' hOther'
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
      by_cases eq : k = handle
      · subst eq; simp [g0, Program.opened, put] at over
      · exact stands.over_after base reached ran0 (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) (h := k)
          (by simpa [g0, Program.opened, put, eq] using over) (by simpa [g0, Program.opened, put, eq] using has))
    (stands.shown_after_others base reached ran0 (by simp [Records.and, hMore]) (by simp [Records.and, hMore])
      ran0.1.within (fun _ _ _ _ mem => hKeepCount _ mem)
      (fun _ _ ne has => stands.program.tcpTable.others_apart held ne has)
      (fun k ne => by simp [hAfter.2.1, hAfter.2.2.2.2.1, g0, Program.opened, put, ne])
      (by simp [hAfter.2.2.2.2.1, g0, Program.opened, put]))
  have hGivenCx : GivenOf { before.ifaceState with cx := cx' }
      (g0.after codeOffsets s step (r.and (recordsSeen (tcpRanSeen (p := p) steps calls) []))
        (recordsSeen (tcpRanSeen (p := p) steps calls) []) g.tcpNow) := by
    have hG0 := (stands.program.given.frame rfl rfl rfl : GivenOf before.ifaceState g0).after codeOffsets s step _ _ g.tcpNow hNothing
    have hGivenSame : ({ before.ifaceState with cx := cx' } : p.Iface).cx.given = before.ifaceState.cx.given := by
      rw [hCxFrame]
    exact hG0.of_reads (fun _ => rfl) (fun _ => rfl)
      (StackEffect.interface_ip_addrs_of_given (by rw [hGivenSame]))
      (StackEffect.interface_routes_of_given (by rw [hGivenSame]))
  have hAddrsCx : ∃ addressing, iface.InterfaceOf.addressing { before.ifaceState with cx := cx' } = ok addressing ∧
      (g0.after codeOffsets s step _ _ g.tcpNow).addrs = heldBy addressing := by
    refine ⟨step.addressing, ?_, rfl⟩
    have hA := shown.addressing
    unfold iface.InterfaceOf.addressing at hA ⊢
    rw [hCxFrame]; exact hA
  exact stands.program.frame_tcp_records rfl
    (by simp [Records.and, hMore]) (by simp [Records.and, hMore]) (by simp [Records.and, hMore])
    ⟨hAfter.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hAfter.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    hTable (hFields.1.trans stands.program.limit) (hFields.2.1.trans stands.program.anyIp)
    ⟨now, nowRan, at_⟩ hAddrsCx hGivenCx
    (stands.program.tcpNow.trans (congrArg UScalar.val hNow).symm)
    (by intro polled last; rw [hFields.2.2] at last; cases last)

#print axioms keepsProgram_listen_ok
#print axioms keepsProgram_connect_ok

end StackAccept
