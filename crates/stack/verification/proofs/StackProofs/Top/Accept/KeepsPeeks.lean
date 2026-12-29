import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Sockets.TcpPeekSlice
import StackProofs.Top.Accept.RunsAfter
import StackProofs.Top.Accept.UdpHeadShown
import StackProofs.Top.Accept.TcpShownWritten
import StackProofs.Top.Glue.PollTcpLookCases

/-! # The step law for the calls that show without taking

`KeepsProgram` for `udpMaxSizes` and for the six calls that show without taking: `tcpReadable`,
`tcpPeek`, `tcpPeekSlice`, `udpPeek`, `udpPeekOptions` and `udpPeekSlice`. The native state after such a call is the
state before it, but that `tcpPeekSlice` writes in the socket's entry how many octets it showed. The
ledger changes in one part only: what was shown of the socket. That the octets of TCP now shown are
what a RECEIVE may give is what `Tells` says of the call; that what is shown of a datagram is of the
first in its queue is what the call read (UdpHeadShown.lean).

Seven of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- A ledger that differs in the octets shown, when the clauses `shown` and `ahead` hold of them. -/
theorem ProgramOf.with_shown {state : p.State} {g : Program} {r : Records} (program : ProgramOf o s state g r)
    (shown' : sockets.TcpHandle → List U8)
    (holds : ShownReceivable o s { g with shown := shown' } r)
    (ahead : ∀ h e nm, TcpNamed state.sockets h e → g.nm h = some nm →
      RunAhead p.tcp.fictionet_layer_tcpmemoryMemoryInst s.tcp r.tcpLog state.sockets.tcp.host nm (shown' h).length
        e.shown.val) :
    ProgramOf o s state { g with shown := shown' } r :=
  { program with
    tcp := fun h e named => { program.tcp h e named with }
    udp := fun h e named => { program.udp h e named with }
    shown := holds
    ahead
    given := program.given.frame rfl rfl rfl }

/-- A ledger that differs in what was shown of the next datagrams, when each is the first in its queue. -/
theorem ProgramOf.with_next {state : p.State} {g : Program} {r : Records} (program : ProgramOf o s state g r)
    (next' : sockets.UdpHandle → NextDatagram)
    (holds : ∀ h, next' h ≠ {} → h ∈ g.udps ∧ UdpShownIs state.sockets.udp h (next' h)) :
    ProgramOf o s state { g with next := next' } r :=
  { program with
    tcp := fun h e named => { program.tcp h e named with }
    udp := fun h e named => { program.udp h e named with }
    next := holds
    given := program.given.frame rfl rfl rfl }

/-- The ledger after a call that leaves the interface as it was and is no poll and no setting is true
of the state before it. -/
private theorem keeps_same {after : p.State} {n : Nat} {m : PublicModel p} {g : Program} {r : Records} {step : Step}
    {call : PublicCall p before after} (iface : after.ifaceState = before.ifaceState)
    (reached : PublicReached p before m) (records : RecordsOf n m r)
    (table : PublicTcpTableKept p before.sockets.tcp) (program : ProgramOf o s before g r) (shown : StepOf call step)
    (read : step.read = []) (noPoll : step.noPoll) (limit : ∀ asked, step.call ≠ .receiveLimit asked)
    (anyIp : ∀ on, step.call ≠ .anyIp on) (nothing : step.givesNothing) :
    ProgramOf o s before (g.after o s step (r.and {}) {} g.tcpNow) (r.and {}) := by
  obtain ⟨now, nowRan, at_, _⟩ := shown.device
  have addressing := shown.addressing
  rw [iface] at nowRan addressing
  have stands : StandsAt o s n before g r := ⟨m, reached, records, program, table.ready⟩
  obtain ⟨_, _, _, after, _⟩ := stands.same_state ⟨now, nowRan, at_⟩ addressing noPoll read
    limit anyIp nothing
  exact after

theorem keepsProgram_udpMaxSizes (source remote : fictionet_core.addresses.Address) (tos : U8)
    (answer : Usize × Usize) (ran : Stack.udp_max_sizes p.link.mem before.ifaceState.stack source remote tos = ok answer) :
    KeepsProgram o s (PublicCall.udpMaxSizes (p := p) (before := before) source remote tos answer ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain rfl : g = told := (tells.2.2 (by rw [said]; rfl)).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, setsTcpClock, said, shownBy, polls] using clock
  obtain ⟨_, _, _, onDevice⟩ := shown.device
  have device : step.read = [] := onDevice.1
  exact keeps_same rfl stands.reached stands.records stands.table stands.program shown device
    (by simp [Step.noPoll, said, shownBy]) (by simp [said, shownBy]) (by simp [said, shownBy])
    (by simp [Step.givesNothing, said, shownBy])

/-- A call that shows octets of a TCP socket, and writes at most how many. `runs`: these are no more than the count in the
entry, or they lie before the end of the ring. -/
private theorem keeps_tcpShown {next : p.TcpTable} {call : PublicCall p before (before.withTcp next)}
    (wrote : next = before.sockets.tcp ∨ ∃ slot, StackEffect.TcpShownLess p.tcp slot 0 before.sockets.tcp next)
    (free : call.layerFree = true)
    {h : sockets.TcpHandle} {most : Nat} {answer : core.result.Result (List U8) sockets.tcp.RecvError}
    (names : shownBy call = .tcpShown h most answer)
    (quietDevice : ∀ step, StepOf call step → step.read = [])
    (runs : ∀ {n : Nat} {m : PublicModel p} {g : Program} {r : Records}, StandsWith codeOffsets s n before m g r →
      ∀ octets, answer = .Ok octets → ∀ e nm, TcpNamed (before.withTcp next).sockets h e → g.nm h = some nm →
        octets.length ≤ e.shown.val ∨
          TcpTop.RunHolds p.tcp.fictionet_layer_tcpmemoryMemoryInst s.tcp next.host nm.row octets.length) :
    KeepsProgram codeOffsets s call := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free free
  obtain rfl := no_items read rfl
  have said : step.call = .tcpShown h most answer := shown.said.trans names
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, setsTcpClock, said, polls] using clock
  have told_ := tells.1
  rw [said, show recordsSeen ([] : List (PublicObservation p)) [] = {} from rfl, Records.and_nothing] at told_
  have quiet : step.noPoll ∧ (∀ asked, step.call ≠ .receiveLimit asked) ∧ (∀ on, step.call ≠ .anyIp on) ∧
      step.givesNothing := by
    simp [Step.noPoll, Step.givesNothing, said]
  -- What stood before the call is true of the table after it.
  have kept : ProgramOf codeOffsets s (before.withTcp next) (g.after codeOffsets s step (r.and {}) {} g.tcpNow)
      (r.and {}) := by
    have program := keeps_same (before := before) (after := before.withTcp next) rfl stands.reached stands.records
      stands.table stands.program shown (quietDevice step shown) quiet.1 quiet.2.1 quiet.2.2.1 quiet.2.2.2
    obtain rfl | ⟨_, less⟩ := wrote
    · exact program
    · exact program.tcp_shown less (by simp [Program.after, said])
  cases answer with
  | Err e =>
    obtain rfl : told = g := told_.2.1
    exact kept
  | Ok octets =>
    obtain ⟨-, -, nm, named, -, may, rfl⟩ := told_
    have same (g : Program) : (g.after codeOffsets s step (r.and {}) {} g.tcpNow).shown = g.shown :=
      (Program.after_tcp codeOffsets s g step (r.and {}) {} g.tcpNow quiet.1 (quietDevice step shown)).shown
    refine (congrArg (fun shown => { g.after codeOffsets s step (r.and {}) {} g.tcpNow with shown })
      (same { g with shown := _ })).symm.subst (motive := (ProgramOf codeOffsets s (before.withTcp next) · (r.and {})))
      (kept.with_shown _ (fun k => ?_) fun k e nm' at_ has => ?_)
    · change ShownWaits codeOffsets s (r.and {}) (g.nm k) _
      rw [Records.and_nothing]
      by_cases here : k = h
      · subst here
        by_cases short : octets.length ≤ (g.shown k).length
        · simpa [put, short] using stands.program.shown k
        · have full : octets ≠ [] := by rintro rfl; simp at short
          have now : ShownWaits codeOffsets s r (g.nm k) octets := fun _ => ⟨nm, named, .inl (by simpa [full] using may)⟩
          simpa [put, short] using now
      · simpa [put, here] using stands.program.shown k
    · have ahead := kept.ahead k e nm' at_ has
      rw [same] at ahead
      by_cases here : k = h
      · subst here
        by_cases short : octets.length ≤ (g.shown k).length
        · simpa [put, short] using ahead
        · simpa [put, short] using RunAhead.mk ahead.fresh fun _ => runs stands octets rfl e nm' at_ has
      · simpa [put, here] using ahead

/-- A read that leaves the first datagram of a UDP socket: the ledger stays, or has more of what was shown of it. -/
private theorem keeps_udpRead {call : PublicCall p before before} (free : call.layerFree = true)
    {h : sockets.UdpHandle} (minted : h.tag ≠ 0#u64)
    (quiet : ∀ step : Step, step.call = shownBy call → step.noPoll ∧ (∀ asked, step.call ≠ .receiveLimit asked) ∧
      (∀ on, step.call ≠ .anyIp on) ∧ step.givesNothing ∧ setsTcpClock step.call = false)
    (tells_ : ∀ {n m g told r addressing}, StandsWith o s n before m g r →
      TellsUdp s r addressing [] [] g told (shownBy call) → told = g ∨ ∃ d options more,
        UdpHeadIs before.sockets.udp h d options ∧ NextDatagram.Of more d.1 options d.2 ∧
          told = { g with next := put g.next h more })
    (quietDevice : ∀ step, StepOf call step → step.read = []) : KeepsProgram o s call := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free free
  obtain rfl := no_items read rfl
  obtain ⟨noPoll, limit, anyIp, nothing, still⟩ := quiet step shown.said
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, still] using clock
  have told_ := tells.2.1
  rw [shown.said, show recordsSeen ([] : List (PublicObservation p)) [] = {} from rfl, Records.and_nothing] at told_
  obtain rfl | ⟨d, options, more, head, of_, rfl⟩ := tells_ stands told_
  · exact keeps_same rfl stands.reached stands.records stands.table stands.program shown (quietDevice step shown)
      noPoll limit anyIp nothing
  · refine keeps_same rfl stands.reached stands.records stands.table (stands.program.with_next _ fun k is => ?_) shown
      (quietDevice step shown) noPoll limit anyIp nothing
    by_cases here : k = h
    · subst here
      exact ⟨stands.program.udp_head_held minted head, d, options, head, by simpa [put] using of_⟩
    · simpa [put, here] using stands.program.next k (by simpa [put, here] using is)

/-- A call that shows a datagram of a UDP socket. -/
private theorem keeps_udpShown {call : PublicCall p before before} (free : call.layerFree = true)
    {h : sockets.UdpHandle} {most : Nat}
    {answer : core.result.Result (List U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (names : shownBy call = .udpShown h most answer)
    (minted : h.tag ≠ 0#u64)
    (head : ∀ m, PublicReached p before m → ∀ d, answer = .Ok d → ∃ options, UdpHeadIs before.sockets.udp h d options)
    (quietDevice : ∀ step, StepOf call step → step.read = []) : KeepsProgram o s call := by
  refine keeps_udpRead free minted (fun step is => by simp [Step.noPoll, Step.givesNothing, setsTcpClock, polls, is.trans names])
    (@fun _ _ g _ _ _ stands told_ => ?_) quietDevice
  rw [names] at told_
  cases answer with
  | Err e => exact .inl told_.2.2.1
  | Ok d =>
    obtain ⟨options, head⟩ := head _ stands.reached d rfl
    exact .inr ⟨d, options, { g.next h with datagram := some d }, head,
      ⟨fun _ is => (Option.some.inj is).symm, (stands.program.udp_shown_of head).2⟩, told_.2.2.2.2⟩

/-- The first run that a look read lies before the end of the ring. -/
private theorem StandsWith.looked_runs {n : Nat} {m : PublicModel p} {g : Program} {r : Records}
    (stands : StandsWith codeOffsets s n before m g r) {h : sockets.TcpHandle} (minted : h.tag ≠ 0#u64)
    {first second : Slice U8} (looked : TcpLooked p.tcp before.sockets.tcp h (.octets first second))
    {nm : fictionet_interface_streams.tcp.TcpName} (has : g.nm h = some nm) :
    TcpTop.RunHolds p.tcp.fictionet_layer_tcpmemoryMemoryInst s.tcp before.sockets.tcp.host nm.row first.length := by
  cases looked with
  | octets row named runs =>
    obtain rfl := Option.some.inj (has.symm.trans (recv_name_says stands.program minted row named))
    exact (tcpRel_of_reached stands.reached stands.records stands.holds).run_holds_first runs

theorem keepsProgram_tcpReadable (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Slice U8) sockets.tcp.RecvError)
    (ran : sockets.tcp_data.TcpSockets.readable p.tcp before.sockets.tcp handle = ok answer) :
    KeepsProgram codeOffsets s (PublicCall.tcpReadable (p := p) (before := before) handle minted answer ran) := by
  refine keeps_tcpShown (call := .tcpReadable handle minted answer ran) (.inl rfl) rfl rfl
    (fun _ shown => shown.device.choose_spec.2.2.1) fun stands octets is e nm _ has => .inr ?_
  rcases tcp_readable_cases ran with ⟨_, rfl, -⟩ | ⟨rfl, -⟩ | ⟨first, _, rfl, looked⟩ <;> cases is
  exact stands.looked_runs minted looked has

theorem keepsProgram_tcpPeek (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (most : Usize)
    (answer : core.result.Result (Slice U8) sockets.tcp.RecvError)
    (ran : sockets.tcp_data.TcpSockets.peek p.tcp before.sockets.tcp handle most = ok answer) :
    KeepsProgram codeOffsets s (PublicCall.tcpPeek (p := p) (before := before) handle minted most answer ran) := by
  refine keeps_tcpShown (call := .tcpPeek handle minted most answer ran) (.inl rfl) rfl rfl
    (fun _ shown => shown.device.choose_spec.2.2.1) fun stands octets is e nm _ has => ?_
  rcases tcp_peek_cases ran with ⟨_, rfl, -⟩ | ⟨lent, rfl, ⟨nil, -⟩ | ⟨first, _, front, looked⟩⟩ <;> cases is
  · exact .inl (by simp [nil])
  · exact .inr ((stands.looked_runs minted looked has).mono (by rw [front]; exact List.length_take_le' _ _))

theorem keepsProgram_tcpPeekSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8)
    (ran : sockets.calls.TcpCallsMutATcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled)) :
    KeepsProgram codeOffsets s
      (PublicCall.tcpPeekSlice (p := p) (before := before) handle minted out answer next filled ran) := by
  have run := StackEffect.tcpSockets_peek_slice_effect.mp (StackEffect.tcp_view_peek_slice _ ▸ ran)
  refine @keeps_tcpShown _ _ _ _ (.tcpPeekSlice handle minted out answer next filled ran)
    (run.moved.imp_right fun ⟨slot, _, less⟩ => ⟨slot, less⟩) rfl _ _ _ rfl
    (fun _ shown => shown.device.choose_spec.2.2.1) fun _ octets is e nm named _ => .inl ?_
  cases run with
  | badHandle | noConnection => cases is
  | @noneReady _ _ _ _ said => cases said <;> cases is; exact Nat.zero_le _
  | @copied slot shown count _ _ _ _ _ row _ _ _ _ showed raised =>
    cases is
    refine (List.length_take_le _ _).trans ?_
    have place : slot.val = handle.row.val := by rw [tcp_row_of_slot row, u32_cast_usize_val]
    split at raised
    next =>
      obtain ⟨_, _, rfl⟩ := (tcpEntryAt_shown raised _ _).mp named.2.1
      simp [place]
    next few =>
      subst raised
      obtain rfl := Library.ok_inj (showed.symm.trans (TcpEntryAt.shown_at named.2.1 place))
      exact Nat.not_lt.mp few

theorem keepsProgram_udpPeek (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
    (ran : sockets.udp_calls.UdpSockets.peek p.udp before.sockets.udp handle = ok answer) :
    KeepsProgram o s (PublicCall.udpPeek (p := p) (before := before) handle minted answer ran) :=
  keeps_udpShown rfl rfl minted (fun _ reached _ => udpPeek_head reached ran) fun _ shown => by
    obtain ⟨_, _, _, onDevice⟩ := shown.device
    exact onDevice.1

theorem keepsProgram_udpPeekOptions (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Slice U8) sockets.udp.UdpRecvError)
    (ran : sockets.udp_calls.UdpSockets.peek_options p.udp before.sockets.udp handle = ok answer) :
    KeepsProgram o s (PublicCall.udpPeekOptions (p := p) (before := before) handle minted answer ran) := by
  refine keeps_udpRead rfl minted (fun step is => by simp [Step.noPoll, Step.givesNothing, setsTcpClock, polls, is, shownBy])
    (@fun _ _ g _ _ _ stands told_ => ?_) fun _ shown => ?_
  · cases answer with
    | Err _ => exact .inl told_.2.2.1
    | Ok lent =>
      obtain ⟨d, options, head, is⟩ := udpPeekOptions_head stands.reached ran rfl
      exact .inr ⟨d, options, { g.next handle with options := some lent.val }, head,
        ⟨(stands.program.udp_shown_of head).1, fun _ same => (Option.some.inj same).symm.trans is⟩, told_.2.2.2⟩
  · obtain ⟨_, _, _, onDevice⟩ := shown.device
    exact onDevice.1

theorem keepsProgram_udpPeekSlice (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (filled : Slice U8)
    (ran : sockets.udp_calls.UdpSockets.peek_slice p.udp before.sockets.udp handle out = ok (answer, filled)) :
    KeepsProgram o s (PublicCall.udpPeekSlice (p := p) (before := before) handle minted out answer filled ran) :=
  keeps_udpShown rfl rfl minted (fun _ reached _ => udpPeekSlice_head reached ran) fun _ shown => by
    obtain ⟨_, _, _, onDevice⟩ := shown.device
    exact onDevice.1

#print axioms keepsProgram_udpMaxSizes
#print axioms keepsProgram_tcpReadable
#print axioms keepsProgram_tcpPeek
#print axioms keepsProgram_tcpPeekSlice
#print axioms keepsProgram_udpPeek
#print axioms keepsProgram_udpPeekOptions
#print axioms keepsProgram_udpPeekSlice

end StackAccept
