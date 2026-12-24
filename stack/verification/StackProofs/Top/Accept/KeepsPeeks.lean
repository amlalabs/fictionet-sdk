import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.UdpHeadShown

/-! # The step law for the calls that leave the state as it was

`KeepsProgram` for `udpMaxSizes` and for the five calls that show without taking: `tcpReadable`,
`tcpPeek`, `tcpPeekSlice`, `udpPeek` and `udpPeekSlice`. The native state after such a call is the
state before it. The ledger changes in one part only: what was shown of the socket. That the octets of TCP
now shown are what a RECEIVE may give is what `Tells` says of the call; that the datagram shown is the first in
its queue is what the call read (UdpHeadShown.lean).

Six of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- A ledger that differs in the octets shown, when the clause `shown` holds of them. -/
theorem ProgramOf.with_shown {state : p.State} {g : Program} {r : Records} (program : ProgramOf o s state g r)
    (shown' : sockets.TcpHandle → List U8)
    (holds : ShownReceivable o s { g with shown := shown' } r) :
    ProgramOf o s state { g with shown := shown' } r :=
  { program with
    tcp := fun h e named =>
      let old := program.tcp h e named
      ⟨old.named, old.nm, old.listens, old.icmp, old.abandoned, old.options, old.room⟩
    udp := fun h e named =>
      let old := program.udp h e named
      ⟨old.named, old.options, old.error, old.slot, old.placed, old.draft⟩
    shown := holds
    given := program.given.frame rfl rfl rfl }

/-- A ledger that differs in the datagrams shown, when each is the first in its queue. -/
theorem ProgramOf.with_next {state : p.State} {g : Program} {r : Records} (program : ProgramOf o s state g r)
    (next' : sockets.UdpHandle → Option (List U8 × sockets.udp.UdpTo))
    (holds : ∀ h d, next' h = some d → h ∈ g.udps ∧ UdpHeadIs state.sockets.udp h d) :
    ProgramOf o s state { g with next := next' } r :=
  { program with
    tcp := fun h e named =>
      let old := program.tcp h e named
      ⟨old.named, old.nm, old.listens, old.icmp, old.abandoned, old.options, old.room⟩
    udp := fun h e named =>
      let old := program.udp h e named
      ⟨old.named, old.options, old.error, old.slot, old.placed, old.draft⟩
    next := holds
    given := program.given.frame rfl rfl rfl }

/-- A call that leaves the state as it was and is no poll and no setting keeps a true ledger true. -/
private theorem keeps_same {n : Nat} {m : PublicModel p} {g : Program} {r : Records} {step : Step}
    {call : PublicCall p before before} (reached : PublicReached p before m) (records : RecordsOf n m r)
    (table : PublicTcpTableKept p before.sockets.tcp) (program : ProgramOf o s before g r) (shown : StepOf call step)
    (read : step.read = []) (noPoll : step.noPoll) (limit : ∀ asked, step.call ≠ .receiveLimit asked)
    (anyIp : ∀ on, step.call ≠ .anyIp on) (nothing : step.givesNothing) :
    ProgramOf o s before (g.after o s step (r.and {}) {} g.tcpNow) (r.and {}) := by
  obtain ⟨now, nowRan, at_, _⟩ := shown.device
  have stands : StandsAt o s n before g r := ⟨m, reached, records, program, table.ready⟩
  obtain ⟨_, _, _, after, _⟩ := stands.same_state ⟨now, nowRan, at_⟩ shown.addressing noPoll read
    limit anyIp nothing
  exact after

theorem keepsProgram_udpMaxSizes (source remote : fictionet_core.addresses.Address) (tos : U8)
    (answer : Usize × Usize) (ran : Stack.udp_max_sizes before.ifaceState.stack source remote tos = ok answer) :
    KeepsProgram o s (PublicCall.udpMaxSizes (p := p) (before := before) source remote tos answer ran) := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free rfl
  obtain rfl := no_items read rfl
  have said := shown.said
  obtain rfl : g = told := (tells.2.2 (by rw [said]; rfl)).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, shownBy, polls] using clock
  obtain ⟨_, _, _, onDevice⟩ := shown.device
  have device : step.read = [] := onDevice.1
  exact keeps_same stands.reached stands.records stands.table stands.program shown device
    (by simp [Step.noPoll, said, shownBy]) (by simp [said, shownBy]) (by simp [said, shownBy])
    (by simp [Step.givesNothing, said, shownBy])

/-- A call that shows octets of a TCP socket. -/
private theorem keeps_tcpShown {call : PublicCall p before before} (free : call.layerFree = true)
    {h : sockets.TcpHandle} {most : Nat} {answer : core.result.Result (List U8) sockets.tcp.RecvError}
    (names : shownBy call = .tcpShown h most answer)
    (quietDevice : ∀ step, StepOf call step → step.read = []) : KeepsProgram o s call := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free free
  obtain rfl := no_items read rfl
  have said : step.call = .tcpShown h most answer := shown.said.trans names
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, polls] using clock
  have told_ := tells.1
  rw [said, show recordsSeen ([] : List (PublicObservation p)) [] = {} from rfl, Records.and_nothing] at told_
  have quiet : step.noPoll ∧ (∀ asked, step.call ≠ .receiveLimit asked) ∧ (∀ on, step.call ≠ .anyIp on) ∧
      step.givesNothing := by
    simp [Step.noPoll, Step.givesNothing, said]
  cases answer with
  | Err e =>
    obtain rfl : told = g := told_.2.1
    exact keeps_same stands.reached stands.records stands.table stands.program shown (quietDevice step shown) quiet.1
      quiet.2.1 quiet.2.2.1 quiet.2.2.2
  | Ok octets =>
    obtain ⟨-, -, nm, named, -, may, rfl⟩ := told_
    refine keeps_same stands.reached stands.records stands.table (stands.program.with_shown _ ?_) shown
      (quietDevice step shown)
      quiet.1 quiet.2.1 quiet.2.2.1 quiet.2.2.2
    intro k
    by_cases here : k = h
    · subst here
      by_cases short : octets.length ≤ (g.shown k).length
      · simpa [put, short] using stands.program.shown k
      · have full : octets ≠ [] := by rintro rfl; simp at short
        have now : ShownWaits o s r (g.nm k) octets := fun _ => ⟨nm, named, .inl (by simpa [full] using may)⟩
        simpa [put, short] using now
    · simpa [put, here] using stands.program.shown k

/-- A call that shows a datagram of a UDP socket. -/
private theorem keeps_udpShown {call : PublicCall p before before} (free : call.layerFree = true)
    {h : sockets.UdpHandle} {most : Nat}
    {answer : core.result.Result (List U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (names : shownBy call = .udpShown h most answer)
    (minted : h.tag ≠ 0#u64)
    (head : ∀ m, PublicReached p before m → ∀ d, answer = .Ok d → UdpHeadIs before.sockets.udp h d)
    (quietDevice : ∀ step, StepOf call step → step.read = []) : KeepsProgram o s call := by
  intro n m nx seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  obtain ⟨rfl, rfl⟩ := saw.of_free free
  obtain rfl := no_items read rfl
  have said : step.call = .udpShown h most answer := shown.said.trans names
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, said, polls] using clock
  have told_ := tells.2.1
  rw [said, show recordsSeen ([] : List (PublicObservation p)) [] = {} from rfl, Records.and_nothing] at told_
  have quiet : step.noPoll ∧ (∀ asked, step.call ≠ .receiveLimit asked) ∧ (∀ on, step.call ≠ .anyIp on) ∧
      step.givesNothing := by
    simp [Step.noPoll, Step.givesNothing, said]
  cases answer with
  | Err e =>
    obtain rfl : told = g := told_.2.2.1
    exact keeps_same stands.reached stands.records stands.table stands.program shown (quietDevice step shown) quiet.1
      quiet.2.1 quiet.2.2.1 quiet.2.2.2
  | Ok shown_ =>
    obtain ⟨octets, from_⟩ := shown_
    obtain ⟨-, -, -, -, -, rfl⟩ := told_
    refine keeps_same stands.reached stands.records stands.table (stands.program.with_next _ ?_) shown
      (quietDevice step shown)
      quiet.1 quiet.2.1 quiet.2.2.1 quiet.2.2.2
    intro k d is
    by_cases here : k = h
    · subst here
      have here := head m stands.reached d (congrArg _ (by simpa [put] using is))
      exact ⟨stands.program.udp_head_held minted here, here⟩
    · exact stands.program.next k d (by simpa [put, here] using is)

theorem keepsProgram_tcpReadable (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Slice U8) sockets.tcp.RecvError)
    (ran : sockets.tcp_data.TcpSockets.readable p.tcp before.sockets.tcp handle = ok answer) :
    KeepsProgram o s (PublicCall.tcpReadable (p := p) (before := before) handle minted answer ran) :=
  keeps_tcpShown rfl rfl fun _ shown => by
    obtain ⟨_, _, _, onDevice⟩ := shown.device
    exact onDevice.1

theorem keepsProgram_tcpPeek (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (most : Usize)
    (answer : core.result.Result (Slice U8) sockets.tcp.RecvError)
    (ran : sockets.tcp_data.TcpSockets.peek p.tcp before.sockets.tcp handle most = ok answer) :
    KeepsProgram o s (PublicCall.tcpPeek (p := p) (before := before) handle minted most answer ran) :=
  keeps_tcpShown rfl rfl fun _ shown => by
    obtain ⟨_, _, _, onDevice⟩ := shown.device
    exact onDevice.1

theorem keepsProgram_tcpPeekSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError) (filled : Slice U8)
    (ran : sockets.tcp_data.TcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok (answer, filled)) :
    KeepsProgram o s (PublicCall.tcpPeekSlice (p := p) (before := before) handle minted out answer filled ran) :=
  keeps_tcpShown rfl rfl fun _ shown => by
    obtain ⟨_, _, _, onDevice⟩ := shown.device
    exact onDevice.1

theorem keepsProgram_udpPeek (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError)
    (ran : sockets.udp_calls.UdpSockets.peek p.udp before.sockets.udp handle = ok answer) :
    KeepsProgram o s (PublicCall.udpPeek (p := p) (before := before) handle minted answer ran) :=
  keeps_udpShown rfl rfl minted (fun _ reached _ => udpPeek_head reached ran) fun _ shown => by
    obtain ⟨_, _, _, onDevice⟩ := shown.device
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
#print axioms keepsProgram_udpPeekSlice

end StackAccept
