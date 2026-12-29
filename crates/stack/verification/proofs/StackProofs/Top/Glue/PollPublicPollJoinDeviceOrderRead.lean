import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderModel
import StackProofs.Top.Glue.PollRefusedCalls

/-! # Two ends of the recording device say which calls were made

A trace between two devices only says that some calls lead from one to the other. On the
recording device the second end holds the list, so the trace gives those very calls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {D : Type} {driver : device.Device D} {now : time.Instant}

private theorem received_of {dev : D × List (PublicDeviceEntry D)} {answer : Option (Slice U8)}
    {next : D × List (PublicDeviceEntry D)} (receive : (recordingDevice driver).receive dev now = ok (answer, next)) :
    driver.receive dev.1 now = ok (answer, next.1) ∧ next.2 = dev.2 ++ [.received now dev.1 answer next.1] := by
  simp only [recordingDevice] at receive
  obtain ⟨⟨_, _⟩, native, rest⟩ := Library.bind_ok_inv receive
  cases Library.ok_inj rest
  exact ⟨native, rfl⟩

private theorem released_of {dev next : D × List (PublicDeviceEntry D)}
    (release : (recordingDevice driver).release dev = ok next) :
    driver.release dev.1 = ok next.1 ∧ next.2 = dev.2 ++ [.released dev.1 next.1] := by
  simp only [recordingDevice] at release
  obtain ⟨_, native, rest⟩ := Library.bind_ok_inv release
  cases Library.ok_inj rest
  exact ⟨native, rfl⟩

private theorem sent_of {dev next : D × List (PublicDeviceEntry D)}
    (send : (recordingDevice driver).send dev = ok next) :
    driver.send dev.1 = ok next.1 ∧ next.2 = dev.2 ++ [.sent dev.1 next.1] := by
  simp only [recordingDevice] at send
  obtain ⟨_, native, rest⟩ := Library.bind_ok_inv send
  cases Library.ok_inj rest
  exact ⟨native, rfl⟩

private theorem asked_of {dev : D × List (PublicDeviceEntry D)} {len : Usize} {raw : Option (Slice U8)}
    {back : Option (Slice U8) → D × List (PublicDeviceEntry D)}
    (transmit : (recordingDevice driver).transmit dev now len = ok (raw, back)) :
    ∃ back', driver.transmit dev.1 now len = ok (raw, back') ∧
      ∀ given, back given = (back' given, dev.2 ++ [.asked now dev.1 len raw given (back' given)]) := by
  simp only [recordingDevice] at transmit
  obtain ⟨⟨_, back'⟩, native, rest⟩ := Library.bind_ok_inv transmit
  cases Library.ok_inj rest
  exact ⟨back', native, fun _ => rfl⟩

/-- Behind a call that found room, a refusal on the one side is a refusal on the other. -/
private theorem refused_later {A B : Type} {one : PublicDeviceCall A} {own : List (PublicDeviceCall A)}
    {two : PublicDeviceCall B} {calls : List (PublicDeviceCall B)} (room : ∀ now len, two ≠ .noRoom now len)
    (same : PublicDeviceCall.NoneRefused own → PublicDeviceCall.NoneRefused calls)
    (none_ : PublicDeviceCall.NoneRefused (one :: own)) : PublicDeviceCall.NoneRefused (two :: calls) :=
  (PublicDeviceCall.noneRefused_cons room).2 (same fun now len here => none_ now len (List.mem_cons_of_mem _ here))

/-- The list at the second end is the calls of the device itself, and a call refused on the one was refused on the other. -/
theorem PublicDeviceOrder.entries {dev next : D × List (PublicDeviceEntry D)}
    {entries : List (PublicDeviceEntry (D × List (PublicDeviceEntry D)))}
    {calls : List (PublicDeviceCall (D × List (PublicDeviceEntry D)))}
    (order : PublicDeviceOrder (recordingDevice driver) dev entries calls next) :
    ∃ more own, next.2 = dev.2 ++ more ∧ PublicDeviceOrder driver dev.1 more own next.1 ∧
      (PublicDeviceCall.NoneRefused own → PublicDeviceCall.NoneRefused calls) := by
  induction order with
  | done => exact ⟨[], [], (List.append_nil _).symm, .done _, fun _ => .nil⟩
  | nothing receive _ ih =>
    obtain ⟨native, list⟩ := received_of receive
    obtain ⟨_, _, whole, order, same⟩ := ih
    exact ⟨_, _, by rw [whole, list, List.append_assoc]; rfl, .nothing native order,
      refused_later (fun _ _ no => nomatch no) same⟩
  | received receive release _ ih =>
    obtain ⟨native, list⟩ := received_of receive
    obtain ⟨native', list'⟩ := released_of release
    obtain ⟨_, _, whole, order, same⟩ := ih
    exact ⟨_, _, by rw [whole, list', list, List.append_assoc, List.append_assoc]; rfl,
      .received (limit := 0#usize) native native' order,
      refused_later (fun _ _ no => nomatch no) same⟩
  | noRoom transmit unavailable _ ih =>
    obtain ⟨_, native, given⟩ := asked_of transmit
    obtain ⟨_, _, whole, order, -⟩ := ih
    rw [given] at whole order
    exact ⟨_, _, by rw [whole, List.append_assoc]; rfl, .noRoom native unavailable order,
      fun none_ => (none_ _ _ (List.mem_cons_self ..)).elim⟩
  | @wrote _ _ _ _ _ _ _ _ _ write _ _ transmit enough length filled send operation _ ih =>
    obtain ⟨_, native, given⟩ := asked_of transmit
    rw [given] at send
    obtain ⟨native', list⟩ := sent_of send
    obtain ⟨_, _, whole, order, same⟩ := ih
    exact ⟨_, _, by rw [whole, list, List.append_assoc, List.append_assoc]; rfl,
      .wrote native enough length filled native' (by rw [write.plain_operation, operation]) order,
      refused_later (fun _ _ no => nomatch no) same⟩

/-- The receives, each with its release, and the time there was none. -/
theorem RxDeviceTrace.entries {dev next : D × List (PublicDeviceEntry D)} {frames : List (Slice U8)}
    (trace : RxDeviceTrace (recordingDevice driver) now dev frames next) (limit : Usize) :
    RxDeviceTrace driver now dev.1 frames next.1 ∧ ∃ entries, next.2 = dev.2 ++ entries ∧
      PublicDeviceOrder driver dev.1 entries (frames.map (.received now limit) ++ [.nothing now]) next.1 := by
  induction trace with
  | none receive =>
    obtain ⟨native, list⟩ := received_of receive
    exact ⟨.none native, _, list, .nothing native (.done _)⟩
  | frame receive release _ ih =>
    obtain ⟨native, list⟩ := received_of receive
    obtain ⟨native', list'⟩ := released_of release
    obtain ⟨tail, entries, whole, order⟩ := ih
    exact ⟨.frame native native' tail, _, by rw [whole, list', list, List.append_assoc, List.append_assoc]; rfl,
      .received native native' order⟩

/-- The attempts, with and without room. -/
theorem TxGrantTrace.entries {dev next : D × List (PublicDeviceEntry D)}
    {writes : List (DeviceTransmitFrame (D × List (PublicDeviceEntry D)))}
    (trace : TxGrantTrace (recordingDevice driver) now dev (writes.map DeviceTransmitFrame.operation) next) :
    TxGrantTrace driver now dev.1 ((writes.map DeviceTransmitFrame.plain).map DeviceTransmitFrame.operation) next.1 ∧
      ∃ entries calls, next.2 = dev.2 ++ entries ∧ PublicDeviceOrder driver dev.1 entries calls next.1 ∧
        calls.filterMap PublicDeviceCall.frame = (writes.map DeviceTransmitFrame.plain).map .written ∧
        (∀ call ∈ calls, call.now = now) ∧ ∀ now' limit frame, .received now' limit frame ∉ calls := by
  generalize same : writes.map DeviceTransmitFrame.operation = ops at trace
  induction trace generalizing writes with
  | nil dev =>
    obtain rfl := List.map_eq_nil_iff.mp same
    exact ⟨.nil _, [], [], (List.append_nil _).symm, .done _, rfl, fun _ no => (nomatch no), fun _ _ _ no => (nomatch no)⟩
  | denied transmit unavailable _ ih =>
    obtain ⟨back, native, given⟩ := asked_of transmit
    obtain ⟨tail, entries, calls, whole, order, shown, times, none_⟩ := ih same
    rw [given] at tail whole order
    refine ⟨.denied native unavailable tail, _, _, by rw [whole, List.append_assoc]; rfl,
      .noRoom native unavailable order, shown, ?_, ?_⟩
    · intro call here
      rcases List.mem_cons.mp here with rfl | here
      · rfl
      · exact times call here
    · intro now' limit frame here
      rcases List.mem_cons.mp here with no | here
      · cases no
      · exact none_ _ _ _ here
  | @sent dev _ sent len buffer emitted written _ _ transmit enough length filled send _ ih =>
    obtain ⟨write, rest, rfl, first, others⟩ := List.map_eq_cons_iff.mp same
    obtain ⟨back, native, given⟩ := asked_of transmit
    rw [given] at send
    obtain ⟨native', list⟩ := sent_of send
    obtain ⟨tail, entries, calls, whole, order, shown, times, none_⟩ := ih others
    have operation : write.plain.operation = ⟨dev.1, len, buffer, emitted, written, sent.1⟩ := by
      rw [write.plain_operation, first]
    refine ⟨?_, _, _, by rw [whole, list, List.append_assoc, List.append_assoc]; rfl,
      .wrote native enough length filled native' operation order, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.map_cons, operation]
      exact .sent native enough length filled native' tail
    · rw [List.map_cons, List.map_cons, ← shown]; rfl
    · intro call here
      rcases List.mem_cons.mp here with rfl | here
      · rfl
      · exact times call here
    · intro now' limit frame here
      rcases List.mem_cons.mp here with no | here
      · cases no
      · exact none_ _ _ _ here

/-- The receive of `poll_ingress_single`, with the release of its frame. -/
theorem IngressSingleReceive.entries {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr} {acquiring active : Bool}
    {ready out : EgressState lm R MB (D × List (PublicDeviceEntry D)) TM UM TE UE B G C O U P Rows Addr}
    {frame : Option (Slice U8)} {answer : iface.PollIngressSingleResult}
    (run : IngressSingleReceive (recordingDevice driver) tcp udp acquiring active now ready frame answer out)
    (limit : Usize) : ∃ entries, out.dev.2 = ready.dev.2 ++ entries ∧
      PublicDeviceOrder driver ready.dev.1 entries
        (frame.elim [.nothing now] fun frame => [.received now limit frame]) out.dev.1 := by
  cases run with
  | empty receive =>
    obtain ⟨native, list⟩ := received_of receive
    exact ⟨_, list, .nothing native (.done _)⟩
  | frame receive _ _ _ _ release _ _ _ =>
    obtain ⟨native, list⟩ := received_of receive
    obtain ⟨native', list'⟩ := released_of release
    exact ⟨_, by rw [list', list, List.append_assoc]; rfl, .received native native' (.done _)⟩

/-- The same device gives the same frame, recorded or not. -/
theorem IngressSingleReceive.same_frame {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {acquiring active acquiring' active' : Bool}
    {ready out : EgressState lm R MB (D × List (PublicDeviceEntry D)) TM UM TE UE B G C O U P Rows Addr}
    {ready' out' : EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr}
    {frame frame' : Option (Slice U8)} {answer answer' : iface.PollIngressSingleResult}
    (run : IngressSingleReceive (recordingDevice driver) tcp udp acquiring active now ready frame answer out)
    (plain : IngressSingleReceive driver tcp udp acquiring' active' now ready' frame' answer' out')
    (same : ready.dev.1 = ready'.dev) : frame = frame' := by
  have one : ∃ next, driver.receive ready'.dev now = ok (frame, next) := by
    cases run with
    | empty receive | frame receive => exact ⟨_, same ▸ (received_of receive).1⟩
  have two : ∃ next, driver.receive ready'.dev now = ok (frame', next) := by
    cases plain with
    | empty receive | frame receive => exact ⟨_, receive⟩
  obtain ⟨_, one⟩ := one
  obtain ⟨_, two⟩ := two
  exact congrArg Prod.fst (Library.ok_inj (one.symm.trans two))

#print axioms RxDeviceTrace.entries
#print axioms TxGrantTrace.entries
#print axioms IngressSingleReceive.entries

end StackGlue.Poll
