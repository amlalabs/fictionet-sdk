import StackProofs.Top.Glue.PollNetTraceTcpLoopbackLifecycleCalls

/-! # The frames of the connection, in every replay

Each frame on the loopback is written by one poll and read by the next. So every replay of these
calls shows exactly these frames of the device, each written once and read once, in this order.

`polls` reads off a trace what was on the loopback before and after each poll. One induction over
the trace, for any calls, says that a poll reads the first and writes the second. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll.TcpLoopback

abbrev Write : Type := DeviceTransmitFrame BareIpLoopbackState

/-- The octets written. -/
abbrev octetsOf (writes : List Write) : List (Slice U8) := writes.map fun w => w.operation.emitted

/-- A poll reads the whole loopback. -/
private theorem loopback_read {now : time.Instant} {before after : BareIpLoopbackState} {frames : List (Slice U8)}
    (trace : RxDeviceTrace bareIpLoopbackDevice now before frames after) :
    frames = before.queue ∧ after.queue = [] := by
  induction trace with
  | none receive =>
    simp only [bareIpLoopbackDevice, ok.injEq, Prod.mk.injEq, List.head?_eq_none_iff] at receive
    obtain ⟨empty, rfl⟩ := receive
    exact ⟨empty.symm, empty⟩
  | frame receive release _ ih =>
    simp only [bareIpLoopbackDevice, ok.injEq, Prod.mk.injEq] at receive release
    obtain ⟨head, rfl⟩ := receive
    subst release
    obtain ⟨tail, queued⟩ := List.head?_eq_some_iff.mp head
    exact ⟨by rw [ih.1, queued]; rfl, ih.2⟩

/-- What a poll writes lies behind what was there. The loopback always has room, and the whole
buffer it lends is the frame. -/
private theorem loopback_sent {now : time.Instant} {before after : BareIpLoopbackState}
    {ops : List (GrantFrameOp BareIpLoopbackState)} (trace : TxGrantTrace bareIpLoopbackDevice now before ops after) :
    after.queue = before.queue ++ ops.map GrantFrameOp.emitted := by
  induction trace with
  | nil => simp
  | denied transmit _ _ ih =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj transmit)
    rw [ih]
  | @sent dev _ _ len buffer emitted _ back _ transmit _ length filled send _ ih =>
    have exact_ := bareIpLoopbackStorage.exactSlice dev now len buffer back transmit
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj transmit)
    cases Library.ok_inj send
    have whole : emitted.length = buffer.length := by
      rw [exact_, grantUsedPrefix_length]; exact congrArg UScalar.val length
    rw [ih, filled, grantWriteback_eq_self whole]
    simp

/-- What was on the loopback before and after each poll of a trace. -/
def polls : {a b : Net.State} → PublicTrace Net a b → List (List (Slice U8) × List (Slice U8))
  | _, _, .nil _ => []
  | a, _, .cons (middle := m) (.poll ..) next => (a.dev.queue, m.dev.queue) :: polls next
  | _, _, .cons _ next => polls next

/-- Every poll of the trace is `poll`. -/
def OnlyPolls : {a b : Net.State} → PublicTrace Net a b → Prop
  | _, _, .nil _ => True
  | _, _, .cons (.pollEgress ..) _ | _, _, .cons (.pollIngressSingle ..) _ => False
  | _, _, .cons _ next => OnlyPolls next

/-- One poll after the other: each reads what was there and writes what there is. -/
inductive Shows : List (PublicDeviceEvent BareIpLoopbackState) → List (List (Slice U8) × List (Slice U8)) → Prop where
  | nil : Shows [] []
  | poll {read : List (Slice U8)} {writes : List Write} {events : List (PublicDeviceEvent BareIpLoopbackState)}
      {next : List (List (Slice U8) × List (Slice U8))} (later : Shows events next) :
      Shows (read.map .received ++ writes.map .transmitted ++ events) ((read, octetsOf writes) :: next)

private theorem device_append (a b : List (PublicObservation Net)) :
    PublicObservation.device (a ++ b) = PublicObservation.device a ++ PublicObservation.device b :=
  List.filterMap_append

theorem replay_shows {a b : Net.State} {calls : PublicTrace Net a b} {start last : PublicModel Net}
    {seen : List (PublicObservation Net)} (replay : PublicReplay Net calls start last seen) (whole : OnlyPolls calls) :
    Shows (PublicObservation.device seen) (polls calls) := by
  induction replay with
  | nil => exact .nil
  | @cons before middle after call rest start next final head tail step _ ih =>
    rw [device_append]
    have device := step.device
    cases call with
    | poll =>
      obtain ⟨_, frames, writes, _, read, sent, shown⟩ := device
      obtain ⟨rfl, empty⟩ := loopback_read read
      have wrote : middle.dev.queue = octetsOf writes := by
        refine (loopback_sent sent).trans ?_
        rw [empty, List.nil_append]
        exact List.map_map
      rw [shown]
      have all := Shows.poll (read := before.dev.queue) (writes := writes) (ih whole)
      rw [← wrote] at all
      exact all
    | pollEgress => exact whole.elim
    | pollIngressSingle => exact whole.elim
    | _ =>
      rw [show PublicObservation.device head = [] from device]
      exact ih whole

/-- The device shows these frames, each written and then read. -/
def Crossed (seen : List (PublicObservation Net)) (frames : List (Slice U8)) : Prop :=
  ∃ writes : List Write, octetsOf writes = frames ∧
    PublicObservation.device seen = writes.flatMap fun w => [.transmitted w, .received w.operation.emitted]

/-- Polls that hand one frame at a time to the next, from an empty loopback to an empty one. -/
private inductive Handed : Option (Slice U8) → List (List (Slice U8) × List (Slice U8)) → List (Slice U8) → Prop where
  | nil : Handed none [] []
  | quiet {before : Option (Slice U8)} {next : List (List (Slice U8) × List (Slice U8))} {frames : List (Slice U8)}
      (later : Handed none next frames) : Handed before ((before.toList, []) :: next) frames
  | write {before : Option (Slice U8)} {frame : Slice U8} {next : List (List (Slice U8) × List (Slice U8))}
      {frames : List (Slice U8)} (later : Handed (some frame) next frames) :
      Handed before ((before.toList, [frame]) :: next) (frame :: frames)

private theorem Handed.crossed {before : Option (Slice U8)} {polled : List (List (Slice U8) × List (Slice U8))}
    {frames : List (Slice U8)} (handed : Handed before polled frames) :
    ∀ {events : List (PublicDeviceEvent BareIpLoopbackState)}, Shows events polled →
      ∃ writes : List Write, octetsOf writes = frames ∧
        events = before.toList.map .received ++ writes.flatMap fun w => [.transmitted w, .received w.operation.emitted] := by
  induction handed with
  | nil => intro events shows; cases shows; exact ⟨[], rfl, rfl⟩
  | quiet _ ih =>
    intro events shows
    generalize same : ([] : List (Slice U8)) = none_ at shows
    cases shows with
    | poll later =>
      obtain rfl := List.map_eq_nil_iff.mp same.symm
      obtain ⟨writes, octets, rfl⟩ := ih later
      exact ⟨writes, octets, by simp⟩
  | @write before frame _ _ _ ih =>
    intro events shows
    generalize same : [frame] = one at shows
    cases shows with
    | poll later =>
      obtain ⟨write, rfl, rfl⟩ := List.map_eq_singleton_iff.mp same.symm
      obtain ⟨writes, octets, rfl⟩ := ih later
      exact ⟨write :: writes, by rw [← octets]; rfl, by simp⟩

variable {start last : PublicModel Net} {seen : List (PublicObservation Net)}
  {iface0 : Net.Iface} {ss : Net.Sockets} {server client : sockets.TcpHandle} {data out : Slice U8}

theorem Opening.device {serverPort clientPort : U16} (o : Opening serverPort clientPort iface0 ss)
    (replay : PublicReplay Net o.calls start last seen) : Crossed seen o.frames :=
  Handed.crossed (before := none) (.write <| .write <| .write <| .quiet .nil) (replay_shows replay trivial)

theorem Echo.device {options : sockets.tcp.TcpOptions} {scratch : Slice U8}
    (e : Echo server client options data scratch out iface0 ss)
    (replay : PublicReplay Net e.calls start last seen) : Crossed seen e.frames :=
  Handed.crossed (before := none) (.write <| .write <| .write <| .write <| .quiet .nil) (replay_shows replay trivial)

theorem ReleasedEnd.device (e : ReleasedEnd server client data out iface0 ss)
    (replay : PublicReplay Net e.calls start last seen) : Crossed seen e.frames :=
  Handed.crossed (before := none) (.write <| .write <| .write <| .write <| .quiet .nil) (replay_shows replay trivial)

theorem UnreadEnd.device (e : UnreadEnd server client data out iface0 ss)
    (replay : PublicReplay Net e.calls start last seen) : Crossed seen e.frames :=
  Handed.crossed (before := none)
    (.write <| .write <| .quiet <| .write <| .write <| .quiet <| .write <| .write <| .quiet .nil)
    (replay_shows replay trivial)

/-! The whole trace -/

/-- A replay of two traces, one after the other, is one of each. -/
theorem replay_join {p : PublicProfile} {a b c : p.State} {one : PublicTrace p a b} {two : PublicTrace p b c}
    {start last : PublicModel p} {seen : List (PublicObservation p)} (replay : PublicReplay p (join one two) start last seen) :
    ∃ middle first second, PublicReplay p one start middle first ∧ PublicReplay p two middle last second ∧
      seen = first ++ second := by
  induction one generalizing start seen with
  | nil => exact ⟨start, [], seen, .nil _ _, replay, rfl⟩
  | cons call rest ih =>
    change PublicReplay p (.cons call (join rest two)) start last seen at replay
    cases replay with
    | cons step continued =>
      obtain ⟨middle, first, second, left, right, rfl⟩ := ih continued
      exact ⟨middle, _, second, .cons step left, right, (List.append_assoc ..).symm⟩

private theorem Crossed.append {one two : List (PublicObservation Net)} {frames more : List (Slice U8)}
    (first : Crossed one frames) (second : Crossed two more) : Crossed (one ++ two) (frames ++ more) := by
  obtain ⟨a, octetsA, shownA⟩ := first
  obtain ⟨b, octetsB, shownB⟩ := second
  exact ⟨a ++ b, by rw [← octetsA, ← octetsB]; exact List.map_append,
    by rw [device_append, shownA, shownB, List.flatMap_append]⟩

theorem Rearm.device {port : U16} {options : sockets.tcp.TcpOptions} {before after : Net.Sockets}
    {listener : Option sockets.TcpHandle} (r : Rearm port options before listener after)
    (replay : PublicReplay Net (r.calls iface0) start last seen) : Crossed seen [] := by
  cases r <;> exact Handed.crossed (before := none) .nil (replay_shows replay trivial)

variable {serverPort clientPort : U16} {listenerOptions options : sockets.tcp.TcpOptions} {scratch : Slice U8}
  {open_ : Net.Sockets} {listener : Option sockets.TcpHandle} (o : Opening serverPort clientPort iface0 ss)
  (r : Rearm serverPort listenerOptions o.s₄ listener open_)
  (e : Echo o.server o.client options data scratch out o.iface5 open_)

theorem releasedCalls_device (end_ : ReleasedEnd o.server o.client data out e.iface5 e.s₅)
    (replay : PublicReplay Net (releasedCalls o r e end_) start last seen) :
    Crossed seen (o.frames ++ e.frames ++ end_.frames) := by
  obtain ⟨_, _, _, opening, accepted, rfl⟩ := replay_join replay
  obtain ⟨_, _, _, rearm, data_, rfl⟩ := replay_join accepted
  obtain ⟨_, _, _, echo, ending, rfl⟩ := replay_join data_
  rw [List.append_assoc]
  exact (o.device opening).append <| (r.device rearm).append <| (e.device echo).append (end_.device ending)

theorem unreadCalls_device (end_ : UnreadEnd o.server o.client data out e.iface5 e.s₅)
    (replay : PublicReplay Net (unreadCalls o r e end_) start last seen) :
    Crossed seen (o.frames ++ e.frames ++ end_.frames) := by
  obtain ⟨_, _, _, opening, accepted, rfl⟩ := replay_join replay
  obtain ⟨_, _, _, rearm, data_, rfl⟩ := replay_join accepted
  obtain ⟨_, _, _, echo, ending, rfl⟩ := replay_join data_
  rw [List.append_assoc]
  exact (o.device opening).append <| (r.device rearm).append <| (e.device echo).append (end_.device ending)

#print axioms replay_shows
#print axioms Opening.device
#print axioms Echo.device
#print axioms ReleasedEnd.device
#print axioms UnreadEnd.device
#print axioms releasedCalls_device
#print axioms unreadCalls_device

end StackGlue.Poll.TcpLoopback
