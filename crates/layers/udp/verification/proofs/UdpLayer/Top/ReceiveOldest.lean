import UdpLayer.Lemmas.Bridge
import UdpLayer.Lemmas.QueueOctets
import UdpLayer.Lemmas.Rfc.Ended
import UdpLayer.Lemmas.Sim.Readings
import UdpLayer.Step.Receive
import UdpLayer.Top.Form.Retained

/-! # What a RECEIVE gives

`rfc/udp` keeps the datagrams it gave each receive port and the application has not taken, in the order they
arrived: `waitingOn` reads one port's. The rules let a RECEIVE give any of them. This host gives the oldest:
`receive_gives_oldest` says when a RECEIVE is answered with a datagram, with none and with the length it needs, and
`receive_takes_oldest` that the call is a step of `retainedUdpForm` that takes that datagram and no other.

The queue is the rules' own, in the state the rules reach, not the socket's ring. `PortQueues` is what ties the two:
a part of `Sim` (`port_queues_of_sim`), and every RECEIVE keeps it. `waiting_after` says how each other event of the rules
changes the queue, and `receive_queue_counts` that the count and the octets a socket reports are the queue's. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

/-- The datagrams the host gave port `p` that the application has not taken, oldest first. -/
def waitingOn (host : State) (p : ReceivePort) : List Held := host.held.filter fun d => decide (d.port = p)

/-- The octets a buffer needs for a datagram: its data and its IP options. -/
def octetsHeld (d : Held) : Nat := d.datagram.data.length + d.options.length

/-- What an event adds to the queue of port `p`. -/
def arrivedOn {Message : Type} (p : ReceivePort) : Udp.Host.Result Message → List Held
  | .arrival (.deliver q d o t) => if q = p then [⟨q, d, o, t⟩] else []
  | _ => []

/-- Of all events but a RECEIVE, a delivery puts its datagram behind those that wait on its port, the close of a port
empties its queue, and nothing else changes one. -/
theorem waiting_after {Message : Type} {host next : State} {event : Event Message} {result : Udp.Host.Result Message}
    (step : Step host event result next) (p : ReceivePort) (other : ∀ q cap, event ≠ .receive q cap) :
    (event = .close p ∧ waitingOn next p = []) ∨
      (event ≠ .close p ∧ waitingOn next p = waitingOn host p ++ arrivedOn p result) := by
  have delivered : ∀ r : ArrivalResult, waitingOn (host.afterArrival r) p =
      waitingOn host p ++ arrivedOn (Message := Message) p (.arrival r) := by
    intro r
    cases r with
    | deliver q d o t =>
      by_cases alike : q = p <;> simp [waitingOn, State.afterArrival, arrivedOn, alike]
    | _ => simp [waitingOn, State.afterArrival, arrivedOn]
  cases event with
  | receive q cap => exact absurd rfl (other q cap)
  | arrival _ _ | acquiredArrival _ _ =>
    cases result with
    | arrival r => obtain ⟨_, rfl⟩ := step; exact .inr ⟨by simp, delivered r⟩
    | _ => exact step.elim
  | close q =>
    cases result with
    | closed =>
      obtain rfl : next = _ := step
      by_cases alike : q = p
      · subst alike
        exact .inl ⟨rfl, by simp [waitingOn, List.filter_eq_nil_iff]⟩
      · refine .inr ⟨by simpa using alike, ?_⟩
        simp only [waitingOn, arrivedOn, List.append_nil, List.filter_filter]
        refine List.filter_congr fun d _ => ?_
        by_cases on : d.port = p
        · simp [on, Ne.symm alike]
        · simp [on]
    | _ => exact step.elim
  | _ =>
    refine .inr ⟨by simp, ?_⟩
    cases result <;> simp only [Step] at step
    all_goals first
      | (obtain ⟨_, rfl⟩ := step; simp [waitingOn, arrivedOn]; done)
      | (obtain ⟨_, rfl⟩ := step; rename_i r _; cases r <;> simp [waitingOn, arrivedOn])
      | (rename_i r; cases r <;>
          first | exact step.elim | (obtain ⟨_, _, rfl⟩ := step; simp [waitingOn, arrivedOn]))

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

local notation "Rows" => mem.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "refM" => mem.coreconvertAsRefSelf_MetaSliceMetaInst
local notation "mutM" => mem.coreconvertAsMutSelf_MetaSliceMetaInst
local notation "refP" => mem.coreconvertAsRefSelf_PayloadSliceU8Inst
local notation "mutP" => mem.coreconvertAsMutSelf_PayloadSliceU8Inst

/-- The sockets of `rows` hold, each in its ring, what waits on the port its handle names. -/
structure PortQueues (mem : memory.Memory X M P R AD) (rows : R) (n : Usize) (named : Usize → ReceivePort)
    (host : State) : Prop where
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok n
  /-- A handle names its socket's port, and the ring holds the datagrams for it. -/
  socket : ∀ (i : Usize) sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock) →
    named i = (if sock.port = 0#u16 then nullPort else portOfSock sock) ∧
    ∃ es met pay, RxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      host.held sock es met pay
  /-- Any other handle names no port. -/
  empty : ∀ i : Usize, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok none →
    named i = nullPort
  far : ∀ i : Usize, n.val ≤ i.val → named i = nullPort
  /-- No two sockets have one port. -/
  apart : ∀ (i j : Usize) si sj, i.val < n.val → j.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some si) →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows j = ok (some sj) → si.port ≠ 0#u16 → sj.port ≠ 0#u16 →
    i ≠ j → portOfSock si ≠ portOfSock sj
  /-- Nothing waits on no port. -/
  onPort : ∀ d ∈ host.held, d.port ≠ nullPort

/-- The relation the layer's rules are proved with has it. -/
theorem port_queues_of_sim {c : Cfg} {s : Udp X M P R AD} {q : Run} {ups : List Up'} {n : Usize}
    (sim : Sim mem c s q ups n) : PortQueues mem s.rows n (handlePort ups) q.host := by
  obtain ⟨_, held, none_, _⟩ := sim.rows
  exact
    { count := sim.count
      socket := fun i sock inside row => ⟨(held i sock inside row).handle, (held i sock inside row).rx⟩
      empty := fun i inside row => (none_ i inside row).2
      far := sim.far
      apart := fun i j si sj hi hj ri rj pi pj ne alike =>
        sim.apart i j si sj hi hj ri rj pi pj ne (by rw [alike]; exact overlaps_refl _)
      onPort := fun d there => port_ne_zero sim (sim.heldPorts d there) }

/-- One socket written back on its port, its ring what waits there now, and the other queues as they were. -/
private theorem PortQueues.write {rows : R} {n hd : Usize} {named : Usize → ReceivePort} {host next : State}
    (queues : PortQueues mem rows n named host) (rowsOk : RowsOk Rows) {old new : Socket M P}
    {back : Option (Socket M P) → R} (row : (Rows).row rows hd = ok (some old))
    (write : (Rows).row_mut rows hd = ok (some old, back)) (inside : hd.val < n.val)
    (port : new.port = old.port) (alike : portOfSock new = portOfSock old)
    (ring : ∃ es met pay, RxQueue refM refP next.held new es met pay)
    (others : ∀ p, p ≠ portOfSock old → waitingOn next p = waitingOn host p)
    (from_ : ∀ d ∈ next.held, d ∈ host.held) : PortQueues mem (back (some new)) n named next := by
  have wrote := rowsOk.law.write rows hd old back write new
  have there : ∀ {i : Usize} {o}, (Rows).row (back (some new)) i = ok o → (i = hd ∧ o = some new) ∨
      (i ≠ hd ∧ (Rows).row rows i = ok o) := by
    intro i o read
    rw [wrote.rows] at read
    by_cases at_ : i = hd
    · rw [ite_eq_left at_] at read; exact .inl ⟨at_, (Library.ok_inj read).symm⟩
    · rw [ite_eq_right at_] at read; exact .inr ⟨at_, read⟩
  refine
    { count := wrote.count.trans queues.count
      socket := fun i sock within read => ?_
      empty := fun i within read => ?_
      far := queues.far
      apart := fun i j si sj hi hj ri rj pi pj ne => ?_
      onPort := fun d waits => queues.onPort d (from_ d waits) }
  · rcases there read with ⟨rfl, eq⟩ | ⟨elsewhere, read⟩
    · cases eq
      refine ⟨?_, ring⟩
      rw [(queues.socket i old within row).1, port, alike]
    · obtain ⟨handle, es, met, pay, held⟩ := queues.socket i sock within read
      refine ⟨handle, es, met, pay, { held with held := fun bound => ?_ }⟩
      have apart : portOfSock sock ≠ portOfSock old := by
        by_cases closed : old.port = 0#u16
        · intro eq
          have ports : sock.port.val = old.port.val := congrArg ReceivePort.port eq
          exact bound (UScalar.eq_of_val_eq (by rw [ports, closed]))
        · exact queues.apart i hd sock old within inside read row bound closed elsewhere
      exact (others _ apart).trans (held.held bound)
  · rcases there read with ⟨_, eq⟩ | ⟨_, read⟩
    · cases eq
    · exact queues.empty i within read
  · rcases there ri with ⟨rfl, eq⟩ | ⟨ei, ri⟩ <;> rcases there rj with ⟨rfl, eq'⟩ | ⟨ej, rj⟩
    · exact absurd rfl ne
    · cases eq; rw [alike]
      exact queues.apart i j old sj hi hj row rj (by rw [← port]; exact pi) pj ne
    · cases eq'; rw [alike]
      exact queues.apart i j si old hi hj ri row pi (by rw [← port]; exact pj) ne
    · exact queues.apart i j si sj hi hj ri rj pi pj ne

/-- A datagram needs the octets of its entry. -/
private theorem octets_of_entry {kept : List Held} {sock : Socket M P} {es : List Meta} {met : Slice Meta}
    {pay : Slice U8} (ring : RxQueue refM refP kept sock es met pay) {m : Meta} (there : m ∈ es) :
    octetsHeld (heldOfEntry sock pay.val m) = m.len.val := by
  obtain ⟨_, _, _, entry⟩ := ring.datagrams m there
  have within : m.offset.val + m.len.val ≤ pay.val.length :=
    UdpRing.layout_bounds ring.view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, there, rfl⟩)
  have run : (octetsOf pay.val m).length = m.len.val := by
    simp only [octetsOf, List.length_take, List.length_drop]; omega
  have options := entry.options_le
  simp only [octetsHeld, heldOfEntry, optionsOf, entry.entry, octs_length, List.length_take, List.length_drop, run]
  omega

/-- **A receive queue holds what waits on its socket's port**: as many datagrams, and as many octets. An unbound socket
has no port, nothing waits there, and its queue is empty. -/
theorem receive_queue_counts {rows : R} {n i : Usize} {named : Usize → ReceivePort} {host : State}
    {sock : Socket M P} (queues : PortQueues mem rows n named host) (inside : i.val < n.val)
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock)) :
    sock.rx.len.val = (waitingOn host (named i)).length ∧
    ∃ total, Queue.octets mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.rx = ok total ∧
      total.val = ((waitingOn host (named i)).map octetsHeld).sum := by
  obtain ⟨handle, es, met, pay, ring⟩ := queues.socket i sock inside row
  have queue : waitingOn host (named i) = es.map (heldOfEntry sock pay.val) := by
    by_cases closed : sock.port = 0#u16
    · rw [handle, ite_eq_left closed, ring.unbound closed]
      exact List.filter_eq_nil_iff.mpr fun d waits => by simpa using queues.onPort d waits
    · rw [handle, ite_eq_right closed]; exact ring.held closed
  obtain ⟨total, run, sum⟩ := octets_view ring.view
  refine ⟨by rw [queue, List.length_map]; exact ring.view.len, total, run, ?_⟩
  rw [sum, queue, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun m there => (octets_of_entry ring there).symm)

/-- What a RECEIVE into a buffer of `room` octets does with the queue it finds: the answer, and what stays. -/
private inductive Takes (room : Nat) : List Held → Udp.Host.Result Msg → List Held → Prop
  | none : Takes room [] (.received none) []
  | oldest {d : Held} {rest : List Held} (fits : octetsHeld d ≤ room) : Takes room (d :: rest) (.received (some d)) rest
  | short {d : Held} {rest : List Held} (longer : room < octetsHeld d) :
      Takes room (d :: rest) (.receiveTooSmall (octetsHeld d)) (d :: rest)

private theorem receive_run {s : Udp X M P R AD} {n : Usize} {named : Usize → ReceivePort} {host : State}
    (rowsOk : RowsOk Rows) (queues : PortQueues mem s.rows n named host) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next out' result host', Udp.call mem s now (.Receive hd) out = ok (x, next, out') ∧
      (∀ u, udpReading.up (.answer (x, out')) u ↔ u = .result result) ∧
      Takes out.length (waitingOn host (named hd)) result (waitingOn host' (named hd)) ∧
      Step host (.receive (named hd) (some out.length)) result host' ∧
      (∀ p, p ≠ named hd → waitingOn host' p = waitingOn host p) ∧ PortQueues mem next.rows n named host' := by
  obtain ⟨o, back, reads⟩ := rowsOk.law.agree s.rows hd
  have nothing (nobody : waitingOn host (named hd) = []) : ∀ d ∈ host.held, d.port ≠ named hd := by
    intro d waits on
    have := List.filter_eq_nil_iff.mp nobody d waits
    exact this (decide_eq_true on)
  cases o with
  | none =>
    have unnamed : named hd = nullPort := by
      by_cases inside : hd.val < n.val
      · exact queues.empty hd inside reads.row
      · exact queues.far hd (by omega)
    have nobody : waitingOn host (named hd) = [] :=
      List.filter_eq_nil_iff.mpr fun d waits => by simpa [unnamed] using queues.onPort d waits
    refine ⟨some (.Received hd none), s, out, .received none, host, ?_, fun u => udpReading_up_iff _ _,
      ?_, ⟨host.held, ⟨nothing nobody, rfl⟩, rfl⟩, fun _ _ => rfl, queues⟩
    · rw [UdpEffect.call_receive_none now out reads.row_mut, rowsOk.none_back s.rows hd back reads.row_mut]
    · rw [nobody]; exact .none
  | some sock =>
    have inside : hd.val < n.val := by
      by_contra past
      cases Library.ok_inj ((rowsOk.past s.rows n hd queues.count (by omega)).symm.trans reads.row)
    obtain ⟨handle, es, met, pay, ring⟩ := queues.socket hd sock inside reads.row
    have kept : PortQueues mem (back (some sock)) n named host :=
      queues.write rowsOk reads.row reads.row_mut inside rfl rfl ⟨es, met, pay, ring⟩ (fun _ _ => rfl) (fun _ h => h)
    cases es with
    | nil =>
      have nobody : waitingOn host (named hd) = [] := by
        by_cases closed : sock.port = 0#u16
        · rw [handle, ite_eq_left closed]
          exact List.filter_eq_nil_iff.mpr fun d waits => by simpa using queues.onPort d waits
        · rw [handle, ite_eq_right closed]; exact ring.held closed
      refine ⟨some (.Received hd none), { s with rows := back (some sock) }, out, .received none, host,
        UdpEffect.call_receive_some now reads.row_mut (receive_empty _ _ _ _ (front_none refM mutM refP mutP ring.view)),
        fun u => udpReading_up_iff _ _, ?_, ⟨host.held, ⟨nothing nobody, rfl⟩, rfl⟩, fun _ _ => rfl, kept⟩
      rw [nobody]; exact .none
    | cons m rest =>
      have bound : sock.port ≠ 0#u16 := fun closed => by cases ring.unbound closed
      have port : named hd = portOfSock sock := by rw [handle, ite_eq_right bound]
      have queue : waitingOn host (named hd) =
          heldOfEntry sock pay.val m :: rest.map (heldOfEntry sock pay.val) := by
        rw [port]; exact ring.held bound
      obtain ⟨sp, ch, k, entry⟩ := ring.datagrams m List.mem_cons_self
      have size := octets_of_entry ring List.mem_cons_self
      obtain ⟨pre, post, head⟩ := filter_head (fun d => decide (d.port = portOfSock sock)) host.held _ _ (ring.held bound)
      have on : (heldOfEntry sock pay.val m).port = named hd := port.symm
      by_cases fits : m.len.val ≤ out.length
      · obtain ⟨hl, ring', out', took⟩ := receive_spec refM mutM refP mutP sock hd out ring.view
          ⟨sp, ch, k, entry⟩ fits
        have stays : ∀ p, waitingOn { host with held := pre ++ post } p =
            if p = portOfSock sock then rest.map (heldOfEntry sock pay.val) else waitingOn host p := by
          intro p
          by_cases mine : p = portOfSock sock
          · subst mine
            rw [ite_eq_left rfl]
            simp only [waitingOn, List.filter_append]
            rw [List.filter_eq_nil_iff.2 (fun d there => by simp [head.before d there]), List.nil_append]
            exact head.after
          · rw [ite_eq_right mine]
            simp only [waitingOn]
            rw [head.split]
            simp [heldOfEntry, Ne.symm mine]
        refine ⟨some (.Received hd (some hl)), { s with rows := back (some { sock with rx := ring' }) }, out',
          .received (some (heldOfEntry sock pay.val m)), { host with held := pre ++ post },
          UdpEffect.call_receive_some now reads.row_mut took.receive, fun u => ?_, ?_,
          ⟨pre ++ post, ⟨pre, post, head.split, on, rfl⟩, rfl⟩, fun p other => ?_, ?_⟩
        · rw [← took.held]; exact udpReading_up_iff _ _
        · rw [queue, stays, ite_eq_left port]
          exact .oldest (by rw [size]; exact fits)
        · rw [stays, ite_eq_right (fun eq => other (eq.trans port.symm))]
        · refine queues.write rowsOk reads.row reads.row_mut inside rfl rfl
            ⟨rest, met, pay, { ring with view := took.view, datagrams := ?_, unbound := ?_, held := ?_ }⟩
            (fun p other => by rw [stays, ite_eq_right other]) (fun d there => ?_)
          · exact fun e there => ring.datagrams e (List.mem_cons_of_mem _ there)
          · exact fun closed => absurd closed bound
          · exact fun _ => (stays _).trans (ite_eq_left rfl)
          · rw [head.split]
            rcases List.mem_append.1 there with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      · have longer : out.length < m.len.val := by omega
        refine ⟨some (.ReceiveTooSmall hd m.len), { s with rows := back (some sock) }, out, .receiveTooSmall m.len.val,
          host, UdpEffect.call_receive_some now reads.row_mut
            (receive_short _ _ _ _ (front_view refM mutM refP mutP ring.view) longer),
          fun u => udpReading_up_iff _ _, ?_, ⟨⟨heldOfEntry sock pay.val m, ?_, on, ?_, longer⟩, rfl⟩, fun _ _ => rfl, kept⟩
        · rw [queue, ← size]; exact .short (by rw [size]; exact longer)
        · rw [head.split]; simp
        · exact size.symm

variable {s next : Udp X M P R AD} {n : Usize} {named : Usize → ReceivePort} {host : State} {now : U64}
  {hd : Usize} {out out' : Slice U8}
  {x : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize fictionet_interface_datagrams.IcmpMessage)}

/-- **What a RECEIVE is answered with**, against what waits on the handle's port. With a datagram exactly when it is
the oldest there and the buffer takes it, with none exactly when nothing waits, and with the length it needs exactly
when the oldest is longer than the buffer. -/
theorem receive_gives_oldest (rowsOk : RowsOk Rows) (queues : PortQueues mem s.rows n named host)
    (ran : Udp.call mem s now (.Receive hd) out = ok (x, next, out')) :
    (∀ d, udpReading.up (.answer (x, out')) (.result (.received (some d))) ↔
      (waitingOn host (named hd)).head? = some d ∧ octetsHeld d ≤ out.length) ∧
    (udpReading.up (.answer (x, out')) (.result (.received none)) ↔ waitingOn host (named hd) = []) ∧
    (∀ needed, udpReading.up (.answer (x, out')) (.result (.receiveTooSmall needed)) ↔
      ∃ d, (waitingOn host (named hd)).head? = some d ∧ needed = octetsHeld d ∧ out.length < needed) := by
  obtain ⟨_, _, _, result, host', run, reads, takes, _⟩ := receive_run rowsOk queues now hd out
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (ran.symm.trans run)) |>.imp_right Prod.mk.inj
  simp only [reads]
  generalize waitingOn host (named hd) = queue at takes
  generalize waitingOn host' (named hd) = left at takes
  cases takes with
  | none => simp
  | oldest fits =>
    refine ⟨fun d => ?_, by simp, fun needed => ?_⟩
    · simp only [Up.result.injEq, Result.received.injEq, Option.some.injEq, List.head?_cons]
      exact ⟨fun eq => by subst eq; exact ⟨rfl, fits⟩, fun ⟨eq, _⟩ => eq.symm⟩
    · simp only [Up.result.injEq, reduceCtorEq, List.head?_cons, Option.some.injEq, false_iff, not_exists]
      rintro _ ⟨rfl, rfl, longer⟩
      omega
  | short longer =>
    refine ⟨fun d => ?_, by simp, fun needed => ?_⟩
    · simp only [Up.result.injEq, reduceCtorEq, List.head?_cons, Option.some.injEq, false_iff, not_and]
      rintro rfl
      omega
    · simp only [Up.result.injEq, Result.receiveTooSmall.injEq, List.head?_cons, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨_, rfl, rfl, longer⟩
      · rintro ⟨_, rfl, eq, _⟩; exact eq

/-- **A RECEIVE as a step of the rules**, from the state `before` they are in: the event of the call and of the answer
given takes the oldest datagram of the port if it was the answer, and nothing else from any queue; and the sockets hold
the queues after it. -/
theorem receive_takes_oldest {facts : Facts} {start : Cfg} {before : RunWithConfig} (rowsOk : RowsOk Rows)
    (queues : PortQueues mem s.rows n named before.res.udp.host) (agrees : before.res.agrees)
    (ran : Udp.call mem s now (.Receive hd) out = ok (x, next, out')) :
    ∃ result after, udpReading.up (.answer (x, out')) (.result result) ∧
      RetainedUdpEvent.step facts start before
        (.configured (.pull (.base (.ordinary (.step (.receive (named hd) (some out.length)) result))))) after ∧
      waitingOn after.res.udp.host (named hd) =
        (match result with
          | .received (some _) => (waitingOn before.res.udp.host (named hd)).tail
          | _ => waitingOn before.res.udp.host (named hd)) ∧
      (∀ p, p ≠ named hd → waitingOn after.res.udp.host p = waitingOn before.res.udp.host p) ∧
      PortQueues mem next.rows n named after.res.udp.host := by
  obtain ⟨_, _, _, result, host, run, reads, takes, step, others, kept⟩ := receive_run rowsOk queues now hd out
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (ran.symm.trans run)) |>.imp_right Prod.mk.inj
  have noEnd : ∀ p, Event.receive (Message := Msg) (named hd) (some out.length) = .permitBootstrap p →
      result = .bootstrap .permitted → False := fun _ eq _ => by cases eq
  refine ⟨result, { before with res := { before.res with udp := { before.res.udp with host } } }, (reads _).2 rfl,
    ⟨rfl, agrees, agrees, trivial, runStep_step_iff.mpr
      { send_error_room := fun _ eq => by cases eq
        unreachable := fun _ _ _ eq => by cases eq
        not_bound := fun _ is => by subst is; exact step
        step
        sending := (sending_after_eq_self noEnd _).symm
        errors := rfl
        ephemeral_binds := by cases result <;> rfl
        sockets := rfl }, (pending_after_eq_self noEnd _).symm⟩, ?_, others, kept⟩
  change waitingOn host (named hd) = _
  generalize waitingOn before.res.udp.host (named hd) = queue at takes
  generalize waitingOn host (named hd) = left at takes
  cases takes <;> rfl

#print axioms waiting_after
#print axioms port_queues_of_sim
#print axioms receive_queue_counts
#print axioms receive_gives_oldest
#print axioms receive_takes_oldest

end UdpLayerTop
