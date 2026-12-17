import StackProofs.Top.Glue.PollPublicActiveUdpWakeFacade

/-! # Both public wake reads while UDP is active

`poll_at` and `poll_delay` at any timestamp, at any occupancy of the UDP table.
The TCP deadline and its idle fact are inputs, as in `PublicWakeReady`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

variable (tcp udp) in
/-- The public wake at one state, with the UDP branch that gave its part. -/
structure ActiveUdpWakeObserved (s : iface.InterfaceOf R MB) (ss : Socks) (lower tcpWake udpWake wake : U64) :
    Prop where
  branch : UdpFacadeBranch udp ss udpWake
  answer : UdpWakeAnswer udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp udpWake
  socketSet : sockets.upper.SocketSet.wake tcp udp ss = ok (if tcpWake < udpWake then tcpWake else udpWake)
  least : wake.val = min lower.val (min tcpWake.val udpWake.val)
  joined : ∀ (control : Control) (joined : Layers), RelatedByRows TcpRows s ss control joined →
    ifaceWake tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst R MB joined = ok wake
  selected : PublicWakeSelected tcp udp s ss wake
  reads : ∀ timestamp, PublicWakeReads tcp udp s ss timestamp wake

/-- The observation at any occupied UDP table. -/
theorem active_udp_wake_observed
    (rowsLaw : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s : iface.InterfaceOf R MB} {ss : Socks} {capacity : Usize} {lower tcpWake : U64}
    (table : UdpSocketOccupiedTable udp ss.udp capacity)
    (tcpIdle : ss.tcp.count = 0#usize → ss.tcp.pending = false → tcpHostWake tcp ss = ok core.num.U64.MAX)
    (lowerRead : Stack.lower_wake s.stack = ok lower) (tcpRead : tcpHostWake tcp ss = ok tcpWake) :
    ∃ udpWake wake, ActiveUdpWakeObserved tcp udp s ss lower tcpWake udpWake wake := by
  obtain ⟨udpWake, udpRead, layer, branch, answer⟩ := udp_facade_wake udp rowsLaw table
  have ready : PublicWakeReady tcp udp ss := ⟨tcpIdle, fun zero => by
    rw [udpFacadeWake, ite_eq_right (by rw [zero]; decide)] at udpRead
    rw [layer, Library.ok_inj udpRead]⟩
  have at_ {control : Control} {joined : Layers} (related : RelatedByRows TcpRows s ss control joined) :=
    public_wake_selected tcp udp related ready lowerRead tcpRead layer
  have value {wake : U64} (selected : PublicWakeSelected tcp udp s ss wake) :
      wake.val = min lower.val (min tcpWake.val udpWake.val) := by
    obtain ⟨⟨_, _, _, _, l, t, u, _, _, v⟩⟩ := selected
    rw [v, Library.ok_inj (l.symm.trans lowerRead), Library.ok_inj (t.symm.trans tcpRead),
      Library.ok_inj (u.symm.trans layer)]
  let control : Control := ⟨.First, .Nothing, .Nothing⟩
  have self : RelatedByRows TcpRows s ss control (joinedView s ss control) := ⟨.refl _ _, rfl⟩
  obtain ⟨wake, joinedWake, selected⟩ := at_ self
  refine ⟨udpWake, wake, branch, answer, socket_set_wake_active tcp udp tcpIdle tcpRead udpRead, value selected,
    fun control joined related => ?_, selected, public_wake_reads_of_joined tcp udp self ready joinedWake⟩
  obtain ⟨other, read, from_⟩ := at_ related
  rw [read, UScalar.eq_of_val_eq ((value from_).trans (value selected).symm)]

/-- A queued datagram that may be tried now makes both reads answer at once, at
every timestamp, whatever the other layers wait for. -/
theorem ActiveUdpWakeObserved.ready_due_now {s : iface.InterfaceOf R MB} {ss : Socks}
    {lower tcpWake udpWake wake : U64} (seen : ActiveUdpWakeObserved tcp udp s ss lower tcpWake udpWake wake)
    (ready : ∃ i sock, UdpTxRow udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows i sock ∧
      (ss.udp.udp.deferred_at = core.num.U64.MAX ∨ sock.deferred = false)) (timestamp : time.Instant) :
    wake = 0#u64 ∧ ∃ at_, at_.micros.val = readMicros s.stack.last_now timestamp ∧
      iface.InterfaceOf.poll_at tcp udp s timestamp ss = ok (some at_, s) ∧
      iface.InterfaceOf.poll_delay tcp udp s timestamp ss = ok (some { micros := 0#u64 }, s) := by
  have zero : wake = 0#u64 := UScalar.eq_of_val_eq (by
    have udpZero := seen.answer.zero_iff.mpr ready
    have : (0#u64 : U64).val = 0 := rfl
    rw [seen.least, udpZero, this]; omega)
  subst zero
  obtain ⟨⟨_, _, atRun, delayRun, answer⟩⟩ := seen.reads timestamp
  have early : instantMicros 0#u64 ≤ readMicros s.stack.last_now timestamp := by
    unfold readMicros instantMicros
    rw [max_instant_micros_val]
    have : (0#u64 : U64).val = 0 := rfl
    split <;> omega
  refine ⟨rfl, ?_⟩
  cases answer with
  | never isMax => exact absurd isMax (by decide)
  | dueNow _ _ at_eq delay_eq => exact ⟨_, at_eq, atRun, by rw [delayRun, ← delay_eq]⟩
  | future _ later => exact absurd later (by omega)

/-- With every queued row deferred, the reads take the least of the other
deadlines and one before the maximum, and always name an instant. -/
theorem ActiveUdpWakeObserved.held_reads {s : iface.InterfaceOf R MB} {ss : Socks}
    {lower tcpWake udpWake wake : U64} (seen : ActiveUdpWakeObserved tcp udp s ss lower tcpWake udpWake wake)
    (recorded : ss.udp.udp.deferred_at ≠ core.num.U64.MAX)
    (some_ : ∃ i sock, UdpTxRow udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows i sock)
    (all : ∀ i sock, UdpTxRow udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows i sock →
      sock.deferred = true) (timestamp : time.Instant) :
    wake.val = min lower.val (min tcpWake.val (U64.max - 1)) ∧ ∃ at_ delay,
      iface.InterfaceOf.poll_at tcp udp s timestamp ss = ok (some at_, s) ∧
      iface.InterfaceOf.poll_delay tcp udp s timestamp ss = ok (some delay, s) ∧
      PublicWakeAnswer s.stack.last_now timestamp wake (some at_) (some delay) := by
  have value := seen.answer.held_iff.mpr ⟨recorded, some_, all⟩
  have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  have big : 1 < U64.max := by scalar_tac
  have least := seen.least
  rw [value] at least
  refine ⟨least, ?_⟩
  obtain ⟨⟨_, _, atRun, delayRun, answer⟩⟩ := seen.reads timestamp
  cases answer with
  | never isMax => rw [isMax, top] at least; omega
  | dueNow notMax due at_eq delay_eq => exact ⟨_, _, atRun, delayRun, .dueNow notMax due at_eq delay_eq⟩
  | future notMax later at_eq delay_eq => exact ⟨_, _, atRun, delayRun, .future notMax later at_eq delay_eq⟩

/-- Neither read names an instant exactly when the lower layers and TCP have no
deadline and every UDP send queue is empty. -/
theorem ActiveUdpWakeObserved.never_iff {s : iface.InterfaceOf R MB} {ss : Socks}
    {lower tcpWake udpWake wake : U64} (seen : ActiveUdpWakeObserved tcp udp s ss lower tcpWake udpWake wake)
    (timestamp : time.Instant) :
    (iface.InterfaceOf.poll_at tcp udp s timestamp ss = ok (none, s) ∧
      iface.InterfaceOf.poll_delay tcp udp s timestamp ss = ok (none, s)) ↔
    (lower = core.num.U64.MAX ∧ tcpWake = core.num.U64.MAX ∧
      ∀ i sock, ¬ UdpTxRow udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows i sock) := by
  have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  have isMax (w : U64) : w = core.num.U64.MAX ↔ w.val = U64.max :=
    ⟨fun eq => by rw [eq, top], fun eq => UScalar.eq_of_val_eq (eq.trans top.symm)⟩
  have whole : wake = core.num.U64.MAX ↔ lower = core.num.U64.MAX ∧ tcpWake = core.num.U64.MAX ∧
      udpWake = core.num.U64.MAX := by
    have := seen.least
    rw [isMax, isMax, isMax, isMax]
    scalar_tac
  rw [← seen.answer.max_iff, ← whole]
  obtain ⟨⟨_, _, atRun, delayRun, answer⟩⟩ := seen.reads timestamp
  constructor
  · rintro ⟨never, _⟩
    rw [never] at atRun
    cases answer with
    | never eq => exact eq
    | dueNow => cases Library.ok_inj atRun
    | future => cases Library.ok_inj atRun
  · intro eq
    cases answer with
    | never => exact ⟨atRun, delayRun⟩
    | dueNow notMax => exact absurd eq notMax
    | future notMax => exact absurd eq notMax

#print axioms active_udp_wake_observed
#print axioms ActiveUdpWakeObserved.ready_due_now
#print axioms ActiveUdpWakeObserved.held_reads
#print axioms ActiveUdpWakeObserved.never_iff

end StackGlue.Poll
