import FictionetEngines
import Spec

open Aeneas Aeneas.Std Result fictionet_engines tcp.state

namespace TcpProofs

private theorem subtract_value (x y : Usize) :
    (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  have bound := x.hBounds
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (by omega)

private theorem add_value (x y : Usize) :
    (core.num.Usize.saturating_add x y).val =
      min (UScalar.max .Usize) (x.val + y.val) := by
  have positive : 0 < 2^UScalarTy.Usize.numBits := by positivity
  have bound : min (UScalar.max .Usize) (x.val + y.val) < 2^UScalarTy.Usize.numBits := by
    calc
      _ ≤ UScalar.max .Usize := Nat.min_le_left _ _
      _ < 2^UScalarTy.Usize.numBits := by rw [UScalar.max]; omega
  simpa only [core.num.Usize.saturating_add, UScalar.saturating_add, UScalar.val,
    BitVec.toNat_ofNat] using Nat.mod_eq_of_lt bound

/-- A handshake can be counted only on its first synchronized observation. -/
theorem establish_once (s : Credit) (synchronized : Bool) :
    Credit.establish s synchronized =
      ok (synchronized && !s.established, { s with established := s.established || synchronized }) := by
  cases s with
  | mk write read established =>
      cases established <;> cases synchronized <;> simp [Credit.establish]

/-- Repeated synchronized observations never count another handshake. -/
theorem established_is_sticky (s : Credit) (h : s.established = true) (synchronized : Bool) :
    Credit.establish s synchronized = ok (false, s) := by
  rw [establish_once]
  cases s
  simp_all

/-- A grant returns only the additional room and raises outstanding credit
    to the larger of its old value and the current room. -/
theorem grant_accounting (s : Credit) (room : Usize) :
    ∃ more after, Credit.grant s room = ok (more, after) ∧
      more.val = room.val - s.write.val ∧
      after.write.val = max s.write.val room.val ∧
      after.read = s.read ∧ after.established = s.established := by
  let more := core.num.Usize.saturating_sub room s.write
  let after := { s with write := core.num.Usize.saturating_add s.write more }
  refine ⟨more, after, by simp [Credit.grant, more, after, lift], subtract_value _ _, ?_, rfl, rfl⟩
  change (core.num.Usize.saturating_add s.write more).val = _
  dsimp [more]
  rw [add_value, subtract_value]
  have writeBound := s.write.hBounds
  have roomBound := room.hBounds
  have sum : s.write.val + (room.val - s.write.val) = max s.write.val room.val := by omega
  rw [sum, Nat.min_eq_right]
  rw [UScalar.max]
  omega

/-- Queued bytes plus granted credit never exceed the buffer after a grant,
    provided the same invariant held before the grant. -/
theorem grant_preserves_capacity (s : Credit) (room : Usize) (queued capacity : Nat)
    (roomIsFree : room.val + queued = capacity)
    (bounded : s.write.val + queued ≤ capacity) :
    ∃ more after, Credit.grant s room = ok (more, after) ∧
      after.write.val + queued = capacity := by
  obtain ⟨more, after, result, _, raised, _, _⟩ := grant_accounting s room
  exact ⟨more, after, result, by omega⟩

/-- A write succeeds exactly within credit and consumes exactly its length;
    a refused write preserves all accounting. -/
theorem write_accounting (s : Credit) (count : Usize) :
    ∃ accepted after, Credit.impl.write s count = ok (accepted, after) ∧
      (accepted = true ↔ count.val ≤ s.write.val) ∧
      (accepted = true → after.write.val + count.val = s.write.val) ∧
      (accepted = false → after = s) ∧ after.read = s.read ∧
      after.established = s.established := by
  have check := Usize.checked_sub_bv_spec s.write count
  cases result : Usize.checked_sub s.write count with
  | none =>
      simp only [result] at check
      refine ⟨false, s, by simp [Credit.impl.write, result, lift], ?_, ?_, ?_, rfl, rfl⟩ <;>
        simp_all
  | some left =>
      simp only [result] at check
      refine ⟨true, { s with write := left }, by simp [Credit.impl.write, result, lift], ?_, ?_, ?_, rfl, rfl⟩ <;>
        simp_all

/-- Delivery consumes exactly its read credit and cannot change write credit
    or the completed-handshake marker. -/
theorem read_accounting (s : Credit) (count : Usize) :
    ∃ accepted after, Credit.impl.read s count = ok (accepted, after) ∧
      (accepted = true ↔ count.val ≤ s.read.val) ∧
      (accepted = true → after.read.val + count.val = s.read.val) ∧
      (accepted = false → after = s) ∧ after.write = s.write ∧
      after.established = s.established := by
  have check := Usize.checked_sub_bv_spec s.read count
  cases result : Usize.checked_sub s.read count with
  | none =>
      simp only [result] at check
      refine ⟨false, s, by simp [Credit.impl.read, result, lift], ?_, ?_, ?_, rfl, rfl⟩ <;>
        simp_all
  | some left =>
      simp only [result] at check
      refine ⟨true, { s with read := left }, by simp [Credit.impl.read, result, lift], ?_, ?_, ?_, rfl, rfl⟩ <;>
        simp_all

/-- Read grants saturate at the machine-word limit instead of wrapping. -/
theorem receive_accounting (s : Credit) (more : Usize) :
    ∃ after, Credit.receive s more = ok after ∧
      after.read.val = min (UScalar.max .Usize) (s.read.val + more.val) ∧
      after.write = s.write ∧ after.established = s.established := by
  refine ⟨{ s with read := core.num.Usize.saturating_add s.read more }, ?_, add_value _ _, rfl, rfl⟩
  simp [Credit.receive, lift]

/-- Pulling an immediate reply returns that packet and clears only its slot. -/
theorem immediate_reply_drain {B R S : Type}
    (buffer : core.convert.AsRef B (Slice U8))
    (owned : core.convert.From B (alloc.vec.Vec U8))
    (random : fictionet_core.Source R U64) (socket : tcp.TcpSocket S)
    (s : tcp.Tcp B R S) (packet : tcp.Segment B) (held : s.reply = some packet) :
    tcp.Tcp.Insts.Fictionet_coreSourceSegment.next buffer owned random socket s =
      ok (some packet, { s with reply := none }) := by
  simp [tcp.Tcp.Insts.Fictionet_coreSourceSegment.next, held,
    core.option.Option.is_some, core.option.Option.take]

/-- An established notification precedes any credit grant and changes only
    its notification marker, for every socket implementation. -/
theorem established_before_credit {B S : Type}
    (buffer : core.convert.AsRef B (Slice U8))
    (owned : core.convert.From B (alloc.vec.Vec U8)) (socket : tcp.TcpSocket S)
    (s : tcp.Live S) (conn : tcp.Conn) (localEndpoint remote : core.net.socket_addr.SocketAddr)
    (live : s.terminal = .None) (established : s.credit.established = true)
    (unannounced : s.established_sent = false) :
    tcp.Live.event socket buffer owned s conn localEndpoint remote =
      ok (some (tcp.Event.Established conn localEndpoint remote), { s with established_sent := true }) := by
  simp [tcp.Live.event, tcp.Terminal.Insts.CoreCmpPartialEqTerminal.eq,
    live, established, unannounced, tcp.Terminal.read_discriminant]

/-- Once a reset is notified, the live entry cannot emit another application
    event, even if its socket has unread bytes or free send space. -/
theorem reset_is_terminal {B S : Type}
    (buffer : core.convert.AsRef B (Slice U8))
    (owned : core.convert.From B (alloc.vec.Vec U8)) (socket : tcp.TcpSocket S)
    (s : tcp.Live S) (conn : tcp.Conn) (localEndpoint remote : core.net.socket_addr.SocketAddr)
    (reset : s.terminal = .Reset) (notified : s.terminal_sent = true) :
    tcp.Live.event socket buffer owned s conn localEndpoint remote = ok (none, s) := by
  simp [tcp.Live.event, tcp.Terminal.Insts.CoreCmpPartialEqTerminal.eq,
    reset, notified, tcp.Terminal.read_discriminant]

/-- Exhaustion refuses allocation without changing the machine or wrapping. -/
theorem name_exhaustion {B R S : Type} (socket : tcp.TcpSocket S)
    (s : tcp.Tcp B R S) (exhausted : s.next_name = none) :
    tcp.Tcp.name socket s = ok (none, s) := by
  simp [tcp.Tcp.name, exhausted, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

/-- Writable credit is offered only after synchronization, including half closure. -/
theorem send_requires_established_or_close_wait {B S : Type}
    (buffer : core.convert.AsRef B (Slice U8))
    (owned : core.convert.From B (alloc.vec.Vec U8)) (socket : tcp.TcpSocket S)
    (s after : tcp.Live S) (conn : tcp.Conn) (localEndpoint remote : core.net.socket_addr.SocketAddr)
    (more : Usize)
    (granted : tcp.Live.event socket buffer owned s conn localEndpoint remote =
      ok (some (tcp.Event.Writable conn more), after)) :
    socket.state s.socket = ok .Established ∨ socket.state s.socket = ok .CloseWait := by
  simp only [tcp.Live.event] at granted
  repeat' first | split at granted | simp_all

/-- A credited read moves a prefix without losing or reordering bytes. -/
theorem delivery_preserves_bytes (s : TcpSpec.Tcb) (submitted : List UInt8)
    (safe : ∃ rest, submitted = s.delivered ++ s.ready ++ rest) :
    ∃ rest, submitted =
      (TcpSpec.deliver s).1.delivered ++ (TcpSpec.deliver s).1.ready ++ rest := by
  obtain ⟨rest, h⟩ := safe
  exact ⟨rest, by rw [TcpSpec.delivery_conserves]; exact h⟩

/-- Conserved bytes imply in-order, duplicate-free prefix delivery. -/
theorem conserved_delivery_is_prefix (s : TcpSpec.Tcb) (submitted : List UInt8)
    (safe : ∃ rest, submitted = s.delivered ++ s.ready ++ rest) :
    s.delivered <+: submitted := by
  obtain ⟨rest, h⟩ := safe
  exact ⟨s.ready ++ rest, by simpa only [List.append_assoc] using h.symm⟩

#print axioms establish_once
#print axioms grant_preserves_capacity
#print axioms write_accounting
#print axioms read_accounting
#print axioms receive_accounting
#print axioms delivery_preserves_bytes
#print axioms immediate_reply_drain
#print axioms established_before_credit
#print axioms reset_is_terminal
#print axioms name_exhaustion

end TcpProofs

