import FictionetEngines
import Shape
import Spec

open Aeneas Aeneas.Std Result fictionet_engines udp udp.wire

namespace UdpProofs

def headerView (h : fictionet_protocols.udp.Header) : UdpSpec.Header :=
  ⟨h.source.val, h.destination.val, h.payload_length.val + 8, h.checksum.val⟩

def pieceView {B : Type} (bytes : B → List Nat) (p : fictionet_core.piece.Piece B) :
    List Nat :=
  ((bytes p.bytes).drop p.start.val).take (p.end.val - p.start.val)

def packetView {B : Type} (bytes : B → List Nat) (p : Datagram B) : UdpSpec.Datagram :=
  ⟨p.source.val.map (fun x => x.val), p.destination.val.map (fun x => x.val),
    pieceView bytes p.bytes, p.reply_allowed⟩

def commandView {B : Type} (bytes : B → List Nat) : Command B → UdpSpec.Command
  | .Send source destination sourcePort destinationPort payload =>
      ⟨source.val.map (fun x => x.val), destination.val.map (fun x => x.val),
        sourcePort.val, destinationPort.val, pieceView bytes payload⟩

def pendingView {B : Type} (bytes : B → List Nat) : Pending B → UdpSpec.Pending
  | .Send c length => .send (commandView bytes c) length.val
  | .Unreachable p => .unreachable (packetView bytes p)

def eventView {B : Type} (bytes : B → List Nat) : Event B → UdpSpec.Event
  | .Received source destination h payload =>
      .received (source.val.map (fun x => x.val)) (destination.val.map (fun x => x.val))
        (headerView h) (pieceView bytes payload)

def outputView {B : Type} (bytes : B → List Nat) : IpOutput B → UdpSpec.IpOutput
  | .Send source destination header payload =>
      .send (source.val.map (fun x => x.val)) (destination.val.map (fun x => x.val))
        (header.val.map (fun x => x.val)) (pieceView bytes payload)
  | .PortUnreachable p => .portUnreachable (packetView bytes p)

def stateView {B : Type} {n : Usize} (bytes : B → List Nat) (s : Udp B n) : UdpSpec.State :=
  ⟨s.ports.val.map (fun x => x.val), s.report_unreachable,
    s.received.map (fun (h, p) => (headerView h, packetView bytes p)),
    s.pending.map (pendingView bytes), s.dropped.val⟩

def discarded {B : Type} {n : Usize} (s : Udp B n) : Udp B n :=
  { s with dropped := core.num.U64.saturating_add s.dropped 1#u64 }

private theorem any_eq (ports : List U16) (port : U16) :
    List.anyM (core.cmp.PartialEqU16.eq port) ports = ok (decide (port ∈ ports)) := by
  induction ports with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.anyM]
      by_cases h : port = p
      · subst p; simp; rfl
      · simp [h, ih]

/-- The actual membership call terminates and tests precisely the configured ports. -/
theorem contains_ports {n : Usize} (ports : Array U16 n) (port : U16) :
    core.slice.Slice.contains core.cmp.PartialEqU16 (Array.to_slice ports) port =
      ok (decide (port ∈ ports.val)) := by
  simpa only [core.slice.Slice.contains, Array.to_slice, Slice.from_val] using any_eq ports.val port

/-- Construction preserves bindings and policy, with empty places and no losses. -/
theorem new_idle {B : Type} {n : Usize} (ports : Array U16 n) (reports : Bool) :
    Udp.new B ports reports = ok (⟨ports, reports, none, none, 0#u64⟩ : Udp B n) := by rfl

/-- Discarding cannot fail and changes only the saturating loss counter. -/
theorem discard_total {B : Type} {n : Usize} (s : Udp B n) :
    Udp.discard s = ok (discarded s) := by simp [Udp.discard, discarded, lift]

/-- The extracted counter update equals the specification's saturating increment. -/
theorem discard_refines {B : Type} {n : Usize} (bytes : B → List Nat) (s : Udp B n) :
    stateView bytes (discarded s) = UdpSpec.discard (stateView bytes s) := by
  unfold stateView discarded UdpSpec.discard
  congr 1
  simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val,
    UScalar.max, UScalarTy.numBits, BitVec.toNat_ofNat]
  change min (2^64 - 1) (s.dropped.val + 1) % 2^64 =
    min (2^64 - 1) (s.dropped.val + 1)
  apply Nat.mod_eq_of_lt
  have := Nat.min_le_left (2^64 - 1) (s.dropped.val + 1)
  omega

private theorem drive_empty {M T I : Type} (TI : shape.Takes M T)
    (src : fictionet_core.Source I T) (s : M) (now : fictionet_core.Time)
    (inputs rest : I)
    (ticked : TI.TimedInst.tick s now = ok (false, s))
    (room : TI.room s = ok true) (woke : TI.TimedInst.wake s = ok none)
    (empty : src.next inputs = ok (none, rest)) :
    shape.drive TI src s now inputs = ok (none, s, rest) := by
  have run : shape.drive_loop TI src s now inputs false true = ok (s, rest, false) := by
    rw [ShapeProofs.drive_loop_turn TI src now s inputs false (s, rest, false, false)
      (by simp [shape.drive_loop.body, empty])]
    exact ShapeProofs.drive_loop_stop TI src now s rest false
  simp [shape.drive, ticked, room, run, woke]

private theorem drive_one {M T I : Type} (TI : shape.Takes M T)
    (src : fictionet_core.Source I T) (s after : M) (now : fictionet_core.Time)
    (inputs rest : I) (item : T)
    (ticked : TI.TimedInst.tick s now = ok (false, s))
    (room : TI.room s = ok true) (roomAfter : TI.room after = ok true)
    (taken : TI.take s now item = ok after)
    (pull : src.next inputs = ok (some item, rest))
    (exhausted : src.next rest = ok (none, rest)) :
    shape.drive TI src s now inputs = ok (some now, after, rest) := by
  have tail : shape.drive_loop TI src after now rest true true = ok (after, rest, true) := by
    rw [ShapeProofs.drive_loop_turn TI src now after rest true (after, rest, true, false)
      (by simp [shape.drive_loop.body, exhausted])]
    exact ShapeProofs.drive_loop_stop TI src now after rest true
  have run : shape.drive_loop TI src s now inputs false true = ok (after, rest, true) := by
    rw [ShapeProofs.drive_loop_turn TI src now s inputs false (after, rest, true, true)
      (by simp [shape.drive_loop.body, pull, taken, roomAfter])]
    exact tail
  simp [shape.drive, ticked, room, run]

/-- An empty IP source is read even when either pending place is full. -/
theorem empty_step {B I : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8))
    (src : fictionet_core.Source I (IpInput B)) (s : Udp B n)
    (now : fictionet_core.Time) (inputs rest : I)
    (empty : src.next inputs = ok (none, rest)) :
    Udp.Insts.Fictionet_coreSMIpInput.step buffer src s now inputs = ok (none, s, rest) := by
  let TI : shape.Takes (Udp B n) (IpInput B) :=
    Udp.Insts.Fictionet_enginesShapeTakesIpInput n buffer
  simpa [Udp.Insts.Fictionet_coreSMIpInput.step, TI] using
    drive_empty TI src s now inputs rest rfl rfl rfl empty

/-- A source holding one IP packet is exhausted in the same step. -/
theorem packet_step {B I : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8))
    (src : fictionet_core.Source I (IpInput B)) (s after : Udp B n)
    (now : fictionet_core.Time) (inputs rest : I) (p : Datagram B)
    (pull : src.next inputs = ok (some (.Datagram p), rest))
    (receive : Udp.Insts.Fictionet_enginesShapeTakesIpInput.take buffer s now (.Datagram p) =
      ok after)
    (exhausted : src.next rest = ok (none, rest)) :
    Udp.Insts.Fictionet_coreSMIpInput.step buffer src s now inputs =
      ok (some now, after, rest) := by
  let TI : shape.Takes (Udp B n) (IpInput B) :=
    Udp.Insts.Fictionet_enginesShapeTakesIpInput n buffer
  simpa [Udp.Insts.Fictionet_coreSMIpInput.step, TI] using
    drive_one TI src s after now inputs rest (.Datagram p) rfl rfl rfl receive pull exhausted

/-- An empty user source produces no work, regardless of pending output. -/
theorem empty_command_step {B I : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8))
    (src : fictionet_core.Source I (Command B)) (s : Udp B n)
    (now : fictionet_core.Time) (inputs rest : I)
    (empty : src.next inputs = ok (none, rest)) :
    Udp.Insts.Fictionet_coreSMCommand.step buffer src s now inputs = ok (none, s, rest) := by
  let TI : shape.Takes (Udp B n) (Command B) :=
    Udp.Insts.Fictionet_enginesShapeTakesCommand n buffer
  simpa [Udp.Insts.Fictionet_coreSMCommand.step, TI] using
    drive_empty TI src s now inputs rest rfl rfl rfl empty

/-- A source holding one user command is exhausted in the same step. -/
theorem command_step {B I : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8))
    (src : fictionet_core.Source I (Command B)) (s after : Udp B n)
    (now : fictionet_core.Time) (inputs rest : I) (c : Command B)
    (pull : src.next inputs = ok (some c, rest))
    (send : Udp.send buffer s c = ok after)
    (exhausted : src.next rest = ok (none, rest)) :
    Udp.Insts.Fictionet_coreSMCommand.step buffer src s now inputs =
      ok (some now, after, rest) := by
  let TI : shape.Takes (Udp B n) (Command B) :=
    Udp.Insts.Fictionet_enginesShapeTakesCommand n buffer
  have taken : TI.take s now c = ok after := by
    simpa [TI, Udp.Insts.Fictionet_enginesShapeTakesCommand.take] using send
  simpa [Udp.Insts.Fictionet_coreSMCommand.step, TI] using
    drive_one TI src s after now inputs rest c rfl rfl rfl taken pull exhausted

/-- Rejected validation counts a loss and preserves both pending datagrams. -/
theorem invalid_discard {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n)
    (now : fictionet_core.Time) (p : Datagram B) (wire : Slice U8)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (invalid : decode now p.source p.destination wire = ok none) :
    Udp.Insts.Fictionet_enginesShapeTakesIpInput.take buffer s now (.Datagram p) = ok (discarded s) := by
  simp [Udp.Insts.Fictionet_enginesShapeTakesIpInput.take,
    Udp.Insts.Fictionet_enginesShapeTakesHeard.take, Udp.receive, read, invalid, discard_total]

/-- A valid bound packet is retained without copying or changing its buffer range. -/
theorem bound_received {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n)
    (now : fictionet_core.Time) (p : Datagram B) (wire : Slice U8)
    (h : fictionet_protocols.udp.Header)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (accepted : decode now p.source p.destination wire = ok (some h))
    (bound : h.destination ∈ s.ports.val) (room : s.received = none) :
    Udp.Insts.Fictionet_enginesShapeTakesIpInput.take buffer s now (.Datagram p) = ok { s with received := some (h, p) } := by
  simp [Udp.Insts.Fictionet_enginesShapeTakesIpInput.take,
    Udp.Insts.Fictionet_enginesShapeTakesHeard.take, Udp.receive, read, accepted, lift, contains_ports, bound, room, core.option.Option.is_none]

/-- Full receive capacity consumes and counts the arriving loss while retaining the old packet. -/
theorem blocked_drop {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n)
    (now : fictionet_core.Time) (p : Datagram B) (wire : Slice U8)
    (h : fictionet_protocols.udp.Header) (held : fictionet_protocols.udp.Header × Datagram B)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (accepted : decode now p.source p.destination wire = ok (some h))
    (bound : h.destination ∈ s.ports.val) (full : s.received = some held) :
    Udp.Insts.Fictionet_enginesShapeTakesIpInput.take buffer s now (.Datagram p) = ok (discarded s) := by
  simp [Udp.Insts.Fictionet_enginesShapeTakesIpInput.take,
    Udp.Insts.Fictionet_enginesShapeTakesHeard.take, Udp.receive, read, accepted, lift, contains_ports, bound, full,
    core.option.Option.is_none, discard_total]

/-- An unbound valid packet requests its original error only when allowed and room exists. -/
theorem unbound_unreachable {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n)
    (now : fictionet_core.Time) (p : Datagram B) (wire : Slice U8)
    (h : fictionet_protocols.udp.Header)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (accepted : decode now p.source p.destination wire = ok (some h))
    (unbound : h.destination ∉ s.ports.val) (reports : s.report_unreachable = true)
    (allowed : p.reply_allowed = true) (room : s.pending = none) :
    Udp.Insts.Fictionet_enginesShapeTakesIpInput.take buffer s now (.Datagram p) = ok { s with pending := some (.Unreachable p) } := by
  simp [Udp.Insts.Fictionet_enginesShapeTakesIpInput.take,
    Udp.Insts.Fictionet_enginesShapeTakesHeard.take, Udp.receive, read, accepted, lift, contains_ports, unbound, reports, allowed, room,
    core.option.Option.is_none]

/-- Silent policy never creates an error and counts the discarded datagram. -/
theorem silent_control {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n)
    (now : fictionet_core.Time) (p : Datagram B) (wire : Slice U8)
    (h : fictionet_protocols.udp.Header)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (accepted : decode now p.source p.destination wire = ok (some h))
    (unbound : h.destination ∉ s.ports.val) (silent : s.report_unreachable = false) :
    Udp.Insts.Fictionet_enginesShapeTakesIpInput.take buffer s now (.Datagram p) = ok (discarded s) := by
  simp [Udp.Insts.Fictionet_enginesShapeTakesIpInput.take,
    Udp.Insts.Fictionet_enginesShapeTakesHeard.take, Udp.receive, read, accepted, lift, contains_ports, unbound, silent, discard_total]

/-- IP's prohibition never creates an error and counts the discarded datagram. -/
theorem prohibited_reply {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n)
    (now : fictionet_core.Time) (p : Datagram B) (wire : Slice U8)
    (h : fictionet_protocols.udp.Header)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (accepted : decode now p.source p.destination wire = ok (some h))
    (unbound : h.destination ∉ s.ports.val) (prohibited : p.reply_allowed = false) :
    Udp.Insts.Fictionet_enginesShapeTakesIpInput.take buffer s now (.Datagram p) = ok (discarded s) := by
  simp [Udp.Insts.Fictionet_enginesShapeTakesIpInput.take,
    Udp.Insts.Fictionet_enginesShapeTakesHeard.take, Udp.receive, read, accepted, lift, contains_ports, unbound, prohibited, discard_total]

/-- Full IP capacity consumes a send without inspecting its buffer and counts the loss. -/
theorem blocked_send {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n) (c : Command B)
    (held : Pending B) (full : s.pending = some held) :
    Udp.send buffer s c = ok (discarded s) := by
  simp [Udp.send, full, core.option.Option.is_some, discard_total]

/-- A checked legal UDP length is accepted in an empty IP place without touching user delivery. -/
theorem accepted_send {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n)
    (source destination : Array U8 4#usize) (sourcePort destinationPort : U16)
    (payload : fictionet_core.piece.Piece B) (length : Usize)
    (room : s.pending = none)
    (sum : Usize.checked_add (core.num.Usize.saturating_sub payload.end payload.start)
      8#usize = some length) (fits : length.val ≤ 65535) :
    Udp.send buffer s (.Send source destination sourcePort destinationPort payload) =
      ok { s with pending := some (.Send
        (.Send source destination sourcePort destinationPort payload) (UScalar.cast .U16 length)) } := by
  simp [Udp.send, room, core.option.Option.is_some, fictionet_core.piece.Piece.len,
    lift, fictionet_protocols.udp.HEADER_LEN, sum]
  intro large
  norm_num [U16.rMax] at large
  omega

/-- A checked oversize UDP length is discarded without overwriting either place. -/
theorem oversize_send {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n)
    (source destination : Array U8 4#usize) (sourcePort destinationPort : U16)
    (payload : fictionet_core.piece.Piece B) (length : Usize)
    (room : s.pending = none)
    (sum : Usize.checked_add (core.num.Usize.saturating_sub payload.end payload.start)
      8#usize = some length) (large : 65535 < length.val) :
    Udp.send buffer s (.Send source destination sourcePort destinationPort payload) =
      ok (discarded s) := by
  simp [Udp.send, room, core.option.Option.is_some, fictionet_core.piece.Piece.len,
    lift, fictionet_protocols.udp.HEADER_LEN, sum, discard_total]
  intro small
  norm_num [U16.rMax] at small
  omega

/-- A machine length overflow is discarded and counted without failing. -/
theorem overflowing_send {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n)
    (source destination : Array U8 4#usize) (sourcePort destinationPort : U16)
    (payload : fictionet_core.piece.Piece B) (room : s.pending = none)
    (sum : Usize.checked_add (core.num.Usize.saturating_sub payload.end payload.start)
      8#usize = none) :
    Udp.send buffer s (.Send source destination sourcePort destinationPort payload) =
      ok (discarded s) := by
  simp [Udp.send, room, core.option.Option.is_some, fictionet_core.piece.Piece.len,
    lift, fictionet_protocols.udp.HEADER_LEN, sum, discard_total]

/-- User draining constructs the delivery from the held packet and clears only its own place. -/
theorem drain_user {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n)
    (h : fictionet_protocols.udp.Header) (p stripped : Datagram B)
    (payload : fictionet_core.piece.Piece B) (held : s.received = some (h, p))
    (strip : Udp.Insts.Fictionet_coreSourceEvent.next_loop buffer p 0#usize = ok stripped)
    (truncate : fictionet_core.piece.Piece.truncate buffer stripped.bytes
      (core.convert.num.FromUsizeU16.from h.payload_length) = ok payload) :
    Udp.Insts.Fictionet_coreSourceEvent.next buffer s =
      ok (some (.Received stripped.source stripped.destination h payload),
        { s with received := none }) := by
  simp [Udp.Insts.Fictionet_coreSourceEvent.next, Udp.take_received, held, core.option.Option.take,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch, strip, lift, truncate]

/-- Empty user output preserves the entire machine. -/
theorem drain_user_empty {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n) (empty : s.received = none) :
    Udp.Insts.Fictionet_coreSourceEvent.next buffer s = ok (none, s) := by
  simp [Udp.Insts.Fictionet_coreSourceEvent.next, Udp.take_received, empty, core.option.Option.take,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  cases s; simp_all

/-- Empty IP output preserves the entire machine. -/
theorem drain_ip_empty {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n) (empty : s.pending = none) :
    Udp.Insts.Fictionet_coreSourceIpOutput.next buffer s = ok (none, s) := by
  simp [Udp.Insts.Fictionet_coreSourceIpOutput.next, Udp.take_pending, empty, core.option.Option.take,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  cases s; simp_all

/-- An unreachable packet is returned exactly once, without reading or copying its buffer. -/
theorem drain {B : Type} {n : Usize}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B n) (p : Datagram B)
    (held : s.pending = some (.Unreachable p)) :
    Udp.Insts.Fictionet_coreSourceIpOutput.next buffer s =
      ok (some (.PortUnreachable p), { s with pending := none }) := by
  simp [Udp.Insts.Fictionet_coreSourceIpOutput.next, Udp.take_pending, held, core.option.Option.take,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch]

/-- Draining the retained unreachable packet is an allowed IP transition. -/
theorem drain_refines {B : Type} {n : Usize} (bytes : B → List Nat) (s : Udp B n)
    (p : Datagram B) (held : s.pending = some (.Unreachable p)) :
    UdpSpec.Transition (stateView bytes s) .drainIp
      (.ip (some (.portUnreachable (packetView bytes p))))
      (stateView bytes { s with pending := none }) := by
  simpa [stateView, held, pendingView, UdpSpec.ipOutput] using
    UdpSpec.Transition.drainIp (stateView bytes s)

/- These obligations are propositions, not assumed axioms. -/

/-- Wire parsing and checksums must implement the independent wire specification. -/
def WireDecodeCorrect : Prop :=
  ∀ (now : fictionet_core.Time) (source destination : Array U8 4#usize) (wire : Slice U8),
    ∃ result, decode now source destination wire = ok result ∧
      result.map headerView = UdpSpec.decode
        ⟨source.val.map (fun x => x.val), destination.val.map (fun x => x.val),
          wire.val.map (fun x => x.val), false⟩

/-- Every lawful owned datagram must receive without failure and match the specification. -/
def ReceiveCorrect : Prop :=
  ∀ (B : Type) (n : Usize) (buffer : core.convert.AsRef B (Slice U8)) (bytes : B → List Nat),
    (∀ b, ∃ wire, buffer.as_ref b = ok wire ∧ wire.val.map (fun x => x.val) = bytes b) →
    ∀ (s : Udp B n) now p,
      p.bytes.start.val ≤ p.bytes.end.val → p.bytes.end.val ≤ (bytes p.bytes.bytes).length →
      ∃ after, Udp.Insts.Fictionet_enginesShapeTakesIpInput.take buffer s now (.Datagram p) = ok after ∧
        stateView bytes after = UdpSpec.receive (stateView bytes s) (packetView bytes p)

/-- Receive refinement gives the IP step for an empty source or one packet, including full places. -/
theorem step_refines_of_receive (receiveCorrect : ReceiveCorrect)
    {B I : Type} {n : Usize} (buffer : core.convert.AsRef B (Slice U8))
    (bytes : B → List Nat)
    (lawful : ∀ b, ∃ wire, buffer.as_ref b = ok wire ∧ wire.val.map (fun x => x.val) = bytes b)
    (src : fictionet_core.Source I (IpInput B)) (s : Udp B n)
    (now : fictionet_core.Time) (inputs rest : I) (input : Option (Datagram B))
    (validInput : ∀ p, input = some p → p.bytes.start.val ≤ p.bytes.end.val ∧
      p.bytes.end.val ≤ (bytes p.bytes.bytes).length)
    (pull : src.next inputs = ok (input.map IpInput.Datagram, rest))
    (exhausted : src.next rest = ok (none, rest)) :
    ∃ wake after progress,
      Udp.Insts.Fictionet_coreSMIpInput.step buffer src s now inputs = ok (wake, after, rest) ∧
      (wake = some now ↔ progress = true) ∧
      UdpSpec.Transition (stateView bytes s) (.ipStep (input.map (packetView bytes)))
        (.stepped progress progress) (stateView bytes after) := by
  cases input with
  | none =>
      refine ⟨none, s, false, empty_step buffer src s now inputs rest pull, by simp, ?_⟩
      exact .ipEmpty _
  | some p =>
      obtain ⟨startBound, endBound⟩ := validInput p rfl
      obtain ⟨after, call, view⟩ :=
        receiveCorrect B n buffer bytes lawful s now p startBound endBound
      refine ⟨some now, after, true,
        packet_step buffer src s after now inputs rest p pull call exhausted, by simp, ?_⟩
      rw [view]
      exact .ipPacket _ _

/-- User delivery must implement the specified payload range without failure. -/
def UserDrainCorrect : Prop :=
  ∀ (B : Type) (n : Usize) (buffer : core.convert.AsRef B (Slice U8)) (bytes : B → List Nat),
    (∀ b, ∃ wire, buffer.as_ref b = ok wire ∧ wire.val.map (fun x => x.val) = bytes b) →
    ∀ (s : Udp B n),
      (∀ h p, s.received = some (h, p) → p.bytes.start.val ≤ p.bytes.end.val ∧
        p.bytes.end.val ≤ (bytes p.bytes.bytes).length) →
      ∃ output after, Udp.Insts.Fictionet_coreSourceEvent.next buffer s = ok (output, after) ∧
        output.map (eventView bytes) = UdpSpec.userOutput (stateView bytes s) ∧
        after = { s with received := none }

/-- Sending must encode the specified header and checksum without failure. -/
def IpDrainCorrect : Prop :=
  ∀ (B : Type) (n : Usize) (buffer : core.convert.AsRef B (Slice U8)) (bytes : B → List Nat),
    (∀ b, ∃ wire, buffer.as_ref b = ok wire ∧ wire.val.map (fun x => x.val) = bytes b) →
    ∀ (s : Udp B n),
      (∀ source destination sourcePort destinationPort payload length,
        s.pending = some (.Send (.Send source destination sourcePort destinationPort payload) length) →
        payload.start.val ≤ payload.end.val ∧ payload.end.val ≤ (bytes payload.bytes).length) →
      ∃ output after, Udp.Insts.Fictionet_coreSourceIpOutput.next buffer s = ok (output, after) ∧
        output.map (outputView bytes) = UdpSpec.ipOutput (stateView bytes s) ∧
        after = { s with pending := none }

#print axioms contains_ports
#print axioms discard_refines
#print axioms packet_step
#print axioms blocked_drop
#print axioms blocked_send
#print axioms unbound_unreachable
#print axioms silent_control
#print axioms prohibited_reply
#print axioms drain_refines
#print axioms step_refines_of_receive

end UdpProofs
