import FictionetEngines
import Shape
import Spec

open Aeneas Aeneas.Std Result fictionet_engines udp udp.wire

namespace UdpProofs

theorem ip_always_has_room {B : Type} (buffer : core.convert.AsRef B (Slice U8))
    (s : Udp B) :
    Udp.Insts.Fictionet_enginesShapeTakesIpInput.room buffer s = ok true := by
  rfl

theorem reports_preserve_command_room {B : Type}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B)
    (report : Option (Datagram B)) :
    Udp.Insts.Fictionet_enginesShapeTakesCommand.room buffer { s with report := report } =
      Udp.Insts.Fictionet_enginesShapeTakesCommand.room buffer s := by
  rfl

def discarded {B : Type} (s : Udp B) : Udp B :=
  { s with dropped := core.num.U64.saturating_add s.dropped 1#u64 }

/-- Discarding changes only the saturating counter. -/
theorem discard_total {B : Type} (s : Udp B) :
    Udp.discard s = ok (discarded s) := by
  simp [Udp.discard, discarded, lift]

theorem discard_refines {B : Type} (s : Udp B) :
    (discarded s).dropped.val = min (2^64 - 1) (s.dropped.val + 1) := by
  simp only [discarded, core.num.U64.saturating_add, UScalar.saturating_add, UScalar.val,
    UScalar.max, UScalarTy.numBits, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := Nat.min_le_left (2^64 - 1) (s.dropped.val + 1)
  omega

#print axioms discard_total
#print axioms discard_refines

theorem new_idle {B : Type} (reports : Bool) (capacity : Usize) :
    ∃ s, Udp.new B reports capacity = ok s ∧ s.report = none ∧
      s.pending = none ∧ s.answer = none ∧ s.dropped = 0#u64 := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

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

theorem empty_step {B I : Type}
    (buffer : core.convert.AsRef B (Slice U8))
    (src : fictionet_core.Source I (IpInput B)) (s : Udp B)
    (now : fictionet_core.Time) (inputs rest : I)
    (empty : src.next inputs = ok (none, rest)) :
    Udp.Insts.Fictionet_coreSMIpInput.step buffer src s now inputs = ok (none, s, rest) := by
  let TI : shape.Takes (Udp B) (IpInput B) :=
    Udp.Insts.Fictionet_enginesShapeTakesIpInput buffer
  simpa [Udp.Insts.Fictionet_coreSMIpInput.step, TI] using
    drive_empty TI src s now inputs rest rfl rfl rfl empty

theorem packet_step {B I : Type}
    (buffer : core.convert.AsRef B (Slice U8))
    (src : fictionet_core.Source I (IpInput B)) (s after : Udp B)
    (now : fictionet_core.Time) (inputs rest : I) (p : Datagram B)
    (pull : src.next inputs = ok (some (.Datagram p), rest))
    (receive : Udp.Insts.Fictionet_enginesShapeTakesIpInput.take buffer s now (.Datagram p) =
      ok after)
    (exhausted : src.next rest = ok (none, rest)) :
    Udp.Insts.Fictionet_coreSMIpInput.step buffer src s now inputs =
      ok (some now, after, rest) := by
  let TI : shape.Takes (Udp B) (IpInput B) :=
    Udp.Insts.Fictionet_enginesShapeTakesIpInput buffer
  simpa [Udp.Insts.Fictionet_coreSMIpInput.step, TI] using
    drive_one TI src s after now inputs rest (.Datagram p) rfl rfl rfl receive pull exhausted

theorem invalid_discard {B : Type}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B)
    (now : fictionet_core.Time) (p : Datagram B) (wire : Slice U8)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (invalid : decode now p.source p.destination wire = ok none) :
    Udp.Insts.Fictionet_enginesShapeTakesIpInput.take buffer s now (.Datagram p) = ok (discarded s) := by
  simp [Udp.Insts.Fictionet_enginesShapeTakesIpInput.take,
    Udp.Insts.Fictionet_enginesShapeTakesHeard.take, Udp.receive, read, invalid, discard_total]

theorem unbound_unreachable {B : Type}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B)
    (now : fictionet_core.Time) (p : Datagram B) (wire : Slice U8)
    (h : fictionet_protocols.udp.Header)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (accepted : decode now p.source p.destination wire = ok (some h))
    (unbound : Udp.position s h.destination = ok none) (reports : s.report_unreachable = true)
    (allowed : p.reply_allowed = true) (room : s.report = none) :
    Udp.Insts.Fictionet_enginesShapeTakesIpInput.take buffer s now (.Datagram p) = ok { s with report := some p } := by
  simp [Udp.Insts.Fictionet_enginesShapeTakesIpInput.take,
    Udp.Insts.Fictionet_enginesShapeTakesHeard.take, Udp.receive, read, accepted, lift, unbound, reports, allowed, room,
    core.option.Option.is_none]

theorem silent_control {B : Type}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B)
    (now : fictionet_core.Time) (p : Datagram B) (wire : Slice U8)
    (h : fictionet_protocols.udp.Header)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (accepted : decode now p.source p.destination wire = ok (some h))
    (unbound : Udp.position s h.destination = ok none) (silent : s.report_unreachable = false) :
    Udp.Insts.Fictionet_enginesShapeTakesIpInput.take buffer s now (.Datagram p) = ok (discarded s) := by
  simp [Udp.Insts.Fictionet_enginesShapeTakesIpInput.take,
    Udp.Insts.Fictionet_enginesShapeTakesHeard.take, Udp.receive, read, accepted, lift, unbound, silent, discard_total]

theorem prohibited_reply {B : Type}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B)
    (now : fictionet_core.Time) (p : Datagram B) (wire : Slice U8)
    (h : fictionet_protocols.udp.Header)
    (read : fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref buffer p.bytes = ok wire)
    (accepted : decode now p.source p.destination wire = ok (some h))
    (unbound : Udp.position s h.destination = ok none) (prohibited : p.reply_allowed = false) :
    Udp.Insts.Fictionet_enginesShapeTakesIpInput.take buffer s now (.Datagram p) = ok (discarded s) := by
  simp [Udp.Insts.Fictionet_enginesShapeTakesIpInput.take,
    Udp.Insts.Fictionet_enginesShapeTakesHeard.take, Udp.receive, read, accepted, lift, unbound, prohibited, discard_total]

theorem drain_ip_empty {B : Type}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B) (empty : s.pending = none) (silent : s.report = none) :
    Udp.Insts.Fictionet_coreSourceIpOutput.next buffer s = ok (none, s) := by
  simp [Udp.Insts.Fictionet_coreSourceIpOutput.next, Udp.take_pending, empty, silent, core.option.Option.take,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  cases s; simp_all

theorem drain {B : Type}
    (buffer : core.convert.AsRef B (Slice U8)) (s : Udp B) (p : Datagram B)
    (empty : s.pending = none) (held : s.report = some p) :
    Udp.Insts.Fictionet_coreSourceIpOutput.next buffer s =
      ok (some (.PortUnreachable p), { s with report := none }) := by
  simp [Udp.Insts.Fictionet_coreSourceIpOutput.next, Udp.take_pending, empty, held, core.option.Option.take,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch]

end UdpProofs
