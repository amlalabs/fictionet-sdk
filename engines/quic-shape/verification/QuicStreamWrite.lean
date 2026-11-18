import QuicStreamSend
import QuicStreamsStorageRefinement

open Aeneas Aeneas.Std Result
open fictionet_engine_quic_shape.stream.send
open QuicStreamControl (sendLimits)
open QuicStreamAdmission (owned)
open QuicStreamSpec QuicStreamSend

namespace QuicStreamWrite

/-- Write-side view of a materialized stream row. The reference's history can
extend past the owners still held by the runtime. -/
structure WriteView {B : Type} (view : B → Slice U8) (r : SendBuffer B) (s : Stream) : Prop where
  layout : Layout r
  config : sendLimits r.limits = s.sendLimits
  cursor : r.next.val = s.sendBytes.length
  owners : owners view r = sendOwners s
  live : r.live.val = (sendFootprints s).length
  charged : r.charged.val = ByteStream.Ownership.visible (sendFootprints s)
  writable : (r.sealed = false ∧ r.abandoned = false) ↔
    (s.send = .ready ∨ s.send = .send) ∧ s.sendFinal = none
  content : ∀ e ∈ entries r, Content s e.offset.val (owned (backingBytes view) e.span).bytes
  history : writesSize s.writes = s.sendBytes.length

theorem row_room {B : Type} (inst : core.convert.AsRef B (Slice U8))
    {view : B → Slice U8} {r : SendBuffer B} {s : Stream} (rep : WriteView view r s) :
    SendBuffer.room inst r ⦃ b => b = true ↔
      ((s.send = .ready ∨ s.send = .send) ∧ s.sendFinal = none) ∧
      ByteStream.Ownership.room s.sendLimits (sendFootprints s) ∧
      s.sendBytes.length + s.sendLimits.segment < bound ⦄ := by
  apply WP.spec_mono (room_spec inst r rep.layout.charge rep.layout.cursor)
  intro b h
  have limits := rep.config
  have slot := congrArg ByteStream.Ownership.Limits.slots limits
  have size := congrArg ByteStream.Ownership.Limits.segment limits
  have bytes := congrArg ByteStream.Ownership.Limits.bytes limits
  change r.limits.slots.val = s.sendLimits.slots at slot
  change r.limits.segment.val = s.sendLimits.segment at size
  change r.limits.bytes.val = s.sendLimits.bytes at bytes
  rw [h, ← and_assoc, rep.writable, rep.live, rep.charged, rep.cursor, slot, size, bytes]
  unfold ByteStream.Ownership.room
  tauto

/-- Room on a live, related row guarantees a reference step for every
fitting write, including when the write cursor is near its ceiling. -/
theorem row_room_admits {B : Type} (inst : core.convert.AsRef B (Slice U8))
    {view : B → Slice U8} {r : SendBuffer B} {s : Stream} {m : Machine} {id : Nat}
    (rep : WriteView view r s) (reachable : Reachable m) (flow : FlowControl m)
    (live : m.closed = false) (member : m.streams id = some s)
    (span : ByteStream.Service.Range) (fits : span.footprint.Fits s.sendLimits)
    (available : SendBuffer.room inst r = ok true) :
    ∃ effects after, MachineStep m (.write id span) effects after := by
  have room := row_room inst rep
  rw [available, WP.spec_ok] at room
  obtain ⟨⟨phase, unfinished⟩, free, offset⟩ := room.mp rfl
  have size : span.bytes.length ≤ s.sendLimits.segment := fits.2.1
  exact (write_enabled_iff reachable flow).mpr
    ⟨live, s, member, phase, unfinished, by omega, room_admits free fits⟩

private theorem ref_admits {B : Type} {view : B → Slice U8} {r : SendBuffer B} {s : Stream}
    (rep : WriteView view r s) (p : Piece B) :
    Admits view r p ↔
      let span := owned (backingBytes view) p
      (s.send = .ready ∨ s.send = .send) ∧ s.sendFinal = none ∧
      s.sendBytes.length + span.bytes.length < bound ∧ WriteRoom s span.footprint := by
  have slot := congrArg ByteStream.Ownership.Limits.slots rep.config
  have bytes := congrArg ByteStream.Ownership.Limits.bytes rep.config
  change r.limits.slots.val = s.sendLimits.slots at slot
  change r.limits.bytes.val = s.sendLimits.bytes at bytes
  unfold Admits WriteRoom
  dsimp only [ByteStream.Transfer.Range.footprint]
  rw [← and_assoc, rep.writable, rep.config, rep.cursor, rep.live, rep.charged, slot, bytes]
  tauto

private theorem owners_written (s : Stream) (span : ByteStream.Service.Range)
    (phase : s.send = .ready ∨ s.send = .send) (size : 0 < span.bytes.length)
    (history : writesSize s.writes = s.sendBytes.length) (bounded : StreamBounded s) :
    sendOwners (written s span) = sendOwners s ++ [(s.sendBytes.length, span.footprint)] := by
  have readable : ¬ SendReset s.send := by
    rcases phase with h | h <;> simp [SendReset, h]
  have owed : Owed s s.sendBytes.length span.footprint := by
    refine ⟨s.sendBytes.length, Nat.le_refl _, Nat.lt_add_of_pos_right size, ?_⟩
    intro a
    have h := bounded.sentEmitted _ (bounded.acknowledgedSent _ a)
    have limit := bounded.emittedBelow
    omega
  rw [sendOwners_live (s := written s span) readable, sendOwners_live readable]
  change ownedFrom (written s span) 0 (s.writes ++ [span.footprint]) = _
  rw [ownedFrom_congr (show (written s span).acknowledged = s.acknowledged from rfl),
    ownedFrom_append, Nat.zero_add, history]
  simp [owed]

/-- For a related row on a live connection, the translated owner transfer
takes precisely the reference write. A refusal returns the same Piece and
rules out every reference result for that input. -/
theorem write_step {B : Type} (inst : core.convert.AsRef B (Slice U8))
    {view : B → Slice U8} (law : OctetsProofs.BufferView inst view)
    {r : SendBuffer B} {s : Stream} {m : Machine}
    (rep : WriteView view r s) (reached : Reachable m) (member : m.streams s.id = some s)
    (connected : m.closed = false) (flow : FlowControl m)
    (p : Piece B) (range : RangeValid view p) :
    let span := owned (backingBytes view) p
    SendBuffer.write inst r p ⦃ (result, next) => match result with
      | .Err returned => returned = p ∧ next = r ∧
          ¬ QuicStreamControl.Enabled m (.write s.id span)
      | .Ok _ => MachineStep m (.write s.id span) [] (replace m s.id (written s span)) ∧
          WriteView view next (written s span) ⦄ := by
  dsimp only
  apply WP.spec_mono (write_storage_spec inst view law r rep.layout p range)
  rintro ⟨result, next⟩ h
  let span := owned (backingBytes view) p
  have admits := ref_admits rep p
  cases result with
  | Err returned =>
    obtain ⟨rfl, rfl, refused⟩ := h
    refine ⟨rfl, rfl, ?_⟩
    intro enabled
    obtain ⟨_, found, present, phase, unfinished, below, room⟩ :=
      (write_enabled_iff reached flow).mp enabled
    have same := Option.some.inj (member.symm.trans present)
    subst found
    exact refused (admits.mpr ⟨phase, unfinished, below, room⟩)
  | Ok _ =>
    obtain ⟨admitted, cursor, charged, live, added, limits, sealed, abandoned, layout⟩ := h
    obtain ⟨phase, unfinished, below, room⟩ := admits.mp admitted
    have bounded := (reachable_bounded reached).streams _ _ member
    have grew := owners_written s span phase room.1.1 rep.history bounded
    have taken : MachineStep m (.write s.id span) [] (replace m s.id (written s span)) :=
      (owned_write_taken span connected member phase unfinished below room flow.emittedLimit
        flow.claimedLimit).1
    have more : sendFootprints (written s span) = sendFootprints s ++ [span.footprint] := by
      simp [sendFootprints, grew]
    refine ⟨taken,
      ⟨layout, limits ▸ rep.config, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simpa [written, rep.cursor] using cursor
    · rw [grew]
      change (entries next).map (footprint view) = _
      rw [added, List.map_append]
      change owners view r ++ [(r.next.val, span.footprint)] = _
      rw [rep.owners, rep.cursor]
    · change next.live.val = (sendFootprints (written s span)).length
      simpa [more, rep.live] using live
    · change next.charged.val = ByteStream.Ownership.visible (sendFootprints (written s span))
      rw [more, ByteStream.Ownership.visible_append]
      change next.charged.val = ByteStream.Ownership.visible (sendFootprints s) + span.bytes.length
      rwa [rep.charged] at charged
    · simpa [sealed, abandoned, written] using rep.writable
    · intro e occurrence
      rw [added, List.mem_append, List.mem_singleton] at occurrence
      rcases occurrence with held | rfl
      · exact Storage.content_append (rep.content e held) span.bytes
      · rw [rep.cursor]
        exact Storage.appended_content s span.bytes
    · simp only [written, List.length_append]
      change writesSize (s.writes ++ [span.footprint]) = s.sendBytes.length + span.bytes.length
      rw [writesSize, List.map_append, List.sum_append]
      change writesSize s.writes + span.bytes.length = _
      rw [rep.history]

#print axioms row_room
#print axioms row_room_admits
#print axioms write_step

def finished (s : Stream) : Stream := { s with sendFinal := some s.sendBytes.length }

private theorem finish_refused {m : Machine} {s : Stream}
    (member : m.streams s.id = some s)
    (shut : ¬ ((s.send = .ready ∨ s.send = .send) ∧ s.sendFinal = none)) :
    ¬ QuicStreamControl.Enabled m (.finish s.id) := by
  rintro ⟨_, _, transition⟩
  cases transition with
  | stream _ found step _ _ _ =>
    generalize eq : Action.finish s.id = a at step
    cases step with
    | finish phase unfinished =>
      rw [← Action.finish.inj eq] at found
      have same := Option.some.inj (member.symm.trans found)
      exact shut (by simpa [← same] using And.intro phase unfinished)
    | _ => cases eq

/-- A first finish seals this row at its write cursor. It keeps every
retained payload owner available for retransmission. -/
theorem finish_step {B : Type} (inst : core.convert.AsRef B (Slice U8))
    {view : B → Slice U8} {r : SendBuffer B} {s : Stream} {m : Machine}
    (rep : WriteView view r s) (member : m.streams s.id = some s)
    (connected : m.closed = false) (flow : FlowControl m) :
    SendBuffer.finish inst r ⦃ (taken, next) =>
      if taken then
        MachineStep m (.finish s.id) [] (replace m s.id (finished s)) ∧
        WriteView view next (finished s) ∧ entries next = entries r
      else next = r ∧ ¬ QuicStreamControl.Enabled m (.finish s.id) ⦄ := by
  unfold SendBuffer.finish
  split
  · rename_i refused
    rw [WP.spec_ok]
    refine ⟨rfl, finish_refused member (fun h => ?_)⟩
    have flags := rep.writable.mpr h
    simp [flags.1, flags.2] at refused
  · rename_i live
    rw [WP.spec_ok]
    have flags : r.sealed = false ∧ r.abandoned = false := by simpa using live
    obtain ⟨phase, unfinished⟩ := rep.writable.mp flags
    have sent := total_replace_preserved member Stream.emitted
      (t := finished s) rfl
    have reserved := total_replace_preserved member charge (t := finished s) (by
      rcases phase with h | h <;> simp [charge, finished, SendReset, h])
    have taken : MachineStep m (.finish s.id) [] (replace m s.id (finished s)) :=
      .stream connected member (.finish phase unfinished) (by intro _ _ _ h; cases h)
        (by simpa only [emitted, sent] using flow.emittedLimit)
        (by simpa only [claimed, reserved] using flow.claimedLimit)
    have ownersSame : sendOwners (finished s) = sendOwners s :=
      sendOwners_congr rfl rfl rfl
    have sizeSame : sendFootprints (finished s) = sendFootprints s := by
      simp [sendFootprints, ownersSame]
    have layout : Layout { r with sealed := true } :=
      ⟨rep.layout.orderSize, rep.layout.indices, rep.layout.distinct, rep.layout.charge, rep.layout.cursor⟩
    refine ⟨taken, ⟨layout, rep.config, rep.cursor, ?_, ?_, ?_, ?_, rep.content, rep.history⟩, rfl⟩
    · rw [ownersSame]
      exact rep.owners
    · rw [sizeSame]
      exact rep.live
    · rw [sizeSame]
      exact rep.charged
    · simp [finished]

#print axioms finish_step

end QuicStreamWrite
