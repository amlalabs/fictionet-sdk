import LayerTcpAcceptance.PlaceClose
import LayerTcpAcceptance.WriteAnswers
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Stream.WriteSendAt
import TcpLayer.Lemmas.Data.Send.WriteTaken
import TcpLayer.Lemmas.Timers.Wake.Step.WakeStep
import TcpLayer.Lemmas.Timers.Wake.WakesAlike
import TcpLayer.Top.Join.InPlace.Send
import TcpLayer.Top.Join.Released

/-! # A write by place is a SEND on the name the place holds

The octets that fit are copied into the free send room, which changes nothing the log shows
(`SizedRel.of_rowsHeld`), and the SEND of those octets is then made on the row itself
(`send_in_place_open`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpLayerNoHangs TcpLayerTopFrameSendHeld TcpLayerAnswers
open TcpLayerTopTimersWake (TablesAlike wake_alike)
open TcpLayerTopDataRing (ringBytes)
open TcpLayerStepClock (stepped effNow stepped_eq effNow_of_le)
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- A call at the time 0 finds the host's clock at or past it. -/
theorem effNow_zero : effNow s 0#u64 = s.clock := effNow_of_le s _ (Nat.zero_le _)

theorem stepped_zero : stepped s 0#u64 = s := by rw [stepped_eq, effNow_zero]

/-- A call made on the row of a name the application holds, as `Made` states it. -/
theorem SizedRel.made_in_place (given : SizedRel mem laws c s l h) {who : TcpName} {row : conn.Conn Bf Rn}
    (present : SlotSome mem s who.row row) (owned : TcpEffect.ownsName row who.generation) {now : U64}
    {q : HostQ} {x : HostA}
    (called : calledName q.1 = some who) (kept : HoldersKept mem s s')
    (fixed : ∀ start, Fixed mem start s → Fixed mem start s')
    (step : let r := tcpForm c.config c.key c.cookieKey c.deviceMtu.val
      ∃ es, TcpRel mem laws c.config c.key c.cookieKey c.deviceMtu.val s' (l ++ es)
          (h ++ [.above (.call (.inl q)), .up (.answer (.inl x))]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) :
    Made c (SizedRel mem laws c) l h now q x s' := by
  obtain ⟨es, rel, at_, onTime⟩ := step
  obtain ⟨start, made, arenas⟩ := given.2
  refine ⟨es, ⟨given.1.of_answered rel (given.1.2.unheld.of_holders kept) kept.seats
      (given.1.2.listens.of_holders kept)
      (fun opens => ?_) fun other named free => ?_,
    start, made, fixed start arenas⟩, ?_, ?_⟩
  · obtain ⟨call, _⟩ := q
    cases call <;> simp [opensCall, calledName] at opens called
  · obtain rfl := Option.some.inj (named.symm.trans called)
    exact (free row present owned).elim
  · dsimp only [formOf]
    rw [settleForm_clock]
    exact at_
  · dsimp only [formOf]
    rw [settleForm_clock]
    exact onTime

/-- Tables that read alike at every place hold the same rows. -/
theorem rowsHeld_of_reads {rows : Rw}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (reads : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i) : RowsHeld mem laws s rows :=
  ⟨count, fun i r found => ⟨r, (reads i).symm.trans found, .refl r⟩,
    fun i r found => ⟨r, (reads i).trans found, .refl r⟩⟩

theorem tablesAlike_of_rowsHeld {rows : Rw} (held : RowsHeld mem laws s rows) : TablesAlike mem s.rows rows := by
  refine ⟨held.count, fun i => ?_⟩
  obtain ⟨seat, -, read, -⟩ := laws.rows.1 s.rows i
  obtain ⟨seat', -, read', -⟩ := laws.rows.1 rows i
  cases seat with
  | some row =>
    obtain ⟨row', found, storage, rfl, -, -⟩ := held.fwd i row read
    exact .inl ⟨row, _, read, found, rfl, rfl, fun _ _ => TcpEffect.plan_send_storage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst _ _ _ _, rfl, rfl, rfl, rfl⟩
  | none =>
    cases seat' with
    | none => exact .inr ⟨read, read'⟩
    | some row' =>
      obtain ⟨_, found, -⟩ := held.back i row' read'
      cases Library.ok_inj (found.symm.trans read)

/-- A host with the same wake has no work earlier. -/
theorem SizedRel.noSooner (given : SizedRel mem laws c s l h) (same : Tcp.earliest mem s' = Tcp.earliest mem s) :
    NoSooner (tcpTakes mem) s s' := by
  obtain ⟨⟨⟨-, _, base, -⟩, -⟩, -⟩ := given
  obtain ⟨w, wakes, -⟩ := TcpLayerTopTimersWakeStep.wake_step base.toRel
  exact ⟨w, w, wakes, same.trans wakes, Nat.le_refl _⟩

/-- The octets a write by place takes are a SEND of the application. -/
theorem SizedRel.write_made (given : SizedRel mem laws c s l h) (now : U64) (untimed : Bool) {place count : Usize} {data : Slice U8}
    {row copied : conn.Conn Bf Rn} {held : ring.Ring Bf} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows place = ok (some row, back))
    (present : SlotSome mem s place row) (owned : row.orphaned = false)
    (fits : count.val ≤ data.length) (room : SendHeld (bufLaw laws) row copied)
    (sent : user.Conn.send_written_urgent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst copied count false = ok (.Ok (), TcpEffect.plainRow row count held))
    (octets : ∀ len : Usize, len.val = copied.send_buffer.len.val + count.val →
      ringBytes (bufLaw laws) { copied.send_buffer with len } =
        ringBytes (bufLaw laws) copied.send_buffer ++ data.val.take count.val) :
    ∃ part : Slice U8, part.val = data.val.take count.val ∧
      Made c (SizedRel mem laws c) l h now (.SendWritten ⟨place, row.generation⟩ count false, part) (.Taken, [])
        { s with text_untimed := untimed, clock := effNow s now, rows := back (some (TcpEffect.plainRow row count held)) } := by
  have bound : (data.val.take count.val).length = count.val := by
    rw [List.length_take]; exact Nat.min_eq_left fits
  obtain ⟨part, isPart⟩ : ∃ part : Slice U8, part.val = data.val.take count.val :=
    ⟨.from (data.val.take count.val) (by scalar_tac), by simp⟩
  have length : part.val.length = count.val := by rw [isPart, bound]
  obtain rfl : Slice.len part = count := UScalar.eq_of_val_eq ((Slice.len_val part).trans length)
  refine ⟨part, isPart, ?_⟩
  let next := TcpEffect.plainRow row (Slice.len part) held
  -- The table with the octets in the free room.
  have wrote : RowsHeld mem laws s (back (some copied)) := .of_write select room
  obtain ⟨count₁, reads₁⟩ := laws.rows.2.1 s.rows place row back select copied
  obtain ⟨seat, back', read, select'⟩ := laws.rows.1 (back (some copied)) place
  obtain rfl : seat = some copied := by
    rw [reads₁, ite_eq_left rfl] at read
    exact (Library.ok_inj read).symm
  have mid := given.of_rowsHeld wrote
  -- The SEND on that row, and the same rows in the table the write leaves.
  obtain ⟨es, rel, at_, onTime, -⟩ := send_in_place_open now untimed mid.1.1 (nm := ⟨place, row.generation⟩) (data := part) select'
    (by obtain ⟨_, rfl, -⟩ := room; exact ⟨rfl, owned⟩) sent
    (fun len is => by rw [isPart]; exact octets len (is.trans (congrArg _ length)))
  obtain ⟨count₂, reads₂⟩ := laws.rows.2.1 (back (some copied)) place copied back' select' next
  obtain ⟨count₃, reads₃⟩ := laws.rows.2.1 s.rows place row back select next
  have last : RowsHeld mem laws { s with text_untimed := untimed, clock := effNow s now, rows := back' (some next) }
      (back (some next)) :=
    rowsHeld_of_reads (count₃.trans (count₂.trans count₁).symm) fun i => by
      dsimp only
      rw [reads₂, reads₃, reads₁]
      split <;> rfl
  have kept : RowsKept mem s { s with text_untimed := untimed, clock := effNow s now, rows := back (some next) } :=
    ((RowsKept.of_rowsHeld wrote).trans (.of_write laws (before := { s with rows := back (some copied) })
      (after := { s with text_untimed := untimed, clock := effNow s now, rows := back' (some next) }) select' rfl
      (.of_waiter (TcpEffect.send_written_urgent_keeps_waiter sent)))).trans
      (RowsKept.of_rowsHeld (s := { s with text_untimed := untimed, clock := effNow s now, rows := back' (some next) }) last)
  refine given.made_in_place present ⟨rfl, owned⟩ rfl kept.holders (fun start arenas => ?_)
    ⟨es, OpenResolutionRelWithSettle.of_rowsHeld
      (s := { s with text_untimed := untimed, clock := effNow s now, rows := back' (some next) }) rel last, at_, onTime⟩
  have kept := TcpRowKept.«fictionet_layer_tcp.user.Conn.send_written_urgent» sent
  exact ((arenas.of_frame (s' := { s with rows := back (some copied) }) wrote.count rfl
    (placeTicks_of_rowsHeld laws wrote)).of_frame
      (s' := { s with text_untimed := untimed, clock := effNow s now, rows := back' (some next) })
      (count_some laws select' _) rfl (ticks_some laws select' kept.storage)).of_frame
    last.count rfl (placeTicks_of_rowsHeld laws last)

/-- The clause of `PlaceCallsOk` for a write, which leaves the lesson `Tcp::learned` tells. -/
theorem SizedRel.writeAt (given : SizedRel mem laws c s l h) (now : U64) (place : Usize) (data : Slice U8) :
    ∃ o s', stream.Tcp.write_send_at mem s now place data = ok (o, s') ∧ s'.too_big = s.too_big ∧
      ((∀ who : TcpName, who.row = place → ¬ NameHeld l (tcpNameId who)) →
        SizedRel mem laws c s' l h ∧ ∃ why, o = .Err why) ∧
      ∀ who : TcpName, who.row = place → NameHeld l (tcpNameId who) →
        (match o with
          | .Ok n => (∃ part : Slice U8, part.val = data.val.take n.val ∧
              Made c (SizedRel mem laws c) l h (movedAt n now) (.SendWritten who n false, part) (.Taken, []) s') ∧
            (n.val = 0 → NoSooner (tcpTakes mem) s s')
          | .Err why => Made c (SizedRel mem laws c) l h 0#u64 (.SendWritten who (Slice.len data) false, data)
              (.Refused why, []) s') ∧
        ∀ cs, Reads c l cs → ∃ last buffer, lastLog (cs (tcpNameId who)) = some last ∧
          SendBuffer mem c place buffer ∧ WriteAnswer buffer last.agreed (entries last.log) data.length o
            (standsOf (recordAt cs (toHostLog (project l)) (tcpNameId who))) := by
  obtain ⟨seat, back, read, select⟩ := laws.rows.1 s.rows place
  cases seat with
  | none =>
    refine ⟨_, _, TcpEffect.write_send_at_vacant mem s now place data select, rfl, fun _ => ⟨?_, _, rfl⟩,
      fun who at_ held => (given.not_held (by rw [at_]; exact read) held).elim⟩
    rw [laws.rows.2.2.2 _ _ _ select]
    exact given
  | some row =>
  have present := slotSome_of_read laws (counted_of_rel given.1.1) read
  have wrote : RowsHeld mem laws s (back (some row)) := .of_write select (.refl row)
  cases owned : row.orphaned with
  | true =>
    exact ⟨_, _, TcpEffect.write_send_at_released mem s now place data select owned, rfl,
      fun _ => ⟨given.of_rowsHeld wrote, _, rfl⟩, fun who at_ held => by
        subst at_
        exact Bool.noConfusion (owned.symm.trans (given.owns present held).2)⟩
  | false =>
  -- A SEND that a row past CLOSED refuses.
  have refused {who : TcpName} (at_ : who.row = place) (held : NameHeld l (tcpNameId who))
      (live : row.state ≠ .Closed) {e : user.CallError} {te : fictionet_interface_streams.tcp.TcpError}
      (told : tcp_error_of e = ok te)
      (ran : user.Conn.send_written_urgent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row (Slice.len data) false = ok (.Err e, row)) :
      Made c (SizedRel mem laws c) l h 0#u64 (.SendWritten who (Slice.len data) false, data) (.Refused te, [])
        { s with rows := back (some row) } := by
    subst at_
    have owned := given.owns present held
    exact given.made_in_place present owned rfl (RowsKept.of_rowsHeld wrote).holders
      (fun _ arenas => arenas.of_frame wrote.count rfl (placeTicks_of_rowsHeld laws wrote))
      (have ⟨es, rel, timed, onTime, _⟩ := send_refused_in_place_open given.1.1 select owned live told ran
       ⟨es, rel, timed, onTime⟩)
  cases refusal : TcpEffect.sendRefusal row with
  | some e =>
    obtain ⟨te, told⟩ : ∃ te, tcp_error_of e = ok te := by
      rw [TcpEffect.tcp_error_of_eq]
      cases e <;> exact ⟨_, rfl⟩
    refine ⟨_, _, TcpEffect.write_send_at_refused mem s now place data select owned refusal told, rfl,
      fun _ => ⟨given.of_rowsHeld wrote, _, rfl⟩, fun who at_ held => ⟨?_, fun cs reads => ?_⟩⟩
    · by_cases closed : row.state = .Closed
      · obtain ⟨_, rows⟩ := given.rows
        have fin : row.incarnation.send.fin = .None := rows.closed_fin_none place row present closed
        obtain rfl : te = .ConnectionDoesNotExist := by
          change row.incarnation.state = _ at closed
          unfold TcpEffect.sendRefusal at refusal
          rw [fin, closed] at refusal
          cases refusal
          rw [TcpEffect.tcp_error_of_eq] at told
          exact (Library.ok_inj told).symm
        have made := given.refused_call 0#u64 (rows := back (some row)) (by rw [stepped_zero]; exact wrote)
          (q := (.SendWritten who (Slice.len data) false, data)) (fun _ => rfl) nofun nofun
        rw [stepped_zero] at made
        exact made
      · exact refused at_ held closed told
          ((TcpEffect.send_written_urgent_effect _ _ _ _ _ _ _ _).mpr
            (.refused ((TcpEffect.send_refusal_eq row).trans (congrArg ok refusal))))
    · subst at_
      exact given.write_refused reads present held refusal told data
  | none =>
  have live : row.state ≠ .Closed := fun closed => by
    change row.incarnation.state = _ at closed
    unfold TcpEffect.sendRefusal at refusal
    rw [closed] at refusal
    cases fin : row.incarnation.send.fin <;> rw [fin] at refusal <;> cases refusal
  have accepts := (TcpEffect.send_refusal_eq row).trans (congrArg ok refusal)
  obtain ⟨past, limit, below⟩ := TcpLayerTopDataUser.user_send_past_limit_spec
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) row
  cases past with
  | true =>
    refine ⟨_, _, TcpEffect.write_send_at_past mem s now place data select owned refusal limit, rfl,
      fun _ => ⟨given.of_rowsHeld wrote, _, rfl⟩, fun who at_ held => ⟨?_, fun cs reads => ?_⟩⟩
    · exact refused at_ held live (e := .InsufficientResources) (by rw [TcpEffect.tcp_error_of_eq])
        ((TcpEffect.send_written_urgent_effect _ _ _ _ _ _ _ _).mpr (.pastLimit accepts limit))
    · subst at_
      exact given.write_accepted reads present held refusal
        (.inr ⟨rfl, Nat.le_of_not_lt fun fits => Bool.noConfusion (below.mpr fits)⟩)
  | false =>
    obtain ⟨_, rows⟩ := given.rows
    obtain ⟨count, held, copied, ran, taken, room, sent, octets, still⟩ := TcpLayerTopDataSend.write_taken
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) data
      (rows.slot_wf place row present).send_ring refusal limit
    refine ⟨_, _, TcpEffect.write_send_at_taken mem s now place data select owned refusal limit ran, rfl, fun no => ?_,
      fun who at_ named => ⟨⟨?_, fun zero => ?_⟩, fun cs reads => ?_⟩⟩
    · exact (live (closed_of_not_held given.1 present owned (no ⟨place, row.generation⟩ rfl)).1).elim
    · subst at_
      obtain ⟨numbered, -⟩ := given.owns present named
      have is : (⟨who.row, row.generation⟩ : TcpName) = who := by rw [numbered]
      have made := given.write_made (movedAt count now)
        (if count.val = 0 then s.text_untimed
          else s.text_untimed || TcpEffect.textUntimed (TcpEffect.plainRow row count held))
        select present owned (by omega) room sent octets
      rw [is] at made
      exact made
    · rw [zero, ite_eq_left rfl, ite_eq_left rfl, effNow_zero]
      exact given.noSooner (wake_alike (tablesAlike_of_rowsHeld (laws := laws) (.of_write select (still zero))))
    · subst at_
      exact given.write_accepted reads present named refusal (.inl ⟨_, rfl, taken⟩)

end TcpLayerAcceptance
