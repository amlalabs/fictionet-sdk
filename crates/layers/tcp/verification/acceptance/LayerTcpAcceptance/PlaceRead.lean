import LayerTcpAcceptance.PlaceWrite
import TcpLayer.Effect.RowKept.User.Consume
import TcpLayer.Lemmas.Data.Recv.ReadTaken
import TcpLayer.Top.Answers.Receive
import TcpLayer.Top.Calls.Reads
import TcpLayer.Top.Calls.WaitsBelow
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Join.InPlace.Receive

/-! # A read by place is a RECEIVE on the name the place holds

The octets given leave the row, and nothing else of it changes but the window update that may now be owed
(`receive_in_place_open`). The answer is the one the host's own RECEIVE gives. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpLayerNoHangs TcpLayerTopFrameSendHeld TcpLayerAnswers
open TcpLayerTopDataRecv (ReadInPlace read_taken receive_row)
open TcpLayerTopTimersWake (TablesAlike WakesAlike wake_alike wake_same)
open TcpLayerStepClock (stepped effNow stepped_eq effNow_val)
open fictionet_interface_streams.tcp (TcpError TcpHostAnswer TcpHostCall TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- The end a read tells is the one a RECEIVE of the row is refused with. -/
theorem readEnd_eq (row : conn.Conn Bf Rn) :
    (TcpEffect.receiveEnd row = none ∧ readEnd row = none) ∨
      ∃ e te, TcpEffect.receiveEnd row = some e ∧ tcp_error_of e = ok te ∧ readEnd row = some te := by
  unfold readEnd
  cases TcpEffect.receiveEnd row with
  | none => exact .inl ⟨rfl, rfl⟩
  | some e => exact .inr ⟨e, toldAs e, rfl, by cases e <;> simp [TcpEffect.tcp_error_of_eq, toldAs], rfl⟩

/-- The answer of a read on the row itself is the answer of the host's RECEIVE. -/
theorem SizedRel.read_answers (given : SizedRel mem laws c s l h) (right : Answered mem (inPlaceCall mem) c s l)
    (now : U64) {who : TcpName} {asked : Usize} {row row' : conn.Conn Bf Rn} (present : SlotSome mem s who.row row)
    (owned : TcpEffect.ownsName row who.generation) {x : TcpHostAnswer × List U8}
    (ran : ReadInPlace laws row asked x row') (cs : Nat → List (Inc Msg)) (reads : Reads c l cs) :
    AnswerOk mem c l cs (fun _ => true) 0 now (.ReceiveRead who asked, Slice.new U8) x.1 := by
  obtain ⟨y, s', es, run, -⟩ := (sized_meets laws c).call now
    (.inl (.ReceiveRead who asked, Slice.new U8)) trivial given
  dsimp only [tcpHostApiWithSettleOn] at run
  obtain ⟨⟨⟨answer, read⟩, _⟩, called, -⟩ := Library.bind_ok_inv run
  have seated := fun slot => laws.rows.1 s.rows slot
  choose table _ readTable _ using seated
  obtain ⟨_, _, owed, -⟩ := laws.owed s.owed
  have ok_ := answerOk_named (filled' := fun _ => true) (ring' := 0) rfl
    (right now (.ReceiveRead who asked) (Slice.new U8) answer read _ trivial called (fun slot => (table slot).isSome) _
      (fun slot => ⟨table slot, readTable slot, rfl⟩) owed cs reads)
  suffices is : answer = x.1 by rw [← is]; exact ok_
  obtain ⟨⟨⟨-, _, base, -⟩, -⟩, -⟩ := given
  obtain ⟨_, -, rows, -⟩ := base.witness
  obtain ⟨refuses, gives⟩ := (receive_answer rows.rows (by rw [stepped_eq]) present (in_place_call called)).2 owned
  cases ran with
  | given some_ least =>
    obtain ⟨n, is, size⟩ := gives (by unfold TcpEffect.receiveRefusal; exact ite_eq_left (by scalar_tac))
    rw [is, UScalar.eq_of_val_eq (size.trans least.symm)]
  | nothing _ least accepts =>
    obtain ⟨n, is, size⟩ := gives accepts
    rw [is, show n = 0#usize from UScalar.eq_of_val_eq (size.trans least.symm)]
  | refused _ refusal told =>
    obtain ⟨te, said, is⟩ := refuses _ refusal
    rw [is, Library.ok_inj (said.symm.trans told)]

/-- A read on the row of a name the application holds is its RECEIVE. -/
theorem SizedRel.read_made (given : SizedRel mem laws c s l h) (now : U64) {who : TcpName} {asked : Usize}
    {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows who.row = ok (some row, back))
    (present : SlotSome mem s who.row row) (owned : TcpEffect.ownsName row who.generation)
    {x : TcpHostAnswer × List U8} (ran : ReadInPlace laws row asked x row') (same : HeldAs row row')
    (kept : TcpRowKept.RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst default row' row) :
    Made mem c (SizedRel mem laws c) l h now (.ReceiveRead who asked, Slice.new U8) x
      { s with clock := effNow s now, rows := back (some row') } :=
  given.made_in_place present owned rfl (.of_write laws select rfl same)
    (fun _ arenas => arenas.of_frame (.some laws select kept) rfl)
    (have ⟨es, rel, timed, onTime, _⟩ := receive_in_place_open now given.1.1 (Slice.new U8) select owned ran
     ⟨es, rel, timed, onTime⟩)

/-- A row whose octets were taken, and that owes nothing, leaves the wake as it was. -/
theorem tablesAlike_of_taken {place : Usize} {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (laws : TcpStorageLaws mem)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows place = ok (some row, back))
    (alike : WakesAlike mem row row') : TablesAlike mem s.rows (back (some row')) := by
  obtain ⟨count, reads⟩ := laws.rows.2.1 s.rows place row back select row'
  refine ⟨count, fun i => ?_⟩
  obtain ⟨seat, _, read, again⟩ := laws.rows.1 s.rows i
  by_cases here : i = place
  · subst here
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj (again.symm.trans select)
    exact .inl ⟨row, row', read, by rw [reads, ite_eq_left rfl], alike⟩
  · have other := (reads i).trans (ite_eq_right here)
    cases seat with
    | none => exact .inr ⟨read, other.trans read⟩
    | some same => exact .inl ⟨same, same, read, other.trans read, .refl mem same⟩

/-- With nothing put off, a later time before the last half of the clock's range is read as the clock was. -/
theorem stepped_wake_fields {now : U64} {rows : Rw} (free : Tcp.waits_below mem s = ok false)
    (early : callTime now < U64.max / 2) :
    TcpLayerWake.SameWakeFields s { s with clock := effNow s now, rows } := by
  rw [TcpEffect.Tcp.waits_below_eq] at free
  have none_ : s.deferred_mask = 0#u8 := by simpa using Library.ok_inj free
  refine ⟨rfl, rfl, rfl, rfl, fun some_ => absurd none_ some_, ?_⟩
  dsimp only
  rw [effNow_val, seq.FAR_val_max]
  omega

/-- The clause of `PlaceCallsOk` for a read, which leaves the lesson `Tcp::learned` tells. -/
theorem SizedRel.readAt (given : SizedRel mem laws c s l h) (right : Answered mem (inPlaceCall mem) c s l)
    (now : U64) (place : Usize) (out : Slice U8) :
    ∃ o s' out', stream.Tcp.read_recv_at mem s now place out = ok (o, s', out') ∧ s'.too_big = s.too_big ∧
      out'.length = out.length ∧
      ((∀ who : TcpName, who.row = place → ¬ NameHeld l (tcpNameId who)) →
        SizedRel mem laws c s' l h ∧ o = .Err .ConnectionDoesNotExist ∧ out' = out) ∧
      ∀ who : TcpName, who.row = place → NameHeld l (tcpNameId who) →
        match o with
        | .Ok (n, owes) => Made mem c (SizedRel mem laws c) l h (movedAt n now)
            (.ReceiveRead who (Slice.len out), Slice.new U8)
              (.Received n, out'.val.take n.val) s' ∧
            out'.val.drop n.val = out.val.drop n.val ∧
            (owes = false → n.val = 0 ∨ Tcp.waits_below mem s = ok false ∧ callTime now < U64.max / 2 →
              NoSooner (tcpTakes mem) s s') ∧
            ∀ cs, Reads c l cs → AnswerOk mem c l cs (fun _ => true) 0 (movedAt n now)
              (.ReceiveRead who (Slice.len out), Slice.new U8) (.Received n)
        | .Err why => Made mem c (SizedRel mem laws c) l h 0#u64 (.ReceiveRead who (Slice.len out), Slice.new U8)
              (.Refused why, []) s' ∧ out' = out ∧
            ∀ cs, Reads c l cs → AnswerOk mem c l cs (fun _ => true) 0 0#u64
              (.ReceiveRead who (Slice.len out), Slice.new U8) (.Refused why) := by
  obtain ⟨seat, back, read, select⟩ := laws.rows.1 s.rows place
  cases seat with
  | none =>
    refine ⟨_, _, _, read_recv_at_absent select (fun _ none_ => nomatch none_) out, rfl, rfl, fun _ => ⟨?_, rfl, rfl⟩,
      fun who at_ held => (given.not_held (by rw [at_]; exact read) held).elim⟩
    rw [laws.rows.2.2.2 _ _ _ select]
    exact given
  | some row =>
  have present := slotSome_of_read laws (counted_of_rel given.1.1) read
  have wrote : RowsHeld mem laws s (back (some row)) := .of_write select (.refl row)
  cases released : row.orphaned with
  | true =>
    refine ⟨_, _, _, read_recv_at_absent select (fun _ same => Option.some.inj same ▸ released) out, rfl, rfl,
      fun _ => ⟨given.of_rowsHeld wrote, rfl, rfl⟩, fun who at_ held => ?_⟩
    subst at_
    have owned := (given.owns present held).2
    rw [released] at owned
    cases owned
  | false =>
  have numbered {who : TcpName} (at_ : who.row = place) (held : NameHeld l (tcpNameId who)) :
      row.generation ≠ 0#u64 := by
    subst at_
    obtain ⟨i, found, there, is, positive, -⟩ := row_of_nameHeld given.1.1 held
    obtain rfl : (⟨i, found.generation⟩ : TcpName) = who := tcpNameId_inj is
    obtain rfl := Option.some.inj (Library.ok_inj (there.choose_spec.2.2.symm.trans present.choose_spec.2.2))
    exact positive
  -- A read that leaves the row as it was.
  have still {who : TcpName} (at_ : who.row = place) (held : NameHeld l (tcpNameId who)) {x : TcpHostAnswer × List U8}
      (ran : ReadInPlace laws row (Slice.len out) x row) :
      Made mem c (SizedRel mem laws c) l h 0#u64 (.ReceiveRead who (Slice.len out), Slice.new U8) x
          { s with rows := back (some row) } ∧
        ∀ cs, Reads c l cs → AnswerOk mem c l cs (fun _ => true) 0 0#u64
          (.ReceiveRead who (Slice.len out), Slice.new U8) x.1 := by
    subst at_
    have owned := given.owns present held
    have made := given.read_made 0#u64 select present owned ran (.refl row) (.same rfl rfl rfl)
    rw [effNow_zero] at made
    exact ⟨made, given.read_answers right 0#u64 present owned ran⟩
  have quiet := given.noSooner (wake_alike (tablesAlike_of_rowsHeld (laws := laws) wrote))
  by_cases some_ : row.recv_buffer.len > 0#usize
  · -- Octets are ready, so the name is held.
    have free (no : ∀ who : TcpName, who.row = place → ¬ NameHeld l (tcpNameId who)) : False := by
      have none_ := (closed_of_not_held given.1 present released (no ⟨place, row.generation⟩ rfl)).2.1
      rw [none_] at some_
      exact absurd some_ (by decide)
    by_cases room : out.length = 0
    · refine ⟨_, _, _, read_recv_at_no_room select released some_ room, rfl, rfl,
        fun no => (free no).elim, fun who at_ held => ?_⟩
      obtain ⟨made, answers⟩ := still at_ held (.nothing (numbered at_ held)
        (by rw [Slice.len_val, room, Nat.zero_min])
        (by unfold TcpEffect.receiveRefusal; exact ite_eq_left some_))
      exact ⟨made, rfl, fun _ _ => quiet, answers⟩
    · obtain ⟨_, rows⟩ := given.rows
      obtain ⟨wf, window, scale⟩ := receive_row rows present
      obtain ⟨count, row', written, ran, consumed, positive, least, size, rest, octets, same, deferred, owes⟩ :=
        read_taken laws s now select released some_ room wf window scale
      refine ⟨_, _, _, ran, rfl, size, fun no => (free no).elim, fun who at_ held => ?_⟩
      subst at_
      have owned := given.owns present held
      have fits : count.val ≤ (Slice.len out).val := by omega
      have read_ : ReadInPlace laws row (Slice.len out) (.Received count, written.val.take count.val) row' := by
        refine .given positive least consumed ?_
        have length := TcpLayerTopDataRecv.ringBytes_length (bufLaw laws) row.recv_buffer wf
        rw [List.take_take, Nat.min_eq_right fits, octets, least, ← length, ← List.take_eq_take_min]
      dsimp only
      rw [show movedAt count now = now from ite_eq_right (Nat.ne_of_gt positive)]
      refine ⟨given.read_made now select present owned read_ (HeldStill.of_consume consumed).1.toHeldAs
          (TcpRowKept.«fictionet_layer_tcp.user.Conn.consume» consumed), rest, fun no quiet => given.noSooner (wake_same (tablesAlike_of_taken laws select ?_) ?_),
        given.read_answers right now present owned read_⟩
      swap
      · obtain ⟨free, early⟩ := quiet.resolve_left (Nat.ne_of_gt positive)
        exact stepped_wake_fields free early
      have before := owes no
      exact ⟨no.trans before.symm, by rw [same], fun yes => (by rw [before] at yes; cases yes), by rw [same], deferred,
        by rw [same], (by rw [same]; rfl)⟩
  · have none_ : row.recv_buffer.len = 0#usize := UScalar.eq_of_val_eq (by
      have : ¬ 0 < row.recv_buffer.len.val := some_
      simpa using this)
    have refusal : TcpEffect.receiveRefusal row = TcpEffect.receiveEnd row := by
      unfold TcpEffect.receiveRefusal
      exact ite_eq_right some_
    have ran := read_recv_at_nothing (now := now) select released none_ out
    rcases readEnd_eq row with ⟨goes, tells⟩ | ⟨e, te, ends, told, tells⟩
    · rw [tells] at ran
      refine ⟨_, _, _, ran, rfl, rfl, fun no => ?_, fun who at_ held => ?_⟩
      · obtain ⟨closed, -⟩ := closed_of_not_held given.1 present released (no ⟨place, row.generation⟩ rfl)
        unfold TcpEffect.receiveEnd at goes
        rw [closed] at goes
        cases fin : row.incarnation.recv.fin <;> rw [fin] at goes <;> cases goes
      · obtain ⟨made, answers⟩ := still at_ held (.nothing (numbered at_ held)
          (by rw [none_]; exact (Nat.min_zero _).symm) (refusal.trans goes))
        exact ⟨made, rfl, fun _ _ => quiet, answers⟩
    · rw [tells] at ran
      refine ⟨_, _, _, ran, rfl, rfl, fun no => ⟨given.of_rowsHeld wrote, ?_, rfl⟩, fun who at_ held => ?_⟩
      · obtain ⟨closed, -, fin, ended⟩ :=
          closed_of_not_held given.1 present released (no ⟨place, row.generation⟩ rfl)
        unfold readEnd TcpEffect.receiveEnd at tells
        rw [fin, closed, ended] at tells
        cases tells
        rfl
      · obtain ⟨made, answers⟩ := still at_ held (.refused (numbered at_ held) (refusal.trans ends) told)
        exact ⟨made, rfl, answers⟩

end TcpLayerAcceptance
