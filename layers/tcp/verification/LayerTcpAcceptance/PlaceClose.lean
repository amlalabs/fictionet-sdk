import LayerTcpAcceptance.NameHeldRow
import LayerTcpAcceptance.PlaceRoom
import TcpLayer.Effect.Stream.CloseAt
import TcpLayer.Effect.Tcp.CallLesson
import TcpLayer.Lemmas.Close.Spec.AbortAtSpec
import TcpLayer.Top.Answers.Host
import TcpLayer.Top.Answers.InPlace
import TcpLayer.Top.Calls.RefusedCall

/-! # CLOSE and ABORT by place are calls on the name the place holds

A place without a row holds no name, and the call on any name of it is refused; a row's name is that of
its generation. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop TcpLayerNoHangs TcpLayerTopFrameSendHeld TcpLayerAnswers
open TcpLayerStepClock (stepped effNow stepped_eq)
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-! ## The name of a place -/

theorem SizedRel.nameOf_row (given : SizedRel mem laws c s l h) {place : Usize} {row : conn.Conn Bf Rn}
    (present : SlotSome mem s place row) : NameOf l place ⟨place, row.generation⟩ := by
  refine ⟨rfl, fun other at_ held => ?_⟩
  obtain ⟨i, found, there, named, -⟩ := row_of_nameHeld given.1.1 held
  obtain rfl := tcpNameId_inj named
  obtain rfl : i = place := at_
  obtain rfl := Option.some.inj (Library.ok_inj (there.choose_spec.2.2.symm.trans present.choose_spec.2.2))
  rfl

theorem SizedRel.not_held (given : SizedRel mem laws c s l h) {who : TcpName}
    (empty : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows who.row = ok none) :
    ¬ NameHeld l (tcpNameId who) := fun held => by
  obtain ⟨i, found, there, named, -⟩ := row_of_nameHeld given.1.1 held
  obtain rfl := tcpNameId_inj named
  cases Library.ok_inj (there.choose_spec.2.2.symm.trans empty)

/-! ## A call on a name, by the host -/

/-- An answer to a call on a name does not depend on which places are filled. -/
theorem answerOk_named {cs : Nat → List (Inc Msg)} {filled filled' : Usize → Bool} {ring ring' : Nat} {now : U64}
    {q : HostQ} {who : TcpName} {answer : TcpHostAnswer} (named : calledName q.1 = some who)
    (right : AnswerOk mem c l cs filled ring now q answer) : AnswerOk mem c l cs filled' ring' now q answer := by
  obtain ⟨call, _⟩ := q
  cases call <;> first | exact right | contradiction

/-- The host's own call on a name, neither SEND nor RECEIVE. -/
theorem SizedRel.host_call (given : SizedRel mem laws c s l h) (right : Answered mem (inPlaceCall mem) c s l)
    (now : U64) {call : TcpHostCall} {who : TcpName} (named : calledName call = some who)
    (plain : inPlaceCall mem s now (call, Slice.new U8) = (do
      let (answer, next) ← Tcp.host_call mem s now call
      ok ((answer, []), next))) :
    ∃ answer s', Tcp.host_call mem s now call = ok (answer, s') ∧
      Made c (SizedRel mem laws c) l h now (call, Slice.new U8) (answer, []) s' ∧
      ∀ cs, Reads c l cs → AnswerOk mem c l cs (fun _ => true) 0 now (call, Slice.new U8) answer := by
  have admits : tcpAdmits c.deviceMtu.val (call, Slice.new U8) := by
    cases call <;> trivial
  obtain ⟨x, s', es, run, rel, at_, onTime⟩ := (sized_meets laws c).call now (.inl (call, Slice.new U8)) admits given
  dsimp only [tcpHostApiWithSettleOn] at run
  obtain ⟨⟨a, _⟩, asked, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  have asked' := asked
  rw [plain] at asked
  obtain ⟨⟨answer, _⟩, host, same⟩ := Library.bind_ok_inv asked
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj same
  refine ⟨answer, _, host, ⟨es, rel, at_, onTime⟩, fun cs reads => ?_⟩
  have seated := fun slot => laws.rows.1 s.rows slot
  choose row _ read _ using seated
  obtain ⟨_, _, owed, -⟩ := laws.owed s.owed
  exact answerOk_named named (right now call _ answer [] _ admits asked' (fun slot => (row slot).isSome) _
    (fun slot => ⟨row slot, read slot, rfl⟩) owed cs reads)

/-- A call that is refused before any row is written: the clock steps, and the free send room may hold other
octets. -/
theorem SizedRel.refused_call (given : SizedRel mem laws c s l h) (now : U64) {rows : Rw}
    (wrote : RowsHeld mem laws (stepped s now) rows) {q : HostQ} {who : Nat} {asked : UserAsk}
    (asks : ∀ us, tcpReading.above us (.call q) = .call who asked) (other : asked ≠ .receive)
    (unread : ∀ nm count, q.1 ≠ .ReceiveRead nm count) :
    Made c (SizedRel mem laws c) l h now q (.Refused .ConnectionDoesNotExist, [])
      { stepped s now with rows := rows } := by
  have rowsSame : (stepped s now).rows = s.rows := by rw [stepped_eq]
  obtain ⟨es, rel, at_, onTime⟩ := TcpRel.of_refused given.1.1 now asks other unread
    (err := .ConnectionDoesNotExist) (why := .connectionDoesNotExist) trivial []
  have holders := (RowsKept.of_rows (mem := mem) rowsSame).holders.trans (RowsKept.of_rowsHeld wrote).holders
  obtain ⟨start, made, kept⟩ := given.2
  refine ⟨es, ⟨given.1.of_answered (OpenResolutionRelWithSettle.of_rowsHeld rel wrote)
    (given.1.2.unheld.of_holders holders) holders.seats (given.1.2.listens.of_holders holders)
      (fun _ _ is => nomatch is) fun _ _ _ => rfl, start, made, ?_⟩, ?_, ?_⟩
  · exact (kept.of_frame (s' := stepped s now) (by rw [rowsSame]) (by rw [stepped_eq]) (by rw [rowsSame])).of_frame
      wrote.count rfl (placeTicks_of_rowsHeld laws wrote)
  · dsimp only [formOf]
    rw [settleForm_clock]
    exact at_
  · dsimp only [formOf]
    rw [settleForm_clock]
    exact onTime

/-! ## The call by place -/

/-- What CLOSE and ABORT share. `byPlace` is the call by place and `said` its answer as the host's. The call
leaves the lesson `Tcp::learned` tells. -/
theorem SizedRel.place_call {O : Type} (given : SizedRel mem laws c s l h)
    (right : Answered mem (inPlaceCall mem) c s l) (now : U64) (place : Usize)
    {byPlace : Result (O × Tcp M Bf Rn Rw Ow)} (said : O → TcpHostAnswer) {call : TcpName → TcpHostCall}
    {asked : UserAsk} (named : ∀ who, calledName (call who) = some who)
    (plain : ∀ who, inPlaceCall mem s now (call who, Slice.new U8) = (do
      let (answer, next) ← Tcp.host_call mem s now (call who)
      ok ((answer, []), next)))
    (asks : ∀ who us, tcpReading.above us (.call (call who, Slice.new U8)) = .call (tcpNameId who) asked)
    (other : asked ≠ .receive) (unread : ∀ who nm count, call who ≠ .ReceiveRead nm count)
    (vacant : ∀ {back} generation, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
        (stepped s now).rows place = ok (none, back) →
      Tcp.host_call mem s now (call ⟨place, generation⟩) = (do let (o, next) ← byPlace; ok (said o, next)))
    (seated : ∀ {row back}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
        (stepped s now).rows place = ok (some row, back) →
      (row.incarnation.state = .Closed → row.orphaned = true) →
      Tcp.host_call mem s now (call ⟨place, row.generation⟩) = (do let (o, next) ← byPlace; ok (said o, next)))
    (closed : ∀ {row back}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
        (stepped s now).rows place = ok (some row, back) → row.incarnation.state = .Closed →
      ∃ o, byPlace = ok (o, { stepped s now with rows := back (some row) }) ∧
        said o = .Refused .ConnectionDoesNotExist)
    (gone : ∀ {row answer next}, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (stepped s now).rows
        place = ok (some row) → row.incarnation.state = .Closed → row.orphaned = false → row.send.fin = .None →
      inPlaceCall mem s now (call ⟨place, row.generation⟩, Slice.new U8) = ok ((answer, []), next) →
      answer = .Refused .ConnectionDoesNotExist) :
    ∃ o s' who, byPlace = ok (o, s') ∧ s'.too_big = s.too_big ∧ NameOf l place who ∧
      Made c (SizedRel mem laws c) l h now (call who, Slice.new U8) (said o, []) s' ∧
      ∀ cs, Reads c l cs → AnswerOk mem c l cs (fun _ => true) 0 now (call who, Slice.new U8) (said o) := by
  have rowsSame : (stepped s now).rows = s.rows := by rw [stepped_eq]
  obtain ⟨seat, back, read, select⟩ := laws.rows.1 s.rows place
  rw [← rowsSame] at select
  -- The host's call with the answer and state of the call by place.
  have through : ∀ who : TcpName, NameOf l place who →
      Tcp.host_call mem s now (call who) = (do let (o, next) ← byPlace; ok (said o, next)) →
      ∃ o s' who, byPlace = ok (o, s') ∧ s'.too_big = s.too_big ∧ NameOf l place who ∧
        Made c (SizedRel mem laws c) l h now (call who, Slice.new U8) (said o, []) s' ∧
        ∀ cs, Reads c l cs → AnswerOk mem c l cs (fun _ => true) 0 now (call who, Slice.new U8) (said o) := by
    intro who isName same
    obtain ⟨_, _, host, made, answers⟩ := given.host_call right now (named who) (plain who)
    have kept := TcpEffect.PathLesson.host_call_keeps_lesson mem host
    rw [same] at host
    obtain ⟨⟨o, next⟩, ran, host⟩ := Library.bind_ok_inv host
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj host
    exact ⟨o, _, who, ran, kept, isName, made, answers⟩
  cases seat with
  | none =>
    refine through ⟨place, 0#u64⟩ ⟨rfl, fun other at_ held => ?_⟩ (vacant _ select)
    exact (given.not_held (by rw [at_]; exact read) held).elim
  | some row =>
    have present := slotSome_of_read laws (counted_of_rel given.1.1) read
    by_cases held : row.incarnation.state = .Closed → row.orphaned = true
    · exact through _ (given.nameOf_row present) (seated select held)
    obtain ⟨isClosed, owned⟩ := Classical.not_imp.mp held
    obtain ⟨o, ran, refused⟩ := closed select isClosed
    obtain ⟨_, rows⟩ := given.rows
    obtain ⟨answer, _, host, -, answers⟩ :=
      given.host_call right now (named ⟨place, row.generation⟩) (plain ⟨place, row.generation⟩)
    obtain rfl := gone (answer := answer) (by rw [rowsSame]; exact read) isClosed (Bool.eq_false_of_not_eq_true owned)
      (rows.closed_fin_none place row present isClosed) (by rw [plain, host, bind_ok]; rfl)
    refine ⟨o, _, ⟨place, row.generation⟩, ran, by rw [stepped_eq], given.nameOf_row present, ?_, fun cs reads => ?_⟩
    · rw [refused]
      exact given.refused_call now (.of_write select (.refl row)) (asks _) other (unread _)
    · rw [refused]
      exact answers cs reads

/-- The clause of `PlaceCallsOk` for CLOSE. -/
theorem SizedRel.closeAt (given : SizedRel mem laws c s l h) (right : Answered mem (inPlaceCall mem) c s l)
    (now : U64) (place : Usize) :
    ∃ o s' who, stream.Tcp.close_at mem s now place = ok (o, s') ∧ s'.too_big = s.too_big ∧ NameOf l place who ∧
      Made c (SizedRel mem laws c) l h now (.Close who, Slice.new U8) (TcpEffect.closeSaid o, []) s' ∧
      ∀ cs, Reads c l cs →
        AnswerOk mem c l cs (fun _ => true) 0 now (.Close who, Slice.new U8) (TcpEffect.closeSaid o) :=
  given.place_call right now place TcpEffect.closeSaid (call := .Close) (asked := .close) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) nofun nofun
    (TcpEffect.close_at_vacant mem s now place) (TcpEffect.close_at_seated mem s now place)
    (fun select closed => ⟨_, TcpEffect.close_at_closed mem s now place select closed, rfl⟩)
    fun read closed owned fin run =>
      (close_answer laws.rows read (in_place_call run)).2.2.1 ⟨rfl, owned⟩ fin closed

/-- The clause of `PlaceCallsOk` for ABORT. -/
theorem SizedRel.abortAt (given : SizedRel mem laws c s l h) (right : Answered mem (inPlaceCall mem) c s l)
    (now : U64) (place : Usize) :
    ∃ o s' who, stream.Tcp.abort_at mem s now place = ok (o, s') ∧ s'.too_big = s.too_big ∧ NameOf l place who ∧
      Made c (SizedRel mem laws c) l h now (.Abort who, Slice.new U8) (TcpEffect.abortSaid o, []) s' ∧
      ∀ cs, Reads c l cs →
        AnswerOk mem c l cs (fun _ => true) 0 now (.Abort who, Slice.new U8) (TcpEffect.abortSaid o) :=
  given.place_call right now place TcpEffect.abortSaid (call := .Abort) (asked := .abort) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) nofun nofun
    (TcpEffect.abort_at_vacant mem s now place) (TcpEffect.abort_at_seated mem s now place)
    (fun select closed => ⟨_, TcpEffect.abort_at_closed mem s now place select closed, rfl⟩)
    fun read closed _ _ run => (abort_answer laws.rows read (in_place_call run)).1 fun live => live.1 closed

end TcpLayerAcceptance
