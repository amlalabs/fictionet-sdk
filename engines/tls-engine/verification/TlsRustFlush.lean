import TlsRustControl

open Aeneas Aeneas.Std Result
open fictionet_engine_tls transport
open TlsRust.TransportProofs
open TableProofs (ok_of_spec)

namespace TlsRust.Flush

variable {S E : Type} {N : Usize}

private theorem cursor_take (rust : SendCursor E) (head : Effect E) (tail : List (Effect E))
    (held : CursorHolds rust (head :: tail)) :
    ∃ next, SendCursor.take rust = ok (head, next) ∧ CursorHolds next tail := by
  change rust.effects.val = _ at held
  have len := congrArg List.length held
  simp only [List.length_append, List.length_replicate, List.length_map, List.length_cons] at len
  have room : rust.next.val < rust.effects.length := by simp [alloc.vec.Vec.length, len]
  have index : rust.effects.val[rust.next.val]? = some (some head) := by
    rw [held, List.getElem?_append_right (by simp)]
    simp
  have read : alloc.vec.Vec.index_usize rust.effects rust.next = ok (some head) := by
    simp [alloc.vec.Vec.index_usize, index]
  obtain ⟨position, ran, advanced⟩ := ok_of_spec
    (Usize.add_spec (x := rust.next) (y := 1#usize) (by
      have := rust.effects.property
      simp only [UScalar.ofNatCore_val_eq]
      omega))
  let atNext : SendCursor E := ⟨rust.effects.set rust.next none, position⟩
  have updated : CursorHolds atNext tail := by
    change (rust.effects.set rust.next none).val = List.replicate position.val none ++ tail.map some
    rw [alloc.vec.Vec.set_val_eq, held]
    have atEnd : (List.replicate rust.next.val (none : Option (Effect E))).length ≤ rust.next.val := by simp
    rw [List.set_append_right rust.next.val none atEnd, advanced]
    simp only [UScalar.ofNatCore_val_eq, List.length_replicate, Nat.sub_self, List.map_cons, List.set_cons_zero]
    rw [List.replicate_succ', List.append_assoc]
    rfl
  have endCheck := cursor_empty (proto := fun _ : E => TlsEngine.Effect.closeWrite)
    (rust := atNext) (effects := tail.map (effect (fun _ => .closeWrite))) ⟨tail, updated, rfl⟩
  simp only [List.map_eq_nil_iff] at endCheck
  change SendCursor.is_empty ⟨rust.effects.set rust.next none, position⟩ = _ at endCheck
  by_cases empty : tail = []
  · refine ⟨⟨alloc.vec.Vec.new _, 0#usize⟩, ?_, by simp [empty, CursorHolds]⟩
    simp [SendCursor.take, alloc.vec.Vec.index_mut_usize, read, ran, endCheck,
      SendCursor.new, empty]
  · exact ⟨atNext, by simp [SendCursor.take, alloc.vec.Vec.index_mut_usize, read, ran,
      endCheck, empty, atNext], updated⟩

private theorem failed_agrees (held : ReadRep live rust.now_ms rust.read state) :
    Transport.failed rust = ok state.failed := by
  have status := held.2
  cases h : rust.read with
  | Open _ | Closed _ => simp [Transport.failed, h, (show state.failed = false from by
      rw [h] at status
      exact status.1)]
  | Failed =>
    rw [h] at status
    have failed : state.failed = true := congrArg TlsEngine.State.failed status
    simp [Transport.failed, h, failed]

/-- Endpoint after emitting one held effect. -/
def flushed (spec : TlsEngine.Endpoint) : TlsEngine.Endpoint :=
  ⟨{ spec.connection with outgoing := spec.connection.outgoing.drop 1 },
    spec.output ++ spec.connection.outgoing.take 1⟩

/-- A flush moves the oldest sealed effect exactly once. It refuses with
the original state precisely when no flush transition can append an effect. -/
theorem flush_step (w : TlsEngine.Codec) (k : TlsEngine.Crypto) (cfg : TlsEngine.Config)
    (live : S → TlsEngine.State → Prop) (proto : E → TlsEngine.Effect)
    (rust : Transport S E N) (spec : TlsEngine.Endpoint)
    (rep : Represents live proto cfg rust spec)
    (keep : ∀ s c effects, live s c → live s { c with outgoing := effects }) :
    (∃ next, Transport.flush rust = ok (true, next) ∧
      TlsEngine.Transition w k cfg spec (.input .flush) .silent (flushed spec) ∧
      Represents live proto cfg next (flushed spec)) ∨
    (Transport.flush rust = ok (false, rust) ∧
      ∀ target, ¬ TlsEngine.Transition w k cfg spec (.input .flush) .silent target) := by
  rcases spec with ⟨c, pending⟩
  have room := Control.output_room rep 1#usize
  obtain ⟨cap, slots, read, queue, held, view, cursor⟩ := rep
  change pending = _ at view
  have status := failed_agrees read
  have vacant := cursor_empty cursor
  by_cases enabled : c.failed = false ∧ c.outgoing ≠ [] ∧ pending.length < cfg.outputLimit
  · obtain ⟨active, nonempty, available⟩ := enabled
    obtain ⟨items, tailHeld, outgoing⟩ := cursor
    cases items with
    | nil => exact (nonempty outgoing).elim
    | cons head tail =>
      obtain ⟨nextCursor, take, suffix⟩ := cursor_take _ head tail tailHeld
      have fits : queue.length < N.val := by simpa [cap, view] using available
      obtain ⟨answer, nextQueue, push, pushed | full⟩ := QueueProofs.push_spec _ _ held head
      · obtain ⟨_, rfl, appended⟩ := pushed
        let target := { c with outgoing := tail.map (effect proto) }
        let next := { rust with outgoing := nextCursor, output := nextQueue }
        change c.outgoing = _ at outgoing
        have choice : flushed ⟨c, pending⟩ = ⟨target, pending ++ [effect proto head]⟩ := by
          simp [flushed, target, outgoing]
        have move : TlsEngine.Step w k cfg c .flush target [effect proto head] :=
          .flush c [effect proto head] (tail.map (effect proto)) active (by simp) outgoing
        rw [choice]
        refine Or.inl ⟨next, ?_, ?_,
          cap, slots, ?_, queue ++ [head], appended, by simp [view], tail, suffix, rfl⟩
        · have one : pending.length + 1 ≤ cfg.outputLimit := by omega
          simp [Transport.flush, status, active, vacant, nonempty, room, one, take, push, next]
        · simpa [TlsEngine.queueAfter, target, active] using
            (TlsEngine.Transition.input c target pending [_] .flush move
              (by simp [TlsEngine.queueAfter, target, active]; omega) :
              TlsEngine.Transition w k cfg ⟨c, pending⟩ (.input .flush) .silent _)
        · refine ⟨read.1, ?_⟩
          have prior := read.2
          cases h : rust.read with
          | Open _ | Closed _ =>
            simp only [h] at prior
            simpa only [next, h, target] using And.intro prior.1 (And.intro prior.2.1 (keep _ _ _ prior.2.2))
          | Failed =>
            simp only [h] at prior
            have dead : c.failed = true := congrArg TlsEngine.State.failed prior
            simp [active] at dead
      · omega
  · refine Or.inr ⟨?_, ?_⟩
    · by_cases active : c.failed = false
      · by_cases empty : c.outgoing = []
        · simp [Transport.flush, status, active, vacant, empty]
        · have full : ¬ pending.length + 1 ≤ cfg.outputLimit := fun fit => enabled ⟨active, empty, by omega⟩
          simp [Transport.flush, status, active, vacant, empty, room, full]
      · simp [Transport.flush, status, Bool.eq_true_of_ne_false active]
    · intro target transition
      cases transition with
      | input _ _ _ _ _ move fit =>
        cases move with
        | flush now later active nonempty ordered =>
          apply enabled
          refine ⟨active, by simp [ordered, nonempty], ?_⟩
          have positive := List.length_pos_iff.mpr nonempty
          simp [TlsEngine.queueAfter, active] at fit
          omega

end TlsRust.Flush

namespace TlsRust.Flush.Witness

open TlsEngine.HandshakeExample (afterHello clientHello codec config crypto)

private abbrev Machine := Transport Unit Tls.Bytes 16#usize

private def live (_ : Unit) (c : TlsEngine.State) : Prop := c.nowMs = 0

private def first : Tls.Bytes :=
  codec.recordBytes ⟨22, 0x0301, (codec.encode (.clientHello clientHello)).take 4⟩

private def second : Tls.Bytes :=
  codec.recordBytes ⟨22, 0x0301, (codec.encode (.clientHello clientHello)).drop 4⟩

private def staged : TlsEngine.State :=
  { afterHello with outgoing := [.wire first, .wire second] }

private theorem move_one (rust : Machine) (c : TlsEngine.State) (front : Tls.Bytes)
    (tail : List TlsEngine.Effect) (pending : c.outgoing = .wire front :: tail)
    (active : c.failed = false) (rep : Represents live .wire config rust ⟨c, []⟩) :
    ∃ next drained event,
      Transport.flush rust = ok (true, next) ∧
      TlsEngine.Transition codec crypto config ⟨c, []⟩ (.input .flush) .silent
        ⟨{ c with outgoing := tail }, [.wire front]⟩ ∧
      Transport.Insts.Fictionet_coreSourceEffect.next next = ok (some event, drained) ∧
      effect TlsEngine.Effect.wire event = .wire front ∧
      Represents live .wire config drained ⟨{ c with outgoing := tail }, []⟩ := by
  let after := { c with outgoing := tail }
  have choice : flushed ⟨c, []⟩ = ⟨after, [.wire front]⟩ := by simp [flushed, after, pending]
  have valid : TlsEngine.Transition codec crypto config ⟨c, []⟩ (.input .flush) .silent
      ⟨after, [.wire front]⟩ := by
    have one := TlsEngine.Step.flush (w := codec) (k := crypto) (cfg := config)
      c [.wire front] tail active (by simp) pending
    simpa [active, after] using TlsEngine.Transition.input c after [] [.wire front] .flush one (by
      simp [active, after, config])
  rcases flush_step codec crypto config live .wire rust ⟨c, []⟩ rep (fun _ _ _ time => time) with
    ⟨next, ran, step, related⟩ | ⟨_, refused⟩
  · rw [choice] at step related
    obtain ⟨observed, drained, result, popped, observedStep, final⟩ :=
      drain_step live .wire codec crypto config next _ related
    have exactDrain {obs : TlsEngine.Observation} {target : TlsEngine.Endpoint}
        (step : TlsEngine.Transition codec crypto config ⟨after, [.wire front]⟩ .drain obs target) :
        obs = .output (some (.wire front)) ∧ target = ⟨after, []⟩ := by
      cases step
      exact ⟨rfl, rfl⟩
    have identifies := exactDrain observedStep
    cases observed with
    | none => cases identifies.1
    | some event =>
      exact ⟨next, drained, event, ran, step, popped,
        Option.some.inj (TlsEngine.Observation.output.inj identifies.1),
        identifies.2 ▸ final⟩
  · exact (refused _ valid).elim

/-- Move two held ClientHello record effects through the translated FIFO.
Each flush and drain observes the correct wire prefix, and a final flush
refuses when the cursor is exhausted. The fixture starts after staging. -/
theorem flush_drain_witness :
    ∃ (start next mid last exhausted : Machine) (left right : Effect Tls.Bytes),
      Transport.flush start = ok (true, next) ∧
      Transport.Insts.Fictionet_coreSourceEffect.next next = ok (some left, mid) ∧
      effect TlsEngine.Effect.wire left = .wire first ∧
      Transport.flush mid = ok (true, last) ∧
      Transport.Insts.Fictionet_coreSourceEffect.next last = ok (some right, exhausted) ∧
      effect TlsEngine.Effect.wire right = .wire second ∧
      Transport.flush exhausted = ok (false, exhausted) := by
  obtain ⟨queue, _, empty⟩ := QueueProofs.new_spec (Effect Tls.Bytes) 16#usize
  let rows : List (Option (Effect Tls.Bytes)) := [some (.Protocol first), some (.Protocol second)]
  let start : Machine := ⟨.Open (), 0#u64, queue, ⟨alloc.vec.Vec.from rows (by simp [rows]; scalar_tac), 0#usize⟩⟩
  have rep : Represents live .wire config start ⟨staged, []⟩ :=
    ⟨rfl, by decide, ⟨rfl, rfl, rfl, rfl⟩, [], empty, rfl, [.Protocol first, .Protocol second], rfl, rfl⟩
  obtain ⟨next, mid, left, ran, _, popped, seen, suffix⟩ :=
    move_one start staged first [.wire second] rfl rfl rep
  obtain ⟨last, finished, right, ran', _, popped', seen', exhausted⟩ :=
    move_one mid { staged with outgoing := [.wire second] } second [] rfl rfl suffix
  let c := { staged with outgoing := [] }
  have rejected : Transport.flush finished = ok (false, finished) := by
    rcases flush_step codec crypto config live .wire finished ⟨c, []⟩ exhausted
        (fun _ _ _ time => time) with ⟨_, _, step, _⟩ | ⟨no, _⟩
    · cases step with
      | input _ _ _ _ _ move _ => cases move with
        | flush _ _ _ nonempty order =>
          have noneNow := (List.append_eq_nil_iff.mp order.symm).1
          exact (nonempty noneNow).elim
    · exact no
  exact ⟨start, next, mid, last, finished, left, right, ran, popped, seen, ran', popped', seen', rejected⟩

end TlsRust.Flush.Witness

#print axioms TlsRust.Flush.flush_step
#print axioms TlsRust.Flush.Witness.flush_drain_witness
