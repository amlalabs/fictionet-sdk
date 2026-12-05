import FictionetEngineDns

/-! # `responder::read::read`, the one place proofs read it

`read q` reads the query `q` with the DNS message reader, one turn at a time:
each turn runs the reader on the rest of the query (`run`), polls it for an
event (`next`) and keeps what the responder needs of it (`take`); when the
reader has no event the turn ends it (`end`). The loop stops after the last
event, a failure, or `len q + 2` turns. The query is whole when the reader
ended cleanly, took every octet and gave an event. `Reads` is that walk,
`Step` one turn of it; `read_effect` is the only proof that reads the loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DnsEffect.Responder.Read

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]
private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all
private theorem add_iff (a b r : Std.Usize) : a + b = ok r ↔ r.val = a.val + b.val := by
  constructor
  · intro e
    have h := UScalar.add_equiv a b
    rw [e] at h
    simp at h
    exact h.2.1
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

/-- The loop's state between turns. -/
structure ReadState where
  reader : fictionet_proto_dns.dns_message.ReadMessage
  query : responder.read.Query
  pos : Std.Usize
  events : Std.Usize
  ended : responder.read.Turn

/-- The state as the loop answers it. -/
def ReadState.tuple (s : ReadState) :
    fictionet_proto_dns.dns_message.ReadMessage × responder.read.Query × Std.Usize × Std.Usize ×
      responder.read.Turn :=
  (s.reader, s.query, s.pos, s.events, s.ended)

/-- The state the loop starts in. -/
def begin (reader : fictionet_proto_dns.dns_message.ReadMessage) (query : responder.read.Query) :
    ReadState :=
  { reader, query, pos := 0#usize, events := 0#usize, ended := .More }

/-- How a turn the reader ended leaves the loop: `Last` when it ended cleanly. -/
def endTurn {α β : Type} : core.result.Result α β → responder.read.Turn
  | .Ok _ => .Last
  | .Err _ => .Failed

/-- How a turn with an event leaves the loop. -/
def fedTurn {T : Type} : fictionet_codec.parse.Fed T → responder.read.Turn
  | .More _ => .More
  | .Last _ => .Last

/-- The event a turn got. -/
def fedEvent {T : Type} : fictionet_codec.parse.Fed T → T
  | .More e => e
  | .Last e => e

/-- Whether the loop stopped after the reader's last event. -/
def lastTurn : responder.read.Turn → Bool
  | .More => false
  | .Last => true
  | .Failed => false

/-- The feeding every turn does: the reader runs on the query from `pos`, the
position moves on by what it took, and the reader is polled. -/
inductive Fed (q : Slice Std.U8) (st : ReadState) :
    fictionet_proto_dns.dns_message.ReadMessage → Std.Usize →
      Option (core.result.Result (fictionet_codec.parse.Fed fictionet_proto_dns.dns_message.Event)
        fictionet_proto_dns.dns_message.Error) → Prop
  | run {n : Std.Usize} {reader1 reader2 : fictionet_proto_dns.dns_message.ReadMessage}
      {o : Option (core.result.Result (fictionet_codec.parse.Fed fictionet_proto_dns.dns_message.Event)
        fictionet_proto_dns.dns_message.Error)}
      (ran : fictionet_proto_dns.dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
        st.reader (Slice.drop q st.pos) = ok (n, reader1))
      (polled :
        fictionet_proto_dns.dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next
          reader1 = ok (o, reader2)) :
      Fed q st reader2 (core.num.Usize.saturating_add st.pos n) o

/-- One turn of the loop. -/
inductive Step (q : Slice Std.U8) (st : ReadState) : ReadState → Prop
  /-- No event: the reader is ended. -/
  | ended {reader2 reader4 : fictionet_proto_dns.dns_message.ReadMessage} {pos1 : Std.Usize}
      {r : core.result.Result Unit fictionet_proto_dns.dns_message.Error}
      (fed : Fed q st reader2 pos1 none)
      (closed : fictionet_proto_dns.dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end
        reader2 = ok (r, reader4)) :
      Step q st { st with reader := reader4, pos := pos1, ended := endTurn r }
  /-- An event: `take` keeps what it needs of it. -/
  | event {reader2 : fictionet_proto_dns.dns_message.ReadMessage} {pos1 events2 : Std.Usize}
      {f : fictionet_codec.parse.Fed fictionet_proto_dns.dns_message.Event}
      {query2 : responder.read.Query}
      (fed : Fed q st reader2 pos1 (some (.Ok f)))
      (took : responder.read.take st.query (fedEvent f) = ok query2)
      (counted : events2.val = st.events.val + 1) :
      Step q st
        { st with
          reader := reader2, query := query2, pos := pos1, events := events2, ended := fedTurn f }
  /-- A reader error. -/
  | failed {reader2 : fictionet_proto_dns.dns_message.ReadMessage} {pos1 : Std.Usize}
      {err : fictionet_proto_dns.dns_message.Error} (fed : Fed q st reader2 pos1 (some (.Err err))) :
      Step q st { st with reader := reader2, pos := pos1, ended := .Failed }

/-- The walk of the loop from `st` at turn `turn` of `turns` to `fin`. -/
inductive Reads (q : Slice Std.U8) (turns : Std.Usize) : ReadState → Std.Usize → ReadState → Prop
  /-- Out of turns, or the reader is done: the loop stops. -/
  | stop {st : ReadState} {turn : Std.Usize}
      (done : turns.val ≤ turn.val ∨ st.ended ≠ .More) : Reads q turns st turn st
  /-- One more turn. -/
  | step {st st' fin : ReadState} {turn turn1 : Std.Usize} (go : turn.val < turns.val)
      (more : st.ended = .More) (one : Step q st st') (next : turn1.val = turn.val + 1)
      (rest : Reads q turns st' turn1 fin) : Reads q turns st turn fin

private theorem tuple_inj {s t : ReadState} (h : s.tuple = t.tuple) : s = t := by
  cases s; cases t
  simp only [ReadState.tuple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h4, h5⟩ := h4
  subst h1 h2 h3 h4 h5
  rfl

private theorem rest_eq (q : Slice Std.U8) (pos : Std.Usize) :
    (if pos ≤ Slice.len q then
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) q
          { start := pos }
      else
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) q
          { start := Slice.len q }) = ok (Slice.drop q pos) := by
  by_cases h : pos ≤ Slice.len q
  · have hv : pos.val ≤ q.length := by scalar_tac
    simp [h, core.slice.index.SliceIndexRangeFromUsizeSlice.index, hv]
  · have hv : ¬ pos.val ≤ q.length := by scalar_tac
    simp only [h, ↓reduceIte, Slice.index_SliceIndexRangeFromUsizeSliceInst,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    have hl : (Slice.len q).val ≤ q.length := by simp
    simp only [hl, ↓reduceIte]
    congr 1
    apply Slice.ext
    simp only [Slice.getElem!_val_drop]
    have hlen : q.val.length < pos.val := by simp [Slice.length] at hv; omega
    have hl2 : q.val.length ≤ (Slice.len q).val := by simp
    rw [List.drop_eq_nil_of_le hl2, List.drop_eq_nil_of_le (Nat.le_of_lt hlen)]

private theorem loop_iff (q : Slice Std.U8) (turns : Std.Usize) :
    ∀ (n : Nat) (st : ReadState) (turn : Std.Usize), turns.val - turn.val = n →
      ∀ fin : ReadState,
        responder.read.read_loop q st.reader st.query st.pos st.events st.ended turns turn =
          ok fin.tuple ↔ Reads q turns st turn fin := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro st turn hn fin
  unfold responder.read.read_loop
  by_cases hgo : turn < turns
  · have go : turn.val < turns.val := by scalar_tac
    simp only [hgo, ↓reduceIte]
    cases st with
    | mk reader query pos events ended =>
    cases ended with
    | Last =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro e
        have := tuple_inj (s := { reader, query, pos, events, ended := .Last }) (t := fin)
          (Eq.mp ok.injEq e)
        subst this
        exact .stop (Or.inr (fun h => nomatch h))
      · intro w
        cases w with
        | stop _ => rfl
        | step _ more => exact nomatch more
    | Failed =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro e
        have := tuple_inj (s := { reader, query, pos, events, ended := .Failed }) (t := fin)
          (Eq.mp ok.injEq e)
        subst this
        exact .stop (Or.inr (fun h => nomatch h))
      · intro w
        cases w with
        | stop _ => rfl
        | step _ more => exact nomatch more
    | More =>
      simp only [bind_ok, ↓reduceIte]
      rw [rest_eq q pos, bind_ok]
      constructor
      · intro e
        obtain ⟨⟨n', reader1⟩, hran, e⟩ := bind_eq_ok.mp e
        obtain ⟨pos1, hpos1, e⟩ := bind_eq_ok.mp e
        have hp1 : pos1 = core.num.Usize.saturating_add pos n' := by
          simp only [lift, ok.injEq] at hpos1; exact hpos1.symm
        subst hp1
        obtain ⟨⟨o, reader2⟩, hpoll, e⟩ := bind_eq_ok.mp e
        obtain ⟨⟨reader3, ⟨query1, ⟨events1, ended1⟩⟩⟩, hcase, e⟩ := bind_eq_ok.mp e
        obtain ⟨turn1, hturn, e⟩ := bind_eq_ok.mp e
        have fed : Fed q { reader, query, pos, events, ended := .More } reader2
            (core.num.Usize.saturating_add pos n') o := .run hran hpoll
        have vt : turn1.val = turn.val + 1 := by
          have := (add_iff _ _ _).mp hturn; simpa using this
        let st' : ReadState :=
          { reader := reader3, query := query1, pos := core.num.Usize.saturating_add pos n',
            events := events1, ended := ended1 }
        have hrest := (ih (turns.val - turn1.val) (by omega) st' turn1 rfl fin).mp e
        have step : Step q { reader, query, pos, events, ended := .More } st' := by
          cases o with
          | none =>
            obtain ⟨⟨r, reader4⟩, hend, hcase⟩ := bind_eq_ok.mp hcase
            obtain ⟨t, ht, hcase⟩ := bind_eq_ok.mp hcase
            have htt : t = endTurn r := by
              cases r <;> simp only [endTurn, ok.injEq] at ht ⊢ <;> exact ht.symm
            simp only [ok.injEq, Prod.mk.injEq] at hcase
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hcase
            subst htt
            exact .ended fed hend
          | some res =>
            cases res with
            | Ok f =>
              obtain ⟨⟨q1, ⟨i1, t⟩⟩, hf, hcase⟩ := bind_eq_ok.mp hcase
              have hc := Eq.mp ok.injEq hcase
              simp only [Prod.mk.injEq] at hc
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
              cases f with
              | More ev =>
                obtain ⟨query2, htake, hf⟩ := bind_eq_ok.mp hf
                obtain ⟨events2, hev, hf⟩ := bind_eq_ok.mp hf
                simp only [ok.injEq, Prod.mk.injEq] at hf
                obtain ⟨rfl, rfl, rfl⟩ := hf
                exact .event fed htake (by have := (add_iff _ _ _).mp hev; simpa using this)
              | Last ev =>
                obtain ⟨query2, htake, hf⟩ := bind_eq_ok.mp hf
                obtain ⟨events2, hev, hf⟩ := bind_eq_ok.mp hf
                simp only [ok.injEq, Prod.mk.injEq] at hf
                obtain ⟨rfl, rfl, rfl⟩ := hf
                exact .event fed htake (by have := (add_iff _ _ _).mp hev; simpa using this)
            | Err err =>
              simp only [ok.injEq, Prod.mk.injEq] at hcase
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hcase
              exact .failed fed
        exact .step go rfl step vt hrest
      · intro w
        cases w with
        | stop done =>
          exfalso
          rcases done with h | h
          · omega
          · exact h rfl
        | @step _ st' _ _ turn1 _ more one next rest =>
          have hturn : turn + 1#usize = ok turn1 := (add_iff _ _ _).mpr (by rw [next]; rfl)
          have hrest := (ih (turns.val - turn1.val) (by omega) st' turn1 rfl fin).mpr rest
          cases one with
          | @ended reader2 reader4 pos1 r fed closed =>
            cases fed with
            | @run n reader1 _ _ ran polled =>
            refine bind_eq_ok.mpr ⟨(n, reader1), ran, ?_⟩
            refine bind_eq_ok.mpr ⟨_, rfl, ?_⟩
            refine bind_eq_ok.mpr ⟨(none, reader2), polled, ?_⟩
            refine bind_eq_ok.mpr ⟨(reader4, query, events, endTurn r), ?_, ?_⟩
            · refine bind_eq_ok.mpr ⟨(r, reader4), closed, ?_⟩
              refine bind_eq_ok.mpr ⟨endTurn r, ?_, rfl⟩
              cases r <;> rfl
            refine bind_eq_ok.mpr ⟨turn1, hturn, ?_⟩
            exact hrest
          | @event reader2 pos1 events2 f query2 fed took counted =>
            cases fed with
            | @run n reader1 _ _ ran polled =>
            have hev : events + 1#usize = ok events2 := (add_iff _ _ _).mpr (by rw [counted]; rfl)
            refine bind_eq_ok.mpr ⟨(n, reader1), ran, ?_⟩
            refine bind_eq_ok.mpr ⟨_, rfl, ?_⟩
            refine bind_eq_ok.mpr ⟨(some (.Ok f), reader2), polled, ?_⟩
            refine bind_eq_ok.mpr ⟨(reader2, query2, events2, fedTurn f), ?_, ?_⟩
            · refine bind_eq_ok.mpr ⟨(query2, events2, fedTurn f), ?_, rfl⟩
              cases f with
              | More ev =>
                refine bind_eq_ok.mpr ⟨query2, took, ?_⟩
                exact bind_eq_ok.mpr ⟨events2, hev, rfl⟩
              | Last ev =>
                refine bind_eq_ok.mpr ⟨query2, took, ?_⟩
                exact bind_eq_ok.mpr ⟨events2, hev, rfl⟩
            refine bind_eq_ok.mpr ⟨turn1, hturn, ?_⟩
            exact hrest
          | @failed reader2 pos1 err fed =>
            cases fed with
            | @run n reader1 _ _ ran polled =>
            refine bind_eq_ok.mpr ⟨(n, reader1), ran, ?_⟩
            refine bind_eq_ok.mpr ⟨_, rfl, ?_⟩
            refine bind_eq_ok.mpr ⟨(some (.Err err), reader2), polled, ?_⟩
            refine bind_eq_ok.mpr ⟨(reader2, query, events, .Failed), rfl, ?_⟩
            refine bind_eq_ok.mpr ⟨turn1, hturn, ?_⟩
            exact hrest
  · have done : turns.val ≤ turn.val := by scalar_tac
    simp only [hgo, ↓reduceIte, ok.injEq]
    constructor
    · intro e
      have := tuple_inj (s := st) (t := fin) e
      subst this
      exact .stop (Or.inl done)
    · intro w
      cases w with
      | stop _ => rfl
      | step go => omega

/-- What `read` answers: the reader made, the query started, the walk of
`len q + 2` turns, and the query it kept, whole when the reader ended
cleanly after taking every octet and giving an event. -/
inductive Reading (q : Slice Std.U8) (Q : responder.read.Query) : Prop
  | run {reader : fictionet_proto_dns.dns_message.ReadMessage} {query : responder.read.Query}
      {turns : Std.Usize} {fin : ReadState} {optSeen : Bool}
      (parser : fictionet_proto_dns.dns_message.Message.parser = ok reader)
      (started : responder.read.start q = ok query) (count : turns.val = q.length + 2)
      (walk : Reads q turns (begin reader query) 0#usize fin)
      (opt : fictionet_proto_dns.dns_message.ReadMessage.opt_present fin.reader = ok optSeen)
      (result : Q = { fin.query with
        whole := lastTurn fin.ended && decide (fin.pos = Slice.len q) && decide (fin.events > 0#usize),
        opt_present := optSeen })

/-- The effect lemma of `read::read`. -/
theorem read_effect (q : Slice Std.U8) (Q : responder.read.Query) :
    responder.read.read q = ok Q ↔ Reading q Q := by
  constructor
  · intro e
    unfold responder.read.read at e
    obtain ⟨reader, hp, e⟩ := bind_eq_ok.mp e
    obtain ⟨query, hs, e⟩ := bind_eq_ok.mp e
    obtain ⟨turns, ht, e⟩ := bind_eq_ok.mp e
    obtain ⟨res, hl, e⟩ := bind_eq_ok.mp e
    obtain ⟨reader1, res⟩ := res
    obtain ⟨query1, res⟩ := res
    obtain ⟨pos, res⟩ := res
    obtain ⟨events, ended⟩ := res
    obtain ⟨b, hb, e⟩ := bind_eq_ok.mp e
    obtain ⟨b1, hb1, e⟩ := bind_eq_ok.mp e
    have walk := (loop_iff q turns _ (begin reader query) 0#usize rfl
      { reader := reader1, query := query1, pos, events, ended }).mp hl
    have hbv : b = lastTurn ended := by
      cases ended <;> simp only [lastTurn, ok.injEq] at hb ⊢ <;> exact hb.symm
    subst hbv
    rw [ok.injEq] at e
    exact .run hp hs (by have := (add_iff _ _ _).mp ht; simpa using this) walk hb1 e.symm
  · intro w
    cases w with
    | @run reader query turns fin optSeen parser started count walk opt result =>
    have hl := (loop_iff q turns _ (begin reader query) 0#usize rfl fin).mpr walk
    have ht : Slice.len q + 2#usize = ok turns := (add_iff _ _ _).mpr (by rw [count]; simp)
    subst result
    cases fin with
    | mk reader1 query1 pos events ended =>
    simp only [begin, ReadState.tuple] at hl opt ⊢
    unfold responder.read.read
    simp only [parser, started, ht, hl, bind_ok]
    cases ended <;> simp [opt, lastTurn]

end DnsEffect.Responder.Read
