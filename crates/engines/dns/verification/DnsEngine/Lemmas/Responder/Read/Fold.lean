import FictionetEngineDns
import DnsMessage
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Responder.Read.Take
import DnsEngine.Effect.Responder.Read.Read
import DnsEngine.Lemmas.Responder.Read.Kept

/-! # The responder's read loop against the codec's fold

`DnsMessage.read_message_rfc` states the codec's reader as a fold of
`DnsMessage.parseStep` over the query's octets. The responder's loop
(`DnsEffect.Responder.Read.Reads`, a walk of `Step` turns) follows it:

* `take_keeps`: `take` keeps the header words, and grows each counter by at
  most one (read through `take_effect`).
* `reads_step`: one turn of the loop lands where one step of the fold does.
* `reads_fold`: the whole walk ends where the fold ends, with the header
  words of the query it started with and `Kept` of the fold's events. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderRead

/-- What `take` keeps of the query: its ID, flag word and QDCOUNT, and each
counter grows by at most one. -/
structure TakeKeeps (query query' : responder.read.Query) : Prop where
  id_eq : query'.id = query.id
  flags_eq : query'.flags = query.flags
  qdcount_eq : query'.qdcount = query.qdcount
  questions_le : query'.questions.val ≤ query.questions.val + 1
  opts_le : query'.opts.val ≤ query.opts.val + 1

theorem take_keeps {query query' : responder.read.Query} {ev : fictionet_proto_dns.dns_message.Event}
    (run : responder.read.take query ev = ok query') : TakeKeeps query query' := by
  have w := (DnsEffect.Responder.Read.take_effect query ev query').mp run
  refine {
    id_eq := ?_
    flags_eq := ?_
    qdcount_eq := ?_
    questions_le := ?_
    opts_le := ?_ }
  all_goals cases w
  all_goals first | rfl | omega | (dsimp only; omega)

/-- The state of `DnsMessage.read_message_rfc`'s fold (`DnsMessage.parseStep`):
position, reader, events, error, and whether the reader is done. -/
abbrev St := Usize × fictionet_proto_dns.dns_message.ReadMessage ×
  List fictionet_proto_dns.dns_message.Event × Option fictionet_proto_dns.dns_message.Error × Bool

@[simp] abbrev stPos : St → Usize | (p, _, _, _, _) => p
@[simp] abbrev stReader : St → fictionet_proto_dns.dns_message.ReadMessage | (_, r, _, _, _) => r
@[simp] abbrev stEvents : St → List fictionet_proto_dns.dns_message.Event | (_, _, evs, _, _) => evs
@[simp] abbrev stErr : St → Option fictionet_proto_dns.dns_message.Error | (_, _, _, err, _) => err
@[simp] abbrev stDone : St → Bool | (_, _, _, _, d) => d

/-- The loop's turn against the fold's state: more to read, the last event, or a failure. -/
inductive TurnAt (ended : responder.read.Turn) (st : St) : Prop
  | more : ended = .More → stDone st = false → stErr st = none → TurnAt ended st
  | last : ended = .Last → stDone st = true → stErr st = none → TurnAt ended st
  | failed : ended = .Failed → stDone st = true → (stErr st).isSome = true → TurnAt ended st

/-- The fold's state `st` stands for the loop's: the same position, reader
and event count, and the turn as `TurnAt` says. -/
structure Rel (reader : fictionet_proto_dns.dns_message.ReadMessage) (pos events : Std.Usize)
    (ended : responder.read.Turn) (st : St) : Prop where
  pos : stPos st = pos
  reader : stReader st = reader
  events : events.val = (stEvents st).length
  turn : TurnAt ended st

/-- One turn: when the reader is not done, the responder's loop takes a turn
(`DnsEffect.Responder.Read.Step`) that lands where the fold's step does. -/
structure ReadsStep (q : Slice U8) (st0 : DnsEffect.Responder.Read.ReadState)
    (evs : List fictionet_proto_dns.dns_message.Event) (s1 : St)
    (st1 : DnsEffect.Responder.Read.ReadState) : Prop where
  one : DnsEffect.Responder.Read.Step q st0 st1
  rel : Rel st1.reader st1.pos st1.events st1.ended s1
  id_eq : st1.query.id = st0.query.id
  flags_eq : st1.query.flags = st0.query.flags
  qdcount_eq : st1.query.qdcount = st0.query.qdcount
  questions_le : st1.query.questions.val ≤ st1.events.val
  opts_le : st1.query.opts.val ≤ st1.events.val
  events_le : st1.events.val ≤ st0.events.val + 1
  kept : Kept st0.query evs → Kept st1.query (stEvents s1)

theorem reads_step (q : Slice U8) (turns turn : Std.Usize) (st0 : DnsEffect.Responder.Read.ReadState)
    (evs : List fictionet_proto_dns.dns_message.Event) (s1 : St) (x : Nat)
    (hlt : turn.val < turns.val) (hturns : turns.val ≤ Usize.max)
    (hev : st0.events.val = evs.length)
    (hstep : DnsMessage.parseStep q (st0.pos, st0.reader, evs, none, false) x = ok s1)
    (hqe : st0.query.questions.val ≤ st0.events.val) (hoe : st0.query.opts.val ≤ st0.events.val)
    (het : st0.events.val ≤ turn.val) :
    ∃ st1, ReadsStep q st0 evs s1 st1 := by
  simp only [DnsMessage.parseStep, Bool.false_eq_true, ↓reduceIte] at hstep
  obtain ⟨⟨n, r1⟩, hrun, hstep⟩ := DnsEffect.Lib.bind_ok_inv hstep
  obtain ⟨⟨o, r2⟩, hnext, hstep⟩ := DnsEffect.Lib.bind_ok_inv hstep
  have fed : DnsEffect.Responder.Read.Fed q st0 r2 (core.num.Usize.saturating_add st0.pos n) o :=
    .run hrun hnext
  have hev1 : st0.events.val + 1 ≤ Usize.max := by omega
  obtain ⟨events2, -, hev2v⟩ := DnsEffect.Lib.ok_of_spec
    (UScalar.add_spec (x := st0.events) (y := 1#usize) (by scalar_tac))
  replace hev2v : events2.val = st0.events.val + 1 := by simpa using hev2v
  have hq1 : st0.query.questions.val + 1 ≤ Usize.max := by omega
  have ho1 : st0.query.opts.val + 1 ≤ Usize.max := by omega
  cases o with
  | none =>
    obtain ⟨⟨e, r3⟩, hendr, hstep⟩ := DnsEffect.Lib.bind_ok_inv hstep
    cases e with
    | Ok u =>
      have h2 := Result.ok.injEq.mp hstep
      subst h2
      exact ⟨_, {
        one := .ended fed hendr
        rel := { pos := rfl, reader := rfl, events := hev, turn := .last rfl rfl rfl }
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl
        questions_le := hqe, opts_le := hoe, events_le := by dsimp only; omega, kept := id }⟩
    | Err err =>
      have h2 := Result.ok.injEq.mp hstep
      subst h2
      exact ⟨_, {
        one := .ended fed hendr
        rel := { pos := rfl, reader := rfl, events := hev, turn := .failed rfl rfl rfl }
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl
        questions_le := hqe, opts_le := hoe, events_le := by dsimp only; omega, kept := id }⟩
  | some res =>
    cases res with
    | Err err =>
      have h2 := Result.ok.injEq.mp hstep
      subst h2
      exact ⟨_, {
        one := .failed fed
        rel := { pos := rfl, reader := rfl, events := hev, turn := .failed rfl rfl rfl }
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl
        questions_le := hqe, opts_le := hoe, events_le := by dsimp only; omega, kept := id }⟩
    | Ok f =>
      cases f with
      | More ev =>
        have h2 := Result.ok.injEq.mp hstep
        subst h2
        obtain ⟨query', htake⟩ := DnsEffect.Responder.Read.take_total st0.query ev hq1 ho1
        have ht := take_keeps htake
        exact ⟨_, {
          one := .event fed htake hev2v
          rel := { pos := rfl, reader := rfl, events := (by simp [hev2v, hev]), turn := .more rfl rfl rfl }
          id_eq := ht.id_eq, flags_eq := ht.flags_eq, qdcount_eq := ht.qdcount_eq
          questions_le := by dsimp only; have := ht.questions_le; omega
          opts_le := by dsimp only; have := ht.opts_le; omega
          events_le := by dsimp only; omega
          kept := fun hk => take_kept st0.query query' evs ev hk htake }⟩
      | Last ev =>
        have h2 := Result.ok.injEq.mp hstep
        subst h2
        obtain ⟨query', htake⟩ := DnsEffect.Responder.Read.take_total st0.query ev hq1 ho1
        have ht := take_keeps htake
        exact ⟨_, {
          one := .event fed htake hev2v
          rel := { pos := rfl, reader := rfl, events := (by simp [hev2v, hev]), turn := .last rfl rfl rfl }
          id_eq := ht.id_eq, flags_eq := ht.flags_eq, qdcount_eq := ht.qdcount_eq
          questions_le := by dsimp only; have := ht.questions_le; omega
          opts_le := by dsimp only; have := ht.opts_le; omega
          events_le := by dsimp only; omega
          kept := fun hk => take_kept st0.query query' evs ev hk htake }⟩

theorem fold_nil (q : Slice U8) (st sF : St)
    (h : List.foldlM (DnsMessage.parseStep q) st [] = ok sF) : sF = st := by
  have : (List.foldlM (DnsMessage.parseStep q) st [] : Result St) = ok st := rfl
  rw [this, ok.injEq] at h
  exact h.symm

/-- The whole loop follows the fold to its end: the walk of
`DnsEffect.Responder.Read.Reads` from `st0` ends at `fin`, which stands to the
fold's last state as `Rel` says. -/
structure ReadsFold (q : Slice U8) (turns : Std.Usize) (sF : St)
    (st0 : DnsEffect.Responder.Read.ReadState) (turn : Std.Usize)
    (fin : DnsEffect.Responder.Read.ReadState) : Prop where
  walk : DnsEffect.Responder.Read.Reads q turns st0 turn fin
  rel : Rel fin.reader fin.pos fin.events fin.ended sF
  id_eq : fin.query.id = st0.query.id
  flags_eq : fin.query.flags = st0.query.flags
  qdcount_eq : fin.query.qdcount = st0.query.qdcount
  kept : Kept fin.query (stEvents sF)

theorem reads_fold (q : Slice U8) (turns : Std.Usize) (hturns : turns.val ≤ Usize.max) :
    ∀ (l : List Nat) (st sF : St) (st0 : DnsEffect.Responder.Read.ReadState) (turn : Std.Usize),
      List.foldlM (DnsMessage.parseStep q) st l = ok sF →
      turn.val + l.length = turns.val →
      Rel st0.reader st0.pos st0.events st0.ended st →
      st0.query.questions.val ≤ st0.events.val → st0.query.opts.val ≤ st0.events.val →
      st0.events.val ≤ turn.val →
      Kept st0.query (stEvents st) →
      ∃ fin, ReadsFold q turns sF st0 turn fin := by
  intro l
  induction l with
  | nil =>
    intro st sF st0 turn hfold hlen hrel _ _ _ hkept
    have hsF := fold_nil q st sF hfold
    subst hsF
    exact ⟨st0, {
      walk := .stop (Or.inl (by rw [List.length_nil] at hlen; omega)), rel := hrel,
      id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl, kept := hkept }⟩
  | cons x l ih =>
    intro st sF st0 turn hfold hlen hrel hqe hoe het hkept
    have hlt : turn.val < turns.val := by rw [List.length_cons] at hlen; omega
    have hpos := hrel.pos; have hreader := hrel.reader; have hev := hrel.events
    cases hrel.turn with
    | more hmore hdone herr =>
      change (DnsMessage.parseStep q st x >>= fun s => List.foldlM (DnsMessage.parseStep q) s l) =
        ok sF at hfold
      obtain ⟨s1, hs1, hfold'⟩ := DnsEffect.Lib.bind_ok_inv hfold
      have hst : st = (st0.pos, st0.reader, stEvents st, none, false) := by
        exact Prod.ext hpos (Prod.ext hreader (Prod.ext rfl (Prod.ext herr hdone)))
      rw [hst] at hs1
      obtain ⟨st1, ls⟩ := reads_step q turns turn st0 (stEvents st) s1 x hlt hturns hev hs1 hqe hoe het
      obtain ⟨turn1, -, hturn1v⟩ := DnsEffect.Lib.ok_of_spec
        (UScalar.add_spec (x := turn) (y := 1#usize) (by clear * - hlt; scalar_tac))
      replace hturn1v : turn1.val = turn.val + 1 := by simpa using hturn1v
      have he1 := ls.events_le
      obtain ⟨fin, hl⟩ := ih s1 sF st1 turn1 hfold' (by rw [List.length_cons] at hlen; omega) ls.rel
        ls.questions_le ls.opts_le (by omega) (ls.kept hkept)
      exact ⟨fin, {
        walk := .step hlt hmore ls.one hturn1v hl.walk, rel := hl.rel,
        id_eq := by rw [hl.id_eq, ls.id_eq], flags_eq := by rw [hl.flags_eq, ls.flags_eq],
        qdcount_eq := by rw [hl.qdcount_eq, ls.qdcount_eq], kept := hl.kept }⟩
    | last hlast hdone herr =>
      rw [DnsMessage.fold_stopped q (x :: l) st hdone, ok.injEq] at hfold
      subst hfold
      exact ⟨st0, {
        walk := .stop (Or.inr (by rw [hlast]; intro h; cases h))
        rel := { pos := hpos, reader := hreader, events := hev, turn := .last hlast hdone herr }
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl, kept := hkept }⟩
    | failed hfail hdone herr =>
      rw [DnsMessage.fold_stopped q (x :: l) st hdone, ok.injEq] at hfold
      subst hfold
      exact ⟨st0, {
        walk := .stop (Or.inr (by rw [hfail]; intro h; cases h))
        rel := { pos := hpos, reader := hreader, events := hev, turn := .failed hfail hdone herr }
        id_eq := rfl, flags_eq := rfl, qdcount_eq := rfl, kept := hkept }⟩

end DnsResponderRead
