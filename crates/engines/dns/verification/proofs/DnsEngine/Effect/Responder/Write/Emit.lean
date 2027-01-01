import FictionetEngineDns
import Library

/-! # `Server::emit`, the one place proofs read it

`emit` encodes a reply into `out`: the header (the query's ID, `flags`),
our question when the reply echoes it, and the first `count` section rows
split into answers, authorities and additionals, with the staged octets the
rows' spans point into. It drops the reply when `count` passes the rows, the
staged length passes the stage, or the answers and authorities pass
`count`, and when the encoder refuses the message; it
answers `NoRoom` with `size` when the encoding does not fit `out`. Only the encoder's scratch changes in the server.
`emit_effect` states each outcome as `EmitRun`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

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


private theorem fail_ne_ok {α : Type} {e : Error} {x : α} (h : (fail e : Result α) = ok x) : False := by
  have h1 : (ok x : Result α) ⦃ fun _ => True ⦄ := by simp
  rw [← h] at h1; simp at h1

/-- The octets or rows up to `e`. -/
theorem to_val {α : Type} {s t : Slice α} {e : Std.Usize}
    (h : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := e } s = ok t) :
    t.val = s.val.slice 0 e.val := by
  have h0 := h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h0
  split at h0
  · rename_i hb
    obtain ⟨z, hz, hzv⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ s hb)
    rw [hz, ok.injEq] at h
    subst h
    exact hzv.1
  · exact (fail_ne_ok h0).elim

private theorem to_exists {α : Type} (s : Slice α) (e : Std.Usize) (hle : e.val ≤ s.length) :
    ∃ t, core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := e } s = ok t := by
  obtain ⟨z, hz, -⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := e } s hle)
  exact ⟨z, hz⟩

/-- The octets or rows from `a` to `b`. -/
theorem range_val {α : Type} {s t : Slice α} {a b : Std.Usize}
    (h : core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } s = ok t) :
    t.val = s.val.slice a.val b.val := by
  have h0 := h
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at h0
  split at h0
  · rename_i hb
    obtain ⟨z, hz, hzv⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ s hb.1 hb.2)
    rw [hz, ok.injEq] at h
    subst h
    exact hzv.1
  · exact (fail_ne_ok h0).elim

private theorem range_exists {α : Type} (s : Slice α) (a b : Std.Usize) (hab : a ≤ b)
    (hle : b.val ≤ s.length) :
    ∃ t, core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } s = ok t := by
  obtain ⟨z, hz, -⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := a, «end» := b } s hab hle)
  exact ⟨z, hz⟩

private theorem slice_ext {α : Type} {a b : Slice α} (h : a.val = b.val) : a = b :=
  Slice.ext a b h

private theorem to_zero {α : Type} (s qs : Slice α) (h : qs.val = []) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize } s = ok qs := by
  obtain ⟨t, ht⟩ := to_exists s 0#usize (by simp)
  rw [ht, ok.injEq]
  apply slice_ext
  rw [to_val ht, h]
  simp [List.slice]

/-- Our question as `emit` writes it: its name the first `qname_len` staged
octets, our QTYPE and QCLASS. -/
structure Asked (reply : responder.write.Reply) (q : fictionet_proto_dns.dns_message.Question) :
    Prop where
  nameStart : q.name.wire.start = 0#usize
  nameEnd : q.name.wire.end = reply.qname_len
  kind : q.kind = reply.qtype
  klass : q.class = reply.qclass

/-- The question section `emit` writes: our question when the reply echoes
it, else none. -/
inductive Questions (reply : responder.write.Reply) :
    Slice fictionet_proto_dns.dns_message.Question → Prop
  | echoed {qs : Slice fictionet_proto_dns.dns_message.Question}
      {q : fictionet_proto_dns.dns_message.Question} (echo : reply.echo = true)
      (single : qs.val = [q]) (asked : Asked reply q) : Questions reply qs
  | silent {qs : Slice fictionet_proto_dns.dns_message.Question} (echo : reply.echo = false)
      (empty : qs.val = []) : Questions reply qs

/-- A reply that does not echo the question takes none of the one that `emit` makes. -/
theorem Questions.none_of {reply : responder.write.Reply} {made : Array fictionet_proto_dns.dns_message.Question 1#usize}
    {qs : Slice fictionet_proto_dns.dns_message.Question} (echo : ¬ reply.echo = true)
    (empty : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice fictionet_proto_dns.dns_message.Question)) made { «end» := 0#usize } = ok qs) :
    Questions reply qs := by
  rw [Array.index_SliceIndexRangeToUsizeSlice] at empty
  exact .silent (Bool.eq_false_iff.mpr echo) (by rw [to_val empty]; simp [List.slice])

/-- The message `emit` hands the encoder: the query's ID, `flags`, the
questions `qs`, and the first `count` rows split into the sections. -/
structure Sections (query : responder.read.Query) (flags : Std.U16)
    (qs : Slice fictionet_proto_dns.dns_message.Question)
    (rows : Slice fictionet_proto_dns.dns_message.Record) (reply : responder.write.Reply)
    (count : Std.Usize) (msg : fictionet_proto_dns.dns_message.Message) : Prop where
  id : msg.id = query.id
  flags : msg.flags = flags
  questions : msg.questions = qs
  answers : msg.answers.val = rows.val.slice 0 reply.answers.val
  authorities : msg.authorities.val =
    rows.val.slice reply.answers.val (reply.answers.val + reply.authorities.val)
  additionals : msg.additionals.val =
    rows.val.slice (reply.answers.val + reply.authorities.val) count.val

variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- A run of `emit`. -/
inductive EmitRun (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (reply : responder.write.Reply) (tc : Bool) (count size : Std.Usize) (out : Slice Std.U8) :
    responder.Outcome → responder.Server M Z R B O S X → Slice Std.U8 → Prop
  /-- `count`, the staged length or the sections do not fit: dropped. -/
  | unfit {stage : Slice Std.U8} {rows : Slice fictionet_proto_dns.dns_message.Record}
      {n : Std.Usize}
      (stageView : mem.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage)
      (rowsView : mem.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections =
        ok rows)
      (sum : n.val = reply.answers.val + reply.authorities.val)
      (over : rows.length < count.val ∨ stage.length < reply.staged.val ∨ count.val < n.val) :
      EmitRun s query reply tc count size out .Dropped s out
  /-- The encoder refuses the message: dropped, its scratch kept. -/
  | refused {stage staged : Slice Std.U8} {rows : Slice fictionet_proto_dns.dns_message.Record}
      {n : Std.Usize} {f : Std.U16} {qs : Slice fictionet_proto_dns.dns_message.Question}
      {msg : fictionet_proto_dns.dns_message.Message} {e : fictionet_proto_dns.dns_message.Error}
      {scratch : fictionet_proto_dns.dns_message.Scratch}
      (stageView : mem.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage)
      (rowsView : mem.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections =
        ok rows)
      (sum : n.val = reply.answers.val + reply.authorities.val)
      (rowsFit : count.val ≤ rows.length) (stageFit : reply.staged.val ≤ stage.length)
      (sectionsFit : n.val ≤ count.val)
      (flags : responder.write.Server.flags mem query reply tc = ok f)
      (questions : Questions reply qs) (message : Sections query f qs rows reply count msg)
      (stagedOctets : staged.val = stage.val.slice 0 reply.staged.val)
      (encode : fictionet_proto_dns.dns_message.Message.emitter msg staged s.scratch =
        ok (.Err e, scratch)) :
      EmitRun s query reply tc count size out .Dropped { s with scratch := scratch } out
  /-- The encoder takes the message and writes it into `out`: the reply's
  length when it all fits, else `NoRoom` with `size`. -/
  | encoded {stage staged : Slice Std.U8} {rows : Slice fictionet_proto_dns.dns_message.Record}
      {n : Std.Usize} {f : Std.U16} {qs : Slice fictionet_proto_dns.dns_message.Question}
      {msg : fictionet_proto_dns.dns_message.Message}
      {writer writer' : fictionet_proto_dns.dns_message.WriteMessage}
      {scratch : fictionet_proto_dns.dns_message.Scratch} {length : Std.Usize} {done : Bool}
      {out' : Slice Std.U8}
      (stageView : mem.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage)
      (rowsView : mem.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections =
        ok rows)
      (sum : n.val = reply.answers.val + reply.authorities.val)
      (rowsFit : count.val ≤ rows.length) (stageFit : reply.staged.val ≤ stage.length)
      (sectionsFit : n.val ≤ count.val)
      (flags : responder.write.Server.flags mem query reply tc = ok f)
      (questions : Questions reply qs) (message : Sections query f qs rows reply count msg)
      (stagedOctets : staged.val = stage.val.slice 0 reply.staged.val)
      (encode : fictionet_proto_dns.dns_message.Message.emitter msg staged s.scratch =
        ok (.Ok writer, scratch))
      (write : fictionet_proto_dns.dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit
        writer out = ok ((length, done), writer', out')) :
      EmitRun s query reply tc count size out (if done then .Reply length else .NoRoom size)
        { s with scratch := scratch } out'

theorem emit_to_run (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (reply : responder.write.Reply) (tc : Bool) (count size : Std.Usize) (out : Slice Std.U8)
    (res : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice Std.U8)
    (h : responder.write.Server.emit mem s query reply tc count size out = ok (res, s', out')) :
    EmitRun mem s query reply tc count size out res s' out' := by
  unfold responder.write.Server.emit at h
  obtain ⟨qs, hqs, h⟩ := Library.bind_eq_ok.mp h
  have hQ : Questions reply qs := by
    cases hecho : reply.echo with
    | true =>
      simp only [hecho, ↓reduceIte, ok.injEq] at hqs
      subst hqs
      exact .echoed hecho rfl { nameStart := rfl, nameEnd := rfl, kind := rfl, klass := rfl }
    | false =>
      simp only [hecho, Bool.false_eq_true, ↓reduceIte] at hqs
      exact .none_of (by simp [hecho]) hqs
  obtain ⟨stage, hst, h⟩ := Library.bind_eq_ok.mp h
  obtain ⟨rows, hrows, h⟩ := Library.bind_eq_ok.mp h
  obtain ⟨n, hn, h⟩ := Library.bind_eq_ok.mp h
  have hnv := (add_iff _ _ _).mp hn
  split at h
  · rename_i hover
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hover
    exact .unfit hst hrows hnv (by scalar_tac)
  · rename_i hfit
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hfit
    obtain ⟨⟨hc, hs⟩, hnc⟩ := hfit
    obtain ⟨f, hf, h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨a1, ha1, h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨a2, ha2, h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨a3, ha3, h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨st, hst', h⟩ := Library.bind_eq_ok.mp h
    obtain ⟨⟨r, scratch⟩, henc, h⟩ := Library.bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    rw [Slice.index_SliceIndexRangeToUsizeSliceInst] at ha1 hst'
    rw [Slice.index_SliceIndexRangeUsizeSliceInst] at ha2 ha3
    have sec : Sections query f qs rows reply count
        (fictionet_proto_dns.dns_message.Message.mk query.id f qs a1 a2 a3) :=
      { id := rfl, flags := rfl, questions := rfl, answers := to_val ha1,
        authorities := by rw [range_val ha2, hnv], additionals := by rw [range_val ha3, hnv] }
    cases r with
    | Err e =>
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .refused hst hrows hnv (by scalar_tac) (by scalar_tac) (by scalar_tac) hf hQ sec
        (to_val hst') henc
    | Ok wm =>
      obtain ⟨⟨⟨len, done⟩, w, out1⟩, hw, h⟩ := Library.bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      have run := EmitRun.encoded (mem := mem) (size := size) (out := out) (tc := tc) hst hrows hnv
        (by scalar_tac) (by scalar_tac) (by scalar_tac) hf hQ sec (to_val hst') henc hw
      cases done with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact run
      | true =>
        simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact run


set_option hygiene false in
/-- The question block of `emit` answers `qs`, from `questions : Questions reply qs`. -/
local macro "questions_ok" : tactic => `(tactic| (
  cases questions with
  | @echoed q echo single asked =>
    simp only [echo, ↓reduceIte, ok.injEq]
    apply slice_ext
    rw [single]
    show [_] = [q]
    congr 1
    cases q with
    | mk nm k c =>
      cases nm with
      | mk wire =>
        cases wire with
        | mk st en =>
          have h1 := asked.nameStart
          have h2 := asked.nameEnd
          have h3 := asked.kind
          have h4 := asked.klass
          simp only at h1 h2 h3 h4
          rw [h1, h2, h3, h4]
  | silent echo empty =>
    simp only [echo, Bool.false_eq_true, ↓reduceIte, Array.index_SliceIndexRangeToUsizeSlice]
    exact to_zero _ _ empty))

set_option hygiene false in
/-- Read the four slices `emit` takes and match the code's message with `msg`
(`message`) and staged octets with `staged` (`stagedOctets`), rewriting `encode`. -/
local macro "sections_ok" : tactic => `(tactic| (
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, Slice.index_SliceIndexRangeUsizeSliceInst]
  obtain ⟨a1, ha1⟩ := to_exists rows reply.answers (by scalar_tac)
  rw [ha1, bind_ok]
  obtain ⟨a2, ha2⟩ := range_exists rows reply.answers n (by scalar_tac) (by scalar_tac)
  rw [ha2, bind_ok]
  obtain ⟨a3, ha3⟩ := range_exists rows n count (by scalar_tac) (by scalar_tac)
  rw [ha3, bind_ok]
  obtain ⟨st, hst⟩ := to_exists stage reply.staged (by scalar_tac)
  rw [hst, bind_ok]
  have e1 : staged = st := slice_ext (stagedOctets.trans (to_val hst).symm)
  cases msg
  rename_i mid mfl mqs man mau mad
  have m1 : mid = query.id := message.id
  have m2 : mfl = f := message.flags
  have m3 : mqs = qs := message.questions
  have m4 : man = a1 := slice_ext (message.answers.trans (to_val ha1).symm)
  have m5 : mau = a2 := slice_ext (message.authorities.trans (by rw [range_val ha2, sum]))
  have m6 : mad = a3 := slice_ext (message.additionals.trans (by rw [range_val ha3, sum]))
  rw [m1, m2, m3, m4, m5, m6, e1] at encode))

theorem emit_of_run {s : responder.Server M Z R B O S X} {query : responder.read.Query}
    {reply : responder.write.Reply} {tc : Bool} {count size : Std.Usize} {out : Slice Std.U8}
    {res : responder.Outcome} {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
    (run : EmitRun mem s query reply tc count size out res s' out') :
    responder.write.Server.emit mem s query reply tc count size out = ok (res, s', out') := by
  unfold responder.write.Server.emit
  cases run with
  | unfit stageView rowsView sum over =>
    cases hecho : reply.echo <;>
      simp only [↓reduceIte, Bool.false_eq_true, bind_ok,
        Array.index_SliceIndexRangeToUsizeSlice] <;>
      (try (rw [Library.bind_eq_ok]; refine ⟨_, (to_exists _ 0#usize (by simp)).choose_spec, ?_⟩)) <;>
      rw [stageView, bind_ok, rowsView, bind_ok, (add_iff _ _ _).mpr sum, bind_ok] <;>
      split <;>
      (try rfl) <;>
      (rename_i hc; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hc;
        exfalso; scalar_tac)
  | @refused stage staged rows n f qs msg e scratch stageView rowsView sum rowsFit stageFit
      sectionsFit flags questions message stagedOctets encode =>
    rw [Library.bind_eq_ok]
    refine ⟨qs, ?_, ?_⟩
    · questions_ok
    rw [stageView, bind_ok, rowsView, bind_ok, (add_iff _ _ _).mpr sum, bind_ok]
    split
    · rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      exfalso; scalar_tac
    rw [flags, bind_ok]
    sections_ok
    rw [encode, bind_ok]
    simp
  | @encoded stage staged rows n f qs msg writer writer' scratch length done out' stageView
      rowsView sum rowsFit stageFit sectionsFit flags questions message stagedOctets encode
      write =>
    rw [Library.bind_eq_ok]
    refine ⟨qs, ?_, ?_⟩
    · questions_ok
    rw [stageView, bind_ok, rowsView, bind_ok, (add_iff _ _ _).mpr sum, bind_ok]
    split
    · rename_i hc
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
      exfalso; scalar_tac
    rw [flags, bind_ok]
    sections_ok
    rw [encode, bind_ok]
    simp only [uncurry_apply_pair]
    rw [write, bind_ok]
    cases done <;> simp

/-- The effect lemma of `Server::emit`. -/
theorem emit_effect (s : responder.Server M Z R B O S X) (query : responder.read.Query)
    (reply : responder.write.Reply) (tc : Bool) (count size : Std.Usize) (out : Slice Std.U8)
    (res : responder.Outcome) (s' : responder.Server M Z R B O S X) (out' : Slice Std.U8) :
    responder.write.Server.emit mem s query reply tc count size out = ok (res, s', out') ↔
      EmitRun mem s query reply tc count size out res s' out' :=
  ⟨emit_to_run mem s query reply tc count size out res s' out', emit_of_run mem⟩

/-- `emit` changes only the server's encoder scratch. -/
theorem emit_frame {s : responder.Server M Z R B O S X} {query : responder.read.Query}
    {reply : responder.write.Reply} {tc : Bool} {count size : Std.Usize} {out : Slice Std.U8}
    {res : responder.Outcome} {s' : responder.Server M Z R B O S X} {out' : Slice Std.U8}
    (h : responder.write.Server.emit mem s query reply tc count size out = ok (res, s', out')) :
    ∃ scratch, s' = { s with scratch := scratch } := by
  cases emit_to_run mem s query reply tc count size out res s' out' h with
  | unfit => exact ⟨s.scratch, rfl⟩
  | refused => exact ⟨_, rfl⟩
  | encoded => exact ⟨_, rfl⟩

/-- Each step of a `do` block ends when the first step ends with a value
meeting `P` and the rest ends for every such value. -/
private theorem bind_ends {α β : Type} {m : Result α} {f : α → Result β} {P : α → Prop}
    (hm : ∃ x, m = ok x ∧ P x) (hf : ∀ x, P x → ∃ y, f x = ok y) :
    ∃ y, Aeneas.Std.bind m f = ok y := by
  obtain ⟨x, hx, hp⟩ := hm
  obtain ⟨y, hy⟩ := hf x hp
  exact ⟨y, by rw [hx, bind_ok, hy]⟩

/-- `emit` ends when the stage and section views are read, the sizes fit, the
flag word is `f`, and on every message it can hand the encoder (questions
`Questions`, sections `Sections`, the staged octets) the encoder ends and,
when it takes the message, the writer ends. -/
theorem emit_ends {s : responder.Server M Z R B O S X} {query : responder.read.Query}
    {reply : responder.write.Reply} {tc : Bool} {count size : Std.Usize} {out : Slice Std.U8}
    {stage : Slice Std.U8} {rows : Slice fictionet_proto_dns.dns_message.Record} {f : Std.U16}
    (stageView : mem.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage)
    (rowsView : mem.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections =
      ok rows)
    (rowsFit : count.val ≤ rows.length) (stageFit : reply.staged.val ≤ stage.length)
    (sectionsFit : reply.answers.val + reply.authorities.val ≤ count.val)
    (flags : responder.write.Server.flags mem query reply tc = ok f)
    (ends : ∀ (qs : Slice fictionet_proto_dns.dns_message.Question)
      (msg : fictionet_proto_dns.dns_message.Message) (staged : Slice Std.U8),
      Questions reply qs → Sections query f qs rows reply count msg →
      staged.val = stage.val.slice 0 reply.staged.val →
      ∃ r scratch, fictionet_proto_dns.dns_message.Message.emitter msg staged s.scratch =
          ok (r, scratch) ∧
        ∀ w, r = .Ok w → ∃ x,
          fictionet_proto_dns.dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit w out =
            ok x) :
    ∃ y, responder.write.Server.emit mem s query reply tc count size out = ok y := by
  obtain ⟨n, hn, hnv⟩ := ok_of_spec
    (UScalar.add_spec (x := reply.answers) (y := reply.authorities) (by scalar_tac))
  have sum : n.val = reply.answers.val + reply.authorities.val := by simpa using hnv
  unfold responder.write.Server.emit
  refine bind_ends (P := Questions reply) ?_ (fun qs hQ => ?_)
  · cases hecho : reply.echo with
    | true =>
      simp only [↓reduceIte]
      exact ⟨_, rfl, .echoed hecho rfl
        { nameStart := rfl, nameEnd := rfl, kind := rfl, klass := rfl }⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Array.index_SliceIndexRangeToUsizeSlice]
      refine ⟨_, (to_exists _ 0#usize
        (by rw [show (0#usize : Std.Usize).val = 0 from rfl]; exact Nat.zero_le _)).choose_spec, .silent hecho ?_⟩
      rw [to_val (to_exists _ 0#usize _).choose_spec]
      · simp [List.slice]
      · rw [show (0#usize : Std.Usize).val = 0 from rfl]; exact Nat.zero_le _
  rw [stageView, bind_ok, rowsView, bind_ok, (add_iff _ _ _).mpr sum, bind_ok]
  split
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
    exfalso; scalar_tac
  rw [flags, bind_ok]
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, Slice.index_SliceIndexRangeUsizeSliceInst]
  obtain ⟨a1, ha1⟩ := to_exists rows reply.answers (by scalar_tac)
  rw [ha1, bind_ok]
  obtain ⟨a2, ha2⟩ := range_exists rows reply.answers n (by scalar_tac) (by scalar_tac)
  rw [ha2, bind_ok]
  obtain ⟨a3, ha3⟩ := range_exists rows n count (by scalar_tac) (by scalar_tac)
  rw [ha3, bind_ok]
  obtain ⟨st, hst⟩ := to_exists stage reply.staged (by scalar_tac)
  rw [hst, bind_ok]
  have sec : Sections query f qs rows reply count
      (fictionet_proto_dns.dns_message.Message.mk query.id f qs a1 a2 a3) :=
    { id := rfl, flags := rfl, questions := rfl, answers := to_val ha1,
      authorities := by rw [range_val ha2, sum], additionals := by rw [range_val ha3, sum] }
  obtain ⟨r, scratch, henc, hw⟩ := ends qs _ st hQ sec (to_val hst)
  rw [henc, bind_ok]
  simp only [uncurry_apply_pair]
  cases r with
  | Err e => exact ⟨_, rfl⟩
  | Ok w =>
    obtain ⟨⟨⟨len, done⟩, w', out1⟩, hw'⟩ := hw w rfl
    simp only [hw', bind_ok]
    cases done <;> exact ⟨_, rfl⟩

end DnsEffect.Responder.Write
