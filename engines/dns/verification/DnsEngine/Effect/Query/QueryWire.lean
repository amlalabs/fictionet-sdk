import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `query::query_wire`, the one place proofs read it

`query_wire` writes the octets of the resolver's query for `question` with
ID `id` into `out`. A question whose name is not valid writes nothing. For
a valid name it builds the message (`QueryWireMessage`: the ID, the flag
word `FLAGS_RD`, the one question naming the name's octets, no answer or
authority records, and the OPT record offering `query::offered` when `opt`
is some) and hands it to the message emitter with the name's octets; when
the emitter refuses the message nothing is written, and otherwise the
emitter's writer writes into `out`, giving the length written when it
finished. `query_wire_effect` states a run as `QueryWireRun`; it is the
only proof that unfolds `query.query_wire`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Query

/-- The question entry of the query: its name is the span from 0 to the end
of the name's octets `qb`, with the question's type and class. -/
structure QueryWireQuestion (question : Question) (qb : Slice U8)
    (q : fictionet_proto_dns.dns_message.Question) : Prop where
  start : q.name.wire.start = 0#usize
  stop : q.name.wire.end = Slice.len qb
  kind : q.kind = question.qtype
  cls : q.class = question.qclass

/-- The OPT record of the query: its owner name is the span from `last` (the
root octet ending the name) to the end of `qb`, type OPT, class the payload
size offered, TTL 0 and no data. -/
structure QueryWireOpt (qb : Slice U8) (last : Usize) (size : U16)
    (r : fictionet_proto_dns.dns_message.Record) : Prop where
  start : r.name.wire.start = last
  stop : r.name.wire.end = Slice.len qb
  kind : r.kind = query.OPT
  cls : r.class = size
  ttl : r.ttl = 0#u32
  data : r.data = fictionet_codec.parse.Span.EMPTY

/-- The message the query hands the emitter: ID `id`, flags `FLAGS_RD`, the
one question, no answers or authorities, and the first `count` of the one
OPT record (one with EDNS, none without). -/
structure QueryWireMessage (id : U16) (question : Question) (qb : Slice U8) (last : Usize)
    (size : U16) (count : Usize) (m : fictionet_proto_dns.dns_message.Message) : Prop where
  id : m.id = id
  flags : m.flags = query.FLAGS_RD
  questions : ∃ q, m.questions.val = [q] ∧ QueryWireQuestion question qb q
  answers : m.answers.val = []
  authorities : m.authorities.val = []
  additionals : ∃ r, m.additionals.val = [r].take count.val ∧ QueryWireOpt qb last size r

/-- The calls a query makes before the emitter: the name is valid, its octets
are `qb`, the root octet is at `last`, the payload size offered is `size`,
the OPT count is `count`, and the message built from them is `m`. -/
structure QueryWireBuilt (id : U16) (question : Question) (opt : Option U16) (qb : Slice U8)
    (last : Usize) (size : U16) (count : Usize) (m : fictionet_proto_dns.dns_message.Message) :
    Prop where
  valid : names.Name.valid question.name = ok true
  bytes : names.Name.bytes question.name = ok qb
  sub : Slice.len qb - 1#usize = ok last
  offered : query.offered opt = ok size
  opts : query.opt_count opt = ok count
  message : QueryWireMessage id question qb last size count m

/-- What a run of `query_wire` did. -/
inductive QueryWireRun (id : U16) (question : Question) (opt : Option U16)
    (scratch : fictionet_proto_dns.dns_message.Scratch) (out : Slice U8) :
    Option Usize × fictionet_proto_dns.dns_message.Scratch × Slice U8 → Prop
  /-- The name is not valid: nothing is written. -/
  | invalid (valid : names.Name.valid question.name = ok false) :
      QueryWireRun id question opt scratch out (none, scratch, out)
  /-- The emitter refuses the message: nothing is written. -/
  | refused {qb : Slice U8} {last : Usize} {size : U16} {count : Usize} {m : fictionet_proto_dns.dns_message.Message}
      {e : fictionet_proto_dns.dns_message.Error} {scratch1 : fictionet_proto_dns.dns_message.Scratch}
      (built : QueryWireBuilt id question opt qb last size count m)
      (emitter : fictionet_proto_dns.dns_message.Message.emitter m qb scratch =
        ok (core.result.Result.Err e, scratch1)) :
      QueryWireRun id question opt scratch out (none, scratch1, out)
  /-- The writer writes the message into `out` and finishes: `len` octets. -/
  | written {qb : Slice U8} {last : Usize} {size : U16} {count : Usize} {m : fictionet_proto_dns.dns_message.Message}
      {wm wm1 : fictionet_proto_dns.dns_message.WriteMessage}
      {scratch1 : fictionet_proto_dns.dns_message.Scratch} {len : Usize} {out1 : Slice U8}
      (built : QueryWireBuilt id question opt qb last size count m)
      (emitter : fictionet_proto_dns.dns_message.Message.emitter m qb scratch =
        ok (core.result.Result.Ok wm, scratch1))
      (emit : fictionet_proto_dns.dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit
        wm out = ok ((len, true), wm1, out1)) :
      QueryWireRun id question opt scratch out (some len, scratch1, out1)
  /-- The writer runs out of room before it finishes: no length. -/
  | cut {qb : Slice U8} {last : Usize} {size : U16} {count : Usize} {m : fictionet_proto_dns.dns_message.Message}
      {wm wm1 : fictionet_proto_dns.dns_message.WriteMessage}
      {scratch1 : fictionet_proto_dns.dns_message.Scratch} {len : Usize} {out1 : Slice U8}
      (built : QueryWireBuilt id question opt qb last size count m)
      (emitter : fictionet_proto_dns.dns_message.Message.emitter m qb scratch =
        ok (core.result.Result.Ok wm, scratch1))
      (emit : fictionet_proto_dns.dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit
        wm out = ok ((len, false), wm1, out1)) :
      QueryWireRun id question opt scratch out (none, scratch1, out1)

private theorem query_wire_take_bound {T : Type} (r : T) (k : Usize) :
    ([r].take k.val).length ≤ Usize.max := by
  have h1 : 1 ≤ Usize.max := by scalar_tac
  rw [List.length_take]; simp only [List.length_singleton]; omega

/-- The first `k` (at most one) of the one-record array. -/
private theorem query_wire_take {T : Type} (r : T) (k : Usize) (hk : k.val ≤ 1) :
    core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice T)) (Array.make 1#usize [r]) { «end» := k } =
      ok (Slice.from ([r].take k.val) (query_wire_take_bound r k)) := by
  obtain ⟨s, hs, hsv, -⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := k }
      (Array.make 1#usize [r]).to_slice (by simp [Array.to_slice]; omega))
  rw [Array.index_SliceIndexRangeToUsizeSlice, hs]
  congr 1
  apply Slice.ext
  rw [hsv, Slice.from_val]
  simp [Array.to_slice, List.slice]

private theorem query_wire_count_le {opt : Option U16} {count : Usize}
    (h : query.opt_count opt = ok count) : count.val ≤ 1 := by
  cases opt with
  | none => rw [← ok_inj h]; decide
  | some _ => rw [← ok_inj h]; decide

private theorem query_wire_one_val {T : Type} (x : T) :
    (Array.to_slice (Array.make 1#usize [x])).val = [x] := by
  simp [Array.to_slice]

private theorem query_wire_question_ext {question : Question} {qb : Slice U8}
    {q q' : fictionet_proto_dns.dns_message.Question}
    (h : QueryWireQuestion question qb q) (h' : QueryWireQuestion question qb q') : q = q' := by
  obtain ⟨⟨⟨a, b⟩⟩, k, c⟩ := q
  obtain ⟨⟨⟨a', b'⟩⟩, k', c'⟩ := q'
  have h1 := h.start; have h2 := h.stop; have h3 := h.kind; have h4 := h.cls
  have g1 := h'.start; have g2 := h'.stop; have g3 := h'.kind; have g4 := h'.cls
  simp only at h1 h2 h3 h4 g1 g2 g3 g4
  subst h1 h2 h3 h4 g1 g2 g3 g4
  rfl

private theorem query_wire_opt_ext {qb : Slice U8} {last : Usize} {size : U16}
    {r r' : fictionet_proto_dns.dns_message.Record}
    (h : QueryWireOpt qb last size r) (h' : QueryWireOpt qb last size r') : r = r' := by
  cases r with
  | mk nm kind cls ttl data =>
    cases r' with
    | mk nm' kind' cls' ttl' data' =>
      obtain ⟨⟨a, b⟩⟩ := nm
      obtain ⟨⟨a', b'⟩⟩ := nm'
      have h1 := h.start; have h2 := h.stop; have h3 := h.kind; have h4 := h.cls
      have h5 := h.ttl; have h6 := h.data
      have g1 := h'.start; have g2 := h'.stop; have g3 := h'.kind; have g4 := h'.cls
      have g5 := h'.ttl; have g6 := h'.data
      simp only at h1 h2 h3 h4 h5 h6 g1 g2 g3 g4 g5 g6
      subst h1 h2 h3 h4 h5 h6 g1 g2 g3 g4 g5 g6
      rfl

private theorem query_wire_message_ext {id : U16} {question : Question} {qb : Slice U8}
    {last : Usize} {size : U16} {count : Usize} {m m' : fictionet_proto_dns.dns_message.Message}
    (h : QueryWireMessage id question qb last size count m)
    (h' : QueryWireMessage id question qb last size count m') : m = m' := by
  obtain ⟨q, hq, hqf⟩ := h.questions
  obtain ⟨q', hq', hqf'⟩ := h'.questions
  obtain ⟨r, hr, hrf⟩ := h.additionals
  obtain ⟨r', hr', hrf'⟩ := h'.additionals
  have hqq := query_wire_question_ext hqf hqf'
  have hrr := query_wire_opt_ext hrf hrf'
  have e1 := h.id; have e2 := h.flags; have e3 := h.answers; have e4 := h.authorities
  have f1 := h'.id; have f2 := h'.flags; have f3 := h'.answers; have f4 := h'.authorities
  cases m with
  | mk mid mfl mq ma mau mad =>
    cases m' with
    | mk mid' mfl' mq' ma' mau' mad' =>
      simp only at e1 e2 e3 e4 f1 f2 f3 f4 hq hq' hr hr'
      subst e1 e2 f1 f2
      have hq2 : mq = mq' := Slice.ext _ _ (by rw [hq, hq', hqq])
      have ha2 : ma = ma' := Slice.ext _ _ (by rw [e3, f3])
      have hau2 : mau = mau' := Slice.ext _ _ (by rw [e4, f4])
      have had2 : mad = mad' := Slice.ext _ _ (by rw [hr, hr', hrr])
      subst hq2 ha2 hau2 had2
      rfl

private theorem query_wire_emitter_bind {β : Type}
    {M m : fictionet_proto_dns.dns_message.Message} {qb : Slice U8}
    {sc : fictionet_proto_dns.dns_message.Scratch}
    {res : core.result.Result fictionet_proto_dns.dns_message.WriteMessage
      fictionet_proto_dns.dns_message.Error × fictionet_proto_dns.dns_message.Scratch}
    {f : core.result.Result fictionet_proto_dns.dns_message.WriteMessage
      fictionet_proto_dns.dns_message.Error × fictionet_proto_dns.dns_message.Scratch → Result β}
    (same : M = m) (emitter : fictionet_proto_dns.dns_message.Message.emitter m qb sc = ok res) :
    (fictionet_proto_dns.dns_message.Message.emitter M qb sc >>= f) = f res := by
  rw [same, emitter]
  simp only [bind_tc_ok]

/-- The message `query_wire` builds meets `QueryWireMessage`. -/
local macro "query_wire_message" : tactic =>
  `(tactic| exact {
      id := rfl
      flags := rfl
      questions := ⟨_, query_wire_one_val _,
        { start := rfl, stop := rfl, kind := rfl, cls := rfl }⟩
      answers := by simp
      authorities := by simp
      additionals := ⟨_, Slice.from_val _ _,
        { start := rfl, stop := rfl, kind := rfl, cls := rfl, ttl := rfl, data := rfl }⟩ })

private theorem query_wire_of_run {id : U16} {question : Question} {opt : Option U16}
    {scratch : fictionet_proto_dns.dns_message.Scratch} {out : Slice U8}
    {res : Option Usize × fictionet_proto_dns.dns_message.Scratch × Slice U8}
    (run : QueryWireRun id question opt scratch out res) :
    query.query_wire id question opt scratch out = ok res := by
  cases run with
  | invalid valid =>
    unfold query.query_wire
    simp only [valid, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | refused built emitter =>
    have hc := query_wire_count_le built.opts
    unfold query.query_wire
    simp only [built.valid, built.bytes, built.sub, built.offered, built.opts, bind_ok, lift,
      ↓reduceIte, query_wire_take _ _ hc, query_wire_take _ 0#usize (by decide)]
    refine Eq.trans (query_wire_emitter_bind
      (query_wire_message_ext (by query_wire_message) built.message) emitter) ?_
    rfl
  | written built emitter emit =>
    have hc := query_wire_count_le built.opts
    unfold query.query_wire
    simp only [built.valid, built.bytes, built.sub, built.offered, built.opts, bind_ok, lift,
      ↓reduceIte, query_wire_take _ _ hc, query_wire_take _ 0#usize (by decide)]
    refine Eq.trans (query_wire_emitter_bind
      (query_wire_message_ext (by query_wire_message) built.message) emitter) ?_
    simp only [uncurry_apply_pair, emit, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
  | cut built emitter emit =>
    have hc := query_wire_count_le built.opts
    unfold query.query_wire
    simp only [built.valid, built.bytes, built.sub, built.offered, built.opts, bind_ok, lift,
      ↓reduceIte, query_wire_take _ _ hc, query_wire_take _ 0#usize (by decide)]
    refine Eq.trans (query_wire_emitter_bind
      (query_wire_message_ext (by query_wire_message) built.message) emitter) ?_
    simp only [uncurry_apply_pair, emit, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]

private theorem query_wire_run_of {id : U16} {question : Question} {opt : Option U16}
    {scratch : fictionet_proto_dns.dns_message.Scratch} {out : Slice U8}
    {res : Option Usize × fictionet_proto_dns.dns_message.Scratch × Slice U8}
    (h : query.query_wire id question opt scratch out = ok res) :
    QueryWireRun id question opt scratch out res := by
  unfold query.query_wire at h
  obtain ⟨b, valid, h⟩ := bind_ok_inv h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .invalid valid
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨qb, bytes, h⟩ := bind_ok_inv h
    obtain ⟨last, sub, h⟩ := bind_ok_inv h
    obtain ⟨size, offered, h⟩ := bind_ok_inv h
    obtain ⟨count, opts, h⟩ := bind_ok_inv h
    have hc := query_wire_count_le opts
    simp only [lift, bind_ok, query_wire_take _ _ hc, query_wire_take _ 0#usize (by decide)] at h
    obtain ⟨⟨r, scratch1⟩, emitter, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    cases r with
    | Err e =>
      rw [← ok_inj h]
      exact .refused { valid, bytes, sub, offered, opts, message := by query_wire_message } emitter
    | Ok wm =>
      obtain ⟨⟨⟨len, done⟩, wm1, out1⟩, emit, h⟩ := bind_ok_inv h
      cases done with
      | true =>
        have hres : (ok (some len, scratch1, out1) : Result _) = ok res := h
        rw [← ok_inj hres]
        exact .written { valid, bytes, sub, offered, opts, message := by query_wire_message }
          emitter emit
      | false =>
        have hres : (ok (none, scratch1, out1) : Result _) = ok res := h
        rw [← ok_inj hres]
        exact .cut { valid, bytes, sub, offered, opts, message := by query_wire_message }
          emitter emit

/-- The effect lemma of `query::query_wire`. -/
theorem query_wire_effect (id : U16) (question : Question) (opt : Option U16)
    (scratch : fictionet_proto_dns.dns_message.Scratch) (out : Slice U8)
    (res : Option Usize × fictionet_proto_dns.dns_message.Scratch × Slice U8) :
    query.query_wire id question opt scratch out = ok res ↔
      QueryWireRun id question opt scratch out res :=
  ⟨query_wire_run_of, query_wire_of_run⟩

/-- The emitter step of `query_wire` ends when it ends, with what comes after
it, on every message meeting `P`, and the code's message meets `P`. -/
private theorem query_wire_emitter_ends {β : Type} {M : fictionet_proto_dns.dns_message.Message}
    {qb : Slice U8} {sc : fictionet_proto_dns.dns_message.Scratch}
    {f : core.result.Result fictionet_proto_dns.dns_message.WriteMessage
      fictionet_proto_dns.dns_message.Error × fictionet_proto_dns.dns_message.Scratch → Result β}
    {P : fictionet_proto_dns.dns_message.Message → Prop} (hM : P M)
    (ends : ∀ m, P m → ∃ r, fictionet_proto_dns.dns_message.Message.emitter m qb sc = ok r ∧
      ∃ y, f r = ok y) :
    ∃ y, (fictionet_proto_dns.dns_message.Message.emitter M qb sc >>= f) = ok y := by
  obtain ⟨r, hr, y, hy⟩ := ends M hM
  exact ⟨y, by rw [hr, bind_tc_ok, hy]⟩

/-- With a valid name, `query_wire` ends when, on every message it can build
(`QueryWireMessage`), the emitter ends and, when it takes the message, the
writer ends. -/
theorem query_wire_ends {id : U16} {question : Question} {opt : Option U16}
    {scratch : fictionet_proto_dns.dns_message.Scratch} {out : Slice U8}
    {qb : Slice U8} {last : Usize} {size : U16} {count : Usize}
    (valid : names.Name.valid question.name = ok true)
    (bytes : names.Name.bytes question.name = ok qb)
    (sub : Slice.len qb - 1#usize = ok last) (offered : query.offered opt = ok size)
    (opts : query.opt_count opt = ok count)
    (ends : ∀ m, QueryWireMessage id question qb last size count m →
      ∃ r scratch1, fictionet_proto_dns.dns_message.Message.emitter m qb scratch =
          ok (r, scratch1) ∧
        ∀ wm, r = core.result.Result.Ok wm → ∃ x,
          fictionet_proto_dns.dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit wm out =
            ok x) :
    ∃ res, query.query_wire id question opt scratch out = ok res := by
  have hc := query_wire_count_le opts
  unfold query.query_wire
  simp only [valid, bytes, sub, offered, opts, bind_ok, lift, ↓reduceIte,
    query_wire_take _ _ hc, query_wire_take _ 0#usize (by decide)]
  refine query_wire_emitter_ends (P := QueryWireMessage id question qb last size count)
    (by query_wire_message) (fun m hm => ?_)
  obtain ⟨r, scratch1, emitter, hw⟩ := ends m hm
  refine ⟨(r, scratch1), emitter, ?_⟩
  simp only [uncurry_apply_pair]
  cases r with
  | Err e => exact ⟨_, rfl⟩
  | Ok wm =>
    obtain ⟨⟨⟨len, done⟩, wm1, out1⟩, emit⟩ := hw wm rfl
    simp only [emit, bind_ok, bind_tc_ok]
    cases done <;> exact ⟨_, rfl⟩

end DnsEffect.Query
