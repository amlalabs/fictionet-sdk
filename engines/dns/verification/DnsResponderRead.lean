import FictionetEngineDns
import DnsProtoSpec
import DnsMessage
import DnsFraming

/-! # How the responder reads a query

`responder::read::read` runs the codec's reader the way
`DnsMessage.read_message_rfc` states it: `run` over what is left, `next`, and
`end` when `next` has nothing, for at most two turns more than the query has
octets.

* `read_rfc`: on any query of at least a header's 12 octets, `read` returns;
  its ID, flag word and QDCOUNT are the header's (RFC 1035 4.1.1); it saw OPT
  exactly when the spec's `optScan` finds one; and it read the query whole
  exactly when the query decodes (`Dns.decodeLenient`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResponderRead

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α : Type u} {β : Type v} {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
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

private theorem usize_succ (a : Std.Usize) (h : a.val + 1 ≤ Usize.max) :
    ∃ z : Std.Usize, a + 1#usize = ok z ∧ z.val = a.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-! ## The header fields -/

theorem octet_spec (x : Slice U8) (at_ : Std.Usize) (h : at_.val < x.val.length) :
    responder.names.octet x at_ = ok (x.val[at_.val]!) := by
  unfold responder.names.octet
  have hlt : at_ < Slice.len x := by scalar_tac
  rw [getElem!_pos x.val at_.val h]
  simp [hlt, Slice.index_usize, List.getElem?_eq_getElem h]

theorem be16_spec (x : Slice U8) (at_ : Std.Usize) (h : at_.val + 2 ≤ x.val.length) :
    ∃ v, responder.read.be16 x at_ = ok v ∧ v.val = Dns.be16 wire(x.val) at_.val := by
  have h0 : at_.val < x.val.length := by omega
  obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ (by have := x.property; scalar_tac)
  have h1 : at1.val < x.val.length := by omega
  have hb0 : (x.val[at_.val]!).val < 256 := by scalar_tac
  have hb1 : (x.val[at1.val]!).val < 256 := by scalar_tac
  have hc0 : (UScalar.cast .U16 (x.val[at_.val]!)).val = (x.val[at_.val]!).val := by scalar_tac
  have hc1 : (UScalar.cast .U16 (x.val[at1.val]!)).val = (x.val[at1.val]!).val := by scalar_tac
  obtain ⟨hi, hshl, hhiv0, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U16 (x.val[at_.val]!)) (y := 8#i32) (size := UScalar.size .U16)
    (by decide) (by decide) rfl)
  have hhiv : hi.val = (x.val[at_.val]!).val * 256 := by
    rw [hc0, Nat.shiftLeft_eq] at hhiv0
    have hsize : UScalar.size .U16 = 65536 := by rw [UScalar.size_def]; decide
    rw [hsize, show (8#i32).toNat = 8 by decide] at hhiv0
    rw [hhiv0, show (2 : Nat) ^ 8 = 256 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hi ||| UScalar.cast .U16 (x.val[at1.val]!), ?_, ?_⟩
  · unfold responder.read.be16
    rw [octet_spec x at_ h0, bind_ok]
    simp only [lift, bind_ok]
    rw [hshl, bind_ok, hat1, bind_ok, octet_spec x at1 h1, bind_ok]
    try simp only [lift, bind_ok]
  · rw [UScalar.val_or, hhiv, hc1, DnsFraming.be16_at x.val at_.val h]
    have hat : at1.val = at_.val + 1 := hat1v
    rw [hat]
    have hshift : (x.val[at_.val]!).val * 256 = (x.val[at_.val]!).val <<< 8 := by
      rw [Nat.shiftLeft_eq]
    rw [hat] at hb1
    rw [hshift, ← Nat.shiftLeft_add_eq_or_of_lt hb1, Nat.shiftLeft_eq]

theorem start_spec (q : Slice U8) (h12 : 12 ≤ q.val.length) :
    ∃ Q, responder.read.start q = ok Q ∧
      Q.id.val = Dns.be16 wire(q.val) 0 ∧ Q.flags.val = Dns.be16 wire(q.val) 2 ∧
      Q.qdcount.val = Dns.be16 wire(q.val) 4 ∧
      Q.questions.val = 0 ∧ Q.opts.val = 0 := by
  obtain ⟨i, hi, hiv⟩ := be16_spec q 0#usize (by simp; omega)
  obtain ⟨f, hf, hfv⟩ := be16_spec q 2#usize (by simp; omega)
  obtain ⟨c, hc, hcv⟩ := be16_spec q 4#usize (by simp; omega)
  refine ⟨_, by unfold responder.read.start; simp [hi, hf, hc]; rfl, hiv, hfv, hcv, rfl, rfl⟩

/-! ## One event -/

theorem take_spec (query : responder.read.Query) (ev : fictionet_proto_dns.dns_message.Event)
    (hq : query.questions.val + 1 ≤ Usize.max) (ho : query.opts.val + 1 ≤ Usize.max) :
    ∃ query', responder.read.take query ev = ok query' ∧
      query'.id = query.id ∧ query'.flags = query.flags ∧ query'.qdcount = query.qdcount ∧
      query'.questions.val ≤ query.questions.val + 1 ∧ query'.opts.val ≤ query.opts.val + 1 := by
  unfold responder.read.take
  cases ev with
  | Header _ => exact ⟨query, rfl, rfl, rfl, rfl, by omega, by omega⟩
  | Question asked =>
    obtain ⟨n, hn, hnv⟩ := usize_succ query.questions hq
    by_cases h0 : query.questions = 0#usize
    · have hn' := hn
      rw [h0] at hn'
      have h0v : query.questions.val = 0 := by simp [h0]
      simp only [h0, ↓reduceIte, bind_ok, hn']
      exact ⟨_, rfl, rfl, rfl, rfl, by simp; omega, by simp⟩
    · simp only [h0, ↓reduceIte, bind_ok, hn]
      exact ⟨_, rfl, rfl, rfl, rfl, by simp; omega, by simp⟩
  | Record sec record =>
    obtain ⟨n, hn, hnv⟩ := usize_succ query.opts ho
    cases sec
    · exact ⟨query, by simp, rfl, rfl, rfl, by omega, by omega⟩
    · exact ⟨query, by simp, rfl, rfl, rfl, by omega, by omega⟩
    · by_cases hk : record.kind = 41#u16
      · by_cases h0 : query.opts = 0#usize
        · have hn' := hn
          rw [h0] at hn'
          have h0v : query.opts.val = 0 := by simp [h0]
          simp only [bind_ok, hk, h0, decide_true, Bool.and_self, Bool.and_true, ↓reduceIte, hn']
          exact ⟨_, rfl, rfl, rfl, rfl, by simp, by simp; omega⟩
        · simp only [bind_ok, hk, h0, decide_true, Bool.and_self, Bool.and_true, ↓reduceIte, hn]
          exact ⟨_, rfl, rfl, rfl, rfl, by simp, by simp; omega⟩
      · exact ⟨query, by simp [hk], rfl, rfl, rfl, by omega, by omega⟩

/-! ## The reader's turns, as `DnsMessage.read_message_rfc` states them -/

/-- The state of `DnsMessage.read_message_rfc`'s fold: position, reader,
events, error, and whether the reader is done. -/
abbrev St := Usize × fictionet_proto_dns.dns_message.ReadMessage ×
  List fictionet_proto_dns.dns_message.Event × Option fictionet_proto_dns.dns_message.Error × Bool

/-- One turn of the fold in `DnsMessage.read_message_rfc`. -/
def step (msg : Slice U8) (st : St) (_ : Nat) : Result St :=
  if st.2.2.2.2 then ok st
  else do
    let (n, p1) ← fictionet_proto_dns.dns_message.ReadMessage.Insts.Fictionet_codecParseBytewise.run
      st.2.1 (Slice.drop msg st.1)
    let pos1 := core.num.Usize.saturating_add st.1 n
    let (out, p2) ←
      fictionet_proto_dns.dns_message.ReadMessage.Insts.Fictionet_codecMachineSourceResultFedEventError.next p1
    match out with
    | some (.Ok (.More ev)) =>
      ok (pos1, p2, st.2.2.1 ++ [ev], none, false)
    | some (.Ok (.Last ev)) =>
      ok (pos1, p2, st.2.2.1 ++ [ev], none, true)
    | some (.Err e) =>
      ok (pos1, p2, st.2.2.1, some e, true)
    | none =>
      let (e, p3) ←
        fictionet_proto_dns.dns_message.ReadMessage.Insts.Fictionet_codecParseParseEventError.end p2
      match e with
      | .Ok () => ok (pos1, p3, st.2.2.1, none, true)
      | .Err err => ok (pos1, p3, st.2.2.1, some err, true)

theorem fold_done (msg : Slice U8) :
    ∀ (l : List Nat) (st : St), st.2.2.2.2 = true → List.foldlM (step msg) st l = ok st := by
  intro l
  induction l with
  | nil => intro st _; rfl
  | cons x l ih =>
    intro st h
    have hs : step msg st x = ok st := by simp [step, h]
    simp only [List.foldlM_cons, hs]
    change Aeneas.Std.bind (ok st) (fun init => List.foldlM (step msg) init l) = ok st
    rw [bind_ok]
    exact ih st h

/-- How the responder's loop state stands to the fold's. -/
def Rel (reader : fictionet_proto_dns.dns_message.ReadMessage) (pos events : Std.Usize)
    (ended : responder.read.Turn) (st : St) : Prop :=
  st.1 = pos ∧ st.2.1 = reader ∧ events.val = st.2.2.1.length ∧
  ((ended = .More ∧ st.2.2.2.2 = false ∧ st.2.2.2.1 = none) ∨
   (ended = .Last ∧ st.2.2.2.2 = true ∧ st.2.2.2.1 = none) ∨
   (ended = .Failed ∧ st.2.2.2.2 = true ∧ st.2.2.2.1.isSome = true))

/-- The rest of the query from `pos`, as the responder takes it. -/
theorem rest_eq (q : Slice U8) (pos : Std.Usize) :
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

/-- One turn: when the reader is not done, the responder's loop takes the
same step as the fold. -/
theorem loop_step (q : Slice U8) (turns turn : Std.Usize)
    (reader : fictionet_proto_dns.dns_message.ReadMessage) (query : responder.read.Query)
    (pos events : Std.Usize) (evs : List fictionet_proto_dns.dns_message.Event) (s1 : St) (x : Nat)
    (hlt : turn.val < turns.val) (hturns : turns.val ≤ Usize.max)
    (hev : events.val = evs.length) (hstep : step q (pos, reader, evs, none, false) x = ok s1)
    (hqe : query.questions.val ≤ events.val) (hoe : query.opts.val ≤ events.val)
    (het : events.val ≤ turn.val) :
    ∃ query1 events1 ended1 turn1,
      responder.read.read_loop q reader query pos events .More turns turn =
        responder.read.read_loop q s1.2.1 query1 s1.1 events1 ended1 turns turn1 ∧
      turn1.val = turn.val + 1 ∧
      Rel s1.2.1 s1.1 events1 ended1 s1 ∧
      query1.id = query.id ∧ query1.flags = query.flags ∧ query1.qdcount = query.qdcount ∧
      query1.questions.val ≤ events1.val ∧ query1.opts.val ≤ events1.val ∧
      events1.val ≤ events.val + 1 := by
  have hltu : turn < turns := by scalar_tac
  obtain ⟨turn1, hturn1, hturn1v⟩ := usize_succ turn (by omega)
  simp only [step, Bool.false_eq_true, ↓reduceIte] at hstep
  obtain ⟨⟨n, r1⟩, hrun, hstep⟩ := bind_eq_ok hstep
  try simp only at hstep
  obtain ⟨⟨o, r2⟩, hnext, hstep⟩ := bind_eq_ok hstep
  try simp only at hstep
  have hev1 : events.val + 1 ≤ Usize.max := by omega
  obtain ⟨events2, hev2, hev2v⟩ := usize_succ events hev1
  have hq1 : query.questions.val + 1 ≤ Usize.max := by omega
  have ho1 : query.opts.val + 1 ≤ Usize.max := by omega
  rw [responder.read.read_loop.eq_1]
  simp only [hltu, ↓reduceIte, bind_ok]
  rw [rest_eq q pos, bind_ok, hrun, bind_ok]
  simp only [lift, bind_ok]
  cases o with
  | none =>
    try simp only at hstep
    obtain ⟨⟨e, r3⟩, hendr, hstep⟩ := bind_eq_ok hstep
    try simp only at hstep
    cases e with
    | Ok u =>
      have h2 := Result.ok.injEq.mp hstep
      subst h2
      refine ⟨query, events, .Last, turn1, by simp [hnext, hendr, hturn1], hturn1v,
        ⟨rfl, rfl, hev, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, rfl, rfl, rfl, hqe, hoe, by omega⟩
    | Err err =>
      have h2 := Result.ok.injEq.mp hstep
      subst h2
      refine ⟨query, events, .Failed, turn1, by simp [hnext, hendr, hturn1], hturn1v,
        ⟨rfl, rfl, hev, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, rfl, rfl, rfl, hqe, hoe, by omega⟩
  | some res =>
    cases res with
    | Err err =>
      have h2 := Result.ok.injEq.mp hstep
      subst h2
      refine ⟨query, events, .Failed, turn1, by simp [hnext, hturn1], hturn1v,
        ⟨rfl, rfl, hev, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, rfl, rfl, rfl, hqe, hoe, by omega⟩
    | Ok f =>
      cases f with
      | More ev =>
        have h2 := Result.ok.injEq.mp hstep
        subst h2
        obtain ⟨query', htake, hid, hfl, hqd, hqs, hos⟩ := take_spec query ev hq1 ho1
        refine ⟨query', events2, .More, turn1, by simp [hnext, htake, hev2, hturn1], hturn1v,
          ⟨rfl, rfl, by simp [hev2v, hev], Or.inl ⟨rfl, rfl, rfl⟩⟩, hid, hfl, hqd,
          by omega, by omega, by omega⟩
      | Last ev =>
        have h2 := Result.ok.injEq.mp hstep
        subst h2
        obtain ⟨query', htake, hid, hfl, hqd, hqs, hos⟩ := take_spec query ev hq1 ho1
        refine ⟨query', events2, .Last, turn1, by simp [hnext, htake, hev2, hturn1], hturn1v,
          ⟨rfl, rfl, by simp [hev2v, hev], Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, hid, hfl, hqd,
          by omega, by omega, by omega⟩

theorem fold_nil (q : Slice U8) (st sF : St) (h : List.foldlM (step q) st [] = ok sF) : sF = st := by
  have : (List.foldlM (step q) st [] : Result St) = ok st := rfl
  rw [this, ok.injEq] at h
  exact h.symm

/-- A reader that is done stays where it is. -/
theorem loop_done (q : Slice U8) (turns turn : Std.Usize)
    (reader : fictionet_proto_dns.dns_message.ReadMessage) (query : responder.read.Query)
    (pos events : Std.Usize) (ended : responder.read.Turn) (hne : ended ≠ .More) :
    responder.read.read_loop q reader query pos events ended turns turn =
      ok (reader, query, pos, events, ended) := by
  unfold responder.read.read_loop
  cases ended with
  | More => exact absurd rfl hne
  | Last => simp
  | Failed => simp

/-- The whole loop follows the fold to its end. -/
theorem loop_spec (q : Slice U8) (turns : Std.Usize) (hturns : turns.val ≤ Usize.max) :
    ∀ (l : List Nat) (st sF : St) (reader : fictionet_proto_dns.dns_message.ReadMessage)
      (query : responder.read.Query) (pos events : Std.Usize) (ended : responder.read.Turn)
      (turn : Std.Usize),
      List.foldlM (step q) st l = ok sF →
      turn.val + l.length = turns.val →
      Rel reader pos events ended st →
      query.questions.val ≤ events.val → query.opts.val ≤ events.val → events.val ≤ turn.val →
      ∃ query' events' ended',
        responder.read.read_loop q reader query pos events ended turns turn =
          ok (sF.2.1, query', sF.1, events', ended') ∧
        Rel sF.2.1 sF.1 events' ended' sF ∧
        query'.id = query.id ∧ query'.flags = query.flags ∧ query'.qdcount = query.qdcount := by
  intro l
  induction l with
  | nil =>
    intro st sF reader query pos events ended turn hfold hlen hrel _ _ _
    have hsF := fold_nil q st sF hfold
    subst hsF
    have hge : ¬ (turn < turns) := by simp at hlen; scalar_tac
    obtain ⟨p, r, evs, err, dn⟩ := sF
    obtain ⟨rfl, rfl, hev, hend⟩ := hrel
    refine ⟨query, events, ended, ?_, ⟨rfl, rfl, hev, hend⟩, rfl, rfl, rfl⟩
    unfold responder.read.read_loop
    simp [hge]
  | cons x l ih =>
    intro st sF reader query pos events ended turn hfold hlen hrel hqe hoe het
    have hlt : turn.val < turns.val := by simp at hlen; omega
    change Aeneas.Std.bind (step q st x) (fun s => List.foldlM (step q) s l) = ok sF at hfold
    obtain ⟨s1, hs1, hfold'⟩ := bind_eq_ok hfold
    obtain ⟨p, r, evs, err, dn⟩ := st
    obtain ⟨rfl, rfl, hev, hend⟩ := hrel
    rcases hend with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, herr⟩ | ⟨rfl, rfl, herr⟩
    · obtain ⟨query1, events1, ended1, turn1, heq, hturn1, hrel1, hid, hfl, hqd, hq1, ho1, he1⟩ :=
        loop_step q turns turn r query p events evs s1 x hlt hturns hev hs1 hqe hoe het
      obtain ⟨query', events', ended', hloop, hrelF, hid', hfl', hqd'⟩ :=
        ih s1 sF s1.2.1 query1 s1.1 events1 ended1 turn1 hfold' (by simp at hlen; omega) hrel1
          hq1 ho1 (by omega)
      exact ⟨query', events', ended', by rw [heq, hloop], hrelF, by rw [hid', hid],
        by rw [hfl', hfl], by rw [hqd', hqd]⟩
    all_goals
      have hs : step q (p, r, evs, err, true) x = ok (p, r, evs, err, true) := by simp [step]
      rw [hs, ok.injEq] at hs1
      subst hs1
      rw [fold_done q l _ rfl, ok.injEq] at hfold'
      subst hfold'
      refine ⟨query, events, _, loop_done q turns turn _ query _ events _ (by simp),
        ⟨rfl, rfl, hev, ?_⟩, rfl, rfl, rfl⟩
      first
        | exact Or.inr (Or.inl ⟨rfl, rfl, herr⟩)
        | exact Or.inr (Or.inr ⟨rfl, rfl, herr⟩)

/-! ## The whole read -/

/-- RFC 1035 4.1.1: `read` returns on every query of at least a header; the
query's ID, flag word and QDCOUNT are the header's; it saw OPT exactly when
`Dns.optScan` finds one (RFC 6891 6.1.1); it took the query whole exactly when
the query decodes. -/
theorem read_rfc (q : Slice U8) (hmax : q.val.length + 65600 ≤ Usize.max)
    (h12 : 12 ≤ q.val.length) :
    ∃ Q, responder.read.read q = ok Q ∧
      Q.id.val = Dns.be16 wire(q.val) 0 ∧ Q.flags.val = Dns.be16 wire(q.val) 2 ∧
      Q.qdcount.val = Dns.be16 wire(q.val) 4 ∧
      Q.opt_present = decide ((Dns.optScan true wire(q.val)).count > 0) ∧
      (Q.whole = true ↔ ∃ m, Dns.decodeLenient wire(q.val) = .ok m) := by
  obtain ⟨p0, posF, pF, evs, errOpt, hp0, hfold, hopt, -, ⟨res, -, hres, hdec⟩, -⟩ :=
    DnsMessage.read_message_rfc q hmax
  subst hres
  have hfold' : List.foldlM (step q) (0#usize, p0, [], none, false)
      (List.range (q.val.length + 2)) = ok (posF, pF, evs, errOpt, true) := hfold
  obtain ⟨Q0, hstart, hid, hfl, hqd, hqs, hos⟩ := start_spec q h12
  obtain ⟨turns, hturns, hturnsv⟩ := ok_of_spec (UScalar.add_spec (x := Slice.len q) (y := 2#usize)
    (by scalar_tac))
  have hturnsv' : turns.val = q.val.length + 2 := by simpa using hturnsv
  obtain ⟨query', events', ended', hloop, hrelF, hid', hfl', hqd'⟩ :=
    loop_spec q turns (by omega) (List.range (q.val.length + 2)) _ _ p0 Q0 0#usize 0#usize
      .More 0#usize hfold' (by simp [hturnsv']) ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      (by simp [hqs]) (by simp [hos]) (by simp)
  obtain ⟨-, -, hev, hend⟩ := hrelF
  have hend' : (ended' = .Last ∧ errOpt = none) ∨ (ended' = .Failed ∧ errOpt.isSome = true) := by
    rcases hend with ⟨-, h, -⟩ | ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
    · cases h
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hb : ∃ b, (match ended' with
      | responder.read.Turn.More => ok false
      | responder.read.Turn.Last => ok true
      | responder.read.Turn.Failed => ok false : Result Bool) = ok b ∧
      (b = true ↔ errOpt = none) := by
    rcases hend' with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact ⟨true, rfl, by simp [h]⟩
    · refine ⟨false, rfl, ?_⟩
      cases errOpt <;> simp_all
  obtain ⟨b, hbm, hbiff⟩ := hb
  refine ⟨{ query' with
      whole := ((b && decide (posF = Slice.len q)) && decide (events' > 0#usize)),
      opt_present := decide ((Dns.optScan true wire(q.val)).count > 0) }, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · unfold responder.read.read
    rcases hend' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp only [ok.injEq] at hbm <;> subst hbm <;>
      simp [hp0, hstart, hturns, hloop, hopt]
  · simp [hid', hid]
  · simp [hfl', hfl]
  · simp [hqd', hqd]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
    rw [hbiff]
    have hpos : posF = Slice.len q ↔ posF.val = q.val.length := by
      constructor
      · intro h; rw [h]; simp
      · intro h; scalar_tac
    have hevp : 0#usize < events' ↔ evs ≠ [] := by
      rw [ne_eq, ← List.length_eq_zero_iff]
      constructor
      · intro h; scalar_tac
      · intro h; scalar_tac
    rw [hpos, hevp]
    cases hd : Dns.decodeLenient wire(q.val) with
    | ok m =>
      rw [hd] at hdec
      obtain ⟨he, hp, h, evsQ, evsAn, evsNs, evsAr, hevs, -⟩ := hdec
      exact ⟨fun _ => ⟨m, rfl⟩, fun _ => ⟨⟨he, hp⟩, by rw [hevs]; simp⟩⟩
    | error e =>
      rw [hd] at hdec
      constructor
      · rintro ⟨⟨he, hp⟩, hne⟩
        rcases hdec with h | h | h
        · rw [he] at h; cases h
        · exact absurd hp h
        · exact absurd h hne
      · rintro ⟨m, hm⟩; cases hm

end DnsResponderRead
