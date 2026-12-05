import Http1Engine.Lemmas.Runs.ClientReport
import Http1Engine.Lemmas.Rules.Client
import Http1Engine.Lemmas.LengthBody.Assembly
import Http1Engine.Lemmas.LengthBody.Run
import Http1DecoderHeadStep
import Http1DecoderRespStep
import Http1DecoderRequest
import Http1DecoderResponse
import Table

/-! # Common machinery for engine runs

Shared lemmas used by both the server and client engine run proofs:
- trace-append helpers for `ServerTraceOk` and `ClientTraceOk`, and `RulesInv`
  from `Rules::new` with any initial recovery gate;
- `method_facts` extended with `AskedOf` and `idempotentMethodKnown`;
- decoder metadata preservation (`server`, `config`, `head_bounds`,
  `trailer_bounds`) and body-state guarantees (`Decoder::step` outside `Head`
  never re-enters `Head` and emits only body events; `EndBody` and `BrokenBody`
  always stop; `Decoder::step` on an empty slice in `Head` is a no-op);
- the exchange table invariant `ExchangesOk`, guaranteeing `Http1::insert` never
  overruns when `rules.pending < PENDING` and `Http1::drop_oldest` preserves the
  correspondence between `exchanges` and `rules`;
- small field-preservation lemmas for the engine's helper functions. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec
open Http1EngineLengthBody (ok_eq_ok Ok Pushed olen octets_len octets_bytes tail_len room_spec
  emit_spec madeOf madeOf_pushed uadd_ok usub_ok)

namespace Http1EngineRuns

set_option autoImplicit false

/-! ## Trace append helpers -/

theorem server_new_inv_any {P : Usize} (ch : Choices) (b : Bool) (hP : 0 < P.val)
    (r : connection.Rules P) (h : connection.Rules.new P b = ok r) :
    Http1EngineRules.RulesInv ch r [] := by
  unfold connection.Rules.new at h
  have h := ok_eq_ok.mp h
  subst h
  refine ⟨hP, by simpa using hP, by simp, fun _ => ⟨rfl, by simp [Http1EngineRules.finalCount],
    by simp [Http1EngineRules.recvCount], fun k hk => ?_, by simp, by simp, fun j => ?_,
    fun k hk => ?_, fun k hk => ?_⟩,
    fun _ _ _ _ h => (by simp at h), fun _ _ _ _ _ _ _ h => (by simp at h),
    fun _ _ _ h => (by simp at h), fun _ h => (by simp at h), fun _ h => (by simp at h),
    fun _ h => (by simp at h), fun h => (by cases h), fun _ => ⟨by simp, by simp⟩⟩
  · simp at hk
  · simp [ServerEvent.answered, Http1EngineRules.finalCount]
  · simp at hk
  · simp at hk

theorem serverTraceOk_snoc_of {ch : Choices} {p : Bool} {safe : Bytes → Bool}
    {log : List ServerEvent} {e : ServerEvent}
    (h1 : ServerTraceOk ch p safe log) (h2 : ServerStepOk ch p safe log e) :
    ServerTraceOk ch p safe (log ++ [e]) :=
  (serverTraceOk_snoc ch p safe log e).mpr ⟨h1, h2⟩

theorem serverTraceOk_snoc2_of {ch : Choices} {p : Bool} {safe : Bytes → Bool}
    {log : List ServerEvent} {e1 e2 : ServerEvent}
    (h0 : ServerTraceOk ch p safe log)
    (h1 : ServerStepOk ch p safe log e1)
    (h2 : ServerStepOk ch p safe (log ++ [e1]) e2) :
    ServerTraceOk ch p safe (log ++ [e1, e2]) := by
  have := serverTraceOk_snoc_of (serverTraceOk_snoc_of h0 h1) h2
  simpa [List.append_assoc] using this

theorem clientTraceOk_snoc_of {ch : Choices} {retry p : Bool}
    {log : List ClientEvent} {e : ClientEvent}
    (h1 : ClientTraceOk ch retry p log) (h2 : ClientStepOk ch retry p log e) :
    ClientTraceOk ch retry p (log ++ [e]) :=
  (clientTraceOk_snoc ch retry p log e).mpr ⟨h1, h2⟩

theorem clientTraceOk_snoc2_of {ch : Choices} {retry p : Bool}
    {log : List ClientEvent} {e1 e2 : ClientEvent}
    (h0 : ClientTraceOk ch retry p log)
    (h1 : ClientStepOk ch retry p log e1)
    (h2 : ClientStepOk ch retry p (log ++ [e1]) e2) :
    ClientTraceOk ch retry p (log ++ [e1, e2]) := by
  have := clientTraceOk_snoc_of (clientTraceOk_snoc_of h0 h1) h2
  simpa [List.append_assoc] using this

theorem client_half_close_spec {P : Usize} (ch : Choices) (retry : Bool)
    {r : connection.Rules P} {log : List ClientEvent}
    (hI : Http1EngineRules.ClientInv retry ch r log) (r' : connection.Rules P)
    (h : connection.Rules.half_close r = ok r') :
    Http1EngineRules.ClientInv retry ch r' log := by
  unfold connection.Rules.half_close at h
  simp only [ok_eq_ok] at h
  subst h
  exact ⟨hI.pos, hI.start, hI.pend, fun a b => (hI.live a b).of_rows rfl rfl rfl rfl (fun _ => rfl),
    fun h => (by cases h), fun _ h => (by cases h), hI.gateOpen⟩

/-! ## Method facts for the client -/

theorem str_PUT : str "PUT" = Http1ChunkLine.specBytes [80#u8, 85#u8, 84#u8] := by decide
theorem str_DELETE : str "DELETE" = Http1ChunkLine.specBytes [68#u8, 69#u8, 76#u8, 69#u8, 84#u8, 69#u8] := by
  decide

theorem method_facts_client (m : Slice U8) :
    ∃ asked safe idem, rules.method_facts m = ok (asked, safe, idem) ∧
      Http1EngineRules.AskedOf (Http1Bridge.sb m) asked ∧
      safe = safeMethodKnown (fun _ => false) (Http1Bridge.sb m) ∧
      idem = idempotentMethodKnown (fun _ => false) (Http1Bridge.sb m) := by
  obtain ⟨asked, safe, idem, hmf, hask, hsafe⟩ := method_facts_spec m
  refine ⟨asked, safe, idem, hmf, ?_, hsafe, ?_⟩
  · rw [hask]
    constructor
    · by_cases hH : Http1Bridge.sb m = str "HEAD"
      · simp [hH]
      · by_cases hC : Http1Bridge.sb m = str "CONNECT"
        · simp [hC]
        · simp [hH, hC]
    · by_cases hH : Http1Bridge.sb m = str "HEAD"
      · have hne : str "HEAD" ≠ str "CONNECT" := by decide
        simp [hH, hne]
      · by_cases hC : Http1Bridge.sb m = str "CONNECT"
        · have hne : str "CONNECT" ≠ str "HEAD" := by decide
          simp [hC, hne]
        · simp [hH, hC]
  · unfold rules.method_facts at hmf
    simp only [Http1Bridge.Head.asked_spec, exact_spec, lift, bind_ok, Std.Array.val_to_slice,
      Std.Array.make_val, ok_eq_ok, Prod.mk.injEq] at hmf
    obtain ⟨-, hs, hi⟩ := hmf
    rw [← hi, hs, hsafe]
    have eP := sb_eq_iff m [80#u8, 85#u8, 84#u8]
    have eD := sb_eq_iff m [68#u8, 69#u8, 76#u8, 69#u8, 84#u8, 69#u8]
    rw [← str_PUT] at eP
    rw [← str_DELETE] at eD
    unfold idempotentMethodKnown
    by_cases hS : safeMethodKnown (fun _ => false) (Http1Bridge.sb m) = true
    · simp [hS]
    · simp only [Bool.not_eq_true] at hS
      by_cases hP : Http1Bridge.sb m = str "PUT"
      · simp [eP.mpr hP, hP]
      · by_cases hD : Http1Bridge.sb m = str "DELETE"
        · simp [eD.mpr hD, hD]
        · have nP : ¬ m.val = [80#u8, 85#u8, 84#u8] := fun h => hP (eP.mp h)
          have nD : ¬ m.val = [68#u8, 69#u8, 76#u8, 69#u8, 84#u8, 69#u8] := fun h => hD (eD.mp h)
          simp [hS, nP, nD, hP, hD]

theorem asked_of_askedOf (m : Slice U8) (asked : fictionet_proto_http1.http1.head.Asked)
    (h : Http1EngineRules.AskedOf (Http1Bridge.sb m) asked) :
    fictionet_proto_http1.http1.head.asked m = ok asked := by
  rw [Http1Bridge.Head.asked_spec]
  congr 1
  cases asked with
  | Head =>
    have hH : Http1Bridge.sb m = str "HEAD" := h.1.mp rfl
    simp [hH]
  | Connect =>
    have hC : Http1Bridge.sb m = str "CONNECT" := h.2.mp rfl
    have hne : str "CONNECT" ≠ str "HEAD" := by decide
    simp [hC, hne]
  | Other =>
    have nH : Http1Bridge.sb m ≠ str "HEAD" := fun e => by cases h.1.mpr e
    have nC : Http1Bridge.sb m ≠ str "CONNECT" := fun e => by cases h.2.mpr e
    simp [nH, nC]

theorem slice_of_bytes (m : Bytes) (hm : m.length ≤ Usize.max) :
    ∃ sl : Slice U8, Http1Bridge.sb sl = m := by
  let l : List U8 := m.map fun b =>
    U8.ofNatCore b.toNat (by have := b.toNat_lt; change b.toNat < 2 ^ 8; omega)
  have hl : l.length ≤ Usize.max := by simpa [l] using hm
  refine ⟨Slice.from l hl, ?_⟩
  unfold Http1Bridge.sb Http1ChunkLine.specBytes Http1ChunkLine.specByte
  rw [Slice.from_val]
  simp only [l, List.map_map]
  have hid : ((fun x : U8 => UInt8.ofNat x.val) ∘
      fun b : UInt8 => U8.ofNatCore b.toNat (by have := b.toNat_lt; change b.toNat < 2 ^ 8; omega)) =
      id := by
    funext b
    simp
  rw [hid, List.map_id]

/-! ## Decoder metadata and body-state invariants -/

section DecoderLemmas

open fictionet_proto_http1

variable {HEAD LINES : Usize}

/-- Fields of `Decoder` that never change after construction. -/
structure DecoderMeta (d d' : http1.decoder.Decoder HEAD LINES) : Prop where
  server : d'.server = d.server
  config : d'.config = d.config
  head_bounds : d'.head_bounds = d.head_bounds
  trailer_bounds : d'.trailer_bounds = d.trailer_bounds

theorem DecoderMeta.refl (d : http1.decoder.Decoder HEAD LINES) : DecoderMeta d d :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem DecoderMeta.trans {d1 d2 d3 : http1.decoder.Decoder HEAD LINES}
    (h1 : DecoderMeta d1 d2) (h2 : DecoderMeta d2 d3) : DecoderMeta d1 d3 :=
  ⟨h2.server.trans h1.server, h2.config.trans h1.config,
   h2.head_bounds.trans h1.head_bounds, h2.trailer_bounds.trans h1.trailer_bounds⟩

theorem decoder_request_meta (d d' : http1.decoder.Decoder HEAD LINES)
    (h : http1.decoder.Decoder.impl.request d = ok d') :
    DecoderMeta d d' ∧ d'.state = .Head := by
  unfold http1.decoder.Decoder.impl.request http1.decoder.Decoder.begin at h
  ok_simp h
  obtain ⟨_, -, h⟩ := h
  subst h
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

theorem decoder_response_meta (d d' : http1.decoder.Decoder HEAD LINES)
    (a : http1.head.Asked) (h : http1.decoder.Decoder.impl.response d a = ok d') :
    DecoderMeta d d' ∧ d'.state = .Head ∧ d'.asked = a := by
  unfold http1.decoder.Decoder.impl.response http1.decoder.Decoder.begin at h
  ok_simp h
  obtain ⟨_, -, h⟩ := h
  subst h
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

theorem scan_meta (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (b : http1.lines.Bounds) {x : http1.lines.Found × Usize}
    {d1 : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.scan d rest b = ok (x, d1)) : DecoderMeta d d1 := by
  unfold http1.decoder.Decoder.scan at h
  invert h
  all_goals
    simp only [ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem enter_meta (d : http1.decoder.Decoder HEAD LINES) (k : http1.head.BodyKind)
    (out : http1.decoder.Step) {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (h : http1.decoder.Decoder.enter d k out = ok (d1, o1)) :
    DecoderMeta d d1 := by
  cases k <;> simp only [http1.decoder.Decoder.enter, http1.decoder.Decoder.chunk_line] at h
  all_goals
    invert h
    all_goals
      simp only [ok_eq_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem request_done_meta (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (found : http1.lines.Found) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (h : http1.decoder.Decoder.request_done d rest found out = ok (d1, o1)) :
    DecoderMeta d d1 := by
  unfold http1.decoder.Decoder.request_done at h
  ok_simp h
  obtain ⟨_, -, rh, a, verdict, -, h⟩ := h
  cases verdict with
  | Head =>
    dsimp only at h
    have hm := enter_meta _ _ _ h
    exact ⟨hm.server, hm.config, hm.head_bounds, hm.trailer_bounds⟩
  | Rejected _ =>
    simp only [http1.decoder.Decoder.stop, ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  | Unfinished =>
    simp only [ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem response_done_meta (d : http1.decoder.Decoder HEAD LINES) (rest : Slice U8)
    (found : http1.lines.Found) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (h : http1.decoder.Decoder.response_done d rest found out = ok (d1, o1)) :
    DecoderMeta d d1 := by
  unfold http1.decoder.Decoder.response_done at h
  cases found with
  | End _ =>
    dsimp only at h
    ok_simp h
    obtain ⟨_, -, _, -, _, -, _, _, _, _, _, -, _, -, _, _, -, read, _, _, -, h⟩ := h
    cases read with
    | Ok _ =>
      dsimp only at h
      have hm := enter_meta _ _ _ h
      exact ⟨hm.server, hm.config, hm.head_bounds, hm.trailer_bounds⟩
    | Err _ =>
      simp only [http1.decoder.Decoder.stop, ok_eq_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  | _ =>
    simp only [http1.decoder.Decoder.stop, ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem head_meta (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (h : http1.decoder.Decoder.head d seg out = ok (g, d1, o1)) :
    DecoderMeta d d1 := by
  unfold http1.decoder.Decoder.head at h
  ok_simp h
  obtain ⟨rest, -, b, -, h⟩ := h
  split at h
  · ok_simp h; obtain ⟨-, rfl, -⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
  · ok_simp h
    obtain ⟨found, taken, d2, hscan, d3, hd3, i, -, b1, -, h⟩ := h
    have m2 := scan_meta d _ _ hscan
    have m3 : DecoderMeta d d3 := by
      split at hd3 <;> (ok_simp hd3; subst hd3; exact ⟨m2.server, m2.config, m2.head_bounds, m2.trailer_bounds⟩)
    split at h
    · ok_simp h; obtain ⟨-, rfl, -⟩ := h; exact m3
    · split at h
      · ok_simp h; obtain ⟨d4, o4, hdone, -, rfl, -⟩ := h
        exact m3.trans (request_done_meta _ _ _ _ hdone)
      · ok_simp h; obtain ⟨d4, o4, hdone, -, rfl, -⟩ := h
        exact m3.trans (response_done_meta _ _ _ _ hdone)

theorem content_meta (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) (left : U64) {left' : U64}
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (h : http1.decoder.Decoder.content d seg out left = ok (left', d1, o1)) :
    d1 = d := by
  unfold http1.decoder.Decoder.content at h
  invert h
  all_goals
    simp only [ok_eq_ok, Prod.mk.injEq] at h
    exact h.2.1.symm

/-- What a body move of `Decoder::advance` keeps: metadata, non-`Head` state,
body events, every `EndBody`/`BrokenBody` stops, unstopped moves stay unstopped,
and on a server an unstopped body never stops without an event. -/
def BodyAdvOk (d d1 : http1.decoder.Decoder HEAD LINES) (g : Bool)
    (o1 : http1.decoder.Step) : Prop :=
  DecoderMeta d d1 ∧ d1.state ≠ .Head ∧
  (g = true → o1.event = none ∧ o1.stop = none) ∧
  Http1DecoderBody.BodyEvent o1.event ∧
  (o1.event = some .EndBody → o1.stop ≠ none) ∧
  (∀ e, o1.event = some (.BrokenBody e) → o1.stop ≠ none) ∧
  ((∀ a, d.state ≠ .Stopped a) → o1.stop = none → ∀ a, d1.state ≠ .Stopped a) ∧
  (d.server = true → (∀ a, d.state ≠ .Stopped a) → o1.stop ≠ none → o1.event ≠ none) ∧
  (∀ sp, o1.event = some (.Content sp) → o1.stop = none) ∧
  ((∀ a, d.state ≠ .Stopped a) → o1.event = none → o1.stop ≠ none → o1.stop = some .Close)

theorem chunk_size_body (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (hev : out.event = none) (hstop : out.stop = none)
    (hns : d.state ≠ .Head)
    (h : http1.decoder.Decoder.chunk_size d seg out = ok (g, d1, o1)) :
    BodyAdvOk d d1 g o1 := by
  unfold http1.decoder.Decoder.chunk_size at h
  invert h
  all_goals
    simp only [ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Http1DecoderBody.BodyEvent, *]

theorem chunk_end_body (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) (after_cr : Bool) {g : Bool}
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (hev : out.event = none) (hstop : out.stop = none) (hns : d.state ≠ .Head)
    (h : http1.decoder.Decoder.chunk_end d seg out after_cr = ok (g, d1, o1)) :
    BodyAdvOk d d1 g o1 := by
  unfold http1.decoder.Decoder.chunk_end http1.decoder.Decoder.chunk_line at h
  invert h
  all_goals
    simp only [ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Http1DecoderBody.BodyEvent, *]

theorem trailers_body (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (hev : out.event = none) (hstop : out.stop = none)
    (hns : d.state ≠ .Head)
    (h : http1.decoder.Decoder.trailers d seg out = ok (g, d1, o1)) :
    BodyAdvOk d d1 g o1 := by
  unfold http1.decoder.Decoder.trailers at h
  ok_simp h
  obtain ⟨rest, -, b, -, h⟩ := h
  split at h
  · ok_simp h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, hns, by simp, Or.inl hev, by simp [hev], by simp [hev],
      fun hnst _ => hnst, fun _ _ hs => absurd hstop hs, by simp [hev], fun _ _ hs => absurd hstop hs⟩
  · ok_simp h
    obtain ⟨found, taken, d2, hscan, d3, hd3, i, -, bytes, -, b1, -, b2, -, i1, -, b3, -,
      tc, flaw, -, flaw1, -, h⟩ := h
    have m2 := scan_meta d _ _ hscan
    have hs2 : d2.state = d.state := Http1DecoderBody.scan_state _ _ _ hscan
    have m3 : DecoderMeta d d3 ∧ d3.state = d.state := by
      split at hd3 <;>
        (ok_simp hd3; subst hd3; exact ⟨⟨m2.server, m2.config, m2.head_bounds, m2.trailer_bounds⟩, hs2⟩)
    split at h
    · simp only [http1.decoder.Decoder.stop, Std.bind_ok, Http1DecoderBody.uncurry_eq,
        ok_eq_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨⟨m3.1.server, m3.1.config, m3.1.head_bounds, m3.1.trailer_bounds⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [Http1DecoderBody.BodyEvent]
    · cases found with
      | More =>
        simp only [ok_eq_ok, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨⟨m3.1.server, m3.1.config, m3.1.head_bounds, m3.1.trailer_bounds⟩,
          by simpa [m3.2] using hns, by simp, Or.inl hev, by simp [hev], by simp [hev],
          fun hnst _ => by simpa [m3.2] using hnst, fun _ _ hs => absurd hstop hs, by simp [hev],
          fun _ _ hs => absurd hstop hs⟩
      | End _ =>
        ok_simp h
        obtain ⟨b4, i2, a, a1, cnt, -, a2, sec, -, h⟩ := h
        split at h <;>
          (simp only [http1.decoder.Decoder.stop,
             Std.bind_ok, Http1DecoderBody.uncurry_eq, ok_eq_ok, Prod.mk.injEq] at h
           obtain ⟨rfl, rfl, rfl⟩ := h
           refine ⟨⟨m3.1.server, m3.1.config, m3.1.head_bounds, m3.1.trailer_bounds⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
           all_goals simp [Http1DecoderBody.BodyEvent])
      | _ =>
        dsimp only at h
        split at h
        · simp only [http1.decoder.Decoder.stop, Std.bind_ok, Http1DecoderBody.uncurry_eq,
            ok_eq_ok, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨⟨m3.1.server, m3.1.config, m3.1.head_bounds, m3.1.trailer_bounds⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals simp [Http1DecoderBody.BodyEvent]
        · rename_i hnsrv
          simp only [http1.decoder.Decoder.give_up, Std.bind_ok, Http1DecoderBody.uncurry_eq,
            ok_eq_ok, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨⟨m3.1.server, m3.1.config, m3.1.head_bounds, m3.1.trailer_bounds⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals first
            | (intro hds; exact absurd (m3.1.server.trans hds) hnsrv)
            | simp [Http1DecoderBody.BodyEvent, hev]

theorem advance_meta_body (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    (out : http1.decoder.Step) {g : Bool} {d1 : http1.decoder.Decoder HEAD LINES}
    {o1 : http1.decoder.Step} (hev : out.event = none) (hstop : out.stop = none)
    (h : http1.decoder.Decoder.advance d seg out = ok (g, d1, o1)) :
    DecoderMeta d d1 ∧ (d.state ≠ .Head → BodyAdvOk d d1 g o1) := by
  unfold http1.decoder.Decoder.advance at h
  split at h
  · exact ⟨head_meta d seg out h, fun hne => absurd ‹d.state = .Head› hne⟩
  · ok_simp h
    obtain ⟨rest, d2, o2, hc, h⟩ := h
    have e2 := content_meta d seg out _ hc
    have hm := Http1DecoderBody.content_move d seg out _ hev hc
    have hno : o2.event ≠ some .EndBody ∧ (∀ e, o2.event ≠ some (.BrokenBody e)) ∧ o2.stop = none := by
      unfold http1.decoder.Decoder.content at hc
      invert hc <;>
        (simp only [ok_eq_ok, Prod.mk.injEq] at hc; obtain ⟨-, -, rfl⟩ := hc; simp [hev, hstop])
    subst e2
    split at h <;>
      (ok_simp h; obtain ⟨rfl, rfl, rfl⟩ := h
       exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨⟨rfl, rfl, rfl, rfl⟩, by simp, hm.1, hm.2,
         fun he => absurd he hno.1, fun e he => absurd he (hno.2.1 e),
         fun _ _ _ => by simp, fun _ _ hs => absurd hno.2.2 hs, fun _ _ => hno.2.2,
         fun _ _ hs => absurd hno.2.2 hs⟩⟩)
  · have hb := chunk_size_body d seg out hev hstop (by simp [‹d.state = _›]) h
    exact ⟨hb.1, fun _ => hb⟩
  · ok_simp h
    obtain ⟨rest, d2, o2, hc, h⟩ := h
    have e2 := content_meta d seg out _ hc
    have hm := Http1DecoderBody.content_move d seg out _ hev hc
    have hno : o2.event ≠ some .EndBody ∧ (∀ e, o2.event ≠ some (.BrokenBody e)) ∧ o2.stop = none := by
      unfold http1.decoder.Decoder.content at hc
      invert hc <;>
        (simp only [ok_eq_ok, Prod.mk.injEq] at hc; obtain ⟨-, -, rfl⟩ := hc; simp [hev, hstop])
    subst e2
    split at h <;>
      (ok_simp h; obtain ⟨rfl, rfl, rfl⟩ := h
       exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨⟨rfl, rfl, rfl, rfl⟩, by simp, hm.1, hm.2,
         fun he => absurd he hno.1, fun e he => absurd he (hno.2.1 e),
         fun _ _ _ => by simp, fun _ _ hs => absurd hno.2.2 hs, fun _ _ => hno.2.2,
         fun _ _ hs => absurd hno.2.2 hs⟩⟩)
  · have hb := chunk_end_body d seg out _ hev hstop (by simp [‹d.state = _›]) h
    exact ⟨hb.1, fun _ => hb⟩
  · have hb := trailers_body d seg out hev hstop (by simp [‹d.state = _›]) h
    exact ⟨hb.1, fun _ => hb⟩
  · ok_simp h
    obtain ⟨rest, d2, o2, hc, h⟩ := h
    have e2 := content_meta d seg out _ hc
    have hm := Http1DecoderBody.content_move d seg out _ hev hc
    have hno : o2.event ≠ some .EndBody ∧ (∀ e, o2.event ≠ some (.BrokenBody e)) ∧ o2.stop = none := by
      unfold http1.decoder.Decoder.content at hc
      invert hc <;>
        (simp only [ok_eq_ok, Prod.mk.injEq] at hc; obtain ⟨-, -, rfl⟩ := hc; simp [hev, hstop])
    obtain ⟨rfl, rfl, rfl⟩ := h
    subst e2
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun hns => ⟨⟨rfl, rfl, rfl, rfl⟩, hns, hm.1, hm.2,
      fun he => absurd he hno.1, fun e he => absurd he (hno.2.1 e),
      fun hnst _ => hnst, fun _ _ hs => absurd hno.2.2 hs, fun _ _ => hno.2.2,
      fun _ _ hs => absurd hno.2.2 hs⟩⟩
  · simp only [http1.decoder.Decoder.finish, http1.decoder.Decoder.stop, Std.bind_ok,
      uncurry_apply_pair, ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨⟨rfl, rfl, rfl, rfl⟩, by simp, by simp,
      by simp [Http1DecoderBody.BodyEvent], by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
  · rename_i after hst
    simp only [ok_eq_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun hns => ⟨⟨rfl, rfl, rfl, rfl⟩, hns, by simp, Or.inl hev,
      by simp [hev], by simp [hev], fun hnst _ => absurd hst (hnst after),
      fun _ hnst _ => absurd hst (hnst after), by simp [hev],
      fun hnst _ _ => absurd hst (hnst after)⟩⟩

def StepLoopMetaOnly (loop : http1.decoder.Decoder HEAD LINES → http1.decoder.Step → Bool →
    Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) : Prop :=
  ∀ (d : http1.decoder.Decoder HEAD LINES) (out : http1.decoder.Step) (going : Bool)
    (st : http1.decoder.Step) (d' : http1.decoder.Decoder HEAD LINES),
    loop d out going = ok (st, d') →
    (going = true → out.event = none ∧ out.stop = none) →
    DecoderMeta d d'

theorem step_loop_meta_only (seg : Slice U8) :
    StepLoopMetaOnly (HEAD := HEAD) (LINES := LINES)
      (fun d out going => http1.decoder.Decoder.step_loop d seg out going) := by
  refine http1.decoder.Decoder.step_loop.fixpoint_induct seg (motive := StepLoopMetaOnly) ?_ ?_
  · unfold StepLoopMetaOnly
    repeat' (apply Lean.Order.admissible_pi; intro)
    rename_i d out going st d'
    apply Lean.Order.admissible_apply (x := d)
      (P := fun _ (loop : http1.decoder.Step → Bool →
        Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        loop out going = ok (st, d') →
        (going = true → out.event = none ∧ out.stop = none) → DecoderMeta d d')
    apply Lean.Order.admissible_apply (x := out)
      (P := fun _ (loop : Bool →
        Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        loop going = ok (st, d') →
        (going = true → out.event = none ∧ out.stop = none) → DecoderMeta d d')
    apply Lean.Order.admissible_apply (x := going)
      (P := fun _ (call : Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        call = ok (st, d') →
        (going = true → out.event = none ∧ out.stop = none) → DecoderMeta d d')
    apply Http1DecoderBody.ok_admissible
  · intro loop ih d out going st d' h htrue
    beta_reduce at h
    split at h
    · rename_i hg
      obtain ⟨hev, hstop⟩ := htrue hg
      ok_simp h
      obtain ⟨g, d1, o1, ha, h1⟩ := h
      have hm := (advance_meta_body d seg out hev hstop ha).1
      have hg1 := (Http1DecoderBody.advance_ok d seg out hev hstop ha).1
      exact hm.trans (ih d1 o1 g st d' h1 hg1)
    · ok_simp h; obtain ⟨rfl, rfl⟩ := h; exact DecoderMeta.refl _

theorem decoder_step_meta (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.step d seg = ok (st, d')) : DecoderMeta d d' :=
  step_loop_meta_only seg d _ true st d' h (fun _ => ⟨rfl, rfl⟩)

def StepLoopBody (loop : http1.decoder.Decoder HEAD LINES → http1.decoder.Step → Bool →
    Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) : Prop :=
  ∀ (d : http1.decoder.Decoder HEAD LINES) (out : http1.decoder.Step) (going : Bool)
    (st : http1.decoder.Step) (d' : http1.decoder.Decoder HEAD LINES),
    loop d out going = ok (st, d') →
    d.state ≠ .Head →
    (going = true → out.event = none ∧ out.stop = none) →
    (going = false → Http1DecoderBody.BodyEvent out.event ∧
      (out.event = some .EndBody → out.stop ≠ none) ∧
      (∀ e, out.event = some (.BrokenBody e) → out.stop ≠ none) ∧
      (out.stop = none → ∀ a, d.state ≠ .Stopped a) ∧
      (d.server = true → out.stop ≠ none → out.event ≠ none) ∧
      (∀ sp, out.event = some (.Content sp) → out.stop = none) ∧
      (out.event = none → out.stop ≠ none → out.stop = some .Close)) →
    (going = true → ∀ a, d.state ≠ .Stopped a) →
    d'.state ≠ .Head ∧ Http1DecoderBody.BodyEvent st.event ∧
      (st.event = some .EndBody → st.stop ≠ none) ∧
      (∀ e, st.event = some (.BrokenBody e) → st.stop ≠ none) ∧
      (st.stop = none → ∀ a, d'.state ≠ .Stopped a) ∧
      (d.server = true → st.stop ≠ none → st.event ≠ none) ∧
      (∀ sp, st.event = some (.Content sp) → st.stop = none) ∧
      (st.event = none → st.stop ≠ none → st.stop = some .Close)

theorem step_loop_body (seg : Slice U8) :
    StepLoopBody (HEAD := HEAD) (LINES := LINES)
      (fun d out going => http1.decoder.Decoder.step_loop d seg out going) := by
  refine http1.decoder.Decoder.step_loop.fixpoint_induct seg (motive := StepLoopBody) ?_ ?_
  · unfold StepLoopBody
    repeat' (apply Lean.Order.admissible_pi; intro)
    rename_i d out going st d'
    apply Lean.Order.admissible_apply (x := d)
      (P := fun _ (loop : http1.decoder.Step → Bool →
        Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        loop out going = ok (st, d') → d.state ≠ .Head →
        (going = true → out.event = none ∧ out.stop = none) →
        (going = false → Http1DecoderBody.BodyEvent out.event ∧
          (out.event = some .EndBody → out.stop ≠ none) ∧
          (∀ e, out.event = some (.BrokenBody e) → out.stop ≠ none) ∧
          (out.stop = none → ∀ a, d.state ≠ .Stopped a) ∧
          (d.server = true → out.stop ≠ none → out.event ≠ none) ∧
          (∀ sp, out.event = some (.Content sp) → out.stop = none) ∧
          (out.event = none → out.stop ≠ none → out.stop = some .Close)) →
        (going = true → ∀ a, d.state ≠ .Stopped a) →
        d'.state ≠ .Head ∧ Http1DecoderBody.BodyEvent st.event ∧
          (st.event = some .EndBody → st.stop ≠ none) ∧
          (∀ e, st.event = some (.BrokenBody e) → st.stop ≠ none) ∧
          (st.stop = none → ∀ a, d'.state ≠ .Stopped a) ∧
          (d.server = true → st.stop ≠ none → st.event ≠ none) ∧
          (∀ sp, st.event = some (.Content sp) → st.stop = none) ∧
          (st.event = none → st.stop ≠ none → st.stop = some .Close))
    apply Lean.Order.admissible_apply (x := out)
      (P := fun _ (loop : Bool →
        Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        loop going = ok (st, d') → d.state ≠ .Head →
        (going = true → out.event = none ∧ out.stop = none) →
        (going = false → Http1DecoderBody.BodyEvent out.event ∧
          (out.event = some .EndBody → out.stop ≠ none) ∧
          (∀ e, out.event = some (.BrokenBody e) → out.stop ≠ none) ∧
          (out.stop = none → ∀ a, d.state ≠ .Stopped a) ∧
          (d.server = true → out.stop ≠ none → out.event ≠ none) ∧
          (∀ sp, out.event = some (.Content sp) → out.stop = none) ∧
          (out.event = none → out.stop ≠ none → out.stop = some .Close)) →
        (going = true → ∀ a, d.state ≠ .Stopped a) →
        d'.state ≠ .Head ∧ Http1DecoderBody.BodyEvent st.event ∧
          (st.event = some .EndBody → st.stop ≠ none) ∧
          (∀ e, st.event = some (.BrokenBody e) → st.stop ≠ none) ∧
          (st.stop = none → ∀ a, d'.state ≠ .Stopped a) ∧
          (d.server = true → st.stop ≠ none → st.event ≠ none) ∧
          (∀ sp, st.event = some (.Content sp) → st.stop = none) ∧
          (st.event = none → st.stop ≠ none → st.stop = some .Close))
    apply Lean.Order.admissible_apply (x := going)
      (P := fun _ (call : Result (http1.decoder.Step × http1.decoder.Decoder HEAD LINES)) =>
        call = ok (st, d') → d.state ≠ .Head →
        (going = true → out.event = none ∧ out.stop = none) →
        (going = false → Http1DecoderBody.BodyEvent out.event ∧
          (out.event = some .EndBody → out.stop ≠ none) ∧
          (∀ e, out.event = some (.BrokenBody e) → out.stop ≠ none) ∧
          (out.stop = none → ∀ a, d.state ≠ .Stopped a) ∧
          (d.server = true → out.stop ≠ none → out.event ≠ none) ∧
          (∀ sp, out.event = some (.Content sp) → out.stop = none) ∧
          (out.event = none → out.stop ≠ none → out.stop = some .Close)) →
        (going = true → ∀ a, d.state ≠ .Stopped a) →
        d'.state ≠ .Head ∧ Http1DecoderBody.BodyEvent st.event ∧
          (st.event = some .EndBody → st.stop ≠ none) ∧
          (∀ e, st.event = some (.BrokenBody e) → st.stop ≠ none) ∧
          (st.stop = none → ∀ a, d'.state ≠ .Stopped a) ∧
          (d.server = true → st.stop ≠ none → st.event ≠ none) ∧
          (∀ sp, st.event = some (.Content sp) → st.stop = none) ∧
          (st.event = none → st.stop ≠ none → st.stop = some .Close))
    apply Http1DecoderBody.ok_admissible
  · intro loop ih d out going st d' h hns htrue hfalse hnst
    beta_reduce at h
    split at h
    · rename_i hg
      obtain ⟨hev, hstop⟩ := htrue hg
      have hnst0 := hnst hg
      ok_simp h
      obtain ⟨g, d1, o1, ha, h1⟩ := h
      obtain ⟨hm1, hns1, hg1, hbe1, hend1, hbrk1, hnst1, hsrv1, hcnt1, hns_cl1⟩ :=
        (advance_meta_body d seg out hev hstop ha).2 hns
      cases g with
      | true =>
        have ho1 := hg1 rfl
        have hih := ih d1 o1 true st d' h1 hns1 (fun _ => ho1) (by simp)
          (fun _ => hnst1 hnst0 ho1.2)
        exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1,
          fun hds hsn => hih.2.2.2.2.2.1 (hm1.server.trans hds) hsn,
          hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2⟩
      | false =>
        have hih := ih d1 o1 false st d' h1 hns1 (by simp)
          (fun _ => ⟨hbe1, hend1, hbrk1, hnst1 hnst0,
            fun hds1 hsn => hsrv1 (hm1.server.symm.trans hds1) hnst0 hsn, hcnt1, hns_cl1 hnst0⟩)
          (by simp)
        exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1,
          fun hds hsn => hih.2.2.2.2.2.1 (hm1.server.trans hds) hsn,
          hih.2.2.2.2.2.2.1, hih.2.2.2.2.2.2.2⟩
    · rename_i hg
      ok_simp h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hns, hfalse (by simpa using hg)⟩

theorem decoder_step_body (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hns : d.state ≠ .Head) (hnst : ∀ a, d.state ≠ .Stopped a)
    (h : http1.decoder.Decoder.step d seg = ok (st, d')) :
    d'.state ≠ .Head ∧ Http1DecoderBody.BodyEvent st.event ∧
      (st.event = some .EndBody → st.stop ≠ none) ∧
      (∀ e, st.event = some (.BrokenBody e) → st.stop ≠ none) ∧
      (st.stop = none → ∀ a, d'.state ≠ .Stopped a) ∧
      (d.server = true → st.stop ≠ none → st.event ≠ none) ∧
      (∀ sp, st.event = some (.Content sp) → st.stop = none) := by
  have h0 := step_loop_body seg d _ true st d' h hns (fun _ => ⟨rfl, rfl⟩) (by simp) (fun _ => hnst)
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1⟩

theorem decoder_step_body_none_stop (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hns : d.state ≠ .Head) (hnst : ∀ a, d.state ≠ .Stopped a)
    (h : http1.decoder.Decoder.step d seg = ok (st, d')) :
    st.event = none → st.stop ≠ none → st.stop = some .Close :=
  (step_loop_body seg d _ true st d' h hns (fun _ => ⟨rfl, rfl⟩) (by simp) (fun _ => hnst)).2.2.2.2.2.2.2

theorem decoder_enter_spec (d : http1.decoder.Decoder HEAD LINES)
    (kind : http1.head.BodyKind) (out : http1.decoder.Step)
    {d' : http1.decoder.Decoder HEAD LINES} {st : http1.decoder.Step}
    (hstop : out.stop = none)
    (h : http1.decoder.Decoder.enter d kind out = ok (d', st)) :
    d'.request = d.request ∧ d'.response = d.response ∧ st.event = out.event ∧
    ((kind = .None ∨ kind = .Tunnel ∨ kind = .Switched ∨ kind = .Length 0#u64) → st.stop ≠ none) ∧
    ((kind = .Chunked ∨ kind = .UntilClose ∨ ∃ n, kind = .Length n ∧ n ≠ 0#u64) →
      st.stop = none ∧ d'.state ≠ .Head ∧ ∀ a, d'.state ≠ .Stopped a) := by
  unfold http1.decoder.Decoder.enter at h
  cases kind with
  | None =>
    ok_simp h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun _ => by simp, fun hc => by rcases hc with h | h | ⟨_, h, _⟩ <;> cases h⟩
  | Tunnel =>
    ok_simp h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun _ => by simp, fun hc => by rcases hc with h | h | ⟨_, h, _⟩ <;> cases h⟩
  | Switched =>
    ok_simp h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun _ => by simp, fun hc => by rcases hc with h | h | ⟨_, h, _⟩ <;> cases h⟩
  | Chunked =>
    unfold http1.decoder.Decoder.chunk_line at h
    ok_simp h; obtain ⟨d1, ⟨a, -, rfl⟩, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun hc => (by rcases hc with h | h | h | h <;> cases h),
      fun _ => ⟨hstop, by simp, fun _ => by simp⟩⟩
  | UntilClose =>
    ok_simp h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun hc => (by rcases hc with h | h | h | h <;> cases h),
      fun _ => ⟨hstop, by simp, fun _ => by simp⟩⟩
  | Length n =>
    dsimp only at h
    split at h
    · ok_simp h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, fun _ => by simp,
        fun hc => by
          rcases hc with h | h | ⟨m, hm, hne⟩
          · cases h
          · cases h
          · cases hm; exact absurd rfl hne⟩
    · rename_i hne
      ok_simp h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, rfl, rfl, fun hc => ?_, fun _ => ⟨hstop, by simp, fun _ => by simp⟩⟩
      rcases hc with h | h | h | h
      · cases h
      · cases h
      · cases h
      · cases h; exact absurd rfl hne

theorem decoder_step_head_enter (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hs : d.state = .Head) (h : http1.decoder.Decoder.step d seg = ok (st, d')) :
    (st.event = some .RequestHead →
      ((d'.request.kind = .None ∨ d'.request.kind = .Tunnel ∨ d'.request.kind = .Switched ∨
        d'.request.kind = .Length 0#u64) → st.stop ≠ none) ∧
      ((d'.request.kind = .Chunked ∨ d'.request.kind = .UntilClose ∨
        ∃ n, d'.request.kind = .Length n ∧ n ≠ 0#u64) →
        st.stop = none ∧ d'.state ≠ .Head ∧ ∀ a, d'.state ≠ .Stopped a)) ∧
    (st.event = some .ResponseHead →
      ((d'.response.kind = .None ∨ d'.response.kind = .Tunnel ∨ d'.response.kind = .Switched ∨
        d'.response.kind = .Length 0#u64) → st.stop ≠ none) ∧
      ((d'.response.kind = .Chunked ∨ d'.response.kind = .UntilClose ∨
        ∃ n, d'.response.kind = .Length n ∧ n ≠ 0#u64) →
        st.stop = none ∧ d'.state ≠ .Head ∧ ∀ a, d'.state ≠ .Stopped a)) ∧
    (∀ e, st.event = some (.RejectedHead e) → st.stop ≠ none) ∧
    (∀ e, st.event = some (.RejectedResponse e) → st.stop ≠ none) ∧
    (d.server = true → st.event = none ∨ st.event = some .RequestHead ∨ ∃ e, st.event = some (.RejectedHead e)) ∧
    (d.server = false → st.event = none ∨ st.event = some .ResponseHead ∨ ∃ e, st.event = some (.RejectedResponse e)) := by
  have hh := Http1Rfc.step_in_head d seg hs h
  unfold http1.decoder.Decoder.head at hh
  ok_simp hh
  obtain ⟨rest, -, b, -, hh⟩ := hh
  split at hh
  · ok_simp hh; obtain ⟨-, rfl, rfl⟩ := hh; simp
  · ok_simp hh
    obtain ⟨found, taken, d1, hscan, d2, hd2, i, -, b1, -, hh⟩ := hh
    have m1 := scan_meta d _ _ hscan
    have hd2s : d2.server = d.server := by
      split at hd2 <;> (ok_simp hd2; subst hd2; exact m1.server)
    split at hh
    · ok_simp hh; obtain ⟨-, rfl, rfl⟩ := hh; simp
    · split at hh
      · rename_i hds
        ok_simp hh
        obtain ⟨d3, st1, hrd, -, rfl, rfl⟩ := hh
        have hdt : d.server = true := hd2s ▸ hds
        unfold http1.decoder.Decoder.request_done at hrd
        simp only [lift, Std.bind_ok] at hrd
        rw [Http1DecoderBody.bind_eq_ok] at hrd
        obtain ⟨ext, -, hrd⟩ := hrd
        rw [Http1DecoderBody.bind_eq_ok] at hrd
        obtain ⟨⟨rh, a, verdict⟩, -, hrd⟩ := hrd
        simp only [Http1DecoderBody.uncurry_eq] at hrd
        cases verdict with
        | Head =>
          have he := decoder_enter_spec _ rh.kind _ rfl hrd
          rw [he.1]
          exact ⟨fun _ => he.2.2.2, fun h' => (by rw [he.2.2.1] at h'; cases h'),
            fun _ h' => (by rw [he.2.2.1] at h'; cases h'), fun _ h' => (by rw [he.2.2.1] at h'; cases h'),
            fun _ => Or.inr (Or.inl he.2.2.1), fun hf => (by rw [hdt] at hf; cases hf)⟩
        | Rejected err =>
          simp only [http1.decoder.Decoder.stop, ok_eq_ok, Prod.mk.injEq] at hrd
          obtain ⟨rfl, rfl⟩ := hrd
          simp [hdt]
        | Unfinished =>
          simp only [ok_eq_ok, Prod.mk.injEq] at hrd
          obtain ⟨rfl, rfl⟩ := hrd
          simp [hdt]
      · rename_i hds
        ok_simp hh
        obtain ⟨d3, st1, hrd, -, rfl, rfl⟩ := hh
        have hdf : d.server = false := by
          cases e : d.server
          · rfl
          · exact absurd (hd2s.trans e) hds
        unfold http1.decoder.Decoder.response_done at hrd
        cases found with
        | End _ =>
          ok_simp hrd
          obtain ⟨rest1, -, s1, -, b2, -, b3, i1, a, a1, cnt, -, bytes, -, s2, to_back, -,
            read, s3, rh, -, hrd⟩ := hrd
          cases read with
          | Ok _ =>
            have he := decoder_enter_spec _ rh.kind _ rfl hrd
            rw [he.2.1]
            exact ⟨fun h' => (by rw [he.2.2.1] at h'; cases h'), fun _ => he.2.2.2,
              fun _ h' => (by rw [he.2.2.1] at h'; cases h'), fun _ h' => (by rw [he.2.2.1] at h'; cases h'),
              fun ht => (by rw [hdf] at ht; cases ht), fun _ => Or.inr (Or.inl he.2.2.1)⟩
          | Err err =>
            simp only [http1.decoder.Decoder.stop, ok_eq_ok, Prod.mk.injEq] at hrd
            obtain ⟨rfl, rfl⟩ := hrd
            simp [hdf]
        | _ =>
          simp only [http1.decoder.Decoder.stop, ok_eq_ok, Prod.mk.injEq] at hrd
          obtain ⟨rfl, rfl⟩ := hrd
          simp [hdf]

theorem decoder_step_empty_head (d : http1.decoder.Decoder HEAD LINES) (seg : Slice U8)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (hs : d.state = .Head) (he : seg.val = [])
    (h : http1.decoder.Decoder.step d seg = ok (st, d')) :
    st = { consumed := 0#usize, event := none, stop := none } ∧ d' = d := by
  have hh := Http1Rfc.step_in_head d seg hs h
  unfold http1.decoder.Decoder.head at hh
  obtain ⟨rest, hrest, hrv⟩ := Http1Bridge.tail_spec seg 0#usize
  have hre : rest.val = [] := by rw [hrv, he]; rfl
  have hemp : core.slice.Slice.is_empty rest = ok true := by
    simp [core.slice.Slice.is_empty, hre]
  rw [hrest, Std.bind_ok, hemp, Std.bind_ok] at hh
  simp only [↓reduceIte, ok_eq_ok, Prod.mk.injEq] at hh
  exact ⟨hh.2.2.symm, hh.2.1.symm⟩

theorem request_done_more_event (d : http1.decoder.Decoder HEAD LINES)
    (rest : Slice U8) (out : http1.decoder.Step)
    {d1 : http1.decoder.Decoder HEAD LINES} {o1 : http1.decoder.Step}
    (hev : out.event = none)
    (h : http1.decoder.Decoder.request_done d rest .More out = ok (d1, o1)) :
    o1.event = none ∨ ∃ e, o1.event = some (.RejectedHead e) := by
  unfold http1.decoder.Decoder.request_done at h
  simp only [lift, Std.bind_ok] at h
  rw [Http1DecoderBody.bind_eq_ok] at h
  obtain ⟨⟨rh, a, verdict⟩, hv, h⟩ := h
  simp only [Http1DecoderBody.uncurry_eq] at h
  cases verdict with
  | Head =>
    exfalso
    rw [Http1DecoderBody.bind_eq_ok] at hv
    obtain ⟨bytes, -, hv⟩ := hv
    simp only [Array.to_slice_mut, Http1DecoderBody.uncurry_eq] at hv
    rw [Http1DecoderBody.bind_eq_ok] at hv
    obtain ⟨⟨vv, s1, rh1⟩, hrh, hv⟩ := hv
    simp only [Http1DecoderBody.uncurry_eq, ok_eq_ok, Prod.mk.injEq] at hv
    obtain ⟨-, -, rfl⟩ := hv
    exact absurd (Http1Rfc.request_head_whole_only _ _ _ _ _ _ _ _ hrh) (by simp)
  | Rejected e =>
    simp only [http1.decoder.Decoder.stop, ok_eq_ok, Prod.mk.injEq] at h
    rw [← h.2]; exact Or.inr ⟨e, rfl⟩
  | Unfinished =>
    simp only [ok_eq_ok, Prod.mk.injEq] at h
    rw [← h.2]; exact Or.inl hev

theorem decoder_end_meta (d : http1.decoder.Decoder HEAD LINES)
    {st : http1.decoder.Step} {d' : http1.decoder.Decoder HEAD LINES}
    (h : http1.decoder.Decoder.end d = ok (st, d')) :
    DecoderMeta d d' ∧
      (d.state ≠ .Head → st.event = none ∨ st.event = some .EndBody) ∧
      (d.server = false → st.event = none ∨ st.event = some .EndBody) ∧
      (d.state = .Head → st.event = none ∨ ∃ e, st.event = some (.RejectedHead e)) := by
  unfold http1.decoder.Decoder.end at h
  ok_simp h
  obtain ⟨d1, o1, h1, h⟩ := h
  have hk : DecoderMeta d d1 ∧
      (d.state ≠ .Head → o1.event = none ∨ o1.event = some .EndBody) ∧
      (d.server = false → o1.event = none ∨ o1.event = some .EndBody) ∧
      (d.state = .Head → o1.event = none ∨ ∃ e, o1.event = some (.RejectedHead e)) := by
    split at h1
    · rename_i hhd
      split at h1
      · rename_i hsrv
        ok_simp h1
        obtain ⟨sl, -, h1⟩ := h1
        exact ⟨request_done_meta _ _ _ _ h1, fun hn => absurd hhd hn,
          fun hf => by simp [hf] at hsrv,
          fun _ => request_done_more_event _ _ _ rfl h1⟩
      · ok_simp h1; obtain ⟨rfl, rfl⟩ := h1
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    all_goals first
      | (simp only [ok_eq_ok, Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
         exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩)
      | (simp only [http1.decoder.Decoder.finish, http1.decoder.Decoder.stop, ok_eq_ok,
          Prod.mk.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
         exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => Or.inr rfl, fun _ => Or.inr rfl,
           fun hh => (by rename_i hst; rw [hst] at hh; cases hh)⟩)
  split at h <;>
    (ok_simp h
     obtain ⟨rfl, rfl⟩ := h
     exact ⟨⟨hk.1.server, hk.1.config, hk.1.head_bounds, hk.1.trailer_bounds⟩,
       hk.2.1, hk.2.2.1, hk.2.2.2⟩)

end DecoderLemmas

/-! ## The exchange table invariant -/

section Exchanges

variable {H : Type} {P : Usize}

/-- The exchange table holds one distinct row for each pending request in
`rules`, and `oldest` points to `rules.first` whenever a request is pending. -/
structure ExchangesOk (t : fictionet_core.table.Table U64 (Exchange H) P) (oldest : Usize)
    (r : connection.Rules P) : Prop where
  distinct : TableProofs.Distinct t.rows.val
  keys : ∀ k : U64,
    (∃ i < P.val, t.rows.val[i]?.bind TableProofs.keyOf = some k) ↔
    Http1EngineRules.offOf r k < r.pending.val
  oldest_hit : 0 < r.pending.val → oldest.val < P.val ∧
    t.rows.val[oldest.val]?.bind TableProofs.keyOf = some r.first

theorem exchanges_new (t : fictionet_core.table.Table U64 (Exchange H) P)
    (ht : t.rows.val = List.replicate P.val none) (r : connection.Rules P)
    (hp : r.pending.val = 0) : ExchangesOk t 0#usize r := by
  refine ⟨?_, ?_, fun h => by omega⟩
  · intro i j hi _ k hk
    have hnone : t.rows.val[i] = none := by
      have : t.rows.val[i]? = some none := by rw [ht]; simp [show i < P.val by rw [← t.rows.property]; exact hi]
      rw [List.getElem?_eq_getElem hi] at this
      exact Option.some.inj this
    rw [hnone] at hk
    simp [TableProofs.keyOf] at hk
  · intro k
    rw [hp]
    constructor
    · rintro ⟨i, hi, hk⟩
      rw [ht] at hk
      simp [hi, TableProofs.keyOf] at hk
    · intro h; omega

theorem offOf_inj {r : connection.Rules P} {a b : U64}
    (h : Http1EngineRules.offOf r a = Http1EngineRules.offOf r b) : a = b := by
  unfold Http1EngineRules.offOf at h
  apply UScalar.eq_of_val_eq
  have ha := Http1EngineRules.u64_lt a
  have hb := Http1EngineRules.u64_lt b
  have hf := Http1EngineRules.u64_lt r.first
  omega

/-- A list of distinct naturals all below `n` has length at most `n`. -/
theorem nodup_lt_length : ∀ (n : Nat) (l : List Nat),
    l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro l _ hlt
    cases l with
    | nil => simp
    | cons x _ => exact absurd (hlt x (by simp)) (by omega)
  | succ n ih =>
    intro l hnd hlt
    let l' := l.filter (fun x => decide (x < n))
    have hnd' : l'.Nodup := hnd.filter _
    have hlt' : ∀ x ∈ l', x < n := by
      intro x hx
      simpa [l'] using (List.mem_filter.mp hx).2
    have hle' := ih l' hnd' hlt'
    let eqs := l.filter (fun x => decide (x = n))
    have hnd_e : eqs.Nodup := hnd.filter _
    have hlen_e : eqs.length ≤ 1 := by
      cases he : eqs with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b _ =>
          have ha : a = n := by
            have : a ∈ eqs := by rw [he]; simp
            simpa [eqs] using (List.mem_filter.mp this).2
          have hb : b = n := by
            have : b ∈ eqs := by rw [he]; simp
            simpa [eqs] using (List.mem_filter.mp this).2
          rw [he, List.nodup_cons] at hnd_e
          exact absurd (by rw [ha, hb]; simp) hnd_e.1
    have hsum : ∀ (xs : List Nat), (∀ x ∈ xs, x < n + 1) →
        xs.length = (xs.filter (fun x => decide (x < n))).length +
          (xs.filter (fun x => decide (x = n))).length := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x xs ihx =>
        have hx := hxs x (by simp)
        have htail := ihx (fun y hy => hxs y (by simp [hy]))
        by_cases hxn : x < n
        · have hne : x ≠ n := by omega
          simp [hxn, hne, htail]; omega
        · have hxe : x = n := by omega
          simp [hxe, htail]; omega
    have := hsum l hlt
    dsimp only [l', eqs] at hle' hlen_e
    omega

/-- When `r.pending < P`, the exchange table has at least one vacant row. -/
theorem exchanges_has_vacant {t : fictionet_core.table.Table U64 (Exchange H) P} {oldest : Usize}
    {r : connection.Rules P} (hE : ExchangesOk t oldest r) (hlt : r.pending.val < P.val) :
    ∃ j, t.rows.val.findIdx? Option.isNone = some j := by
  cases hf : t.rows.val.findIdx? Option.isNone with
  | some j => exact ⟨j, rfl⟩
  | none =>
    exfalso
    rw [List.findIdx?_eq_none_iff] at hf
    have hall : ∀ i (hi : i < t.rows.val.length), ∃ kv, t.rows.val[i] = some kv := by
      intro i hi
      cases hx : t.rows.val[i] with
      | none =>
        have := hf t.rows.val[i] (List.getElem_mem hi)
        rw [hx] at this; simp at this
      | some kv => exact ⟨kv, rfl⟩
    let f : Nat → Nat := fun i =>
      match t.rows.val[i]? with
      | some (some kv) => Http1EngineRules.offOf r kv.1
      | _ => 0
    let offs := (List.range P.val).map f
    have hlen : t.rows.val.length = P.val := t.rows.property
    have hnd : offs.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      obtain ⟨kva, hka⟩ := hall a (by omega)
      obtain ⟨kvb, hkb⟩ := hall b (by omega)
      have fa : f a = Http1EngineRules.offOf r kva.1 := by
        simp [f, List.getElem?_eq_getElem (by omega : a < t.rows.val.length), hka]
      have fb : f b = Http1EngineRules.offOf r kvb.1 := by
        simp [f, List.getElem?_eq_getElem (by omega : b < t.rows.val.length), hkb]
      rw [fa, fb] at hab
      have keq := offOf_inj hab
      exact hE.distinct a b (by omega) (by omega) kva.1
        (by rw [hka]; rfl) (by rw [hkb, keq]; rfl)
    have hlt_all : ∀ x ∈ offs, x < r.pending.val := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hi
      obtain ⟨kv, hkv⟩ := hall i (by omega)
      have fi : f i = Http1EngineRules.offOf r kv.1 := by
        simp [f, List.getElem?_eq_getElem (by omega : i < t.rows.val.length), hkv]
      rw [fi]
      exact (hE.keys kv.1).mp ⟨i, hi, by
        rw [List.getElem?_eq_getElem (by omega : i < t.rows.val.length), hkv]; rfl⟩
    have := nodup_lt_length r.pending.val offs hnd hlt_all
    simp only [offs, List.length_map, List.length_range] at this
    omega

theorem offOf_next {r : connection.Rules P}
    (hnext : r.next_number.val = (r.first.val + r.pending.val) % 2 ^ 64)
    (hp : r.pending.val < 2 ^ 64) :
    Http1EngineRules.offOf r r.next_number = r.pending.val := by
  unfold Http1EngineRules.offOf
  have hf := Http1EngineRules.u64_lt r.first
  rw [hnext]
  omega

theorem exchanges_insert_ok {t t' : fictionet_core.table.Table U64 (Exchange H) P}
    {oldest oldest' : Usize} {r r' : connection.Rules P} {ex : Exchange H}
    {res : core.result.Result Usize (U64 × Exchange H)}
    (hE : ExchangesOk t oldest r)
    (hroom : r.pending.val < P.val)
    (hfirst : r'.first = r.first)
    (hpend : r'.pending.val = r.pending.val + 1)
    (hnext : r.next_number.val = (r.first.val + r.pending.val) % 2 ^ 64)
    (hins : fictionet_core.table.Table.insert t r.next_number ex = ok (res, t'))
    (holdest : oldest' = if r'.pending = 1#usize then
        (match res with | .Ok row => row | .Err _ => oldest) else oldest) :
    ∃ row : Usize, res = .Ok row ∧ row.val < P.val ∧ ExchangesOk t' oldest' r' := by
  obtain ⟨r0, t0, hspec, hmatch⟩ := TableProofs.insert_spec t r.next_number ex
  rw [hspec] at hins
  simp only [ok_eq_ok, Prod.mk.injEq] at hins
  obtain ⟨rfl, rfl⟩ := hins
  obtain ⟨j, hj⟩ := exchanges_has_vacant hE hroom
  rw [hj] at hmatch
  obtain ⟨row, rfl, rfl, hrows⟩ := hmatch
  have hj_lt : row.val < P.val := by
    have := (List.findIdx?_eq_some_iff_getElem.mp hj).1
    rw [t.rows.property] at this
    exact this
  have hj_none : t.rows.val[row.val]? = some none := by
    have hget := (List.findIdx?_eq_some_iff_getElem.mp hj).2.1
    rw [List.getElem?_eq_getElem (by rw [t.rows.property]; exact hj_lt)]
    cases hx : t.rows.val[row.val]'(by rw [t.rows.property]; exact hj_lt) with
    | none => rfl
    | some _ => rw [hx] at hget; simp at hget
  have hoff_next : Http1EngineRules.offOf r r.next_number = r.pending.val :=
    offOf_next hnext (Http1EngineRules.usize_lt r.pending)
  have habsent : t.rows.val.findIdx?
      (TableProofs.hit fun k' => decide (k' = r.next_number)) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    cases hx' : t.rows.val[i] with
    | none => rfl
    | some kv =>
      simp only [TableProofs.hit, decide_eq_false_iff_not]
      intro heq
      have hlt := (hE.keys kv.1).mp ⟨i, by rw [← t.rows.property]; exact hi, by
        rw [List.getElem?_eq_getElem hi, hx']; rfl⟩
      rw [heq, hoff_next] at hlt
      omega
  have hoff_eq : ∀ k : U64, Http1EngineRules.offOf r' k = Http1EngineRules.offOf r k := by
    intro k; unfold Http1EngineRules.offOf; rw [hfirst]
  refine ⟨row, rfl, hj_lt, ?_, ?_, ?_⟩
  · rw [hrows]
    exact TableProofs.distinct_insert t.rows.val hE.distinct r.next_number ex habsent row.val
  · intro k
    rw [hoff_eq, hpend, hrows]
    constructor
    · rintro ⟨i, hi, hk⟩
      by_cases e : i = row.val
      · subst e
        rw [List.getElem?_set_self (by rw [t.rows.property]; exact hj_lt)] at hk
        simp only [Option.bind_some, TableProofs.keyOf, Option.some.injEq] at hk
        subst hk
        omega
      · rw [List.getElem?_set_ne (Ne.symm e)] at hk
        have := (hE.keys k).mp ⟨i, hi, hk⟩
        omega
    · intro hk
      by_cases e : Http1EngineRules.offOf r k = r.pending.val
      · have keq : k = r.next_number := @offOf_inj _ r k r.next_number (by rw [hoff_next]; exact e)
        subst keq
        refine ⟨row.val, hj_lt, ?_⟩
        rw [List.getElem?_set_self (by rw [t.rows.property]; exact hj_lt)]
        rfl
      · obtain ⟨i, hi, hki⟩ := (hE.keys k).mpr (by omega)
        have hne : i ≠ row.val := by
          intro h; subst h; rw [hj_none] at hki; simp [TableProofs.keyOf] at hki
        exact ⟨i, hi, by rw [List.getElem?_set_ne (Ne.symm hne)]; exact hki⟩
  · intro _
    rw [holdest, hrows, hfirst]
    by_cases hp0 : r.pending.val = 0
    · have h1 : r'.pending = 1#usize := UScalar.eq_of_val_eq (by simp; omega)
      simp only [h1, ↓reduceIte]
      have hfn : r.next_number = r.first := by
        apply UScalar.eq_of_val_eq
        have hf := Http1EngineRules.u64_lt r.first
        rw [hnext, hp0, Nat.add_zero, Nat.mod_eq_of_lt hf]
      refine ⟨hj_lt, ?_⟩
      rw [List.getElem?_set_self (by rw [t.rows.property]; exact hj_lt), hfn]
      rfl
    · have h1 : ¬ r'.pending = 1#usize := by
        intro h; have := congrArg UScalar.val h; simp at this; omega
      simp only [h1, ↓reduceIte]
      obtain ⟨ho_lt, ho_hit⟩ := hE.oldest_hit (by omega)
      have hne : oldest.val ≠ row.val := by
        intro h; rw [h, hj_none] at ho_hit; simp [TableProofs.keyOf] at ho_hit
      refine ⟨ho_lt, ?_⟩
      rw [List.getElem?_set_ne (Ne.symm hne)]
      exact ho_hit

theorem exchanges_get_mut {t : fictionet_core.table.Table U64 (Exchange H) P} {oldest : Usize}
    {r : connection.Rules P} (hE : ExchangesOk t oldest r) (i : Usize)
    (v : Option (Exchange H)) (back : Option (Exchange H) → fictionet_core.table.Table U64 (Exchange H) P)
    (hgm : fictionet_core.table.Table.get_mut t i = ok (v, back)) (x : Option (Exchange H)) :
    ExchangesOk (back x) oldest r := by
  obtain ⟨back', hgm', hmod⟩ := TableProofs.get_mut_spec t i
  rw [hgm'] at hgm
  simp only [ok_eq_ok, Prod.mk.injEq] at hgm
  obtain ⟨-, rfl⟩ := hgm
  have hkeys : ∀ j : Nat, (back' x).rows.val[j]?.bind TableProofs.keyOf =
      t.rows.val[j]?.bind TableProofs.keyOf := by
    intro j
    rw [hmod x, List.getElem?_modify]
    by_cases hji : i.val = j
    · subst hji
      cases hrow : t.rows.val[i.val]? with
      | none => simp
      | some o => simp [TableProofs.keyOf_putValue]
    · simp [hji]
  refine ⟨by rw [hmod x]; exact TableProofs.distinct_modify t.rows.val hE.distinct i.val x,
    fun k => by simp only [hkeys]; exact hE.keys k,
    fun hp => by rw [hkeys]; exact hE.oldest_hit hp⟩

theorem offOf_step_first {r r' : connection.Rules P}
    (hfirst : r'.first.val = (r.first.val + 1) % 2 ^ 64) (k : U64) :
    (k = r.first ∧ Http1EngineRules.offOf r k = 0) ∨
    (k ≠ r.first ∧ Http1EngineRules.offOf r k = Http1EngineRules.offOf r' k + 1) := by
  unfold Http1EngineRules.offOf
  have hk := Http1EngineRules.u64_lt k
  have hf := Http1EngineRules.u64_lt r.first
  by_cases e : k = r.first
  · left; subst e; exact ⟨rfl, by omega⟩
  · right
    have hne : k.val ≠ r.first.val := fun h => e (UScalar.eq_of_val_eq h)
    refine ⟨e, ?_⟩
    rw [hfirst]
    omega

theorem exchanges_drop_oldest {B K C : Type} {HEAD LINES USER WIRE : Usize}
    (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
    (s : Http1 B H K C HEAD LINES P USER WIRE) (r_old : connection.Rules P)
    (hE : ExchangesOk s.exchanges s.oldest r_old)
    (hpos : 0 < r_old.pending.val)
    (hpend : s.rules.pending.val = r_old.pending.val - 1)
    (hfirst : s.rules.first.val = (r_old.first.val + 1) % 2 ^ 64) :
    Ok (rules.Http1.drop_oldest aR aM cB hH kK cC s) fun s' =>
      ExchangesOk s'.exchanges s'.oldest s.rules ∧
      s'.rules = s.rules ∧ s'.read = s.read ∧ s'.write = s.write ∧
      s'.connection = s.connection ∧ s'.decoder = s.decoder ∧ s'.reading = s.reading ∧
      s'.segment = s.segment ∧ s'.user = s.user ∧ s'.server = s.server ∧ s'.config = s.config ∧
      s'.pending_handoff = s.pending_handoff := by
  intro s' h
  unfold rules.Http1.drop_oldest at h
  obtain ⟨t1, hrem, ht1⟩ := TableProofs.remove_spec s.exchanges s.oldest
  rw [hrem] at h
  simp only [bind_ok, connection.Rules.impl.pending] at h
  obtain ⟨ho_lt, ho_hit⟩ := hE.oldest_hit hpos
  have hdist1 : TableProofs.Distinct t1.rows.val := by
    rw [ht1]; exact TableProofs.distinct_remove s.exchanges.rows.val hE.distinct s.oldest.val
  have hkeys1 : ∀ k : U64,
      (∃ i < P.val, t1.rows.val[i]?.bind TableProofs.keyOf = some k) ↔
      Http1EngineRules.offOf s.rules k < s.rules.pending.val := by
    intro k
    rw [ht1]
    constructor
    · rintro ⟨i, hi, hk⟩
      by_cases e : i = s.oldest.val
      · subst e
        rw [List.getElem?_set_self (by rw [s.exchanges.rows.property]; exact ho_lt)] at hk
        simp [TableProofs.keyOf] at hk
      · rw [List.getElem?_set_ne (Ne.symm e)] at hk
        have hlt := (hE.keys k).mp ⟨i, hi, hk⟩
        rcases offOf_step_first hfirst k with ⟨rfl, -⟩ | ⟨-, hstep⟩
        · exfalso
          have h1 : TableProofs.keyOf (s.exchanges.rows.val[i]'(by rw [s.exchanges.rows.property]; exact hi)) = some r_old.first := by
            rw [List.getElem?_eq_getElem (by rw [s.exchanges.rows.property]; exact hi)] at hk
            simpa using hk
          have h2 : TableProofs.keyOf (s.exchanges.rows.val[s.oldest.val]'(by rw [s.exchanges.rows.property]; exact ho_lt)) = some r_old.first := by
            rw [List.getElem?_eq_getElem (by rw [s.exchanges.rows.property]; exact ho_lt)] at ho_hit
            simpa using ho_hit
          exact e (hE.distinct i s.oldest.val _ _ r_old.first h1 h2)
        · omega
    · intro hlt
      rcases offOf_step_first hfirst k with ⟨rfl, -⟩ | ⟨hne, hstep⟩
      · exfalso
        have h0 : Http1EngineRules.offOf s.rules r_old.first = 2 ^ 64 - 1 := by
          unfold Http1EngineRules.offOf
          have hf := Http1EngineRules.u64_lt r_old.first
          rw [hfirst]
          omega
        have := Http1EngineRules.usize_lt s.rules.pending
        have := Http1EngineRules.usize_lt r_old.pending
        omega
      · obtain ⟨i, hi, hk⟩ := (hE.keys k).mpr (by omega)
        have hne_i : i ≠ s.oldest.val := by
          intro e; subst e; rw [ho_hit] at hk; exact hne (Option.some.inj hk).symm
        exact ⟨i, hi, by rw [List.getElem?_set_ne (Ne.symm hne_i)]; exact hk⟩
  split at h
  · rename_i hne0
    have hp1 : 0 < s.rules.pending.val := by
      have : s.rules.pending ≠ 0#usize := by simpa using hne0
      by_contra h0
      apply this
      exact UScalar.eq_of_val_eq (by simp; omega)
    simp only [connection.Rules.impl.first, bind_ok] at h
    have hpure : TableProofs.Pure Is.Insts.Fictionet_coreTableMatchesU64 s.rules.first
        (fun k => decide (k = s.rules.first)) := fun k => rfl
    obtain ⟨res, hfind, hrv⟩ := TableProofs.find_spec
      Is.Insts.Fictionet_coreTableMatchesU64 t1 s.rules.first _ hpure
    have h1 : (do
        let o ← fictionet_core.table.Table.find Is.Insts.Fictionet_coreTableMatchesU64 t1 s.rules.first
        match o with
        | none => ok { s with exchanges := t1, oldest := 0#usize }
        | some row => ok { s with exchanges := t1, oldest := row }) = ok s' := h
    rw [hfind] at h1
    simp only [bind_ok] at h1
    have h0 : Http1EngineRules.offOf s.rules s.rules.first = 0 := by
      unfold Http1EngineRules.offOf
      have hf := Http1EngineRules.u64_lt s.rules.first
      omega
    obtain ⟨i0, hi0, hk0⟩ := (hkeys1 s.rules.first).mpr (by omega)
    have hlen1 : i0 < t1.rows.val.length := by rw [t1.rows.property]; exact hi0
    have hkey0 : TableProofs.keyOf (t1.rows.val[i0]'hlen1) = some s.rules.first := by
      rw [List.getElem?_eq_getElem hlen1] at hk0
      simpa using hk0
    have hidx := TableProofs.find_distinct t1.rows.val hdist1 s.rules.first i0 hlen1 hkey0
    rw [hidx] at hrv
    cases res with
    | none => simp at hrv
    | some row =>
      simp only [Option.map_some, Option.some.injEq] at hrv
      simp only [ok_eq_ok] at h1
      subst h1
      refine ⟨⟨hdist1, hkeys1, fun _ => ⟨by dsimp only; omega, by rw [hrv]; exact hk0⟩⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i heq0
    have hp0 : s.rules.pending.val = 0 := by simpa using heq0
    have h1 : ok { s with exchanges := t1, oldest := 0#usize } = ok s' := h
    simp only [ok_eq_ok] at h1
    subst h1
    exact ⟨⟨hdist1, hkeys1, fun h => by omega⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Exchanges

/-! ## Small helper specs for `Http1` methods -/

section Helpers

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Fields kept by pure queue/bookkeeping helpers (`send`, `cancel_requests`,
`active`, `emit`, `abandon_response`, `unpark`). -/
structure SameCore (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  server : s'.server = s.server
  config : s'.config = s.config
  rules : s'.rules = s.rules
  read : s'.read = s.read
  write : s'.write = s.write
  connection : s'.connection = s.connection
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  segment : s'.segment = s.segment
  exchanges : s'.exchanges = s.exchanges
  oldest : s'.oldest = s.oldest
  handoff : s'.pending_handoff = s.pending_handoff

theorem SameCore.refl (s : Http1 B H K C HEAD LINES PENDING USER WIRE) : SameCore s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem SameCore.trans {s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h1 : SameCore s1 s2) (h2 : SameCore s2 s3) : SameCore s1 s3 :=
  ⟨h2.server.trans h1.server, h2.config.trans h1.config, h2.rules.trans h1.rules,
   h2.read.trans h1.read, h2.write.trans h1.write, h2.connection.trans h1.connection,
   h2.decoder.trans h1.decoder, h2.reading.trans h1.reading, h2.segment.trans h1.segment,
   h2.exchanges.trans h1.exchanges, h2.oldest.trans h1.oldest, h2.handoff.trans h1.handoff⟩

theorem active_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.active aR aM cB hH kK cC s) fun s' => SameCore s s' ∧ s'.user = s.user := by
  intro s' h
  unfold rules.Http1.active at h
  ok_simp h; subst h
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem send_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Wire B) :
    Ok (rules.Http1.send aR aM cB hH kK cC s w) fun s' => SameCore s s' ∧ s'.user = s.user := by
  intro s' h
  unfold rules.Http1.send at h
  ok_simp h
  obtain ⟨_, -, h⟩ := h
  split at h
  · ok_simp h; subst h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · ok_simp h
    obtain ⟨_, _, -, h⟩ := h
    split at h <;> (ok_simp h; subst h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)

theorem emit_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (ev : Event B) :
    Ok (rules.Http1.emit aR aM cB hH kK cC s ev) fun s' =>
      SameCore s s' ∧
      ((s.user.len.val < USER.val ∧ Pushed s.user s'.user [ev]) ∨
       (USER.val ≤ s.user.len.val ∧ Pushed s.user s'.user [])) := by
  intro s' h
  obtain ⟨hpush, -, -⟩ := emit_spec aR aM cB hH kK cC s ev s' h
  have hsc : SameCore s s' := by
    unfold rules.Http1.emit at h
    ok_simp h
    obtain ⟨_, -, _, -, _, _, -, h⟩ := h
    split at h
    · ok_simp h
      obtain ⟨_, -, h⟩ := h
      split at h
      · ok_simp h; obtain ⟨_, -, h⟩ := h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · ok_simp h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · ok_simp h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hsc, ?_⟩
  rcases hpush with ⟨c, hlt⟩ | ⟨c, hge⟩
  · exact Or.inl ⟨hlt, c.user⟩
  · exact Or.inr ⟨hge, c.user⟩

theorem cancel_requests_loop_core :
    ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (left : Usize),
      Ok (rules.Http1.cancel_requests_loop aR aM cB hH kK cC s left) fun s' =>
        SameCore s s' ∧ s'.user = s.user := by
  apply rules.Http1.cancel_requests_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s left, Ok (f s left) fun s' => SameCore s s' ∧ s'.user = s.user)
  · exact Ok.admissible2 (fun s _ s' => SameCore s s' ∧ s'.user = s.user)
  · intro f ih s left s' h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨o, q, -, s1, h1, l1, -, h⟩ := h
      have hsc1 : SameCore s s1 ∧ s1.user = s.user := by
        split at h1
        · ok_simp h1; subst h1; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        · split at h1
          · ok_simp h1; subst h1; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          all_goals
            obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC { s with wire := q } _ s1 h1
            exact ⟨⟨sc.server, sc.config, sc.rules, sc.read, sc.write, sc.connection,
              sc.decoder, sc.reading, sc.segment, sc.exchanges, sc.oldest, sc.handoff⟩, hu⟩
      obtain ⟨hsc2, hu2⟩ := ih s1 l1 s' h
      exact ⟨hsc1.1.trans hsc2, hu2.trans hsc1.2⟩
    · ok_simp h; subst h; exact ⟨SameCore.refl _, rfl⟩

theorem cancel_requests_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.cancel_requests aR aM cB hH kK cC s) fun s' =>
      SameCore s s' ∧ s'.user = s.user := by
  intro s' h
  unfold rules.Http1.cancel_requests at h
  generalize core.option.Option.take s.front = p at h
  obtain ⟨o, o1⟩ := p
  ok_simp h
  obtain ⟨o2, -, left, -, s1, h1, h⟩ := h
  obtain ⟨hsc1, hu1⟩ := cancel_requests_loop_core aR aM cB hH kK cC { s with front := o2 } left s1 h1
  split at h
  · ok_simp h; obtain ⟨_, _, -, h⟩ := h; subst h
    exact ⟨⟨hsc1.server, hsc1.config, hsc1.rules, hsc1.read, hsc1.write, hsc1.connection,
      hsc1.decoder, hsc1.reading, hsc1.segment, hsc1.exchanges, hsc1.oldest, hsc1.handoff⟩, hu1⟩
  · ok_simp h; subst h
    exact ⟨⟨hsc1.server, hsc1.config, hsc1.rules, hsc1.read, hsc1.write, hsc1.connection,
      hsc1.decoder, hsc1.reading, hsc1.segment, hsc1.exchanges, hsc1.oldest, hsc1.handoff⟩, hu1⟩

theorem clear_pending_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.clear_pending aR aM cB hH kK cC s) fun s' =>
      s'.server = s.server ∧ s'.config = s.config ∧ s'.rules = s.rules ∧
      s'.read = s.read ∧ s'.write = s.write ∧ s'.connection = s.connection ∧
      s'.decoder = s.decoder ∧ s'.reading = s.reading ∧ s'.segment = s.segment ∧
      s'.user = s.user := by
  have hloop : ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (row : Usize),
      Ok (rules.Http1.clear_pending_loop s row) fun s' =>
        s'.server = s.server ∧ s'.config = s.config ∧ s'.rules = s.rules ∧
        s'.read = s.read ∧ s'.write = s.write ∧ s'.connection = s.connection ∧
        s'.decoder = s.decoder ∧ s'.reading = s.reading ∧ s'.segment = s.segment ∧
        s'.user = s.user := by
    apply rules.Http1.clear_pending_loop.fixpoint_induct
      (motive := fun f => ∀ (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (row : Usize),
        Ok (f s row) fun s' =>
          s'.server = s.server ∧ s'.config = s.config ∧ s'.rules = s.rules ∧
          s'.read = s.read ∧ s'.write = s.write ∧ s'.connection = s.connection ∧
          s'.decoder = s.decoder ∧ s'.reading = s.reading ∧ s'.segment = s.segment ∧
          s'.user = s.user)
    · exact Ok.admissible2 (fun (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (_ : Usize)
        (s' : Http1 B H K C HEAD LINES PENDING USER WIRE) =>
        s'.server = s.server ∧ s'.config = s.config ∧ s'.rules = s.rules ∧
        s'.read = s.read ∧ s'.write = s.write ∧ s'.connection = s.connection ∧
        s'.decoder = s.decoder ∧ s'.reading = s.reading ∧ s'.segment = s.segment ∧
        s'.user = s.user)
    · intro f ih s row s' h
      dsimp only at h
      split at h
      · ok_simp h; obtain ⟨_, t1, -, row1, -, h⟩ := h
        exact ih { s with exchanges := t1 } row1 s' h
      · ok_simp h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact hloop s 0#usize

theorem abandon_response_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.abandon_response aR aM cB hH kK cC s) fun s' =>
      SameCore s s' ∧ ∃ es, Pushed s.user s'.user es ∧
        (es = [] ∨ ∃ rd, s.read = .Body rd ∧ es = [Event.Error rd.number Error.Incomplete]) := by
  intro s' h
  unfold rules.Http1.abandon_response at h
  split at h
  · ok_simp h; subst h; exact ⟨SameCore.refl _, [], Pushed.refl _, Or.inl rfl⟩
  · rename_i rd hrd
    split at h
    · split at h
      · ok_simp h; subst h; exact ⟨SameCore.refl _, [], Pushed.refl _, Or.inl rfl⟩
      · obtain ⟨hsc, hp⟩ := emit_core aR aM cB hH kK cC s _ s' h
        rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
        · exact ⟨hsc, _, hp, Or.inr ⟨rd, hrd, rfl⟩⟩
        · exact ⟨hsc, [], hp, Or.inl rfl⟩
    · obtain ⟨hsc, hp⟩ := emit_core aR aM cB hH kK cC { s with abandoned := some rd.number } _ s' h
      have hsc' : SameCore s s' :=
        ⟨hsc.server, hsc.config, hsc.rules, hsc.read, hsc.write, hsc.connection,
         hsc.decoder, hsc.reading, hsc.segment, hsc.exchanges, hsc.oldest, hsc.handoff⟩
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
      · exact ⟨hsc', _, hp, Or.inr ⟨rd, hrd, rfl⟩⟩
      · exact ⟨hsc', [], hp, Or.inl rfl⟩
  all_goals (ok_simp h; subst h; exact ⟨SameCore.refl _, [], Pushed.refl _, Or.inl rfl⟩)

/-- An engine event that is neither a length-body event nor `Event.Interim`. -/
def QuietEvt {B : Type} (e : Event B) : Prop :=
  Http1EngineLengthBody.Benign e ∧
  match e with
  | Event.Interim _ _ _ => False
  | _ => True

theorem stop_body_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.stop_body aR aM cB hH kK cC s) fun s' =>
      s'.server = s.server ∧ s'.config = s.config ∧ s'.rules = s.rules ∧
      s'.read = s.read ∧ s'.connection = s.connection ∧ s'.decoder = s.decoder ∧
      s'.reading = s.reading ∧ s'.segment = s.segment ∧
      s'.exchanges = s.exchanges ∧ s'.oldest = s.oldest ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e := by
  intro s' h
  unfold rules.Http1.stop_body at h
  ok_simp h
  obtain ⟨s1, h1, h⟩ := h
  obtain ⟨sc1, hu1⟩ := cancel_requests_core aR aM cB hH kK cC s s1 h1
  split at h
  · ok_simp h; subst h
    exact ⟨sc1.server, sc1.config, sc1.rules, sc1.read, sc1.connection, sc1.decoder,
      sc1.reading, sc1.segment, sc1.exchanges, sc1.oldest, [], hu1 ▸ Pushed.refl _, by simp⟩
  · ok_simp h
    obtain ⟨s2, h2, h⟩ := h
    obtain ⟨sc2, hu2⟩ := send_core aR aM cB hH kK cC _ _ s2 h2
    obtain ⟨sc3, hp3⟩ := emit_core aR aM cB hH kK cC s2 _ s' h
    have hp : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e := by
      rcases hp3 with ⟨-, hp3⟩ | ⟨-, hp3⟩
      · exact ⟨_, (hu1 ▸ hu2 ▸ hp3), by simp [QuietEvt, Http1EngineLengthBody.Benign]⟩
      · exact ⟨[], (hu1 ▸ hu2 ▸ hp3), by simp⟩
    exact ⟨sc3.server.trans (sc2.server.trans sc1.server),
      sc3.config.trans (sc2.config.trans sc1.config),
      sc3.rules.trans (sc2.rules.trans sc1.rules),
      sc3.read.trans (sc2.read.trans sc1.read),
      sc3.connection.trans (sc2.connection.trans sc1.connection),
      sc3.decoder.trans (sc2.decoder.trans sc1.decoder),
      sc3.reading.trans (sc2.reading.trans sc1.reading),
      sc3.segment.trans (sc2.segment.trans sc1.segment),
      sc3.exchanges.trans (sc2.exchanges.trans sc1.exchanges),
      sc3.oldest.trans (sc2.oldest.trans sc1.oldest), hp⟩
  · ok_simp h; subst h
    exact ⟨sc1.server, sc1.config, sc1.rules, sc1.read, sc1.connection, sc1.decoder,
      sc1.reading, sc1.segment, sc1.exchanges, sc1.oldest, [], hu1 ▸ Pushed.refl _, by simp⟩

theorem half_close_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.half_close aR aM cB hH kK cC s) fun s' =>
      s'.server = s.server ∧ s'.config = s.config ∧
      connection.Rules.half_close s.rules = ok s'.rules ∧
      (s'.read = .Discard ∨ s'.read = .Ended) ∧
      s'.write = .Ended ∧ s'.connection = s.connection ∧ s'.decoder = s.decoder ∧
      s'.reading = s.reading ∧ s'.segment = s.segment ∧
      s'.exchanges = s.exchanges ∧ s'.oldest = s.oldest ∧ s'.user = s.user ∧
      s'.pending_handoff = s.pending_handoff := by
  intro s' h
  unfold rules.Http1.half_close at h
  ok_simp h
  obtain ⟨ended, -, r, hr, r1, hr1, h⟩ := h
  have hre : r = .Discard ∨ r = .Ended := by
    split at hr <;> (ok_simp hr; subst hr; simp)
  split at h
  · ok_simp h; subst h
    exact ⟨rfl, rfl, hr1, hre, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC _ _ s' h
    exact ⟨sc.server, sc.config, sc.rules ▸ hr1, sc.read ▸ hre, sc.write,
      sc.connection, sc.decoder, sc.reading, sc.segment, sc.exchanges, sc.oldest, hu, sc.handoff⟩

theorem close_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.close aR aM cB hH kK cC s) fun s' =>
      s'.server = s.server ∧ s'.config = s.config ∧
      connection.Rules.close s.rules = ok s'.rules ∧
      s'.read = .Ended ∧ s'.write = .Ended ∧ s'.connection.live = false ∧
      s'.decoder = s.decoder ∧ s'.reading = s.reading ∧ s'.segment = s.segment ∧
      ∃ es, Pushed s.user s'.user es ∧
        ∀ e ∈ es, QuietEvt e := by
  intro s' h
  unfold rules.Http1.close at h
  ok_simp h
  obtain ⟨s1, h1, s2, h2, r, hr, s3, h3, h⟩ := h
  have hs1 : SameCore s s1 ∧ ∃ es1, Pushed s.user s1.user es1 ∧
      ∀ e ∈ es1, QuietEvt e := by
    split at h1
    · ok_simp h1; subst h1; exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
    · ok_simp h1
      obtain ⟨s1a, h1a, r0, b, hrb, first, -, from_, -, i, -, i1, -, i2, -, b2, -, h1⟩ := h1
      have hre : r0 = s1a.read := by
        split at hrb <;> (ok_simp hrb; obtain ⟨rfl, -⟩ := hrb; simp [*])
      obtain ⟨sc1a, hu1a⟩ := cancel_requests_core aR aM cB hH kK cC s s1a h1a
      obtain ⟨sc1b, hp1b⟩ := emit_core aR aM cB hH kK cC _ _ s1 h1
      have hsc : SameCore s s1 :=
        ⟨sc1b.server.trans sc1a.server, sc1b.config.trans sc1a.config,
         sc1b.rules.trans sc1a.rules, sc1b.read.trans (hre.trans sc1a.read),
         sc1b.write.trans sc1a.write, sc1b.connection.trans sc1a.connection,
         sc1b.decoder.trans sc1a.decoder, sc1b.reading.trans sc1a.reading,
         sc1b.segment.trans sc1a.segment, sc1b.exchanges.trans sc1a.exchanges,
         sc1b.oldest.trans sc1a.oldest, sc1b.handoff.trans sc1a.handoff⟩
      rcases hp1b with ⟨-, hp⟩ | ⟨-, hp⟩
      · exact ⟨hsc, _, hu1a ▸ hp, by simp [QuietEvt, Http1EngineLengthBody.Benign]⟩
      · exact ⟨hsc, [], hu1a ▸ hp, by simp⟩
  obtain ⟨sc1, es1, hp1, hb1⟩ := hs1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    clear_pending_core aR aM cB hH kK cC _ s2 h2
  obtain ⟨sc3, hu3⟩ := send_core aR aM cB hH kK cC _ _ s3 h3
  obtain ⟨sc4, hp4⟩ := emit_core aR aM cB hH kK cC s3 _ s' h
  have hpush : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e := by
    have hp13 : Pushed s.user s3.user es1 := by rw [hu3, c10]; exact hp1
    rcases hp4 with ⟨-, hp4⟩ | ⟨-, hp4⟩
    · refine ⟨es1 ++ [Event.Closed], hp13.trans hp4, fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact hb1 e he
      · simp at he; subst he; simp [QuietEvt, Http1EngineLengthBody.Benign]
    · exact ⟨es1, by simpa using hp13.trans hp4, hb1⟩
  refine ⟨sc4.server.trans (sc3.server.trans (c1.trans sc1.server)),
    sc4.config.trans (sc3.config.trans (c2.trans sc1.config)),
    by rw [sc4.rules, sc3.rules]; exact (c3.trans sc1.rules) ▸ hr,
    sc4.read.trans (sc3.read.trans c4),
    sc4.write.trans (sc3.write.trans c5),
    by rw [sc4.connection, sc3.connection, c6],
    sc4.decoder.trans (sc3.decoder.trans (c7.trans sc1.decoder)),
    sc4.reading.trans (sc3.reading.trans (c8.trans sc1.reading)),
    sc4.segment.trans (sc3.segment.trans (c9.trans sc1.segment)),
    hpush⟩

theorem finish_closure_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.finish_closure aR aM cB hH kK cC s) fun s' =>
      (s' = s) ∨
      (s'.server = s.server ∧ s'.config = s.config ∧
       connection.Rules.close s.rules = ok s'.rules ∧
       s'.read = .Ended ∧ s'.write = .Ended ∧ s'.connection.live = false ∧
       s'.decoder = s.decoder ∧ s'.reading = s.reading ∧ s'.segment = s.segment ∧
       ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e) := by
  intro s' h
  unfold rules.Http1.finish_closure at h
  ok_simp h
  obtain ⟨w, b, hw, h⟩ := h
  have hwe : w = s.write := by
    split at hw <;> (ok_simp hw; obtain ⟨rfl, -⟩ := hw; simp [*])
  have hsw : ({ s with write := w } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by
    rw [hwe]
  rw [hsw] at h
  split at h
  · exact Or.inr (close_core aR aM cB hH kK cC s s' h)
  · ok_simp h; subst h; exact Or.inl rfl

theorem hand_over_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (hand : Handoff) :
    Ok (rules.Http1.hand_over aR aM cB hH kK cC s hand) fun s' =>
      s'.server = s.server ∧ s'.config = s.config ∧
      connection.Rules.end_requests s.rules = ok s'.rules ∧
      s'.connection.live = false ∧ s'.decoder = s.decoder ∧ s'.reading = s.reading ∧
      s'.segment = s.segment ∧
      ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e := by
  intro s' h
  unfold rules.Http1.hand_over at h
  ok_simp h
  obtain ⟨s1, h1, r, hr, h⟩ := h
  have hs1 : SameCore s s1 ∧ ∃ es1, Pushed s.user s1.user es1 ∧
      ∀ e ∈ es1, QuietEvt e := by
    split at h1
    · ok_simp h1; subst h1; exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
    · ok_simp h1
      obtain ⟨i, -, h1⟩ := h1
      split at h1
      · ok_simp h1
        obtain ⟨first, -, i1, -, i2, -, h1⟩ := h1
        obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC s _ s1 h1
        rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
        · exact ⟨sc, _, hp, by simp [QuietEvt, Http1EngineLengthBody.Benign]⟩
        · exact ⟨sc, [], hp, by simp⟩
      · ok_simp h1; subst h1; exact ⟨SameCore.refl _, [], Pushed.refl _, by simp⟩
  obtain ⟨sc1, es1, hp1, hb1⟩ := hs1
  obtain ⟨sc2, hp2⟩ := emit_core aR aM cB hH kK cC _ _ s' h
  have hpush : ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e := by
    rcases hp2 with ⟨-, hp2⟩ | ⟨-, hp2⟩
    · refine ⟨es1 ++ [Event.HandedOff hand.number hand.tunnel], hp1.trans hp2, fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact hb1 e he
      · simp at he; subst he; simp [QuietEvt, Http1EngineLengthBody.Benign]
    · exact ⟨es1, by simpa using hp1.trans hp2, hb1⟩
  exact ⟨sc2.server.trans sc1.server, sc2.config.trans sc1.config,
    sc2.rules ▸ (sc1.rules ▸ hr), by rw [sc2.connection],
    sc2.decoder.trans sc1.decoder, sc2.reading.trans sc1.reading,
    sc2.segment.trans sc1.segment, hpush⟩

theorem takes_command_room (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.takes_command aR aM cB hH kK cC s = ok true) :
    s.user.len.val + 1 ≤ USER.val := by
  unfold rules.Http1.takes_command at h
  split at h
  · unfold rules.Http1.command_room at h
    ok_simp h
    obtain ⟨_, -, b, hb, h⟩ := h
    split at h
    · rename_i hbt
      have := room_spec aR aM cB hH kK cC s _ _ b hb hbt
      simp [rules.RULE_EVENTS] at this
      omega
    · simp at h
  · have := room_spec aR aM cB hH kK cC s 1#usize 0#usize true h rfl
    simp at this
    omega

theorem encode_response_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (resp : rules.ResponseMessage) (room : B) (cl : Bool) :
    Ok (rules.Http1.encode_response aR aM cB hH kK cC s head resp room cl) fun p =>
      SameCore s p.2 ∧ p.2.user = s.user := by
  intro p h
  unfold rules.Http1.encode_response at h
  ok_simp h
  obtain ⟨octets, -, out, back, -, reason, -, started, e, out1, -, e1, out2, lines, -, h⟩ := h
  have htail : ∀ (e0 : fictionet_proto_http1.http1.encoder.Encoder K LINES) (o0 : Slice U8),
      (do
        let o ← fictionet_core.table.Table.get s.exchanges s.oldest
        match o with
        | none => ok (none, { s with encoder := e0 })
        | some request =>
          let o1 ← connection.Rules.oldest s.rules
          match o1 with
          | none => ok (none, { s with encoder := e0 })
          | some exchange =>
            let date ← cC.date s.clock s.now
            let ctx ← rules.response_context request.request octets resp.context date cl exchange.received
            let (r, e2, out3) ←
              fictionet_proto_http1.http1.encoder.Encoder.head kK e0 o0
                (fictionet_proto_http1.http1.send.SendContext.Response ctx) resp.kind
            match r with
            | .Ok length =>
              let room1 := back out3
              let bytes ← fictionet_core.piece.Piece.new aR room1
              let bytes1 ← fictionet_core.piece.Piece.truncate aR bytes length
              ok (some (fictionet_core.byte_stream.octets.Octets.Range bytes1),
                { s with encoder := e2 })
            | .Err _ => ok (none, { s with encoder := e2 })) = ok p →
      SameCore s p.2 ∧ p.2.user = s.user := by
    intro e0 o0 ht
    ok_simp ht
    obtain ⟨o, -, ht⟩ := ht
    cases o with
    | none => ok_simp ht; subst ht; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    | some req =>
      ok_simp ht
      obtain ⟨o1, -, ht⟩ := ht
      cases o1 with
      | none => ok_simp ht; subst ht; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      | some ex =>
        ok_simp ht
        obtain ⟨_, -, _, -, r, e2, out3, -, ht⟩ := ht
        cases r with
        | Ok len =>
          ok_simp ht
          obtain ⟨_, -, _, -, ht⟩ := ht
          subst ht
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        | Err _ =>
          ok_simp ht; subst ht
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  split at h
  · ok_simp h
    obtain ⟨f, -, h⟩ := h
    split at h
    · ok_simp h
      obtain ⟨_, -, _, -, r, e2, out3, -, h⟩ := h
      cases r with
      | Ok _ => exact htail e2 out3 h
      | Err _ => ok_simp h; subst h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · exact htail e1 out2 h
  · ok_simp h; subst h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem encode_request_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (line : rules.RequestLine) (room : B)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool) (ctx : RequestContext) :
    Ok (rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx) fun p =>
      SameCore s p.2 ∧ p.2.user = s.user ∧
      ∀ bytes asked traits, p.1 = some (bytes, asked, traits) →
        ∃ octets meth safe idem,
          hH.octets head = ok octets ∧
          fields.part octets line.method.start line.method.end = ok meth ∧
          rules.method_facts meth = ok (asked, safe, idem) ∧
          traits.safe = safe ∧ traits.idempotent = idem := by
  intro p h
  unfold rules.Http1.encode_request at h
  ok_simp h
  obtain ⟨octets, hoct, meth, hmeth, asked, safe, idem, hmf, mod, -, out, back, -,
    target, -, started, e0, out1, -, e1, out2, written, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨turi, -, r1, e2, out3, -, h⟩ := h
    cases r1 with
    | Ok len =>
      ok_simp h
      obtain ⟨bytes, -, bytes1, -, h⟩ := h
      subst h
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun b a tr hc => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨-, rfl, rfl⟩ := hc
      exact ⟨octets, meth, safe, idem, hoct, hmeth, hmf, rfl, rfl⟩
    | Err _ =>
      ok_simp h; subst h
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ hc => by cases hc⟩
  · ok_simp h; subst h
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun _ _ _ hc => by cases hc⟩

theorem finish_sending_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (w : Sending) :
    Ok (rules.Http1.finish_sending aR aM cB hH kK cC s w) fun s' =>
      s'.server = s.server ∧ s'.config = s.config ∧
      s'.decoder = s.decoder ∧ s'.reading = s.reading ∧ s'.segment = s.segment ∧
      ∃ r1, (if s.server then ok s.rules else connection.Rules.request_sent s.rules w.number) = ok r1 ∧
        ((w.close.closing = true ∧
          ((connection.Rules.half_close r1 = ok s'.rules ∧
            (s'.read = .Discard ∨ s'.read = .Ended) ∧ s'.write = .Ended ∧
            s'.connection = s.connection ∧ s'.exchanges = s.exchanges ∧ s'.oldest = s.oldest ∧
            s'.user = s.user ∧ s'.pending_handoff = s.pending_handoff) ∨
           (∃ r2, connection.Rules.half_close r1 = ok r2 ∧ connection.Rules.close r2 = ok s'.rules ∧
            s'.read = .Ended ∧ s'.write = .Ended ∧ s'.connection.live = false ∧
            ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e))) ∨
         (w.close.closing = false ∧
          ((s'.rules = r1 ∧ s'.read = s.read ∧ s'.write = .Ready ∧
            s'.connection = s.connection ∧ s'.exchanges = s.exchanges ∧ s'.oldest = s.oldest ∧
            s'.user = s.user ∧ s'.pending_handoff = none) ∨
           (s.pending_handoff ≠ none ∧ connection.Rules.end_requests r1 = ok s'.rules ∧
            s'.connection.live = false ∧
            ∃ es, Pushed s.user s'.user es ∧ ∀ e ∈ es, QuietEvt e)))) := by
  intro s' h
  unfold rules.Http1.finish_sending at h
  ok_simp h
  obtain ⟨s1, h1, r1, w1, hr1, h⟩ := h
  obtain ⟨sc1, hu1⟩ := active_core aR aM cB hH kK cC s s1 h1
  have hrw : (if s.server then ok s.rules else connection.Rules.request_sent s.rules w.number) =
      ok r1 ∧ w1 = w := by
    rw [← sc1.server, ← sc1.rules]
    split at hr1
    · rename_i hs
      simp only [ok_eq_ok, Prod.mk.injEq] at hr1
      simp only [hs, ↓reduceIte]
      exact ⟨congrArg ok hr1.1, hr1.2.symm⟩
    · rename_i hs
      ok_simp hr1
      obtain ⟨r1', hr1', hp⟩ := hr1
      simp only [Prod.mk.injEq] at hp
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hp.1 ▸ hr1', hp.2.symm⟩
  obtain ⟨hr1', hw1⟩ := hrw
  rw [hw1] at h
  split at h
  · rename_i hcl
    ok_simp h
    obtain ⟨s2, h2, h⟩ := h
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13⟩ :=
      half_close_core aR aM cB hH kK cC _ s2 h2
    rcases finish_closure_core aR aM cB hH kK cC s2 s' h with rfl | hfc
    · exact ⟨hc1.trans sc1.server, hc2.trans sc1.config, hc7.trans sc1.decoder,
        hc8.trans sc1.reading, hc9.trans sc1.segment, r1, hr1',
        Or.inl ⟨hcl, Or.inl ⟨hc3, hc4, hc5, hc6.trans sc1.connection,
          hc10.trans sc1.exchanges, hc11.trans sc1.oldest, hc12.trans hu1, hc13.trans sc1.handoff⟩⟩⟩
    · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, es, hp, hb⟩ := hfc
      exact ⟨f1.trans (hc1.trans sc1.server), f2.trans (hc2.trans sc1.config),
        f7.trans (hc7.trans sc1.decoder), f8.trans (hc8.trans sc1.reading),
        f9.trans (hc9.trans sc1.segment), r1, hr1',
        Or.inl ⟨hcl, Or.inr ⟨s2.rules, hc3, f3, f4, f5, f6, es, (hc12.trans hu1) ▸ hp, hb⟩⟩⟩
  · rename_i hcl
    have hclf : w.close.closing = false := by simpa using hcl
    cases hph : s1.pending_handoff with
    | none =>
      simp only [hph, core.option.Option.take] at h
      ok_simp h; subst h
      exact ⟨sc1.server, sc1.config, sc1.decoder, sc1.reading, sc1.segment, r1, hr1',
        Or.inr ⟨hclf, Or.inl ⟨rfl, sc1.read, rfl, sc1.connection, sc1.exchanges, sc1.oldest, hu1, rfl⟩⟩⟩
    | some hand =>
      simp only [hph, core.option.Option.take] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, es, hp, hb⟩ :=
        hand_over_core aR aM cB hH kK cC _ hand s' h
      have hne : s.pending_handoff ≠ none := by rw [← sc1.handoff, hph]; simp
      exact ⟨h1.trans sc1.server, h2.trans sc1.config, h5.trans sc1.decoder,
        h6.trans sc1.reading, h7.trans sc1.segment, r1, hr1',
        Or.inr ⟨hclf, Or.inr ⟨hne, h3, h4, es, hu1 ▸ hp, hb⟩⟩⟩

theorem send_data_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (bytes : fictionet_core.byte_stream.octets.Octets B) :
    Ok (rules.Http1.send_data aR aM cB hH kK cC s bytes) fun p =>
      (p.1 = false ∧ SameCore s p.2 ∧ p.2.user = s.user) ∨
      (p.1 = true ∧ ∃ w : Sending, s.write = .Body w ∧
        s.server = p.2.server ∧ s.config = p.2.config ∧
        s.decoder = p.2.decoder ∧ s.reading = p.2.reading ∧ s.segment = p.2.segment ∧
        ((p.2.rules = s.rules ∧ p.2.read = s.read ∧ p.2.connection = s.connection ∧
          p.2.exchanges = s.exchanges ∧ p.2.oldest = s.oldest ∧ p.2.user = s.user ∧
          p.2.pending_handoff = s.pending_handoff ∧
          ∃ w', p.2.write = .Body w' ∧ w'.close = w.close) ∨
         ∃ s1, rules.Http1.finish_sending aR aM cB hH kK cC s1
           { w with left := some 0#u64, waiting := none, sent := true } = ok p.2 ∧
           s1.server = s.server ∧ s1.config = s.config ∧ s1.rules = s.rules ∧
           s1.read = s.read ∧
           s1.write = .Body { w with left := some 0#u64, waiting := none, sent := true } ∧
           s1.connection = s.connection ∧ s1.decoder = s.decoder ∧
           s1.reading = s.reading ∧ s1.segment = s.segment ∧
           s1.exchanges = s.exchanges ∧ s1.oldest = s.oldest ∧ s1.user = s.user ∧
           s1.pending_handoff = s.pending_handoff)) := by
  intro p h
  unfold rules.Http1.send_data at h
  split at h
  · ok_simp h; subst h; exact Or.inl ⟨rfl, SameCore.refl _, rfl⟩
  · rename_i w hw
    ok_simp h
    obtain ⟨len, -, h⟩ := h
    split at h
    · split at h
      · ok_simp h; subst h; exact Or.inl ⟨rfl, SameCore.refl _, rfl⟩
      · split at h
        · ok_simp h; subst h; exact Or.inl ⟨rfl, SameCore.refl _, rfl⟩
        · cases hwl : w.left with
          | none =>
            simp only [hwl] at h
            ok_simp h
            obtain ⟨before, -, s0, rb0, -, r, e, s1_, -, h⟩ := h
            cases r with
            | Err _ =>
              ok_simp h; subst h
              exact Or.inl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
            | Ok pref =>
              ok_simp h
              obtain ⟨s1, h1, s2, h2, i, -, s2_, rb1, -, r1, e1, s3_, -, s3, h3, s4, h4, h⟩ := h
              have sc1 : SameCore s s1 ∧ s1.user = s.user := by
                split at h1
                · ok_simp h1; obtain ⟨_, -, h1⟩ := h1
                  obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC { s with encoder := e } _ s1 h1
                  exact ⟨⟨sc.server, sc.config, sc.rules, sc.read, sc.write, sc.connection,
                    sc.decoder, sc.reading, sc.segment, sc.exchanges, sc.oldest, sc.handoff⟩, hu⟩
                · ok_simp h1; subst h1
                  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
              have sc2 := send_core aR aM cB hH kK cC s1 _ s2 h2
              have sc3 : SameCore s2 s3 ∧ s3.user = s2.user := by
                cases r1 with
                | Ok suf =>
                  dsimp only at h3
                  split at h3
                  · ok_simp h3; obtain ⟨_, -, h3⟩ := h3
                    obtain ⟨sc, hu⟩ :=
                      send_core aR aM cB hH kK cC { s2 with encoder := e1, wire_octets := i } _ s3 h3
                    exact ⟨⟨sc.server, sc.config, sc.rules, sc.read, sc.write, sc.connection,
                      sc.decoder, sc.reading, sc.segment, sc.exchanges, sc.oldest, sc.handoff⟩, hu⟩
                  · ok_simp h3; subst h3
                    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
                | Err _ =>
                  dsimp only at h3
                  ok_simp h3; subst h3
                  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
              have sc4 := active_core aR aM cB hH kK cC s3 s4 h4
              have sc14 : SameCore s s4 ∧ s4.user = s.user :=
                ⟨sc1.1.trans (sc2.1.trans (sc3.1.trans sc4.1)),
                 sc4.2.trans (sc3.2.trans (sc2.2.trans sc1.2))⟩
              subst h
              exact Or.inr ⟨rfl, w, hw, sc14.1.server.symm, sc14.1.config.symm,
                sc14.1.decoder.symm, sc14.1.reading.symm, sc14.1.segment.symm,
                Or.inl ⟨sc14.1.rules, sc14.1.read, sc14.1.connection, sc14.1.exchanges,
                  sc14.1.oldest, sc14.2, sc14.1.handoff, _, rfl, rfl⟩⟩
          | some left =>
            simp only [hwl] at h
            ok_simp h
            obtain ⟨i, -, h⟩ := h
            split at h
            · ok_simp h; subst h; exact Or.inl ⟨rfl, SameCore.refl _, rfl⟩
            · ok_simp h
              obtain ⟨i1, -, i2, -, before, -, s0, rb0, -, r, e, s1_, -, h⟩ := h
              cases r with
              | Err _ =>
                ok_simp h; subst h
                exact Or.inl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
              | Ok pref =>
                ok_simp h
                obtain ⟨s1, h1, s2, h2, i3, -, s2_, rb1, -, r1, e1, s3_, -, s3, h3, s4, h4, b0, hb0, h⟩ := h
                have sc1 : SameCore s s1 ∧ s1.user = s.user := by
                  split at h1
                  · ok_simp h1; obtain ⟨_, -, h1⟩ := h1
                    obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC { s with encoder := e } _ s1 h1
                    exact ⟨⟨sc.server, sc.config, sc.rules, sc.read, sc.write, sc.connection,
                      sc.decoder, sc.reading, sc.segment, sc.exchanges, sc.oldest, sc.handoff⟩, hu⟩
                  · ok_simp h1; subst h1
                    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
                have sc2 := send_core aR aM cB hH kK cC s1 _ s2 h2
                have sc3 : SameCore s2 s3 ∧ s3.user = s2.user := by
                  cases r1 with
                  | Ok suf =>
                    dsimp only at h3
                    split at h3
                    · ok_simp h3; obtain ⟨_, -, h3⟩ := h3
                      obtain ⟨sc, hu⟩ :=
                        send_core aR aM cB hH kK cC { s2 with encoder := e1, wire_octets := i3 } _ s3 h3
                      exact ⟨⟨sc.server, sc.config, sc.rules, sc.read, sc.write, sc.connection,
                        sc.decoder, sc.reading, sc.segment, sc.exchanges, sc.oldest, sc.handoff⟩, hu⟩
                    · ok_simp h3; subst h3
                      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
                  | Err _ =>
                    dsimp only at h3
                    ok_simp h3; subst h3
                    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
                have sc4 := active_core aR aM cB hH kK cC s3 s4 h4
                have sc14 : SameCore s s4 ∧ s4.user = s.user :=
                  ⟨sc1.1.trans (sc2.1.trans (sc3.1.trans sc4.1)),
                   sc4.2.trans (sc3.2.trans (sc2.2.trans sc1.2))⟩
                split at h
                · rename_i hbt
                  have hi2 : i2 = 0#u64 := by
                    rw [hbt] at hb0
                    split at hb0
                    · rfl
                    · simp at hb0
                  ok_simp h
                  obtain ⟨s4_, _, -, r2, e2, _, -, fin, -, s5, h5, h⟩ := h
                  subst h
                  rw [hi2] at h5
                  have hfc := finish_sending_core aR aM cB hH kK cC _ _ s5 h5
                  exact Or.inr ⟨rfl, w, hw,
                    (hfc.1.trans sc14.1.server).symm, (hfc.2.1.trans sc14.1.config).symm,
                    (hfc.2.2.1.trans sc14.1.decoder).symm, (hfc.2.2.2.1.trans sc14.1.reading).symm,
                    (hfc.2.2.2.2.1.trans sc14.1.segment).symm,
                    Or.inr ⟨_, h5, sc14.1.server, sc14.1.config, sc14.1.rules, sc14.1.read, rfl,
                      sc14.1.connection, sc14.1.decoder, sc14.1.reading, sc14.1.segment,
                      sc14.1.exchanges, sc14.1.oldest, sc14.2, sc14.1.handoff⟩⟩
                · ok_simp h; subst h
                  exact Or.inr ⟨rfl, w, hw, sc14.1.server.symm, sc14.1.config.symm,
                    sc14.1.decoder.symm, sc14.1.reading.symm, sc14.1.segment.symm,
                    Or.inl ⟨sc14.1.rules, sc14.1.read, sc14.1.connection, sc14.1.exchanges,
                      sc14.1.oldest, sc14.2, sc14.1.handoff, _, rfl, rfl⟩⟩
    · ok_simp h; subst h; exact Or.inl ⟨rfl, SameCore.refl _, rfl⟩
  · ok_simp h; subst h; exact Or.inl ⟨rfl, SameCore.refl _, rfl⟩

theorem send_end_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (trailers : Option (H × B)) :
    Ok (rules.Http1.send_end aR aM cB hH kK cC s trailers) fun p =>
      (p.1 = false ∧ SameCore s p.2 ∧ p.2.user = s.user) ∨
      (p.1 = true ∧ ∃ w : Sending, s.write = .Body w ∧
        ∃ s1, rules.Http1.finish_sending aR aM cB hH kK cC s1 w = ok p.2 ∧
          SameCore s s1 ∧ s1.user = s.user) := by
  intro p h
  unfold rules.Http1.send_end at h
  split at h
  · ok_simp h; subst h; exact Or.inl ⟨rfl, SameCore.refl _, rfl⟩
  · rename_i w hw
    dsimp only at h
    split at h
    · ok_simp h; subst h; exact Or.inl ⟨rfl, SameCore.refl _, rfl⟩
    · split at h
      on_goal 2 =>
        split at h
        on_goal 1 =>
          split at h
          on_goal 2 => ok_simp h; subst h; exact Or.inl ⟨rfl, SameCore.refl _, rfl⟩
      all_goals
        cases trailers with
        | none =>
          dsimp only at h
          ok_simp h
          obtain ⟨_, -, _, _, -, r, e, _, -, h⟩ := h
          cases r with
          | Ok len =>
            dsimp only at h
            ok_simp h
            obtain ⟨_, -, s1, hs1, s2, hs2, rfl⟩ := h
            obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC { s with encoder := e } _ s1 hs1
            exact Or.inr ⟨rfl, w, hw, s1, hs2,
              ⟨sc.server, sc.config, sc.rules, sc.read, sc.write, sc.connection,
               sc.decoder, sc.reading, sc.segment, sc.exchanges, sc.oldest, sc.handoff⟩, hu⟩
          | Err _ =>
            dsimp only at h
            ok_simp h; subst h
            exact Or.inl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        | some x =>
          rcases x with ⟨trailer, room⟩
          dsimp only at h
          ok_simp h
          obtain ⟨_, _, -, r, e, _, -, h⟩ := h
          cases r with
          | Ok _ =>
            dsimp only at h
            ok_simp h
            obtain ⟨written, e1, _, -, h⟩ := h
            split at h
            · ok_simp h
              obtain ⟨r1, e2, _, -, h⟩ := h
              cases r1 with
              | Ok len =>
                dsimp only at h
                ok_simp h
                obtain ⟨_, -, _, -, s1, hs1, s2, hs2, rfl⟩ := h
                obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC { s with encoder := e2 } _ s1 hs1
                exact Or.inr ⟨rfl, w, hw, s1, hs2,
                  ⟨sc.server, sc.config, sc.rules, sc.read, sc.write, sc.connection,
                   sc.decoder, sc.reading, sc.segment, sc.exchanges, sc.oldest, sc.handoff⟩, hu⟩
              | Err _ =>
                dsimp only at h
                ok_simp h; subst h
                exact Or.inl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
            · ok_simp h; subst h
              exact Or.inl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
          | Err _ =>
            dsimp only at h
            ok_simp h; subst h
            exact Or.inl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · ok_simp h; subst h; exact Or.inl ⟨rfl, SameCore.refl _, rfl⟩

end Helpers

end Http1EngineRuns
