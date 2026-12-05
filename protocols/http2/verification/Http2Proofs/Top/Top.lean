import Http2Proofs.Lemmas.TopHelpers

/-! # The translated frame reader and writer against RFC 9113

`frame_reader_rfc`: the translated `FrameParser`, fed octet by octet from a
fresh parser with the receiver's SETTINGS_MAX_FRAME_SIZE, waits exactly
while no complete frame starts the octets (`Http2.splitFrame`), gives a
complete frame as `Http2.ReadAllowed` allows, and refuses only as the RFC
allows (`Permitted`), whatever octets complete the frame.

`frame_emitter_rfc`: `Frame::emitter` accepts a frame exactly when the spec
lets a sender write its meaning, and `PutFrame::emit` writes `Http2.encode`
of that meaning.

`early_refusal_rfc`: any refusal after the nine header octets is backed by
`Http2.headerViolations` or `Http2.streamIdViolations`. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

set_option quotPrecheck false in
/-- The spec's octets for translated octets. -/
local notation:max "octs " l:max => List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) l

/-! ## The whole reader against RFC 9113 -/

set_option quotPrecheck false in
local notation "CONTENT " c:max f:max =>
  ((match (f : Http2.Frame) with
   | .settings false ps => Http2.settingsViolations c ps
   | .pushPromise _ _ _ promised _ => Http2.pushViolations c promised
   | .windowUpdate s inc => Http2.windowUpdateViolations c s inc
   | _ => []) : List Http2.Violation)

set_option quotPrecheck false in
local notation "PERMITTED " m:max e:max bs:max H:max P:max R:max =>
  ∃ v : Http2.Violation,
    (match (e : http2.Error) with
     | .Length => some Http2.ErrorCode.frameSizeError
     | .Stream => some Http2.ErrorCode.protocolError
     | .Padding => some Http2.ErrorCode.protocolError
     | .PaddingOctets => some Http2.ErrorCode.protocolError
     | .Setting => some Http2.ErrorCode.protocolError
     | .SettingWindow => some Http2.ErrorCode.flowControlError
     | .Window => some Http2.ErrorCode.protocolError
     | _ => none) = some v.code ∧
    (Http2.ReadAllowed m bs (.frame H P (.error v) R) ∨ v ∈ Http2.streamIdViolations H ∨
      ∃ f, Http2.ReadAllowed m bs (.frame H P (.ok f) R) ∧ v.mandatory = true ∧
        ∀ c : Http2.Conn, v ∈ CONTENT c f ∧
          (v.scope ≠ .connection →
            ∀ w ∈ CONTENT c f, w.mandatory = true → w.scope ≠ .connection))

set_option quotPrecheck false in
local notation "SPAN " fr:max s:max =>
  List.map (fun b : U8 => (⟨b.bv⟩ : UInt8))
    (List.take (UScalar.val (fictionet_codec.parse.Span.end s) - UScalar.val (fictionet_codec.parse.Span.start s))
      (List.drop (UScalar.val (fictionet_codec.parse.Span.start s)) fr))

set_option quotPrecheck false in
local notation "DEP " d:max =>
  (⟨decide (2 ^ 31 ≤ Wire.beNat (http2.Dependency.node d).val),
    Wire.beNat (http2.Dependency.node d).val % 2 ^ 31, (http2.Dependency.weight d).val⟩ : Http2.Priority)

set_option quotPrecheck false in
local notation "MEANING " fr:max f:max =>
  (match (http2.Frame.payload f : http2.Payload) with
   | .Data d pad => Http2.Frame.data (http2.Frame.stream f).val (Http2.bit (http2.Frame.flags f).val 0)
       (pad.map (fun s => SPAN fr s)) (SPAN fr d)
   | .Headers frag pri pad =>
     Http2.Frame.headers (http2.Frame.stream f).val (Http2.bit (http2.Frame.flags f).val 0)
       (Http2.bit (http2.Frame.flags f).val 2) (pad.map (fun s => SPAN fr s)) (pri.map (fun d => DEP d))
       (SPAN fr frag)
   | .Priority d => Http2.Frame.priority (http2.Frame.stream f).val (DEP d)
   | .Reset code => Http2.Frame.rstStream (http2.Frame.stream f).val (Http2.ErrorCode.ofNat code.val)
   | .Settings l => Http2.Frame.settings (Http2.bit (http2.Frame.flags f).val 0)
       (Http2.decodeSettings (SPAN fr l.span))
   | .PushPromise pr frag pad => Http2.Frame.pushPromise (http2.Frame.stream f).val
       (Http2.bit (http2.Frame.flags f).val 2) (pad.map (fun s => SPAN fr s)) pr.val (SPAN fr frag)
   | .Ping a => Http2.Frame.ping (Http2.bit (http2.Frame.flags f).val 0)
       (List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) a.val)
   | .GoAway last code dbg => Http2.Frame.goaway last.val (Http2.ErrorCode.ofNat code.val) (SPAN fr dbg)
   | .WindowUpdate inc => Http2.Frame.windowUpdate (http2.Frame.stream f).val inc.val
   | .Continuation frag => Http2.Frame.continuation (http2.Frame.stream f).val
       (Http2.bit (http2.Frame.flags f).val 2) (SPAN fr frag)
   | .Unknown k b => Http2.Frame.unknown k.val (http2.Frame.flags f).val (http2.Frame.stream f).val
       (SPAN fr b))

theorem permitted_eq (m : Nat) (e : http2.Error) (bs : Http2.Bytes) (H : Http2.FrameHeader)
    (P R : Http2.Bytes) (hs : Http2.splitFrame bs = some (H, P, R)) :
    Permitted m e H P → PERMITTED m e bs H P R := by
  rintro ⟨v, hc, hv | hv | ⟨f, hd, hm, hall⟩⟩
  · refine ⟨v, hc, ?_⟩; left; simp only [Http2.ReadAllowed]; exact ⟨hs, hv⟩
  · refine ⟨v, hc, ?_⟩; right; left; exact hv
  · refine ⟨v, hc, ?_⟩; right; right
    refine ⟨f, by simp only [Http2.ReadAllowed]; exact ⟨hs, hd⟩, hm, ?_⟩
    intro c
    obtain ⟨h1, h2⟩ := hall c
    cases f <;> exact ⟨h1, h2⟩

theorem meaning_eq (fr : List U8) (f : http2.Frame) : meaning fr f = MEANING fr f := by
  unfold meaning spanOf depMeaning
  cases f with | mk s fl p =>
  cases p <;> first | rfl | simp only [bit_eq]

/-- RFC 9113 §4.1, §4.2, §5.4, §6. `Frame::parser(mx)`, for a receiver
whose SETTINGS_MAX_FRAME_SIZE `mx` is one §6.5.2 allows, given any octets
one at a time (`Bytewise::byte`), then `next`. -/
theorem frame_reader_rfc (mx : U32) (hm : Http2.minMaxFrameSize ≤ mx.val) (input : List U8) :
    ∃ s o s', (do
        let p ← http2.Frame.parser mx
        input.foldlM http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte p) = ok s ∧
      http2.FrameParser.Insts.Fictionet_codecMachineSourceResultFedFrameError.next s = ok (o, s') ∧
      match Http2.splitFrame (octs input) with
      | none =>
        (∀ v, o ≠ some (.Ok v)) ∧
        (o = none → ∃ s'', http2.FrameParser.Insts.Fictionet_codecParseParseFrameError.end s =
            ok ((if input = [] then .Ok () else .Err .Cut), s'')) ∧
        (∀ e, o = some (.Err e) → ∀ w : List U8, input <+: w → ∀ H P R,
            Http2.splitFrame (octs w) = some (H, P, R) → PERMITTED mx.val e (octs w) H P R)
      | some (H, P, R) =>
        match o with
        | some (.Ok (.Last f)) =>
          s.read.val = 9 + P.length ∧
          Http2.ReadAllowed mx.val (octs input)
            (.frame H P (.ok (MEANING (input.take (9 + P.length)) f)) (octs (input.drop s.read.val))) ∧
          Http2.streamIdViolations H = []
        | some (.Err e) => PERMITTED mx.val e (octs input) H P R
        | _ => False := by
  have hm' : 256 ≤ mx.val := by simp only [Http2.minMaxFrameSize] at hm; omega
  have hfold : (do
      let p ← http2.Frame.parser mx
      input.foldlM http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte p) =
      ok (feedC (c0 mx) input).1.toP := by
    rw [parser_eq]
    simpa using fold_eq (c0 mx) (inv_c0 mx) input
  have hinv := inv_feed (c0 mx) (inv_c0 mx) input
  exists (feedC (c0 mx) input).1.toP, (feedC (c0 mx) input).1.out,
    ({ (feedC (c0 mx) input).1 with out := none } : Cfg).toP
  refine ⟨hfold, next_eq _, ?_⟩
  cases hs : Http2.splitFrame (octs input) with
  | some t =>
    obtain ⟨H, P, R⟩ := t
    have hs0 := hs
    obtain ⟨sp⟩ := split_inv _ H P R hs
    have hop := op_frame mx sp.h9 sp.p sp.rest sp.h9Len sp.pLen
    have hrr := read_rfc (mx := mx) sp.h9 sp.p sp.h9Len sp.pLen hm'
    have h9l := sp.h9Len
    have hpl := sp.pLen
    have hinp := sp.eq
    have hHeq := sp.hdrEq
    have hPeq := sp.pEq
    have hReq := sp.rEq
    generalize sp.h9 = h9, sp.p = p, sp.rest = rest at hop hrr h9l hpl hinp hHeq hPeq hReq
    clear sp
    subst hinp hHeq hPeq hReq
    simp only [List.length_map]
    cases hr : rustRead mx h9 p with
    | frame f =>
      rw [hr] at hop hrr
      obtain ⟨hfull, hout, hrest⟩ := hop
      rw [hout]
      dsimp only
      have hcount : (feedC (c0 mx) (h9 ++ p ++ rest)).1.read = 9 + p.length := by
        rcases feed_count (c0 mx) (h9 ++ p ++ rest) with ⟨e, he⟩ | hc
        · rw [he] at hout; simp [refusal_out] at hout
        · rw [hrest] at hc
          simp only [show (c0 mx).read = 0 from rfl, List.length_append, h9l] at hc
          omega
      have hread : (feedC (c0 mx) (h9 ++ p ++ rest)).1.toP.read.val = 9 + p.length := by
        show (uz _).val = _
        rw [uz_val_of _ hinv.1.read, hcount]
      have h9p : 9 + p.length = (h9 ++ p).length := by simp [h9l]
      have htake : (h9 ++ p ++ rest).take (9 + p.length) = h9 ++ p := by
        rw [h9p, List.take_left]
      have hdrop : (h9 ++ p ++ rest).drop (9 + p.length) = rest := by
        rw [h9p, List.drop_left]
      refine ⟨hread, ?_, hrr.2⟩
      simp only [Http2.ReadAllowed]
      refine ⟨?_, ?_⟩
      · rw [hs, hread, hdrop]
      · have hd := hrr.1
        rw [meaning_eq] at hd
        rw [htake]
        exact hd
    | refused e k =>
      rw [hr] at hop hrr
      obtain ⟨h1, -⟩ := hop
      rw [h1]
      simp only [refusal_out]
      exact permitted_eq _ e _ _ _ _ hs0 hrr
  | none =>
    dsimp only
    by_cases hf : fullC (feedC (c0 mx) input).1 = true
    · obtain ⟨cn⟩ := complete_of_none input hs
      have hop := op_frame mx cn.h9 cn.p [] cn.h9Len cn.pLen
      rw [List.append_nil, ← cn.eq, feedC_append_full _ _ _ hf] at hop
      cases hr : rustRead mx cn.h9 cn.p with
      | frame f =>
        rw [hr] at hop
        obtain ⟨-, -, hrest⟩ := hop
        simp only at hrest
        exact absurd (List.append_eq_nil_iff.mp hrest).2 cn.zsNe
      | refused e k =>
        rw [hr] at hop
        obtain ⟨h1, -⟩ := hop
        have hc : (feedC (c0 mx) input).1 = refusal mx e := (Prod.mk.inj h1).1
        rw [hc, refusal_out]
        refine ⟨(fun v h => by cases h), (fun h => by cases h), ?_⟩
        intro e' he' w hw H P R hsw
        simp only [Option.some.injEq, core.result.Result.Err.injEq] at he'
        subst he'
        obtain ⟨n, hn⟩ := feed_suffix (c0 mx) input
        have hpre : feedC (c0 mx) (input.take n) = (refusal mx e, []) := by
          apply feed_prefix (c0 mx) (refusal mx e) (input.take n) (input.drop n) _ (fullC_refusal mx e)
          rw [List.take_append_drop, ← hn, ← hc]
        exact permitted_eq _ e _ H P R hsw
          (refuse_permitted mx hm' (input.take n) e hpre w ((List.take_prefix n input).trans hw) H P R hsw)
    · have hf' : fullC (feedC (c0 mx) input).1 = false := by simpa using hf
      have ho := fullC_out _ hf'
      rw [ho]
      refine ⟨(fun v h => by cases h), (fun _ => ?_), (fun e h => by cases h)⟩
      have hleft : (feedC (c0 mx) input).2 = [] := by
        by_contra hne
        exact hf (feed_left_full (c0 mx) input hne)
      have hcount : (feedC (c0 mx) input).1.read = input.length := by
        rcases feed_count (c0 mx) input with ⟨e, he⟩ | hc
        · rw [he] at hf'; simp [fullC_refusal] at hf'
        · rw [hleft] at hc; simpa [show (c0 mx).read = 0 from rfl] using hc
      refine ⟨(feedC (c0 mx) input).1.toP, ?_⟩
      rw [stop_eq _ hinv.1, fullC_state _ hf', hcount]
      by_cases hi : input = []
      · subst hi; rfl
      · simp [hi]

/-- RFC 9113 §4.1, §6.5: input that ends inside a frame identifiable as
SETTINGS (`Http2.incompleteSettings`) is never taken as a frame. -/
theorem incomplete_settings_rfc (mx : U32) (hm : Http2.minMaxFrameSize ≤ mx.val) (input : List U8)
    (h : Http2.incompleteSettings (octs input) = true) :
    ∃ s o s', (do
        let p ← http2.Frame.parser mx
        input.foldlM http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte p) = ok s ∧
      http2.FrameParser.Insts.Fictionet_codecMachineSourceResultFedFrameError.next s = ok (o, s') ∧
      (∀ v, o ≠ some (.Ok v)) ∧
      (o = none → ∃ e s'', http2.FrameParser.Insts.Fictionet_codecParseParseFrameError.end s =
        ok (.Err e, s'')) := by
  unfold Http2.incompleteSettings at h
  have hs : Http2.splitFrame (octs input) = none := by
    cases hsp : Http2.splitFrame (octs input) <;> simp_all
  have hne : input ≠ [] := by
    rintro rfl; simp at h
  have hfr := frame_reader_rfc mx hm input
  cases hfr with | intro s hfr =>
  cases hfr with | intro o hfr =>
  cases hfr with | intro s' hfr =>
  have hrun := hfr.1
  have hnext := hfr.2.1
  have hr := hfr.2.2
  rw [hs] at hr
  exists s, o, s'
  refine ⟨hrun, hnext, hr.1, fun ho => ?_⟩
  obtain ⟨s'', he⟩ := hr.2.1 ho
  simp only [hne, ↓reduceIte] at he
  exact ⟨_, s'', he⟩

/-! ## The frame writer against RFC 9113 -/

set_option quotPrecheck false in
local notation "INSIDE " st:max s:max =>
  (UScalar.val (fictionet_codec.parse.Span.start s) ≤ UScalar.val (fictionet_codec.parse.Span.end s) ∧
    UScalar.val (fictionet_codec.parse.Span.end s) ≤ List.length st)

set_option quotPrecheck false in
local notation "SPANSIN " st:max f:max =>
  (match (http2.Frame.payload f : http2.Payload) with
   | .Data d pad => INSIDE st d ∧ ∀ p, pad = some p → INSIDE st p
   | .Headers frag _ pad => INSIDE st frag ∧ ∀ p, pad = some p → INSIDE st p
   | .Settings l => INSIDE st (http2.SettingList.span l) ∧
       (http2.SettingList.count l).val * 6 =
         (fictionet_codec.parse.Span.end (http2.SettingList.span l)).val -
           (fictionet_codec.parse.Span.start (http2.SettingList.span l)).val
   | .PushPromise _ frag pad => INSIDE st frag ∧ ∀ p, pad = some p → INSIDE st p
   | .GoAway _ _ dbg => INSIDE st dbg
   | .Continuation frag => INSIDE st frag
   | .Unknown _ b => INSIDE st b
   | _ => True)

set_option quotPrecheck false in
local notation "SENDRULES " role:max F:max =>
  (match (F : Http2.Frame) with
   | .data s _ pad _ => s ≠ 0 ∧ Http2.padSendViolations pad = []
   | .headers s _ _ pad pri _ => s ≠ 0 ∧ Http2.padSendViolations pad = [] ∧
       (match pri with | some p => Http2.prioritySendViolations p | none => []) = []
   | .priority s p => s ≠ 0 ∧ Http2.prioritySendViolations p = []
   | .rstStream s _ => s ≠ 0
   | .settings _ ps => ps.flatMap (Http2.settingSendViolations
       (match (role : http2.Role) with | .Client => .client | .Server => .server)) = []
   | .pushPromise s _ pad promised _ => s ≠ 0 ∧ Http2.padSendViolations pad = [] ∧ promised ≠ 0
   | .ping _ _ => True
   | .goaway _ _ _ => True
   | .windowUpdate _ inc => inc ≠ 0
   | .continuation s _ _ => s ≠ 0
   | .unknown _ _ _ _ => True)

set_option quotPrecheck false in
local notation "SENDABLE " role:max st:max f:max =>
  (SPANSIN st f ∧ (http2.Frame.flags f).val = (MEANING st f).flagBits ∧
    (http2.Frame.stream f).val = (MEANING st f).streamId ∧
    (MEANING st f).header.sendValid Http2.maxMaxFrameSize = true ∧
    Http2.Properties.WellFormed (MEANING st f) ∧ SENDRULES role (MEANING st f))

theorem sendRules_eq (role : http2.Role) (F : Http2.Frame) : SendRules role F ↔ SENDRULES role F := by
  cases role <;> cases F <;> exact Iff.rfl

theorem sendable_eq (role : http2.Role) (st : List U8) (f : http2.Frame) :
    Sendable role st f ↔ SENDABLE role st f := by
  have hm := meaning_eq st f
  have hsp : SpansIn st f ↔ SPANSIN st f := Iff.rfl
  cases role with
  | Client =>
    have hsr := sendRules_eq .Client (MEANING st f)
    constructor
    · intro h
      have h1 : SPANSIN st f := hsp.mp h.spansIn
      have h2 : (http2.Frame.flags f).val = (MEANING st f).flagBits := by rw [← hm]; exact h.flagsEq
      have h3 : (http2.Frame.stream f).val = (MEANING st f).streamId := by rw [← hm]; exact h.streamEq
      have h4 : (MEANING st f).header.sendValid Http2.maxMaxFrameSize = true := by rw [← hm]; exact h.headerValid
      have h5 : Http2.Properties.WellFormed (MEANING st f) := by rw [← hm]; exact h.wellFormed
      have h6 : SENDRULES http2.Role.Client (MEANING st f) := hsr.mp (by rw [← hm]; exact h.sendRules)
      refine ⟨h1, h2, ?_⟩
      refine ⟨h3, h4, ?_⟩
      exact ⟨h5, h6⟩
    · intro h
      refine { spansIn := hsp.mpr (by tauto),
               flagsEq := by rw [hm]; tauto,
               streamEq := by rw [hm]; tauto,
               headerValid := by rw [hm]; tauto,
               wellFormed := by rw [hm]; tauto,
               sendRules := by rw [hm]; exact hsr.mpr (by tauto) }
  | Server =>
    have hsr := sendRules_eq .Server (MEANING st f)
    constructor
    · intro h
      have h1 : SPANSIN st f := hsp.mp h.spansIn
      have h2 : (http2.Frame.flags f).val = (MEANING st f).flagBits := by rw [← hm]; exact h.flagsEq
      have h3 : (http2.Frame.stream f).val = (MEANING st f).streamId := by rw [← hm]; exact h.streamEq
      have h4 : (MEANING st f).header.sendValid Http2.maxMaxFrameSize = true := by rw [← hm]; exact h.headerValid
      have h5 : Http2.Properties.WellFormed (MEANING st f) := by rw [← hm]; exact h.wellFormed
      have h6 : SENDRULES http2.Role.Server (MEANING st f) := hsr.mp (by rw [← hm]; exact h.sendRules)
      refine ⟨h1, h2, ?_⟩
      refine ⟨h3, h4, ?_⟩
      exact ⟨h5, h6⟩
    · intro h
      refine { spansIn := hsp.mpr (by tauto),
               flagsEq := by rw [hm]; tauto,
               streamEq := by rw [hm]; tauto,
               headerValid := by rw [hm]; tauto,
               wellFormed := by rw [hm]; tauto,
               sendRules := by rw [hm]; exact hsr.mpr (by tauto) }

/-- RFC 9113 §4.1, §6. `Frame::emitter`, given a frame and the storage its
spans name, accepts it exactly when the spec lets a sender write the frame's
meaning, and `PutFrame::emit` writes `Http2.encode` of that meaning. -/
theorem frame_emitter_rfc (role : http2.Role) (f : http2.Frame) (storage : Slice U8) :
    ∃ r, http2.Frame.emitter f role storage = ok r ∧
      ((∃ e, r = .Ok e) ↔ SENDABLE role storage.val f) ∧
      ∀ e, r = .Ok e → ∀ out : Slice U8, (Http2.encode (MEANING storage.val f)).length ≤ out.val.length →
        ∃ n e' out', http2.PutFrame.Insts.Fictionet_codecEmitEmit.emit e out = ok ((n, true), e', out') ∧
          octs (out'.val.take n.val) = Http2.encode (MEANING storage.val f) := by
  obtain ⟨r, hr, hpost⟩ := Library.ok_of_spec (emitter_spec role f storage)
  refine ⟨r, hr, ?_⟩
  have hw := write_rfc role f storage.val
  rw [← meaning_eq]
  cases hW : writeN role f storage.val with
  | none =>
    rw [hW] at hpost hw
    rcases r with e | err
    · exact hpost.elim
    · refine ⟨⟨(fun ⟨e, he⟩ => by cases he), (fun hS => absurd ((sendable_eq _ _ _).mpr hS) hw)⟩, ?_⟩
      intro e he
      cases he
  | some W =>
    obtain ⟨kind, fb, c, pad⟩ := W
    rw [hW] at hpost hw
    obtain ⟨hS, hbytes, hhdr⟩ := hw
    rcases r with e | err
    · refine ⟨⟨fun _ => (sendable_eq _ _ _).mp hS, fun _ => ⟨e, rfl⟩⟩, ?_⟩
      intro e' he' out hroom
      simp only [core.result.Result.Ok.injEq] at he'
      subst he'
      have hlen8 := fields_len e fb hpost.lenEq hpost.fieldsEq
      have hencl : (Http2.encode (meaning storage.val f)).length = 9 + fb.length + c.length + pad.length := by
        unfold Http2.encode
        rw [List.length_append, ← hhdr, encodeHeader_length, ← hbytes]
        simp only [List.length_map, List.length_append]
        omega
      have hpem := putFrame_emit e hpost.headerAt hpost.atEq hlen8 out
        (by rw [hpost.lenEq, hpost.contentEq, hpost.paddingEq]; omega)
      cases hpem with | intro n hpem =>
      cases hpem with | intro e' hpem =>
      cases hpem with | intro out' hpem =>
      obtain ⟨hem, htake⟩ := hpem
      exists n, e', out'
      refine ⟨hem, ?_⟩
      rw [htake, hpost.fieldsEq, hpost.contentEq, hpost.paddingEq, List.map_append,
        List.map_append, List.map_append, hpost.headerBytes]
      unfold Http2.encode
      rw [← hhdr, ← hbytes, List.map_append, List.map_append]
      simp only [List.append_assoc]
    · exact hpost.elim

/-! ## A refusal from the nine header octets alone -/

set_option quotPrecheck false in
local notation "CODE " e:max =>
  (match (e : http2.Error) with
   | .Length => some Http2.ErrorCode.frameSizeError
   | .Stream => some Http2.ErrorCode.protocolError
   | .Padding => some Http2.ErrorCode.protocolError
   | .PaddingOctets => some Http2.ErrorCode.protocolError
   | .Setting => some Http2.ErrorCode.protocolError
   | .SettingWindow => some Http2.ErrorCode.flowControlError
   | .Window => some Http2.ErrorCode.protocolError
   | _ => none)

theorem code_eq (e : http2.Error) : codeOf e = CODE e := by
  cases e <;> rfl

/-- RFC 9113 §4.2, §5.4, §6. After the nine octets of a frame header, the
translated reader with SETTINGS_MAX_FRAME_SIZE `mx` either goes on or
refuses the frame for what its header alone shows. -/
theorem early_refusal_rfc (mx : U32) (h9 : List U8) (h9l : h9.length = 9) :
    ∃ s o s', (do
        let p ← http2.Frame.parser mx
        h9.foldlM http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte p) = ok s ∧
      http2.FrameParser.Insts.Fictionet_codecMachineSourceResultFedFrameError.next s = ok (o, s') ∧
      ∀ e, o = some (.Err e) → ∀ H rest, Http2.parseHeader (octs h9) = some (H, rest) →
        ∃ v : Http2.Violation, CODE e = some v.code ∧
          (Http2.ReadAllowed mx.val (octs h9) (.early H v) ∨ v ∈ Http2.streamIdViolations H) := by
  have hfold : (do
      let p ← http2.Frame.parser mx
      h9.foldlM http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte p) =
      ok (feedC (c0 mx) h9).1.toP := by
    rw [parser_eq]
    simpa using fold_eq (c0 mx) (inv_c0 mx) h9
  exists (feedC (c0 mx) h9).1.toP, (feedC (c0 mx) h9).1.out,
    ({ (feedC (c0 mx) h9).1 with out := none } : Cfg).toP
  refine ⟨hfold, next_eq _, ?_⟩
  intro e he H rest hp
  have hf := early_core mx h9 h9l e he
  have hp' : Http2.parseHeader (octs h9) = some (specHdr h9, []) := by
    match h9, h9l with
    | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
      have := parse_hdr a0 a1 a2 a3 a4 a5 a6 a7 a8 []
      simpa using this
  have hpH := hp
  rw [hp'] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, -⟩ := hp
  rcases fields_hdr mx h9 h9l e hf with hb | ⟨v, hv, hc⟩
  · obtain ⟨v, hv, hc, hs⟩ := hdr_early mx.val (specHdr h9) e hb
    refine ⟨v, by rw [← code_eq]; exact hc, Or.inl ?_⟩
    simp only [Http2.ReadAllowed]
    exact ⟨⟨rest, hpH⟩, hv, hs⟩
  · exact ⟨v, by rw [← code_eq]; exact hc, Or.inr hv⟩

end ProtoHttp2
