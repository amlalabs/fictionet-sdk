import Http1Engine.Lemmas.Rules.Server
import Http1Engine.Lemmas.LengthBody.ReceiveServer
import Http1DecoderHeadFacts
import Http1Decode

/-! # The head report: a request head as the engine records it

`server_head` (`rules.rs`, `Move.serverHead`) reads the head the decoder just
reported and enters it in the rule state (`connection::Rules::receive_request`)
as an `Info` row. `server_head_report`: the row it enters is `Accepted` for the
method, version and field section the decoder read from the octets
(`Http1Rfc.RequestHeadReads`, the codec's account of a delivered head), with
the body kind the RFC's framing gives for those fields; and the rule state the
call leaves is the one `receive_request` returned.

The row's facts come from the decoder's head and the method's octets:
* `asked`, `safe` from the method octets (`method_facts`, `asked_spec`);
* `modern` from the version (`Version::at_least_11`);
* `close`, `expects`, `upgrade` from the decoder's readings of the field section
  (`RequestHeadReads.close`, `expect_continue`, `connection_upgrade`);
* `continue_due` from those and the body kind (`RequestHeadReads.body`, the
  request kinds of `Http1Spec.request_kind`).

Each function `server_head` calls has its own `*_spec` here or in
`Http1EngineLengthBody`; `server_head_report` uses only those. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec
open Http1EngineLengthBody (ok_eq_ok Ok)
open Http1Spec.Ref
open Http1ChunkLine (specBytes)

namespace Http1EngineRuns

set_option autoImplicit false

/-! ## The engine's octet helpers (`fields.rs`) -/

/-- `fields::at`: the octet at `i` widened, or 256 past the end. -/
theorem at_spec (a : Slice U8) (i : Usize) (h : i.val < a.val.length) :
    fields.at a i = ok (core.convert.num.FromU16U8.from (a.val[i.val]'h)) := by
  unfold fields.at
  rw [CodecMeaning.get_usize]
  simp [List.getElem?_eq_getElem h]

theorem from16_inj {a b : U8} (h : core.convert.num.FromU16U8.from a = core.convert.num.FromU16U8.from b) :
    a = b := by
  apply UScalar.eq_of_val_eq
  rw [← core.convert.num.FromU16U8.from_val_eq a, ← core.convert.num.FromU16U8.from_val_eq b, h]

theorem exact_loop_stop (a b : Slice U8) (i : Usize) : fields.exact_loop a b i false = ok false := by
  rw [fields.exact_loop]
  simp

theorem exact_loop_spec (a b : Slice U8) (hl : a.val.length = b.val.length) :
    ∀ (k : Nat) (i : Usize), i.val ≤ a.val.length → a.val.length - i.val = k →
      fields.exact_loop a b i true = ok (decide (a.val.drop i.val = b.val.drop i.val)) := by
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have hnot : ¬ i < Slice.len a := by
      intro hlt
      have : i.val < a.val.length := by simpa [Slice.len] using hlt
      omega
    rw [fields.exact_loop]
    simp only [hnot, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro i hi hk
    have hia : i.val < a.val.length := by omega
    have hib : i.val < b.val.length := by omega
    have hlt : i < Slice.len a := by
      change i.val < (Slice.len a).val
      simpa [Slice.len] using hia
    obtain ⟨i1, hi1, hi1v⟩ : ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
      have h1 : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.add_spec h1)
      exact ⟨z, hz, by rw [hzv]; simp⟩
    rw [fields.exact_loop]
    simp only [hlt, decide_true, Bool.and_self, ↓reduceIte, at_spec a i hia, at_spec b i hib,
      bind_ok, hi1]
    have hcons : (a.val.drop i.val = b.val.drop i.val) ↔
        (a.val[i.val]'hia = b.val[i.val]'hib ∧
          a.val.drop (i.val + 1) = b.val.drop (i.val + 1)) := by
      rw [List.drop_eq_getElem_cons hia, List.drop_eq_getElem_cons hib, List.cons.injEq]
    by_cases heq : a.val[i.val]'hia = b.val[i.val]'hib
    · simp only [heq, decide_true]
      rw [ih i1 (by omega) (by omega), hi1v]
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hcons]
      exact ⟨fun h => ⟨heq, h⟩, fun h => h.2⟩
    · have hc : ¬ (core.convert.num.FromU16U8.from (a.val[i.val]'hia) =
          core.convert.num.FromU16U8.from (b.val[i.val]'hib)) := fun h => heq (from16_inj h)
      simp only [hc, decide_false]
      rw [exact_loop_stop]
      congr 1
      symm
      rw [decide_eq_false_iff_not, hcons]
      exact fun h => heq h.1

/-- `fields::exact`: whether two slices hold the same octets. -/
theorem exact_spec (a b : Slice U8) : fields.exact a b = ok (decide (a.val = b.val)) := by
  unfold fields.exact
  by_cases hl : a.val.length = b.val.length
  · have hne : ¬ (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not]
      apply UScalar.eq_of_val_eq
      simpa [Slice.len] using hl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [exact_loop_spec a b hl _ 0#usize (by simp) rfl]
    simp
  · have hne : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      have := congrArg UScalar.val h
      simp [Slice.len] at this
      exact hl this
    simp only [hne, ↓reduceIte]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h
    exact hl (by rw [h])

/-- `fields::part` of a range of the slice: the octets of that range. -/
theorem part_spec (bytes : Slice U8) (frm stop : Usize) (h1 : frm.val ≤ stop.val)
    (h2 : stop.val ≤ bytes.val.length) :
    ∃ out, fields.part bytes frm stop = ok out ∧ out.val = (bytes.val.take stop.val).drop frm.val := by
  unfold fields.part
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  have h' : frm ≤ stop ∧ stop ≤ bytes.length := ⟨h1, h2⟩
  simp only [h', and_self, ↓reduceIte, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [Slice.from_val, List.slice]
  rw [List.drop_take]

/-! ## The method -/

theorem sb_eq_iff (m : Slice U8) (l : List U8) : (m.val = l) ↔ Http1Bridge.sb m = specBytes l :=
  ⟨fun h => by rw [Http1Bridge.sb, h], fun h => Http1Bridge.specBytes_inj h⟩

theorem str_GET : str "GET" = specBytes [71#u8, 69#u8, 84#u8] := by decide
theorem str_OPTIONS : str "OPTIONS" = specBytes [79#u8, 80#u8, 84#u8, 73#u8, 79#u8, 78#u8, 83#u8] := by
  decide
theorem str_TRACE : str "TRACE" = specBytes [84#u8, 82#u8, 65#u8, 67#u8, 69#u8] := by decide

/-- `method_facts`: the method's kind for framing (`asked`), and whether it is
safe (RFC 9110 9.2.1: GET, HEAD, OPTIONS and TRACE; no other method is taken
as safe). The third component is not used here. -/
theorem method_facts_spec (m : Slice U8) :
    ∃ asked safe idem, rules.method_facts m = ok (asked, safe, idem) ∧
      asked = (if Http1Bridge.sb m = str "HEAD" then .Head
        else if Http1Bridge.sb m = str "CONNECT" then .Connect else .Other) ∧
      safe = safeMethodKnown (fun _ => false) (Http1Bridge.sb m) := by
  unfold rules.method_facts
  simp only [Http1Bridge.Head.asked_spec, exact_spec, lift, bind_ok, Std.Array.val_to_slice,
    Std.Array.make_val]
  refine ⟨_, _, _, rfl, rfl, ?_⟩
  have eG := sb_eq_iff m [71#u8, 69#u8, 84#u8]
  have eH := sb_eq_iff m [72#u8, 69#u8, 65#u8, 68#u8]
  have eO := sb_eq_iff m [79#u8, 80#u8, 84#u8, 73#u8, 79#u8, 78#u8, 83#u8]
  have eT := sb_eq_iff m [84#u8, 82#u8, 65#u8, 67#u8, 69#u8]
  rw [← str_GET] at eG
  rw [← Http1Bridge.Head.str_HEAD] at eH
  rw [← str_OPTIONS] at eO
  rw [← str_TRACE] at eT
  unfold safeMethodKnown
  by_cases hG : Http1Bridge.sb m = str "GET"
  · simp [eG.mpr hG, hG]
  by_cases hH : Http1Bridge.sb m = str "HEAD"
  · simp [eH.mpr hH, hH]
  by_cases hO : Http1Bridge.sb m = str "OPTIONS"
  · simp [eO.mpr hO, hO]
  by_cases hT : Http1Bridge.sb m = str "TRACE"
  · simp [eT.mpr hT, hT]
  have nG : ¬ m.val = [71#u8, 69#u8, 84#u8] := fun h => hG (eG.mp h)
  have nH : ¬ m.val = [72#u8, 69#u8, 65#u8, 68#u8] := fun h => hH (eH.mp h)
  have nO : ¬ m.val = [79#u8, 80#u8, 84#u8, 73#u8, 79#u8, 78#u8, 83#u8] := fun h => hO (eO.mp h)
  have nT : ¬ m.val = [84#u8, 82#u8, 65#u8, 67#u8, 69#u8] := fun h => hT (eT.mp h)
  simp [nG, nH, nO, nT, hG, hH, hO, hT]

/-! ## The version and the body kind -/

theorem at_least_11_spec (v : fictionet_proto_http1.http1.start.Version) :
    fictionet_proto_http1.http1.start.Version.at_least_11 v =
      ok (Http1Bridge.Head.specVersion v).atLeast11 := by
  unfold fictionet_proto_http1.http1.start.Version.at_least_11 Http1Bridge.Head.specVersion
    Version.atLeast11
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1]; rfl, ?_⟩
    exact (UScalar.le_equiv _ _).mp h2
  · rintro ⟨h1, h2⟩
    refine ⟨UScalar.eq_of_val_eq (by simpa using h1), ?_⟩
    exact (UScalar.le_equiv _ _).mpr (by simpa using h2)

/-- A request's body is empty exactly when its framing shows no content
(`contentFollows`), for the kinds a request frames as (`request_kind`). -/
theorem empty_body_iff {ch : Choices} (hS : StrictServer ch) {fs : List Field} {kind : BodyKind}
    (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind)
    (k : fictionet_proto_http1.http1.head.BodyKind) (hk : Http1Bridge.Head.KindAgrees k kind) :
    ∃ e, rules.empty_body k = ok e ∧ (e = true ↔ ¬ contentFollows kind) := by
  rcases DecodeFacts.request_kind hS hf with ⟨o, rfl⟩ | ⟨n, rfl⟩ | rfl <;>
    cases k <;> simp only [Http1Bridge.Head.KindAgrees] at hk <;>
    simp [rules.empty_body, contentFollows]
  rename_i len
  constructor
  · intro h; subst h; simp at hk; omega
  · intro h; apply UScalar.eq_of_val_eq; simp; omega

/-! ## The row of an accepted head -/

/-- The method octets `server_head` reads (the decoder's method span of the
octets it was given) are the request-line's method. -/
theorem method_sb {ch : Choices} {bytes : Slice U8} {read : fictionet_proto_http1.http1.head.RequestHead}
    {rows : Slice fictionet_proto_http1.http1.lines.Row} {rl : RequestLine} {fs : List Field}
    {kind : BodyKind} (hR : Http1Rfc.RequestHeadReads ch bytes read rows rl fs kind) :
    ∃ m, fields.part bytes read.method.start read.method.end = ok m ∧ Http1Bridge.sb m = rl.method := by
  obtain ⟨m, hm, hmv⟩ := part_spec bytes read.method.start read.method.end hR.methodIn.1 hR.methodIn.2
  refine ⟨m, hm, ?_⟩
  rw [← hR.method]
  unfold Http1Bridge.sb specBytes Http1Rfc.spanOctets
  rw [hmv]
  rfl

/-- The row `server_head` enters for a head the decoder read as `rl` and `fs`,
framed as `kind`, is `Accepted` for that method, version and field section:
each fact the row keeps is the RFC's reading of those (RFC 9110 9.2.1 for
`safe`, RFC 9112 6.1, 9.3, 9.6 for `close` through `closeRequired`, RFC 9110
10.1.1 for the owed 100, RFC 9110 7.8 for the offered upgrade). -/
theorem accepted_of_reads {ch : Choices} {bytes : Slice U8}
    {read : fictionet_proto_http1.http1.head.RequestHead}
    {rows : Slice fictionet_proto_http1.http1.lines.Row} {rl : RequestLine} {fs : List Field}
    {kind : BodyKind} (hR : Http1Rfc.RequestHeadReads ch bytes read rows rl fs kind)
    (hf : framingF ch ⟨true, [], 0, fs⟩ = .ok kind) {m : Slice U8} (hm : Http1Bridge.sb m = rl.method)
    {empty : Bool} (hempty : empty = true ↔ ¬ contentFollows kind) (info : connection.Info)
    (hasked : info.asked = (if Http1Bridge.sb m = str "HEAD" then .Head
        else if Http1Bridge.sb m = str "CONNECT" then .Connect else .Other))
    (hsafe : info.traits.safe = safeMethodKnown (fun _ => false) (Http1Bridge.sb m))
    (hmodern : info.traits.modern = (Http1Bridge.Head.specVersion read.version).atLeast11)
    (hclose : info.close = read.close) (herr : info.error = none)
    (hwork : info.work = connection.Work.Waiting) (hsent : info.expect.sent100 = false)
    (hexp : info.expect.expects = read.expect_continue) (hup : info.upgrade = read.connection_upgrade)
    (hdue : info.expect.continue_due = true ↔
      (info.traits.modern = true ∧ read.expect_continue = true ∧ empty = false)) :
    Http1EngineRules.Accepted ch rl.method rl.version fs info := by
  have hv : Http1Bridge.Head.specVersion read.version = rl.version := hR.version
  rw [hm] at hasked hsafe
  rw [hv] at hmodern
  refine ⟨herr, hwork, hsent, ?_, hsafe, hmodern, ?_, ?_, ?_, ?_⟩
  · rw [hasked]
    by_cases hH : rl.method = str "HEAD"
    · simp only [hH, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; exact absurd h (by decide)
    · by_cases hC : rl.method = str "CONNECT"
      · have hCH : ¬ str "CONNECT" = str "HEAD" := by decide
        simp [hC, hCH]
      · simp [hH, hC]
  · rw [hclose]; exact hR.close
  · rw [hexp]; exact hR.expect_continue
  · rw [hup]; exact hR.connection_upgrade
  · rw [hdue, hmodern]
    have hk : (∃ k, Framing ch ⟨true, [], 0, fs⟩ (.ok k) ∧ contentFollows k) ↔ contentFollows kind := by
      constructor
      · rintro ⟨k, hk, hc⟩
        rw [Http1Spec.Ref.framingF_iff, hf] at hk
        cases hk
        exact hc
      · intro hc
        exact ⟨kind, (Http1Spec.Ref.framingF_iff _ _ _).mpr hf.symm, hc⟩
    rw [hk, ← hR.expect_continue]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      by_contra hn
      exact absurd (hempty.mpr hn) (by rw [h3]; simp)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      cases he : empty
      · rfl
      · exact absurd h3 (hempty.mp he)

/-! ## `server_head` -/

section ServerHead

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- `insert` leaves the rule state as it is. -/
theorem insert_rules (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (number : U64) (head : Option H) :
    Ok (rules.Http1.insert aR aM cB hH kK cC s number head) fun p => p.2.rules = s.rules := by
  unfold rules.Http1.insert
  intro p h
  ok_simp h
  obtain ⟨rr, t, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨i, -, h⟩ := h
    split at h <;> (ok_simp h; subst h; rfl)
  · ok_simp h; subst h; rfl

/-- `expose_request_fields` leaves the rule state as it is. -/
theorem expose_rules (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (absolute : Bool) :
    Ok (rules.Http1.expose_request_fields aR aM cB hH kK cC s absolute) fun s' =>
      s'.rules = s.rules := by
  unfold rules.Http1.expose_request_fields
  intro s' h
  split at h
  · ok_simp h
    obtain ⟨cnt, -, a, bb, vis, -, h⟩ := h
    subst h; rfl
  · ok_simp h; subst h; rfl

/-- `emit` leaves the rule state as it is. -/
theorem emit_rules (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (ev : Event B) :
    Ok (rules.Http1.emit aR aM cB hH kK cC s ev) fun s' => s'.rules = s.rules := by
  intro s' h
  unfold rules.Http1.emit at h
  ok_simp h
  obtain ⟨octets, -, parks, -, r, q, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨i, -, h⟩ := h
    split at h
    · ok_simp h
      obtain ⟨i1, -, h⟩ := h
      subst h; rfl
    · ok_simp h; subst h; rfl
  · ok_simp h; subst h; rfl

/-- `server_head` (`Move.serverHead`) enters the head in the rule state with one
call of `Rules::receive_request`, and the rule state it leaves is the one that
call returned. The row it enters is `Accepted` for the method, version and field
section the decoder read from the octets of the segment (`Http1.octets`, the
octets the decoder's spans index): whenever the codec's account of the
delivered head (`RequestHeadReads`) holds for those octets, with the body kind
the RFC framing gives. -/
theorem server_head_report (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Ok (rules.Http1.server_head aR aM cB hH kK cC s) fun s' =>
      ∃ info o, connection.Rules.receive_request s.rules info = ok (o, s'.rules) ∧
        ∀ (ch : Choices) (bytes : Slice U8) (rows : Slice fictionet_proto_http1.http1.lines.Row)
          (rl : RequestLine) (fs : List Field) (kind : BodyKind),
          StrictServer ch → Http1.octets aR aM cB hH kK cC s = ok bytes →
          Http1Rfc.RequestHeadReads ch bytes s.decoder.request rows rl fs kind →
          framingF ch ⟨true, [], 0, fs⟩ = .ok kind →
          Http1EngineRules.Accepted ch rl.method rl.version fs info := by
  unfold rules.Http1.server_head
  intro s' h
  ok_simp h
  obtain ⟨head, hhead, oc, hoc, s1, hs1, asked, safe, idem, hmf, modern, hmod, empty, hempty,
    connect, -, b, hb, o, rr, hrr, h⟩ := h
  have hk : head = s.decoder.request := by
    unfold fictionet_proto_http1.http1.decoder.Decoder.request_head at hhead
    ok_simp hhead; exact hhead.symm
  subst hk
  -- the rule state after the call
  have hrules : s'.rules = rr := by
    split at h
    · ok_simp h; subst h; rfl
    · ok_simp h
      obtain ⟨o1, self1, hins, h⟩ := h
      have r1 : self1.rules = rr := insert_rules aR aM cB hH kK cC _ _ _ _ hins
      split at h
      · ok_simp h; subst h; exact r1
      · ok_simp h
        obtain ⟨request, -, o2, gmb, -, t, -, h⟩ := h
        split at h
        all_goals
          ok_simp h
          obtain ⟨self2, hexp, r, -, self3, hact, self4, he1, h⟩ := h
          have r2 := expose_rules aR aM cB hH kK cC _ _ _ hexp
          unfold rules.Http1.active at hact
          ok_simp hact
          subst hact
          have r4 := emit_rules aR aM cB hH kK cC _ _ _ he1
          split at h
          · rw [emit_rules aR aM cB hH kK cC _ _ _ h, r4]; simp only at r2 ⊢; rw [r2]; exact r1
          · ok_simp h; subst h; rw [r4]; simp only at r2 ⊢; rw [r2]; exact r1
  rw [hrules]
  refine ⟨_, o, hrr, ?_⟩
  intro ch bytes rows rl fs kind hS hbytes hR hf
  rw [hoc] at hbytes
  simp only [ok_eq_ok] at hbytes
  subst hbytes
  obtain ⟨m, hm, hsb⟩ := method_sb hR
  rw [hm] at hs1
  simp only [ok_eq_ok] at hs1
  subst hs1
  obtain ⟨asked', safe', idem', hmf', ha', hs'⟩ := method_facts_spec m
  rw [hmf'] at hmf
  simp only [ok_eq_ok, Prod.mk.injEq] at hmf
  obtain ⟨rfl, rfl, rfl⟩ := hmf
  rw [at_least_11_spec] at hmod
  simp only [ok_eq_ok] at hmod
  obtain ⟨e, he, hee⟩ := empty_body_iff hS hf _ hR.body
  rw [he] at hempty
  simp only [ok_eq_ok] at hempty
  subst hempty
  subst hmod
  refine accepted_of_reads hR hf hsb hee _ ha' hs' rfl rfl rfl rfl rfl rfl rfl ?_
  simp only
  split at hb
  · split at hb
    · simp only [ok_eq_ok] at hb; subst hb
      rename_i h1 h2
      simp [h1, h2]
    · simp only [ok_eq_ok] at hb; subst hb
      rename_i h1 h2
      simp [h1, h2]
  · simp only [ok_eq_ok] at hb; subst hb
    rename_i h1
    simp [h1]

/-- `server_rejected` (`Move.serverRejected`) enters a head the decoder refused
with one call of `Rules::receive_request`, as a `Refused` row (it is answered
with an error and the connection closes after it); when the rule state has no
place for it, the call is followed by `end_requests`. Nothing more is read. -/
theorem server_rejected_report (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (error : fictionet_proto_http1.http1.head.RequestError) :
    Ok (rules.Http1.server_rejected aR aM cB hH kK cC s error) fun s' =>
      ∃ info o r, connection.Rules.receive_request s.rules info = ok (o, r) ∧
        Http1EngineRules.Refused info ∧ s'.read = Read.Discard ∧
        ((o ≠ none ∧ s'.rules = r) ∨ (o = none ∧ connection.Rules.end_requests r = ok s'.rules)) := by
  unfold rules.Http1.server_rejected
  intro s' h
  ok_simp h
  obtain ⟨reason, -, status, -, rh, -, oc, -, s1, -, asked, x1, x2, -, request, -, o, r, hrr, h⟩ := h
  refine ⟨_, o, r, hrr, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  split at h
  · ok_simp h
    obtain ⟨r1, hr1, h⟩ := h
    subst h
    exact ⟨rfl, Or.inr ⟨rfl, hr1⟩⟩
  · ok_simp h
    obtain ⟨o1, self1, hins, h⟩ := h
    have r1 : self1.rules = r := insert_rules aR aM cB hH kK cC _ _ _ _ hins
    split at h
    · ok_simp h; subst h; exact ⟨rfl, Or.inl ⟨by simp, r1⟩⟩
    · ok_simp h
      obtain ⟨o2, gmb, -, h⟩ := h
      split at h <;> (ok_simp h; subst h; exact ⟨rfl, Or.inl ⟨by simp, r1⟩⟩)

end ServerHead

end Http1EngineRuns

#print axioms Http1EngineRuns.exact_spec
#print axioms Http1EngineRuns.method_facts_spec
#print axioms Http1EngineRuns.accepted_of_reads
#print axioms Http1EngineRuns.server_head_report
#print axioms Http1EngineRuns.server_rejected_report
