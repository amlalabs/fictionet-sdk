import Http2Proofs.Effect.Header

/-! # Pure effect lemmas for the frame parser

Owns `dependency`, `pad_fault`, `FrameParser::begin_body`, `FrameParser::advance`,
`FrameParser::advance_byte`, `FrameParser::settle`, `Bytewise::full`,
`Bytewise::byte`, `Source::next`, and `Parse::end`.
No RFC specifications are imported here. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

/-- The dependency the low five octets of a number hold (`dependency`). -/
def depOf (n : Nat) : http2.Dependency :=
  http2.Dependency.mk (core.num.U32.to_be_bytes (u32 (n / 256))) (u8 n)

theorem dependency_eq (v : U64) : http2.dependency v = ok (depOf v.val) := by
  unfold http2.dependency depOf
  rw [shr_ok v 8#i32 (by decide) (by decide)]
  simp only [bind_ok, lift, cast_u32_of_u64, cast_u8_of_u64, Pz.u32_new]
  congr 3
  apply u32_inj
  rw [shr_val]
  simp

/-! ## The payload, once the fixed fields are read -/

/-- The frame a parser gives once its payload is read. -/
def frameOf (c : Cfg) : http2.Frame := http2.Frame.mk c.seen.stream c.seen.flags c.payload

/-- The payload `begin_body` builds, from the content's span `st..ce`, the end
of the frame `e`, and the content octets still to come `left`. -/
def payloadOf (c : Cfg) (st ce e left : Nat) : core.result.Result http2.Payload http2.Error :=
  let kind := c.seen.kind.val
  let flags := c.seen.flags.val
  let content : fictionet_codec.parse.Span := fictionet_codec.parse.Span.mk (uz st) (uz ce)
  let padding : Option fictionet_codec.parse.Span :=
    if paddedN kind flags then some (fictionet_codec.parse.Span.mk (uz ce) (uz e)) else none
  if kind = 0 then .Ok (.Data content padding)
  else if kind = 1 then
    .Ok (.Headers content (if bitN flags 5 then some (depOf c.fields) else none) padding)
  else if kind = 2 then .Ok (.Priority (depOf c.fields))
  else if kind = 3 then .Ok (.Reset (u32 c.fields))
  else if kind = 4 then .Ok (.Settings (http2.SettingList.mk content (uz (left / 6))))
  else if kind = 5 then
    (if c.fields % 2 ^ 31 = 0 then .Err .Stream
     else .Ok (.PushPromise (u32 (c.fields % 2 ^ 31)) content padding))
  else if kind = 6 then .Ok (.Ping (core.num.U64.to_be_bytes (u64 c.fields)))
  else if kind = 7 then .Ok (.GoAway (u32 (c.fields / 2 ^ 32 % 2 ^ 31)) (u32 c.fields) content)
  else if kind = 8 then
    (if c.fields % 2 ^ 31 = 0 then .Err .Window else .Ok (.WindowUpdate (u32 (c.fields % 2 ^ 31))))
  else if kind = 9 then .Ok (.Continuation content)
  else .Ok (.Unknown c.seen.kind content)

/-- `begin_body`. -/
def beginBodyC (c : Cfg) : Except http2.Error Cfg :=
  let e := 9 + c.seen.length.val
  if Usize.max < e then .error .Length
  else if e < c.pad then .error .Padding
  else if Usize.max < 9 + c.want then .error .Length
  else if e - c.pad < 9 + c.want then .error .Padding
  else
    let left := e - c.pad - (9 + c.want)
    match payloadOf c (9 + c.want) (e - c.pad) e left with
    | .Ok p => .ok { c with state := .Body, left := left, payload := p }
    | .Err er => .error er

/-- A translated outcome and parser stand for an outcome on numbers: the same
parser when it went on, the same refusal when it stopped, from a parser that
kept its limit `mx`. -/
def RanR (mx : U32) (r : Result (core.result.Result Unit http2.Error × http2.FrameParser))
    (o : Except http2.Error Cfg) : Prop :=
  match o with
  | .ok c => r = ok (.Ok (), c.toP)
  | .error e => ∃ p, r = ok (.Err e, p) ∧ p.payload_bytes_max = mx

@[simp] theorem toP_header (c : Cfg) : c.toP.header = c.hp := rfl
@[simp] theorem toP_seen (c : Cfg) : c.toP.seen = c.seen := rfl
@[simp] theorem toP_fields (c : Cfg) : c.toP.fields = u64 c.fields := rfl
@[simp] theorem toP_fields_read (c : Cfg) : c.toP.fields_read = uz c.fieldsRead := rfl
@[simp] theorem toP_setting (c : Cfg) : c.toP.setting = u64 c.setting := rfl
@[simp] theorem toP_setting_read (c : Cfg) : c.toP.setting_read = u8 c.settingRead := rfl
@[simp] theorem toP_state (c : Cfg) : c.toP.state = c.state := rfl
@[simp] theorem toP_read (c : Cfg) : c.toP.read = uz c.read := rfl
@[simp] theorem toP_want (c : Cfg) : c.toP.want = uz c.want := rfl
@[simp] theorem toP_left (c : Cfg) : c.toP.left = uz c.left := rfl
@[simp] theorem toP_pad (c : Cfg) : c.toP.pad = uz c.pad := rfl
@[simp] theorem toP_payload (c : Cfg) : c.toP.payload = c.payload := rfl
@[simp] theorem toP_out (c : Cfg) : c.toP.out = c.out := rfl
@[simp] theorem toP_mx (c : Cfg) : c.toP.payload_bytes_max = c.mx := rfl

theorem toP_body (c : Cfg) (l : Nat) (p : http2.Payload) :
    { c.toP with state := .Body, left := uz l, payload := p } =
      ({ c with state := .Body, left := l, payload := p } : Cfg).toP := rfl

theorem u64_c (c : Cfg) (hc : c.Fits) : (u64 c.fields).val = c.fields := by
  rw [u64_val, Nat.mod_eq_of_lt hc.fields]

theorem begin_body_eq (c : Cfg) (hc : c.Fits) :
    RanR c.mx (http2.FrameParser.begin_body c.toP) (beginBodyC c) := by
  have hl := u32_lt c.seen.length
  have hbig := usize_big
  have hmax := usize_max_eq
  have hf := hc.fields
  have hdiv : (c.fields / 2 ^ 32) % 2 ^ 64 = c.fields / 2 ^ 32 :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hf)
  have hu := u64_c c hc
  have h9 : (uz 9).val = 9 := uz_val_lt _ (by decide)
  have hlz : (uz c.seen.length.val).val = c.seen.length.val := uz_val_lt _ hl
  unfold http2.FrameParser.begin_body beginBodyC
  simp only [toP_seen, toP_pad, toP_want, toP_fields, cast_uz_of_u32, lift, bind_ok, nine_eq]
  by_cases h1 : Usize.max < 9 + c.seen.length.val
  · rw [checked_add_none _ _ (by rw [h9, hlz]; exact h1)]
    simp only [ok_or_none, bind_ok, branch_err, residual_err, h1, ↓reduceIte, RanR]
    exact ⟨_, rfl, rfl⟩
  rw [checked_add_some _ _ (by rw [h9, hlz]; omega)]
  have he : (uz (9 + c.seen.length.val)).val = 9 + c.seen.length.val := uz_val_of _ (by omega)
  have hpad : (uz c.pad).val = c.pad := uz_val_of _ hc.pad
  simp only [h9, hlz, ok_or_some, bind_ok, branch_ok, h1, ↓reduceIte]
  by_cases h2 : 9 + c.seen.length.val < c.pad
  · rw [checked_sub_none _ _ (by rw [he, hpad]; exact h2)]
    simp only [ok_or_none, bind_ok, branch_err, residual_err, h2, ↓reduceIte, RanR]
    exact ⟨_, rfl, rfl⟩
  rw [checked_sub_some _ _ (by rw [he, hpad]; omega)]
  simp only [he, hpad, ok_or_some, bind_ok, branch_ok, h2, ↓reduceIte]
  have hw : (uz c.want).val = c.want := uz_val_of _ hc.want
  by_cases h3 : Usize.max < 9 + c.want
  · rw [checked_add_none _ _ (by rw [h9, hw]; exact h3)]
    simp only [ok_or_none, bind_ok, branch_err, residual_err, h3, ↓reduceIte, RanR]
    exact ⟨_, rfl, rfl⟩
  rw [checked_add_some _ _ (by rw [h9, hw]; omega)]
  have hce : (uz (9 + c.seen.length.val - c.pad)).val = 9 + c.seen.length.val - c.pad :=
    uz_val_of _ (by omega)
  have hst : (uz (9 + c.want)).val = 9 + c.want := uz_val_of _ (by omega)
  simp only [h9, hw, ok_or_some, bind_ok, branch_ok, h3, ↓reduceIte]
  by_cases h4 : 9 + c.seen.length.val - c.pad < 9 + c.want
  · rw [checked_sub_none _ _ (by rw [hce, hst]; exact h4)]
    simp only [ok_or_none, bind_ok, branch_err, residual_err, h4, ↓reduceIte, RanR]
    exact ⟨_, rfl, rfl⟩
  rw [checked_sub_some _ _ (by rw [hce, hst]; omega)]
  simp only [hce, hst, ok_or_some, bind_ok, branch_ok, h4, ↓reduceIte]
  have hL : 9 + c.seen.length.val - c.pad - (9 + c.want) ≤ Usize.max := by omega
  generalize 9 + c.seen.length.val - c.pad - (9 + c.want) = l at hL ⊢
  rw [padded_eq]
  by_cases hp : paddedN c.seen.kind.val c.seen.flags.val = true
  all_goals
    simp only [hp, ↓reduceIte, Bool.false_eq_true, bind_ok]
    split
    · rename_i heq
      have hk : c.seen.kind.val = 0 := by
        have := congrArg UScalar.val heq; simpa [CodecMeaning.uscalar_mk_val] using this
      simp only [hk] at hp
      simp only [RanR, payloadOf, hk, hp, ↓reduceIte]
      rfl
    · rename_i heq
      have hk : c.seen.kind.val = 1 := by
        have := congrArg UScalar.val heq; simpa [CodecMeaning.uscalar_mk_val] using this
      simp only [hk] at hp
      simp only [RanR, payloadOf, hk, hp, ↓reduceIte, bne32]
      by_cases h5 : bitN c.seen.flags.val 5 = true
      · simp only [h5, ↓reduceIte, bind_ok, dependency_eq, hu]
        rfl
      · simp only [h5, Bool.false_eq_true, ↓reduceIte]
        rfl
    · rename_i heq
      have hk : c.seen.kind.val = 2 := by
        have := congrArg UScalar.val heq; simpa [CodecMeaning.uscalar_mk_val] using this
      simp only [hk] at hp
      simp only [RanR, payloadOf, hk, ↓reduceIte, bind_ok, dependency_eq, hu]
      rfl
    · rename_i heq
      have hk : c.seen.kind.val = 3 := by
        have := congrArg UScalar.val heq; simpa [CodecMeaning.uscalar_mk_val] using this
      simp only [hk] at hp
      simp only [RanR, payloadOf, hk, ↓reduceIte, cast_u32_of_u64, hu]
      rfl
    · rename_i heq
      have hk : c.seen.kind.val = 4 := by
        have := congrArg UScalar.val heq; simpa [CodecMeaning.uscalar_mk_val] using this
      simp only [hk] at hp
      simp only [RanR, payloadOf, hk, ↓reduceIte, uz_div6 _ hL, bind_ok, settingList_new_eq]
      rfl
    · rename_i heq
      have hk : c.seen.kind.val = 5 := by
        have := congrArg UScalar.val heq; simpa [CodecMeaning.uscalar_mk_val] using this
      simp only [hk] at hp
      simp only [RanR, payloadOf, hk, hp, ↓reduceIte, cast_u32_of_u64, hu, low31']
      simp only [show (2 : Nat) ^ 31 = 2147483648 from rfl]
      by_cases hz : c.fields % 2147483648 = 0
      · simp only [hz, ↓reduceIte]
        exact ⟨_, rfl, rfl⟩
      · have : ¬ u32 (c.fields % 2147483648) = 0#u32 := by
          intro h; apply hz; have := congrArg UScalar.val h; rw [u32_val] at this
          have : (0#u32 : U32).val = 0 := rfl
          omega
        simp only [this, hz, ↓reduceIte]
        rfl
    · rename_i heq
      have hk : c.seen.kind.val = 6 := by
        have := congrArg UScalar.val heq; simpa [CodecMeaning.uscalar_mk_val] using this
      simp only [hk] at hp
      simp only [RanR, payloadOf, hk, ↓reduceIte]
      rfl
    · rename_i heq
      have hk : c.seen.kind.val = 7 := by
        have := congrArg UScalar.val heq; simpa [CodecMeaning.uscalar_mk_val] using this
      simp only [hk] at hp
      simp only [RanR, payloadOf, hk, ↓reduceIte, u64_shr32, hu, cast_u32_of_u64, u64_val, hdiv,
        low31', bind_ok]
      rfl
    · rename_i heq
      have hk : c.seen.kind.val = 8 := by
        have := congrArg UScalar.val heq; simpa [CodecMeaning.uscalar_mk_val] using this
      simp only [hk] at hp
      simp only [RanR, payloadOf, hk, hp, ↓reduceIte, cast_u32_of_u64, hu, low31']
      simp only [show (2 : Nat) ^ 31 = 2147483648 from rfl]
      by_cases hz : c.fields % 2147483648 = 0
      · simp only [hz, ↓reduceIte]
        exact ⟨_, rfl, rfl⟩
      · have : ¬ u32 (c.fields % 2147483648) = 0#u32 := by
          intro h; apply hz; have := congrArg UScalar.val h; rw [u32_val] at this
          have : (0#u32 : U32).val = 0 := rfl
          omega
        simp only [this, hz, ↓reduceIte]
        rfl
    · rename_i heq
      have hk : c.seen.kind.val = 9 := by
        have := congrArg UScalar.val heq; simpa [CodecMeaning.uscalar_mk_val] using this
      simp only [hk] at hp
      simp only [RanR, payloadOf, hk, hp, ↓reduceIte]
      rfl
    · rename_i n0 n1 n2 n3 n4 n5 n6 n7 n8 n9
      have ne : ∀ k : Nat, k ≤ 9 → c.seen.kind.val ≠ k := by
        intro k hk e
        have : c.seen.kind = u8 k := by rw [u8_eq c.seen.kind, e]
        interval_cases k
        · exact n0 this
        · exact n1 this
        · exact n2 this
        · exact n3 this
        · exact n4 this
        · exact n5 this
        · exact n6 this
        · exact n7 this
        · exact n8 this
        · exact n9 this
      simp only [RanR, payloadOf, ne 0 (by decide), ne 1 (by decide), ne 2 (by decide),
        ne 3 (by decide), ne 4 (by decide), ne 5 (by decide), ne 6 (by decide), ne 7 (by decide),
        ne 8 (by decide), ne 9 (by decide), ↓reduceIte]
      rfl

/-! ## `advance` -/

/-- What `advance` does after the fixed fields: a payload that is read ends
in its padding, and padding that is read ends the frame. -/
def tailC (c : Cfg) : Cfg :=
  match c.state with
  | .Body =>
    if c.left = 0 then
      (if c.pad = 0 then { c with state := .Given, out := some (.Ok (.Last (frameOf c))) }
       else { c with state := .Padding })
    else c
  | .Padding =>
    if c.pad = 0 then { c with state := .Given, out := some (.Ok (.Last (frameOf c))) } else c
  | _ => c

/-- `advance`. -/
def advanceC (c : Cfg) : Except http2.Error Cfg :=
  match c.state with
  | .Fields =>
    if c.fieldsRead = c.want then
      (match beginBodyC c with
       | .ok c1 => .ok (tailC c1)
       | .error e => .error e)
    else .ok c
  | _ => .ok (tailC c)

theorem toP_state_self (c : Cfg) : { c.toP with state := c.state } = c.toP := by
  rfl

/-- The tail of `advance`, as the translation writes it. -/
theorem tail_eq (c : Cfg) (hc : c.Fits) :
    (do
      let b1 ← http2.State.Insts.CoreCmpPartialEqState.eq c.toP.state http2.State.Body
      let s ← if b1 then (if c.toP.left = 0#usize then ok http2.State.Padding else ok c.toP.state)
        else ok c.toP.state
      let b2 ← http2.State.Insts.CoreCmpPartialEqState.eq s http2.State.Padding
      if b2 then
        (if c.toP.pad = 0#usize then
          ok ((core.result.Result.Ok () : core.result.Result Unit http2.Error),
            { c.toP with
              state := http2.State.Given
              out := some (core.result.Result.Ok (fictionet_codec.parse.Fed.Last
                (http2.Frame.mk c.toP.seen.stream c.toP.seen.flags c.toP.payload))) })
        else ok ((core.result.Result.Ok () : core.result.Result Unit http2.Error), { c.toP with state := s }))
      else ok ((core.result.Result.Ok () : core.result.Result Unit http2.Error), { c.toP with state := s })) =
      ok (core.result.Result.Ok (), (tailC c).toP) := by
  have hl := uz_zero_iff c.left hc.left
  have hp := uz_zero_iff c.pad hc.pad
  have z : uz 0 = 0#usize := rfl
  unfold tailC
  cases hst : c.state
  · simp only [toP_state, hst, state_eq, stEq, bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [← hst, toP_state_self]
  · simp only [toP_state, hst, state_eq, stEq, bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [← hst, toP_state_self]
  · simp only [toP_state, toP_left, toP_pad, hst, state_eq, stEq, bind_ok, ↓reduceIte]
    by_cases a : c.left = 0
    · simp only [a, z, ↓reduceIte, state_eq, stEq, bind_ok]
      by_cases b : c.pad = 0
      · simp only [b, z, ↓reduceIte]
        rfl
      · have b' : ¬ uz c.pad = 0#usize := fun h => b (hp.mp h)
        simp only [b', b, ↓reduceIte]
        rfl
    · have a' : ¬ uz c.left = 0#usize := fun h => a (hl.mp h)
      simp only [a', a, ↓reduceIte, state_eq, stEq, bind_ok, Bool.false_eq_true]
      simp [Cfg.toP, ← hst]
  · simp only [toP_state, toP_pad, hst, state_eq, stEq, bind_ok, Bool.false_eq_true, ↓reduceIte]
    by_cases b : c.pad = 0
    · simp only [b, z, ↓reduceIte]
      rfl
    · have b' : ¬ uz c.pad = 0#usize := fun h => b (hp.mp h)
      simp only [b', b, ↓reduceIte]
      simp [Cfg.toP, ← hst]
  · simp only [toP_state, hst, state_eq, stEq, bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [← hst, toP_state_self]

/-- Witness for a successful `beginBodyC` transition. -/
structure BeginBodyOk (c c1 : Cfg) where
  left : Nat
  payload : http2.Payload
  eq : c1 = { c with state := .Body, left := left, payload := payload }
  leftLe : left ≤ 9 + c.seen.length.val
  endLe : 9 + c.seen.length.val ≤ Usize.max

theorem beginBodyC_ok {c c1 : Cfg} (h : beginBodyC c = .ok c1) :
    Nonempty (BeginBodyOk c c1) := by
  unfold beginBodyC at h
  by_cases h1 : Usize.max < 9 + c.seen.length.val
  · simp [h1] at h
  by_cases h2 : 9 + c.seen.length.val < c.pad
  · simp [h1, h2] at h
  by_cases h3 : Usize.max < 9 + c.want
  · simp [h1, h2, h3] at h
  by_cases h4 : 9 + c.seen.length.val - c.pad < 9 + c.want
  · simp [h1, h2, h3, h4] at h
  simp only [h1, h2, h3, h4, ↓reduceIte] at h
  split at h
  · rename_i p _
    simp only [Except.ok.injEq] at h
    exact ⟨{ left := _, payload := p, eq := h.symm, leftLe := by omega, endLe := by omega }⟩
  · cases h

theorem fits_body {c : Cfg} (hc : c.Fits) (l : Nat) (p : http2.Payload) (hl : l ≤ Usize.max) :
    ({ c with state := .Body, left := l, payload := p } : Cfg).Fits :=
  { fields := hc.fields, fieldsRead := hc.fieldsRead, setting := hc.setting,
    settingRead := hc.settingRead, read := hc.read, want := hc.want, left := hl, pad := hc.pad }

theorem advance_eq (c : Cfg) (hc : c.Fits) :
    RanR c.mx (http2.FrameParser.advance c.toP) (advanceC c) := by
  unfold http2.FrameParser.advance
  by_cases hs : c.state = .Fields
  · have e1 : http2.State.Insts.CoreCmpPartialEqState.eq c.toP.state http2.State.Fields =
        ok true := by rw [toP_state, hs, state_eq]; rfl
    rw [e1]
    simp only [bind_ok, ↓reduceIte, toP_fields_read, toP_want]
    have hadv : advanceC c = (if c.fieldsRead = c.want then
        (match beginBodyC c with | .ok c1 => .ok (tailC c1) | .error e => .error e)
        else .ok c) := by simp [advanceC, hs]
    rw [hadv]
    by_cases hw : c.fieldsRead = c.want
    · have hw' : uz c.fieldsRead = uz c.want := by rw [hw]
      simp only [hw, ↓reduceIte]
      have hb := begin_body_eq c hc
      cases hbc : beginBodyC c with
      | error e =>
        rw [hbc] at hb
        obtain ⟨p, hp, hpm⟩ := hb
        simp [hp, hpm, branch_err, residual_err, RanR]
      | ok c1 =>
        rw [hbc] at hb
        rw [hb]
        obtain ⟨bo⟩ := beginBodyC_ok hbc
        rw [bo.eq]
        have ht := tail_eq _ (fits_body hc bo.left bo.payload (by have := bo.leftLe; have := bo.endLe; omega))
        simp only [RanR]
        simpa [branch_ok] using ht
    · have hw' : ¬ uz c.fieldsRead = uz c.want := by
        rw [uz_eq_iff _ _ hc.fieldsRead hc.want]; exact hw
      simp only [hw', hw, ↓reduceIte, RanR]
      have ht := tail_eq c hc
      have hc' : tailC c = c := by simp [tailC, hs]
      rw [hc'] at ht
      exact ht
  · have e1 : http2.State.Insts.CoreCmpPartialEqState.eq c.toP.state http2.State.Fields =
        ok false := by
      rw [toP_state, state_eq]; cases h : c.state <;> first | (exfalso; exact hs h) | rfl
    rw [e1]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    have hadv : advanceC c = .ok (tailC c) := by
      unfold advanceC; cases h : c.state <;> first | (exfalso; exact hs h) | rfl
    rw [hadv]
    exact tail_eq c hc

/-! ## One octet: `advance_byte` -/

/-- `pad_fault`. -/
def padFaultN (len fields pad : Nat) : Option http2.Error :=
  if len ≤ pad then some .Padding else if len - pad < fields then some .Length else none

theorem pad_fault_eq (len : U32) (fields pad : Nat) (hf : fields ≤ Usize.max) (hp : pad < 256) :
    http2.pad_fault len (uz fields) (uz pad) = ok (padFaultN len.val fields pad) := by
  have hl := u32_lt len
  unfold http2.pad_fault padFaultN
  simp only [lift, bind_ok, cast_uz_of_u32]
  have hlz : (uz len.val).val = len.val := uz_val_lt _ hl
  have hpz : (uz pad).val = pad := uz_val_lt _ (by omega)
  have hfz : (uz fields).val = fields := uz_val_of _ hf
  by_cases h1 : len.val ≤ pad
  · have : uz pad ≥ uz len.val := by show (uz len.val).val ≤ (uz pad).val; rw [hlz, hpz]; exact h1
    simp [this, h1]
  · have : ¬ uz pad ≥ uz len.val := by show ¬ (uz len.val).val ≤ (uz pad).val; rw [hlz, hpz]; exact h1
    simp only [this, h1, ↓reduceIte]
    rw [uz_sub _ _ (by omega) (by have := usize_big; rw [usize_max_eq]; omega)]
    simp only [bind_ok]
    have hsz : (uz (len.val - pad)).val = len.val - pad := uz_val_lt _ (by omega)
    by_cases h2 : len.val - pad < fields
    · have : uz (len.val - pad) < uz fields := by
        show (uz (len.val - pad)).val < (uz fields).val; rw [hsz, hfz]; exact h2
      simp [this, h2]
    · have : ¬ uz (len.val - pad) < uz fields := by
        show ¬ (uz (len.val - pad)).val < (uz fields).val; rw [hsz, hfz]; exact h2
      simp [this, h2]

/-- `advance_byte`: one octet, before `byte` settles a refusal. -/
def advByteC (c : Cfg) (b : U8) : Except http2.Error Cfg :=
  if Usize.max < c.read + 1 then .error .Length else
  match c.state with
  | .Header =>
    match (hpStep c.hp b).out with
    | none => advanceC { c with hp := { hpStep c.hp b with out := none }, read := c.read + 1 }
    | some (.Err e) => .error e
    | some (.Ok fed) =>
      match fieldsN c.mx.val (fedFound fed).length.val (fedFound fed).kind.val
          (fedFound fed).flags.val (fedFound fed).stream.val with
      | .Err e => .error e
      | .Ok w => advanceC { c with hp := { hpStep c.hp b with out := none }, seen := fedFound fed, state := .Fields, read := c.read + 1, want := w }
  | .Fields =>
    if c.fieldsRead = 0 ∧ paddedN c.seen.kind.val c.seen.flags.val = true then
      match padFaultN c.seen.length.val c.want b.val with
      | some e => .error e
      | none =>
        if Usize.max < c.fieldsRead + 1 then .error .Length
        else advanceC { c with fieldsRead := c.fieldsRead + 1, read := c.read + 1, pad := b.val }
    else if Usize.max < c.fieldsRead + 1 then .error .Length
    else advanceC { c with fields := (c.fields * 256 + b.val) % 2 ^ 64, fieldsRead := c.fieldsRead + 1, read := c.read + 1 }
  | .Body =>
    if c.seen.kind.val = 4 then
      if min 255 (c.settingRead + 1) = 6 then
        match faultOf ((c.setting * 256 + b.val) % 2 ^ 64 / 2 ^ 32 % 2 ^ 16)
            ((c.setting * 256 + b.val) % 2 ^ 64 % 2 ^ 32) with
        | some e => .error e
        | none =>
          if c.left = 0 then .error .Length
          else advanceC { c with setting := 0, settingRead := 0, read := c.read + 1, left := c.left - 1 }
      else if c.left = 0 then .error .Length
      else advanceC { c with setting := (c.setting * 256 + b.val) % 2 ^ 64, settingRead := min 255 (c.settingRead + 1), read := c.read + 1, left := c.left - 1 }
    else if c.left = 0 then .error .Length
    else advanceC { c with read := c.read + 1, left := c.left - 1 }
  | .Padding =>
    if b.val ≠ 0 then .error .PaddingOctets
    else if c.pad = 0 then .error .Padding
    else advanceC { c with read := c.read + 1, pad := c.pad - 1 }
  | .Given => advanceC { c with read := c.read + 1 }

theorem hpStep_read (hp : http2.HeaderParser) (b : U8) (h : hp.read.val ≤ 8) :
    (hpStep hp b).read.val ≤ 9 := by
  simp only [hpStep]
  split_ifs <;> simp [u8_val] <;> omega

theorem adv_of (c' : Cfg) (hc' : c'.Fits) (p : http2.FrameParser) (hp : p = c'.toP) :
    RanR c'.mx (http2.FrameParser.advance p) (advanceC c') := by
  subst hp; exact advance_eq c' hc'

theorem advance_byte_full (c : Cfg) (hc : c.Fits) (b : U8) (ho : Usize.max < c.read + 1) :
    RanR c.mx (http2.FrameParser.advance_byte c.toP b) (advByteC c b) := by
  unfold http2.FrameParser.advance_byte advByteC
  have h1z : (1#usize : Usize).val = 1 := by simp
  rw [toP_read, checked_add_none _ _ (by rw [uz_val_of _ hc.read, h1z]; exact ho)]
  simp [branch_err, residual_err, ho, RanR, lift]

theorem read_step (c : Cfg) (hc : c.Fits) (ho : ¬ Usize.max < c.read + 1) :
    Usize.checked_add (uz c.read) 1#usize = some (uz (c.read + 1)) := by
  have h1z : (1#usize : Usize).val = 1 := by simp
  rw [checked_add_some _ _ (by rw [uz_val_of _ hc.read, h1z]; omega), uz_val_of _ hc.read, h1z]

theorem advance_byte_header (c : Cfg) (hc : c.Fits) (hs : c.state = .Header)
    (hr : c.hp.read.val ≤ 8) (b : U8) (ho : ¬ Usize.max < c.read + 1) :
    RanR c.mx (http2.FrameParser.advance_byte c.toP b) (advByteC c b) := by
  have hfr : (c.read + 1) ≤ Usize.max := by omega
  unfold http2.FrameParser.advance_byte advByteC
  simp only [toP_read, lift, read_step c hc ho, ok_or_some, bind_ok, branch_ok, ho, ↓reduceIte,
    toP_state, hs]
  rw [toP_header, hp_advance _ _ hr, bind_ok, hp_next, bind_ok]
  cases ho' : (hpStep c.hp b).out with
  | none =>
    have := adv_of { c with hp := { hpStep c.hp b with out := none }, read := c.read + 1 }
      { fields := hc.fields, fieldsRead := hc.fieldsRead, setting := hc.setting,
        settingRead := hc.settingRead, read := hfr, want := hc.want, left := hc.left, pad := hc.pad }
      _ rfl
    simpa [Cfg.toP, hs] using this
  | some r =>
    cases r with
    | Err e => simp [branch_err, residual_err, RanR]
    | Ok fed =>
      cases hf : fieldsN c.mx.val (fedFound fed).length.val (fedFound fed).kind.val
          (fedFound fed).flags.val (fedFound fed).stream.val with
      | Err e => simp [branch_ok, found_eq, fields_eq, fieldsR, hf, branch_err, residual_err, RanR]
      | Ok w =>
        have := adv_of { c with hp := { hpStep c.hp b with out := none }, seen := fedFound fed, state := .Fields, read := c.read + 1, want := w }
          { fields := hc.fields, fieldsRead := hc.fieldsRead, setting := hc.setting,
            settingRead := hc.settingRead, read := hfr,
            want := by show w ≤ Usize.max; have := fieldsN_le hf; rw [usize_max_eq]; have := usize_big; omega,
            left := hc.left, pad := hc.pad } _ rfl
        simpa [Cfg.toP, branch_ok, found_eq, fields_eq, fieldsR, hf] using this

theorem advance_byte_fields (c : Cfg) (hc : c.Fits) (hs : c.state = .Fields) (b : U8)
    (ho : ¬ Usize.max < c.read + 1) :
    RanR c.mx (http2.FrameParser.advance_byte c.toP b) (advByteC c b) := by
  have hfr : (c.read + 1) ≤ Usize.max := by omega
  have hb := u8_lt b
  have hbig := usize_big
  have hmax := usize_max_eq
  have hm1 : ¬ Usize.max < 0 + 1 := by omega
  have hm0 : ¬ Usize.max = 0 := by omega
  unfold http2.FrameParser.advance_byte
  simp only [toP_read, lift, read_step c hc ho, ok_or_some, bind_ok, branch_ok, toP_state, hs,
    toP_fields_read, uz_zero_iff _ hc.fieldsRead, toP_seen, toP_fields, toP_want]
  obtain ⟨hsh, hor⟩ := shl8_or_u64 (u64 c.fields) b
  have hu : (u64 c.fields).val = c.fields := u64_c c hc
  rw [hu] at hor
  have hmod : u64 (c.fields * 256 + b.val) = u64 ((c.fields * 256 + b.val) % 2 ^ 64) :=
    u64_inj (by simp)
  by_cases f0 : c.fieldsRead = 0
  · simp only [f0, ↓reduceIte, padded_eq]
    by_cases pd : paddedN c.seen.kind.val c.seen.flags.val = true
    · simp only [pd, ↓reduceIte, bind_ok, from_u8_uz, pad_fault_eq _ _ _ hc.want hb]
      have ha : advByteC c b = (match padFaultN c.seen.length.val c.want b.val with
          | some e => .error e
          | none => advanceC { c with fieldsRead := 0 + 1, read := c.read + 1, pad := b.val }) := by
        simp [advByteC, ho, hs, f0, pd, hm1, hm0]
      rw [ha]
      cases hpf : padFaultN c.seen.length.val c.want b.val with
      | some e => simp [RanR]
      | none =>
        simp only
        rw [uz_add1 0 (by omega)]
        simp only [ok_or_some, bind_ok, branch_ok]
        have := adv_of { c with fieldsRead := 0 + 1, read := c.read + 1, pad := b.val }
          { fields := hc.fields, fieldsRead := by show 0 + 1 ≤ Usize.max; omega,
            setting := hc.setting, settingRead := hc.settingRead, read := hfr, want := hc.want,
            left := hc.left, pad := by show b.val ≤ Usize.max; omega } _ rfl
        simpa [Cfg.toP, f0, hs] using this
    · simp only [pd, Bool.false_eq_true, ↓reduceIte, hsh, bind_ok, lift, hor]
      have ha : advByteC c b = advanceC { c with fields := (c.fields * 256 + b.val) % 2 ^ 64, fieldsRead := 0 + 1, read := c.read + 1 } := by
        simp [advByteC, ho, hs, f0, pd, hm1, hm0]
      rw [ha, uz_add1 0 (by omega)]
      simp only [ok_or_some, bind_ok, branch_ok]
      have := adv_of { c with fields := (c.fields * 256 + b.val) % 2 ^ 64, fieldsRead := 0 + 1, read := c.read + 1 }
        { fields := Nat.mod_lt _ (by decide), fieldsRead := by show 0 + 1 ≤ Usize.max; omega,
          setting := hc.setting, settingRead := hc.settingRead, read := hfr, want := hc.want,
          left := hc.left, pad := hc.pad } _ rfl
      simpa [Cfg.toP, hmod, hs, f0] using this
  · simp only [f0, ↓reduceIte, hsh, bind_ok, lift, hor]
    by_cases hf : Usize.max < c.fieldsRead + 1
    · rw [uz_add1_none _ hc.fieldsRead hf]
      have ha : advByteC c b = .error .Length := by simp [advByteC, ho, hs, f0, hf]
      rw [ha]
      simp [ok_or_none, branch_err, residual_err, RanR]
    · rw [uz_add1 _ (by omega)]
      simp only [ok_or_some, bind_ok, branch_ok]
      have ha : advByteC c b = advanceC { c with fields := (c.fields * 256 + b.val) % 2 ^ 64, fieldsRead := c.fieldsRead + 1, read := c.read + 1 } := by
        simp [advByteC, ho, hs, f0, hf]
      rw [ha]
      have := adv_of { c with fields := (c.fields * 256 + b.val) % 2 ^ 64, fieldsRead := c.fieldsRead + 1, read := c.read + 1 }
        { fields := Nat.mod_lt _ (by decide), fieldsRead := by show c.fieldsRead + 1 ≤ Usize.max; omega,
          setting := hc.setting, settingRead := hc.settingRead, read := hfr, want := hc.want,
          left := hc.left, pad := hc.pad } _ rfl
      simpa [Cfg.toP, hmod, hs] using this

theorem advance_byte_body (c : Cfg) (hc : c.Fits) (hs : c.state = .Body) (b : U8)
    (ho : ¬ Usize.max < c.read + 1) :
    RanR c.mx (http2.FrameParser.advance_byte c.toP b) (advByteC c b) := by
  have hfr : (c.read + 1) ≤ Usize.max := by omega
  have hb := u8_lt b
  have hbig := usize_big
  have hmax := usize_max_eq
  unfold http2.FrameParser.advance_byte
  simp only [toP_read, lift, read_step c hc ho, ok_or_some, bind_ok, branch_ok, toP_state, hs,
    toP_seen, toP_setting, toP_setting_read, toP_left]
  by_cases k4 : c.seen.kind.val = 4
  · have e4 : c.seen.kind = 4#u8 := UScalar.eq_of_val_eq (by rw [k4]; rfl)
    obtain ⟨hsh, hor⟩ := shl8_or_u64 (u64 c.setting) b
    have hu : (u64 c.setting).val = c.setting := by rw [u64_val, Nat.mod_eq_of_lt hc.setting]
    rw [hu] at hor
    simp only [e4, ↓reduceIte, hsh, bind_ok, hor, u8_sat _ hc.settingRead]
    by_cases h6 : min 255 (c.settingRead + 1) = 6
    · have e6 : u8 (min 255 (c.settingRead + 1)) = 6#u8 :=
        (u8_eq_lit _ 6 (by omega) (by decide) _ rfl).mpr h6
      simp only [e6, ↓reduceIte, u64_shr32, cast_u16_of_u64, cast_u32_of_u64, setting_fault_eq,
        bind_ok, u16_val, u32_val, u64_val]
      cases hf : faultOf ((c.setting * 256 + b.val) % 2 ^ 64 / 2 ^ 32 % 2 ^ 16)
          ((c.setting * 256 + b.val) % 2 ^ 64 % 2 ^ 32) with
      | some e =>
        have hf' := hf
        simp at hf'
        have ha : advByteC c b = .error e := by simp [advByteC, ho, hs, k4, h6, hf']
        rw [ha]
        simp [hf', RanR]
      | none =>
        have hf' := hf
        simp at hf'
        by_cases l0 : c.left = 0
        · have ha : advByteC c b = .error .Length := by simp [advByteC, ho, hs, k4, h6, hf', l0]
          rw [ha, uz_sub1_none _ hc.left l0]
          simp [hf', branch_err, residual_err, RanR]
        · have ha : advByteC c b = advanceC { c with setting := 0, settingRead := 0, read := c.read + 1, left := c.left - 1 } := by
            simp [advByteC, ho, hs, k4, h6, hf', l0]
          rw [ha, uz_sub1 _ hc.left l0]
          have := adv_of { c with setting := 0, settingRead := 0, read := c.read + 1, left := c.left - 1 }
            { fields := hc.fields, fieldsRead := hc.fieldsRead,
              setting := by show 0 < 2 ^ 64; decide,
              settingRead := by show 0 < 2 ^ 8; decide,
              read := hfr, want := hc.want,
              left := by show c.left - 1 ≤ Usize.max; have := hc.left; omega,
              pad := hc.pad } _ rfl
          simpa [Cfg.toP, hf', hs, branch_ok, ok_or_some, u64_zero, u8_zero] using this
    · have e6 : ¬ u8 (min 255 (c.settingRead + 1)) = 6#u8 := fun h =>
        h6 ((u8_eq_lit _ 6 (by omega) (by decide) _ rfl).mp h)
      simp only [e6, ↓reduceIte]
      by_cases l0 : c.left = 0
      · have ha : advByteC c b = .error .Length := by simp [advByteC, ho, hs, k4, h6, l0]
        rw [ha, uz_sub1_none _ hc.left l0]
        simp [branch_err, residual_err, RanR]
      · have ha : advByteC c b = advanceC { c with setting := (c.setting * 256 + b.val) % 2 ^ 64, settingRead := min 255 (c.settingRead + 1), read := c.read + 1, left := c.left - 1 } := by
          simp [advByteC, ho, hs, k4, h6, l0]
        rw [ha, uz_sub1 _ hc.left l0]
        have hmod : u64 (c.setting * 256 + b.val) = u64 ((c.setting * 256 + b.val) % 2 ^ 64) :=
          u64_inj (by simp)
        have := adv_of { c with setting := (c.setting * 256 + b.val) % 2 ^ 64, settingRead := min 255 (c.settingRead + 1), read := c.read + 1, left := c.left - 1 }
          { fields := hc.fields, fieldsRead := hc.fieldsRead,
            setting := Nat.mod_lt _ (by decide),
            settingRead := by show min 255 (c.settingRead + 1) < 2 ^ 8; omega,
            read := hfr, want := hc.want,
            left := by show c.left - 1 ≤ Usize.max; have := hc.left; omega,
            pad := hc.pad } _ rfl
        simpa [Cfg.toP, hmod, hs, branch_ok, ok_or_some] using this
  · have e4 : ¬ c.seen.kind = 4#u8 := fun h => k4 (by rw [h]; rfl)
    simp only [e4, ↓reduceIte]
    by_cases l0 : c.left = 0
    · have ha : advByteC c b = .error .Length := by simp [advByteC, ho, hs, k4, l0]
      rw [ha, uz_sub1_none _ hc.left l0]
      simp [branch_err, residual_err, RanR]
    · have ha : advByteC c b = advanceC { c with read := c.read + 1, left := c.left - 1 } := by
        simp [advByteC, ho, hs, k4, l0]
      rw [ha, uz_sub1 _ hc.left l0]
      have := adv_of { c with read := c.read + 1, left := c.left - 1 }
        { fields := hc.fields, fieldsRead := hc.fieldsRead, setting := hc.setting,
          settingRead := hc.settingRead, read := hfr, want := hc.want,
          left := by show c.left - 1 ≤ Usize.max; have := hc.left; omega,
          pad := hc.pad } _ rfl
      simpa [Cfg.toP, hs, branch_ok, ok_or_some] using this

theorem advance_byte_padding (c : Cfg) (hc : c.Fits) (hs : c.state = .Padding) (b : U8)
    (ho : ¬ Usize.max < c.read + 1) :
    RanR c.mx (http2.FrameParser.advance_byte c.toP b) (advByteC c b) := by
  have hfr : (c.read + 1) ≤ Usize.max := by omega
  unfold http2.FrameParser.advance_byte
  simp only [toP_read, lift, read_step c hc ho, ok_or_some, bind_ok, branch_ok, toP_state, hs,
    toP_pad]
  by_cases b0 : b.val = 0
  · have e0 : ¬ (b != 0#u8) = true := by
      have : b = 0#u8 := UScalar.eq_of_val_eq (by rw [b0]; rfl)
      simp [this]
    simp only [e0, Bool.false_eq_true, ↓reduceIte]
    by_cases p0 : c.pad = 0
    · have ha : advByteC c b = .error .Padding := by simp [advByteC, ho, hs, b0, p0]
      rw [ha, uz_sub1_none _ hc.pad p0]
      simp [branch_err, residual_err, RanR]
    · have ha : advByteC c b = advanceC { c with read := c.read + 1, pad := c.pad - 1 } := by
        simp [advByteC, ho, hs, b0, p0]
      rw [ha, uz_sub1 _ hc.pad p0]
      have := adv_of { c with read := c.read + 1, pad := c.pad - 1 }
        { fields := hc.fields, fieldsRead := hc.fieldsRead, setting := hc.setting,
          settingRead := hc.settingRead, read := hfr, want := hc.want, left := hc.left,
          pad := by show c.pad - 1 ≤ Usize.max; have := hc.pad; omega } _ rfl
      simpa [Cfg.toP, hs, branch_ok, ok_or_some] using this
  · have e0 : (b != 0#u8) = true := by
      have : b ≠ 0#u8 := fun h => b0 (by rw [h]; rfl)
      simp [this]
    have ha : advByteC c b = .error .PaddingOctets := by simp [advByteC, ho, hs, b0]
    rw [ha]
    simp [e0, RanR]

theorem advance_byte_given (c : Cfg) (hc : c.Fits) (hs : c.state = .Given) (b : U8)
    (ho : ¬ Usize.max < c.read + 1) :
    RanR c.mx (http2.FrameParser.advance_byte c.toP b) (advByteC c b) := by
  have hfr : (c.read + 1) ≤ Usize.max := by omega
  unfold http2.FrameParser.advance_byte
  simp only [toP_read, lift, read_step c hc ho, ok_or_some, bind_ok, branch_ok, toP_state, hs]
  have ha : advByteC c b = advanceC { c with read := c.read + 1 } := by simp [advByteC, ho, hs]
  rw [ha]
  have := adv_of { c with read := c.read + 1 }
    { fields := hc.fields, fieldsRead := hc.fieldsRead, setting := hc.setting,
      settingRead := hc.settingRead, read := hfr, want := hc.want, left := hc.left, pad := hc.pad }
    _ rfl
  simpa [Cfg.toP, hs] using this

theorem advance_byte_eq (c : Cfg) (hc : c.Fits) (hh : c.state = .Header → c.hp.read.val ≤ 8)
    (b : U8) : RanR c.mx (http2.FrameParser.advance_byte c.toP b) (advByteC c b) := by
  by_cases ho : Usize.max < c.read + 1
  · exact advance_byte_full c hc b ho
  cases hs : c.state
  · exact advance_byte_header c hc hs (hh hs) b ho
  · exact advance_byte_fields c hc hs b ho
  · exact advance_byte_body c hc hs b ho
  · exact advance_byte_padding c hc hs b ho
  · exact advance_byte_given c hc hs b ho

/-! ## `byte`, `full`, `next`, and `end` -/

/-- `full`: the parser holds a frame or a refusal, or is done. -/
def fullC (c : Cfg) : Bool :=
  (match c.state with | .Given => true | _ => false) || c.out.isSome

/-- What `byte` keeps of an octet's outcome: the parser, or one that holds
the refusal alone. -/
def settleC (mx : U32) : Except http2.Error Cfg → Cfg
  | .ok c' => c'
  | .error e => refusal mx e

@[simp] theorem settleC_ok (mx : U32) (c : Cfg) : settleC mx (.ok c) = c := rfl
@[simp] theorem settleC_error (mx : U32) (e : http2.Error) :
    settleC mx (.error e) = refusal mx e := rfl

/-- `Bytewise::byte`: one octet, a refusal settled into a parser that holds
it alone, with the same limit. -/
def byteC (c : Cfg) (b : U8) : Cfg :=
  if fullC c then c else settleC c.mx (advByteC c b)

theorem full_eq (c : Cfg) :
    http2.FrameParser.Insts.Fictionet_codecParseBytewise.full c.toP = ok (fullC c) := by
  unfold http2.FrameParser.Insts.Fictionet_codecParseBytewise.full fullC
  rw [toP_state, state_eq]
  cases c.state <;> simp [stEq, toP_out, core.option.Option.is_some]

theorem refusal_toP (mx : U32) (e : http2.Error) :
    (refusal mx e).toP = { (c0 mx).toP with state := .Given, out := some (.Err e) } := rfl

theorem byte_eq (c : Cfg) (hc : c.Fits) (hh : c.state = .Header → c.hp.read.val ≤ 8) (b : U8) :
    http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte c.toP b = ok (byteC c b).toP := by
  unfold http2.FrameParser.Insts.Fictionet_codecParseBytewise.byte byteC
  rw [full_eq, bind_ok]
  by_cases hf : fullC c = true
  · simp [hf]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have ha := advance_byte_eq c hc hh b
    cases hr : advByteC c b with
    | ok c' =>
      rw [hr] at ha
      simp only [RanR] at ha
      rw [ha, bind_ok]
      rfl
    | error e =>
      rw [hr] at ha
      obtain ⟨p, hp, hpm⟩ := ha
      simp [hp, hpm, http2.FrameParser.settle, parser_eq, refusal_toP, settleC]

theorem next_eq (c : Cfg) :
    http2.FrameParser.Insts.Fictionet_codecMachineSourceResultFedFrameError.next c.toP =
      ok (c.out, ({ c with out := none } : Cfg).toP) := rfl

theorem stop_eq (c : Cfg) (hc : c.Fits) :
    http2.FrameParser.Insts.Fictionet_codecParseParseFrameError.end c.toP =
      ok ((if c.read = 0 then .Ok () else if stEq c.state .Given then .Ok () else .Err .Cut), c.toP) := by
  unfold http2.FrameParser.Insts.Fictionet_codecParseParseFrameError.end
  have hr : (c.toP.read = 0#usize) ↔ c.read = 0 := uz_zero_iff _ hc.read
  by_cases h0 : c.read = 0
  · have h' : c.toP.read = 0#usize := hr.mpr h0
    simp only [h', ↓reduceIte, h0]
  · have : ¬ c.toP.read = 0#usize := fun h => h0 (hr.mp h)
    simp only [this, ↓reduceIte, h0, toP_state, state_eq, bind_ok]
    cases stEq c.state .Given <;> rfl

/-! ## The numbers stay in their fields -/

theorem fits_c0 (mx : U32) : (c0 mx).Fits := by
  have := usize_big
  have := usize_max_eq
  refine { fields := by simp [c0], fieldsRead := by simp [c0], setting := by simp [c0],
           settingRead := by simp [c0], read := by simp [c0], want := by simp [c0],
           left := by simp [c0], pad := by simp [c0] }

/-- A parser whose numbers are another's fits when that one does. -/
theorem fits_same {c c' : Cfg} (hc : c.Fits) (h1 : c'.fields = c.fields)
    (h2 : c'.fieldsRead = c.fieldsRead) (h3 : c'.setting = c.setting)
    (h4 : c'.settingRead = c.settingRead) (h5 : c'.read = c.read) (h6 : c'.want = c.want)
    (h7 : c'.left = c.left) (h8 : c'.pad = c.pad) : c'.Fits :=
  { fields := h1 ▸ hc.fields, fieldsRead := h2 ▸ hc.fieldsRead, setting := h3 ▸ hc.setting,
    settingRead := h4 ▸ hc.settingRead, read := h5 ▸ hc.read, want := h6 ▸ hc.want,
    left := h7 ▸ hc.left, pad := h8 ▸ hc.pad }

theorem fits_refusal (mx : U32) (e : http2.Error) : (refusal mx e).Fits :=
  fits_same (fits_c0 mx) rfl rfl rfl rfl rfl rfl rfl rfl

theorem tailC_fits {c : Cfg} (hc : c.Fits) : (tailC c).Fits := by
  unfold tailC
  split <;> (try split_ifs) <;> exact fits_same hc rfl rfl rfl rfl rfl rfl rfl rfl

theorem tailC_state_header {c : Cfg} (h : (tailC c).state = .Header) : c.state = .Header ∧ tailC c = c := by
  unfold tailC at h ⊢
  split at h <;> (try split_ifs at h) <;> simp_all

theorem advanceC_fits {c c' : Cfg} (hc : c.Fits) (h : advanceC c = .ok c') : c'.Fits := by
  unfold advanceC at h
  split at h
  · split_ifs at h
    · cases hb : beginBodyC c with
      | error e => rw [hb] at h; cases h
      | ok c1 =>
        rw [hb] at h
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨bo⟩ := beginBodyC_ok hb
        rw [bo.eq]
        exact tailC_fits (fits_body hc bo.left bo.payload (by have := bo.leftLe; have := bo.endLe; omega))
    · simp only [Except.ok.injEq] at h
      subst h; exact hc
  · simp only [Except.ok.injEq] at h
    subst h; exact tailC_fits hc

theorem advanceC_header {c c' : Cfg} (h : advanceC c = .ok c') (hs : c'.state = .Header) :
    c.state = .Header ∧ c' = c := by
  unfold advanceC at h
  split at h
  · rename_i hsf
    split_ifs at h
    · cases hb : beginBodyC c with
      | error e => rw [hb] at h; cases h
      | ok c1 =>
        rw [hb] at h
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨bo⟩ := beginBodyC_ok hb
        rw [bo.eq] at hs
        have := (tailC_state_header hs).1
        simp at this
    · simp only [Except.ok.injEq] at h
      subst h
      rw [hsf] at hs; cases hs
  · simp only [Except.ok.injEq] at h
    subst h
    exact tailC_state_header hs

end ProtoHttp2
