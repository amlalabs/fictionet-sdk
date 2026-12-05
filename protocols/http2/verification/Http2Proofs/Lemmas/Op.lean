import Http2Proofs.Lemmas.Feed

/-! # What the reader decides about one frame

`Outcome`: the frame the reader gives, or its refusal with the payload
octets it took. `bodyOutcome` and `rustRead` say, from the octets alone,
which outcome the reader comes to; `op_body` and `op_frame` show the
translated reader (through `feedC`) comes to it. -/

open Aeneas Aeneas.Std Result fictionet_proto_http2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ProtoHttp2

/-- What the reader comes to on a frame. -/
inductive Outcome where
  | frame (f : http2.Frame)
  | refused (e : http2.Error) (k : Nat)

/-- What a feed shows of an outcome: the frame next, with the rest of the
input left, or the refusal after `k` octets of `q`. -/
def Shows (mx : U32) (r : Cfg × List U8) (q rest : List U8) : Outcome → Prop
  | .frame f => fullC r.1 = true ∧ r.1.out = some (.Ok (.Last f)) ∧ r.2 = rest
  | .refused e k => r = (refusal mx e, (q ++ rest).drop k) ∧ k ≤ q.length

/-- The index of the first octet of `l` that is not zero. -/
def firstNonzero : List U8 → Option Nat
  | [] => none
  | x :: l => if x.val ≠ 0 then some 0 else (firstNonzero l).map (· + 1)

/-- After the fixed fields: the content `q.take B.left`, SETTINGS entries
checked, then the padding, every octet zero. -/
def bodyOutcome (B : Cfg) (q : List U8) : Outcome :=
  match (if B.seen.kind.val = 4 then firstFault (q.take B.left) 0 else none) with
  | some (j, e) => .refused e (6 * (j + 1))
  | none =>
    match firstNonzero (q.drop B.left) with
    | some j => .refused .PaddingOctets (B.left + j + 1)
    | none => .frame (frameOf B)

theorem firstNonzero_none : ∀ (zs : List U8), firstNonzero zs = none → ∀ x ∈ zs, x.val = 0
  | [], _, x, hx => by simp at hx
  | z :: zs, h, x, hx => by
    simp only [firstNonzero] at h
    split at h
    · cases h
    · rename_i hz
      simp only [Option.map_eq_none_iff] at h
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simpa using hz
      · exact firstNonzero_none zs h x hx

/-- Decomposition of a list at its first nonzero octet. -/
structure NonzeroSplit (zs : List U8) (j : Nat) where
  pre : List U8
  b : U8
  post : List U8
  eq : zs = pre ++ b :: post
  lenEq : pre.length = j
  preZero : ∀ x ∈ pre, x.val = 0
  bNe : b.val ≠ 0

theorem firstNonzero_some : ∀ (zs : List U8) (j : Nat), firstNonzero zs = some j →
    Nonempty (NonzeroSplit zs j)
  | [], j, h => by simp [firstNonzero] at h
  | z :: zs, j, h => by
    simp only [firstNonzero] at h
    split at h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨{ pre := [], b := z, post := zs, eq := rfl, lenEq := rfl, preZero := by simp, bNe := hz }⟩
    · rename_i hz
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨sp⟩ := firstNonzero_some zs j' hj'
      refine ⟨{ pre := z :: sp.pre, b := sp.b, post := sp.post,
                eq := congrArg (z :: ·) sp.eq,
                lenEq := by simp [sp.lenEq],
                preZero := ?_, bNe := sp.bNe }⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simpa using hz
      · exact sp.preZero x hx

theorem firstNonzero_lt : ∀ (zs : List U8) (j : Nat), firstNonzero zs = some j → j < zs.length := by
  intro zs j h
  obtain ⟨sp⟩ := firstNonzero_some zs j h
  have hlen := sp.lenEq
  rw [sp.eq]; simp; omega

theorem frameOf_with (c : Cfg) (st : http2.State) (r l p : Nat) :
    frameOf { c with state := st, read := r, left := l, pad := p } = frameOf c := rfl

theorem feed_padding (c : Cfg) (hs : c.state = .Padding) (ho : c.out = none) (hp0 : c.pad ≠ 0)
    (zs rest : List U8) (hl : zs.length = c.pad) (hr : c.read + zs.length ≤ Usize.max) :
    Shows c.mx (feedC c (zs ++ rest)) zs rest
      (match firstNonzero zs with
       | some j => .refused .PaddingOctets (j + 1)
       | none => .frame (frameOf c)) := by
  cases hf : firstNonzero zs with
  | none =>
    have hz := firstNonzero_none zs hf
    have h := feed_pad_zero c hs ho zs hz (by omega) hp0 hr
    rw [ite_t _ _ hl] at h
    rw [feedC_append _ _ _ _ h]
    have hfull : fullC (tailC { c with read := c.read + zs.length, pad := 0 }) = true := by
      simp [tailC, hs, fullC]
    rw [feedC_full _ _ hfull]
    refine ⟨hfull, ?_, rfl⟩
    simp [tailC, hs, frameOf]
  | some j =>
    obtain ⟨sp⟩ := firstNonzero_some zs j hf
    have hlen := sp.lenEq
    have hzeq := sp.eq
    rw [hzeq] at hl hr ⊢
    have h := feed_pad_bad c hs ho sp.pre sp.b (sp.post ++ rest) sp.preZero sp.bNe
      (by simp at hl; omega) (by simp at hr; omega)
    simp only [List.append_assoc, List.cons_append] at h ⊢
    refine ⟨?_, by simp; omega⟩
    have hdrop : ∀ n, sp.pre.length = n →
        (sp.pre ++ sp.b :: sp.post ++ rest).drop (n + 1) = sp.post ++ rest := by
      rintro _ rfl
      simp [List.drop_append]
    rw [h, hdrop j hlen]

theorem firstFault_len : ∀ (xs : List U8) (i j : Nat) (e : http2.Error),
    firstFault xs i = some (j, e) → 6 * (j - i + 1) ≤ xs.length
  | e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: rest, i, j, e, h => by
    simp only [firstFault] at h
    split at h
    · simp at h; obtain ⟨rfl, -⟩ := h; simp
    · have := firstFault_len rest (i + 1) j e h
      have := firstFault_ge rest (i + 1) j e h
      simp; omega
  | [], _, _, _, h | [_], _, _, _, h | [_, _], _, _, _, h | [_, _, _], _, _, _, h
  | [_, _, _, _], _, _, _, h | [_, _, _, _, _], _, _, _, h => by simp [firstFault] at h

theorem feedC_stop (c s : Cfg) (a r b : List U8) (h : feedC c a = (s, r)) (hf : fullC s = true) :
    feedC c (a ++ b) = (s, r ++ b) := by
  unfold feedC at h ⊢
  rw [CodecInputProofs.feed_cut, h]
  by_cases hr : r = []
  · subst hr; simp only [ite_true, List.nil_append]; exact feedC_full s b hf
  · simp [hr]

theorem tailC_given (c : Cfg) (hs : c.state = .Body) (hl : c.left = 0) (hp : c.pad = 0) :
    tailC c = { c with state := .Given, out := some (.Ok (.Last (frameOf c))) } := by
  simp [tailC, hs, hl, hp]

theorem tailC_padding (c : Cfg) (hs : c.state = .Body) (hl : c.left = 0) (hp : c.pad ≠ 0) :
    tailC c = { c with state := .Padding } := by
  simp [tailC, hs, hl, hp]

/-- The content and the padding once the fixed fields are read, when the
content is read in full: the frame, a SETTINGS refusal, or a padding one. -/
theorem op_after_content (B : Cfg) (hs : B.state = .Body) (ho : B.out = none) (hl : B.left = 0)
    (zs rest : List U8) (hq : zs.length = B.pad) (hr : B.read + zs.length ≤ Usize.max) :
    Shows B.mx (feedC (tailC B) (zs ++ rest)) zs rest
      (match firstNonzero zs with
       | some j => .refused .PaddingOctets (j + 1)
       | none => .frame (frameOf B)) := by
  by_cases hp : B.pad = 0
  · have hz : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz
    rw [tailC_given B hs hl hp]
    have hfull : fullC { B with state := .Given, out := some (.Ok (.Last (frameOf B))) } = true := rfl
    simp only [List.nil_append, feedC_full _ _ hfull, firstNonzero]
    exact ⟨hfull, rfl, rfl⟩
  · rw [tailC_padding B hs hl hp]
    exact feed_padding { B with state := .Padding } rfl (by simp [ho]) (by simpa using hp) zs rest
      (by simpa using hq) (by simpa using hr)

theorem op_body (B : Cfg) (hs : B.state = .Body) (ho : B.out = none)
    (hset : B.seen.kind.val = 4 → B.pad = 0 ∧ B.setting = 0 ∧ B.settingRead = 0 ∧ B.left % 6 = 0)
    (q rest : List U8) (hq : q.length = B.left + B.pad) (hr : B.read + q.length ≤ Usize.max) :
    Shows B.mx (feedC (tailC B) (q ++ rest)) q rest (bodyOutcome B q) := by
  by_cases hk : B.seen.kind.val = 4
  · obtain ⟨hp, hz, h0, h6⟩ := hset hk
    have hql : q.length = B.left := by omega
    have hdrop : q.drop B.left = [] := List.drop_eq_nil_of_le (by omega)
    have htake : q.take B.left = q := List.take_of_length_le (by omega)
    simp only [bodyOutcome, hk, ↓reduceIte, htake, hdrop, firstNonzero]
    by_cases hL : B.left = 0
    · have hq0 : q = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hq0
      have := op_after_content B hs ho hL [] rest (by simp [hp]) (by simpa using hr)
      simpa [firstFault, firstNonzero] using this
    · rw [tailC_body_open B hs hL]
      have hfs := feed_settings B hs ho hk h0 hz hp (B.left / 6 - 1) q 0 (by omega) (by omega)
        (by omega)
      cases hff : firstFault q 0 with
      | some p =>
        obtain ⟨j, e⟩ := p
        rw [hff] at hfs
        simp only at hfs
        rw [feedC_stop _ _ _ _ _ hfs (fullC_refusal _ e)]
        have hj := firstFault_len q 0 j e hff
        rw [show j - 0 = j by omega] at hj ⊢
        refine ⟨?_, hj⟩
        rw [List.drop_append_of_le_length hj]
      | none =>
        rw [hff] at hfs
        simp only at hfs
        rw [feedC_append _ _ _ _ hfs]
        have hfull : fullC (tailC { B with read := B.read + q.length, left := 0 }) = true := by
          simp [tailC, fullC, hs, hp]
        rw [feedC_full _ _ hfull]
        exact ⟨hfull, by simp [tailC, hs, hp, frameOf], rfl⟩
  · simp only [bodyOutcome, hk, ↓reduceIte]
    by_cases hL : B.left = 0
    · simp only [hL, List.drop_zero]
      have := op_after_content B hs ho hL q rest (by omega) hr
      simpa using this
    · rw [tailC_body_open B hs hL]
      have htl : (q.take B.left).length = B.left := by simp; omega
      have hsplit : q.take B.left ++ q.drop B.left = q := List.take_append_drop _ _
      have hb := feed_body B hs ho hk (q.take B.left) (by simp) hL (by simp; omega)
      rw [ite_t _ _ htl] at hb
      rw [← hsplit, List.append_assoc, feedC_append _ _ _ _ hb]
      have := op_after_content { B with read := B.read + (q.take B.left).length, left := 0 }
        (by simp [hs]) (by simp [ho]) rfl (q.drop B.left) rest (by simp; omega) (by simp; omega)
      rw [hsplit]
      cases hfn : firstNonzero (q.drop B.left) with
      | none =>
        simp only [hfn] at this ⊢
        exact ⟨this.1, by simpa [frameOf] using this.2.1, this.2.2⟩
      | some j =>
        simp only [hfn] at this ⊢
        obtain ⟨h1, h2⟩ := this
        refine ⟨?_, by simp at h2; omega⟩
        rw [h1]
        have e1 : (q ++ rest).drop B.left = q.drop B.left ++ rest :=
          List.drop_append_of_le_length (by omega)
        have e2 : (q ++ rest).drop (B.left + j + 1) = ((q ++ rest).drop B.left).drop (j + 1) := by
          rw [List.drop_drop, Nat.add_assoc]
        rw [e2, e1]

/-! ## The whole frame -/

theorem beginBodyC_spec {c B : Cfg} (h : beginBodyC c = .ok B) :
    ∃ pl, B = { c with state := .Body, left := c.seen.length.val - c.pad - c.want, payload := pl } ∧
      c.pad + c.want ≤ c.seen.length.val ∧
      payloadOf c (9 + c.want) (9 + c.seen.length.val - c.pad) (9 + c.seen.length.val)
        (c.seen.length.val - c.pad - c.want) = .Ok pl := by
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
  have hl : 9 + c.seen.length.val - c.pad - (9 + c.want) = c.seen.length.val - c.pad - c.want := by
    omega
  rw [hl] at h
  split at h
  · rename_i p hp
    simp only [Except.ok.injEq] at h
    exact ⟨p, h.symm, by omega, hp⟩
  · cases h

/-- The parser once a frame's fixed fields are read: the Pad Length `pl`, the
fixed fields' number `fv`. -/
def afterFields (mx : U32) (h9 : List U8) (w pl fv : Nat) : Cfg :=
  { c0 mx with hp := hp9 h9, seen := hdrOf h9, state := .Fields, read := 9 + w, want := w, fieldsRead := w, fields := fv, pad := pl }

/-- Shift the payload octets of a refusal by the `w` octets read before. -/
def Outcome.after (w : Nat) : Outcome → Outcome
  | .frame f => .frame f
  | .refused e k => .refused e (w + k)

/-- What the reader comes to on the nine header octets `h9` and the payload
`p` the header declares. -/
def rustRead (mx : U32) (h9 p : List U8) : Outcome :=
  match fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
      (hdrOf h9).stream.val with
  | .Err e => .refused e 0
  | .Ok w =>
    if paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val then
      match padFaultN (hdrOf h9).length.val w (p.headD 0#u8).val with
      | some e => .refused e 1
      | none =>
        match beginBodyC (afterFields mx h9 w (p.headD 0#u8).val (Wire.beNat ((p.drop 1).take (w - 1)))) with
        | .error e => .refused e w
        | .ok B => (bodyOutcome B (p.drop w)).after w
    else
      match beginBodyC (afterFields mx h9 w 0 (Wire.beNat (p.take w))) with
      | .error e => .refused e w
      | .ok B => (bodyOutcome B (p.drop w)).after w

theorem shows_after (mx : U32) (r : Cfg × List U8) (pre q rest : List U8) (o : Outcome)
    (h : Shows mx r q rest o) : Shows mx r (pre ++ q) rest (o.after pre.length) := by
  cases o with
  | frame f => exact h
  | refused e k =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, by simp; omega⟩
    rw [h1, List.append_assoc]
    simp [List.drop_append]

theorem advanceC_wait (c : Cfg) (hs : c.state = .Fields) (h : c.fieldsRead ≠ c.want) :
    advanceC c = .ok c := by
  simp [advanceC, hs, h]

theorem advanceC_body (c : Cfg) (hs : c.state = .Fields) (h : c.fieldsRead = c.want) :
    advanceC c = (match beginBodyC c with | .ok c1 => .ok (tailC c1) | .error e => .error e) := by
  simp only [advanceC, hs, h, ↓reduceIte]
  rfl

/-- Facts guaranteed when `fieldsN` accepts a frame header. -/
structure FieldsNOk (mx len kind flags stream w : Nat) : Prop where
  fixedEq : w = fixedN kind flags
  lenLe : len ≤ mx
  paddedMin : paddedN kind flags = true → 1 ≤ len
  unpaddedMin : paddedN kind flags = false → w ≤ len
  lengthOk : lengthOkN kind flags len = true
  streamOk : streamOkN kind stream = true
  streamLe : stream ≤ 2147483647

theorem fieldsN_ok {mx len kind flags stream w : Nat} (h : fieldsN mx len kind flags stream = .Ok w) :
    FieldsNOk mx len kind flags stream w := by
  unfold fieldsN at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;> simp at h
  all_goals subst h
  all_goals
    refine { fixedEq := rfl, lenLe := by omega, paddedMin := fun hp => ?_,
             unpaddedMin := fun hp => ?_, lengthOk := by simpa using h3,
             streamOk := by simpa using h2, streamLe := by omega }
  all_goals simp_all
  all_goals omega

theorem fixedN_padded {kind flags : Nat} (h : paddedN kind flags = true) : 1 ≤ fixedN kind flags := by
  have hk : kind = 0 ∨ kind = 1 ∨ kind = 5 := by
    simp only [paddedN, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h; omega
  unfold fixedN; simp only [h, ↓reduceIte]; split_ifs <;> omega

theorem settings_unpadded {flags : Nat} : paddedN 4 flags = false := by simp [paddedN]

theorem fixedN_settings {flags : Nat} : fixedN 4 flags = 0 := by simp [fixedN]

theorem settings_len {flags len : Nat} (h : lengthOkN 4 flags len = true) : len % 6 = 0 := by
  unfold lengthOkN at h
  simp only [show (4 : Nat) ≠ 2 by decide, show ¬ (4 = 3 ∨ 4 = 8) by decide, ↓reduceIte] at h
  split_ifs at h <;> simp at h <;> omega

theorem hdrOf_len_lt (h9 : List U8) : (hdrOf h9).length.val < 2 ^ 32 := u32_lt _

/-- The length field of nine header octets has 24 bits. -/
theorem hdrOf_len24 (h9 : List U8) (h : h9.length = 9) : (hdrOf h9).length.val ≤ 16777215 := by
  match h9, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
    have := u8_lt a0; have := u8_lt a1; have := u8_lt a2
    simp only [hdrOf, u32_val]
    omega

theorem max_frame : 9 + 16777215 + 16777215 ≤ Usize.max := by
  have := max_big; omega

/-- From the parser once the fixed fields are read, on the rest `q` of the
payload: what `begin_body` gives, then the content and the padding. -/
theorem op_from_fields (mx : U32) (h9 : List U8) (w pl fv : Nat) (q rest : List U8)
    (hq : w + q.length = (hdrOf h9).length.val) (hlen : (hdrOf h9).length.val ≤ 16777215)
    (hk4 : (hdrOf h9).kind.val = 4 → pl = 0 ∧ (hdrOf h9).length.val % 6 = 0 ∧ w = 0) :
    Shows mx (feedC (settleC mx (advanceC (afterFields mx h9 w pl fv))) (q ++ rest)) q rest
      (match beginBodyC (afterFields mx h9 w pl fv) with
       | .error e => .refused e 0
       | .ok B => bodyOutcome B q) := by
  have := max_frame
  rw [advanceC_body _ rfl rfl]
  cases hb : beginBodyC (afterFields mx h9 w pl fv) with
  | error e =>
    simp only [settleC]
    rw [feedC_full _ _ (fullC_refusal _ e)]
    exact ⟨rfl, Nat.zero_le _⟩
  | ok B =>
    simp only [settleC]
    obtain ⟨pp, rfl, hle, -⟩ := beginBodyC_spec hb
    simp only [afterFields] at hle ⊢
    apply op_body _ rfl rfl
    · intro hk
      obtain ⟨h1, h2, h3⟩ := hk4 hk
      simp [c0, h1, h2, h3]
    · simp only; omega
    · simp only; omega

theorem beNat_small (l : List U8) (h : l.length ≤ 8) : Wire.beNat l < 2 ^ 64 := by
  have := Wire.beNat_lt l
  have h2 : (256 : Nat) ^ l.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) h
  have : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  omega

theorem after_bb (X : Except http2.Error Cfg) (q : List U8) (w : Nat) :
    Outcome.after w (match X with | .error e => Outcome.refused e 0 | .ok B => bodyOutcome B q) =
      (match X with | .error e => .refused e w | .ok B => (bodyOutcome B q).after w) := by
  cases X <;> simp [Outcome.after]

theorem padFaultN_none {len w pl : Nat} (h : padFaultN len w pl = none) : pl < len ∧ w ≤ len - pl := by
  unfold padFaultN at h
  split_ifs at h with h1 h2
  exact ⟨by omega, by omega⟩

/-- The reader on one complete frame: the nine header octets `h9`, the
payload `p` the header declares, and any octets after it. -/
theorem op_frame (mx : U32) (h9 p rest : List U8) (h9l : h9.length = 9)
    (hpl : p.length = (hdrOf h9).length.val) :
    Shows mx (feedC (c0 mx) (h9 ++ p ++ rest)) p rest (rustRead mx h9 p) := by
  have hmf := max_frame
  have hlen := hdrOf_len24 h9 h9l
  match h9, h9l with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ =>
    have hsplit : [a0, a1, a2, a3, a4, a5, a6, a7, a8] ++ p ++ rest =
        [a0, a1, a2, a3, a4, a5, a6, a7] ++ a8 :: (p ++ rest) := by simp
    rw [hsplit, feed_hdr9 mx _ rfl, hdr_last mx _ rfl a8]
    have h8 : [a0, a1, a2, a3, a4, a5, a6, a7] ++ [a8] = [a0, a1, a2, a3, a4, a5, a6, a7, a8] := rfl
    simp only [h8]
    generalize hH : [a0, a1, a2, a3, a4, a5, a6, a7, a8] = h9 at *
    unfold rustRead
    cases hf : fieldsN mx.val (hdrOf h9).length.val (hdrOf h9).kind.val (hdrOf h9).flags.val
        (hdrOf h9).stream.val with
    | Err e =>
      simp only
      rw [feedC_full _ _ (fullC_refusal _ e)]
      exact ⟨rfl, Nat.zero_le _⟩
    | Ok w =>
      simp only
      have hfok := fieldsN_ok hf
      have hw := hfok.fixedEq
      have hpad1 := hfok.paddedMin
      have hpad0 := hfok.unpaddedMin
      have hlok := hfok.lengthOk
      have hfx := fixedN_le (hdrOf h9).kind.val (hdrOf h9).flags.val
      have hmb := max_big
      by_cases pd : paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val = true
      · simp only [pd, ↓reduceIte]
        have hw1 : 1 ≤ w := hw ▸ fixedN_padded pd
        have hl1 := hpad1 pd
        have hk4' : ∀ x : Nat, (hdrOf h9).kind.val = 4 → x = 0 ∧ (hdrOf h9).length.val % 6 = 0 ∧ w = 0 := by
          intro x hk
          rw [hk] at pd
          simp [settings_unpadded] at pd
        rw [advanceC_wait _ rfl (by simp [c0]; omega)]
        simp only [settleC]
        match p, hpl with
        | [], hpl => simp at hpl; omega
        | pb :: p', hpl =>
          simp only [List.length_cons] at hpl
          rw [List.cons_append, feedC_open _ _ _ rfl,
            fields_pad _ rfl rfl rfl pd (by simp; omega) pb]
          simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero]
          cases hpf : padFaultN (hdrOf h9).length.val w pb.val with
          | some e =>
            simp only
            rw [feedC_full _ _ (fullC_refusal _ e)]
            exact ⟨by simp, by simp⟩
          | none =>
            simp only
            obtain ⟨hpb, hwp⟩ := padFaultN_none hpf
            obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            by_cases hw0 : w' = 0
            · subst hw0
              have e : ({ ({ c0 mx with hp := hp9 h9, seen := hdrOf h9, state := .Fields, read := 9, want := 0 + 1 } : Cfg) with fieldsRead := 0 + 1, read := 9 + 1, pad := pb.val } : Cfg) =
                  afterFields mx h9 (0 + 1) pb.val (Wire.beNat (p'.take 0)) := by
                simp [afterFields, c0, Wire.beNat]
              rw [e]
              have := op_from_fields mx h9 (0 + 1) pb.val (Wire.beNat (p'.take 0)) p' rest (by omega) hlen
                (hk4' pb.val)
              have := shows_after mx _ [pb] p' rest _ this
              rw [after_bb] at this
              simpa using this
            · rw [advanceC_wait _ rfl (by simp; omega)]
              simp only [settleC]
              have hsplit2 : p' ++ rest = p'.take w' ++ (p'.drop w' ++ rest) := by
                rw [← List.append_assoc, List.take_append_drop]
              rw [hsplit2]
              have hff := feed_fields ({ ({ c0 mx with hp := hp9 h9, seen := hdrOf h9, state := .Fields, read := 9, want := w' + 1 } : Cfg) with fieldsRead := 0 + 1, read := 9 + 1, pad := pb.val } : Cfg)
                rfl rfl (by simp) (p'.take w')
                (by intro h; have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; omega) (by simp; omega)
                (by simp; omega) (by simp; omega)
              rw [feedC_append _ _ _ _ hff]
              have hsm := beNat_small (p'.take w') (by simp; omega)
              have e : ({ ({ ({ c0 mx with hp := hp9 h9, seen := hdrOf h9, state := .Fields, read := 9, want := w' + 1 } : Cfg) with fieldsRead := 0 + 1, read := 9 + 1, pad := pb.val } : Cfg) with fields := ((({ ({ c0 mx with hp := hp9 h9, seen := hdrOf h9, state := .Fields, read := 9, want := w' + 1 } : Cfg) with fieldsRead := 0 + 1, read := 9 + 1, pad := pb.val } : Cfg).fields) * 256 ^ (p'.take w').length + Wire.beNat (p'.take w')) % 2 ^ 64, fieldsRead := w' + 1, read := 9 + 1 + (p'.take w').length } : Cfg) =
                  afterFields mx h9 (w' + 1) pb.val (Wire.beNat (p'.take w')) := by
                simp only [afterFields, c0, zero_mul, zero_add, Nat.mod_eq_of_lt hsm, List.length_take]
                congr 1
                omega
              rw [e]
              have := op_from_fields mx h9 (w' + 1) pb.val (Wire.beNat (p'.take w')) (p'.drop w') rest
                (by simp; omega) hlen (hk4' pb.val)
              have := shows_after mx _ (pb :: p'.take w') (p'.drop w') rest _ this
              have hlw : (pb :: p'.take w').length = w' + 1 := by simp; omega
              rw [hlw, after_bb] at this
              have hpp : pb :: p'.take w' ++ p'.drop w' = pb :: p' := by
                simp [List.take_append_drop]
              rw [hpp] at this
              exact this
      · have pd' : paddedN (hdrOf h9).kind.val (hdrOf h9).flags.val = false := by simpa using pd
        simp only [pd', Bool.false_eq_true, ↓reduceIte]
        have hwl := hpad0 pd'
        have hk4' : (hdrOf h9).kind.val = 4 → 0 = 0 ∧ (hdrOf h9).length.val % 6 = 0 ∧ w = 0 := by
          intro hk
          rw [hk] at hlok hw
          exact ⟨rfl, settings_len hlok, by rw [hw, fixedN_settings]⟩
        by_cases hw0 : w = 0
        · subst hw0
          have e : ({ c0 mx with hp := hp9 h9, seen := hdrOf h9, state := .Fields, read := 9, want := 0 } : Cfg) =
              afterFields mx h9 0 0 (Wire.beNat (p.take 0)) := by
            simp [afterFields, c0, Wire.beNat]
          rw [e]
          have := op_from_fields mx h9 0 0 (Wire.beNat (p.take 0)) p rest (by omega) hlen hk4'
          have := shows_after mx _ [] p rest _ this
          rw [after_bb] at this
          simpa using this
        · rw [advanceC_wait _ rfl (by simp [c0]; omega)]
          simp only [settleC]
          have hsplit2 : p ++ rest = p.take w ++ (p.drop w ++ rest) := by
            rw [← List.append_assoc, List.take_append_drop]
          rw [hsplit2]
          have hff := feed_fields ({ c0 mx with hp := hp9 h9, seen := hdrOf h9, state := .Fields, read := 9, want := w } : Cfg)
            rfl rfl (by simp [pd']) (p.take w)
            (by intro h; have := congrArg List.length h; rw [List.length_take, List.length_nil] at this; omega) (by simp [c0]; omega)
            (by simp; omega) (by simp; omega)
          rw [feedC_append _ _ _ _ hff]
          have hsm := beNat_small (p.take w) (by simp; omega)
          have e : ({ ({ c0 mx with hp := hp9 h9, seen := hdrOf h9, state := .Fields, read := 9, want := w } : Cfg) with fields := ((({ c0 mx with hp := hp9 h9, seen := hdrOf h9, state := .Fields, read := 9, want := w } : Cfg).fields) * 256 ^ (p.take w).length + Wire.beNat (p.take w)) % 2 ^ 64, fieldsRead := w, read := 9 + (p.take w).length } : Cfg) =
              afterFields mx h9 w 0 (Wire.beNat (p.take w)) := by
            simp only [afterFields, c0, zero_mul, zero_add, Nat.mod_eq_of_lt hsm, List.length_take]
            congr 1
            omega
          rw [e]
          have := op_from_fields mx h9 w 0 (Wire.beNat (p.take w)) (p.drop w) rest
            (by simp; omega) hlen hk4'
          have := shows_after mx _ (p.take w) (p.drop w) rest _ this
          have hlw : (p.take w).length = w := by simp; omega
          rw [hlw, List.take_append_drop, after_bb] at this
          exact this

end ProtoHttp2
