import QuicPacketRules

/-!
# QUIC frames on the wire: one meaning, and an encoding for every frame

Properties of the frame encoding of RFC 9000 sections 12.4, 16 and 19 as
`QuicProtoSpec` states it (`BodyEnc`, `FrameWire`, `FrameEnc`, `FramesEnc`,
`PrefixParse`):

* One meaning. Bytes that start with a frame start with exactly one frame:
  its type, its fields and its length are fixed by the bytes, whatever
  follows (`frame_front`). A payload has one reading as a frame sequence,
  both as a sender writes it (`frames_unique`) and as a receiver reads it
  (`parse_unique`), and the two readings agree (`frames_parse`).
* An encoding for every frame. A frame has an encoding exactly when its
  fields fit the field formats of section 19 (`FieldsOk`):
  `frame_enc_exists` writes one, `frame_wire_fields` shows that nothing
  outside those formats is read as a frame.
-/

namespace QuicSpec.WireProofs

open QuicSpec

/-! ## Runs of varints -/

theorem varints_front {vs ws : List Nat} {b b' r r' : Bytes} (h : VarintsEnc vs b)
    (h' : VarintsEnc ws b') (len : vs.length = ws.length) (same : b ++ r = b' ++ r') :
    vs = ws ∧ b = b' ∧ r = r' := by
  induction h generalizing ws b' r r' with
  | nil =>
    cases h' with
    | nil => exact ⟨rfl, rfl, by simpa using same⟩
    | cons => simp at len
  | @cons v vs bv bvs hv _ ih =>
    cases h' with
    | nil => simp at len
    | @cons w ws bw bws hw hws =>
      simp only [List.append_assoc] at same
      obtain ⟨vw, bvw, rest⟩ := varint_front hv hw same
      obtain ⟨l, b, r⟩ := ih hws (by simpa using len) rest
      subst vw bvw l b r
      exact ⟨rfl, rfl, rfl⟩

theorem varints_append {xs ys : List Nat} {b : Bytes} (h : VarintsEnc (xs ++ ys) b) :
    ∃ b₁ b₂, b = b₁ ++ b₂ ∧ VarintsEnc xs b₁ ∧ VarintsEnc ys b₂ := by
  induction xs generalizing b with
  | nil => exact ⟨[], b, rfl, .nil, h⟩
  | cons x xs ih =>
    cases h with
    | @cons _ _ bx brest hx hrest =>
      obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := ih hrest
      exact ⟨bx ++ b₁, b₂, by simp, .cons hx h₁, h₂⟩

theorem varints_bound {vs : List Nat} {b : Bytes} (h : VarintsEnc vs b) :
    ∀ v ∈ vs, v ≤ varintMax := by
  induction h with
  | nil => simp
  | cons hv _ ih =>
    intro v mem
    rcases List.mem_cons.mp mem with rfl | mem
    · have := Wire.Varint.encodes_bound hv
      simp only [varintMax, Wire.Varint.max]
      omega
    · exact ih v mem

/-- The shortest encoding of each value, one after another. -/
def writeAll (vs : List Nat) : Bytes := vs.flatMap fun v => (Wire.Varint.write v : Bytes)

theorem write_enc {v : Nat} (h : v ≤ varintMax) : VarintEnc v (Wire.Varint.write v : Bytes) := by
  apply Wire.Varint.write_encodes
  simp only [varintMax, Wire.Varint.max] at h
  omega

theorem writeAll_enc {vs : List Nat} (h : ∀ v ∈ vs, v ≤ varintMax) : VarintsEnc vs (writeAll vs) := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih =>
    simp only [writeAll, List.flatMap_cons]
    exact .cons (write_enc (h v (by simp))) (ih fun w m => h w (by simp [m]))

/-- The ACK Range pairs, flattened as the frame carries them. -/
theorem ranges_inj : ∀ {rs qs : List AckRange},
    rs.flatMap (fun r => [r.gap, r.len]) = qs.flatMap (fun r => [r.gap, r.len]) → rs = qs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | ⟨g, l⟩ :: rs, ⟨g', l'⟩ :: qs, h => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl, rest⟩ := h
    rw [ranges_inj rest]

/-! ## The Frame Type fixes the kind of frame -/

/-- Which of the frames of section 19 a frame is. -/
def frameKind : Frame → Nat
  | .padding => 0 | .ping => 1 | .ack .. => 2 | .resetStream .. => 3
  | .stopSending .. => 4 | .crypto .. => 5 | .newToken .. => 6 | .stream .. => 7
  | .maxData .. => 8 | .maxStreamData .. => 9 | .maxStreams .. => 10
  | .dataBlocked .. => 11 | .streamDataBlocked .. => 12 | .streamsBlocked .. => 13
  | .newConnectionId .. => 14 | .retireConnectionId .. => 15 | .pathChallenge .. => 16
  | .pathResponse .. => 17 | .connectionCloseQuic .. => 18 | .connectionCloseApp .. => 19
  | .handshakeDone => 20

/-- RFC 9000 12.4, Table 3: the frame a Frame Type value names. -/
def kindOfType (t : Nat) : Nat :=
  if t ≤ 1 then t else if t ≤ 3 then 2 else if t ≤ 7 then t - 1
  else if t ≤ 15 then 7 else if t ≤ 0x11 then t - 8 else if t ≤ 0x13 then 10
  else if t ≤ 0x15 then t - 9 else if t ≤ 0x17 then 13 else t - 10

theorem body_kind {a : Prop} {f : Frame} {t : Nat} {b : Bytes} (h : BodyEnc a f t b) :
    frameKind f = kindOfType t := by
  cases f with
  | ack _ _ _ _ ecn =>
    obtain ⟨rfl, -⟩ := h
    cases ecn <;> rfl
  | stream _ _ _ fin =>
    obtain ⟨o, l, rfl, -⟩ := h
    cases o <;> cases l <;> cases fin <;> rfl
  | maxStreams d _ =>
    obtain ⟨rfl, -⟩ := h
    cases d <;> rfl
  | streamsBlocked d _ =>
    obtain ⟨rfl, -⟩ := h
    cases d <;> rfl
  | pathChallenge | pathResponse =>
    obtain ⟨rfl, -⟩ := h
    rfl
  | _ =>
    obtain ⟨rfl, -⟩ := h
    rfl

/-! ## One meaning -/

/-- The header-then-data shape of CRYPTO, NEW_TOKEN and the closes: a run of
varints whose last value is the data length, then the data. -/
theorem varints_data {vs ws : List Nat} {h h' data data' r r' : Bytes}
    (hv : VarintsEnc (vs ++ [data.length]) h) (hv' : VarintsEnc (ws ++ [data'.length]) h')
    (len : vs.length = ws.length) (same : h ++ data ++ r = h' ++ data' ++ r') :
    vs = ws ∧ h = h' ∧ data = data' ∧ r = r' := by
  simp only [List.append_assoc] at same
  obtain ⟨l, hh, rest⟩ := varints_front hv hv' (by simp [len]) same
  obtain ⟨lv, ld⟩ := List.append_inj l len
  have ld' : data.length = data'.length := by simpa using ld
  obtain ⟨dd, rr⟩ := List.append_inj rest ld'
  exact ⟨lv, hh, dd, rr⟩

/-- RFC 9000 19: the fields after a Frame Type are read one way. Two frames
of the same type at the front of the same bytes are the same frame with the
same encoding, and what follows is the same. `r` is what follows the frame
in the packet payload (a STREAM frame without a Length field runs to its
end, 19.8). -/
theorem body_front {f f' : Frame} {t : Nat} {body body' r r' : Bytes}
    (h : BodyEnc (r = []) f t body) (h' : BodyEnc (r' = []) f' t body')
    (same : body ++ r = body' ++ r') : f = f' ∧ body = body' ∧ r = r' := by
  have k : frameKind f = frameKind f' := (body_kind h).trans (body_kind h').symm
  cases f <;> cases f' <;> simp only [frameKind] at k <;> simp only [BodyEnc] at h h'
  case padding.padding | ping.ping | handshakeDone.handshakeDone =>
    obtain ⟨-, rfl⟩ := h
    obtain ⟨-, rfl⟩ := h'
    exact ⟨rfl, rfl, by simpa using same⟩
  case ack.ack l d first ranges ecn l' d' first' ranges' ecn' =>
    obtain ⟨ht, hv⟩ := h
    obtain ⟨ht', hv'⟩ := h'
    have ecnSome : ecn.isSome = ecn'.isSome := by
      cases ecn <;> cases ecn' <;> simp_all
    obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := varints_append (xs := [l, d, ranges.length, first]) (by
      simpa only [List.append_assoc] using hv)
    obtain ⟨b₁', b₂', rfl, h₁', h₂'⟩ := varints_append (xs := [l', d', ranges'.length, first']) (by
      simpa only [List.append_assoc] using hv')
    simp only [List.append_assoc] at same
    obtain ⟨heads, rfl, rest⟩ := varints_front h₁ h₁' rfl same
    simp only [List.cons.injEq] at heads
    obtain ⟨rfl, rfl, rlen, rfl, -⟩ := heads
    obtain ⟨c₁, c₂, rfl, hc₁, hc₂⟩ := varints_append h₂
    obtain ⟨c₁', c₂', rfl, hc₁', hc₂'⟩ := varints_append h₂'
    simp only [List.append_assoc] at rest
    obtain ⟨rangesEq, rfl, rest2⟩ := varints_front hc₁ hc₁' (by simp [rlen]) rest
    have := ranges_inj rangesEq
    subst this
    cases ecn <;> cases ecn' <;> simp at ecnSome
    · cases hc₂
      cases hc₂'
      exact ⟨rfl, rfl, by simpa using rest2⟩
    · obtain ⟨ecnEq, rfl, rfl⟩ := varints_front hc₂ hc₂' rfl rest2
      simp only [List.cons.injEq] at ecnEq
      obtain ⟨e0, e1, ece, -⟩ := ecnEq
      rename_i e e'
      cases e
      cases e'
      simp only at e0 e1 ece
      subst e0 e1 ece
      exact ⟨rfl, rfl, rfl⟩
  case resetStream.resetStream =>
    obtain ⟨-, hv⟩ := h
    obtain ⟨-, hv'⟩ := h'
    obtain ⟨eq, rfl, rfl⟩ := varints_front hv hv' rfl same
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl, rfl, rfl, -⟩ := eq
    exact ⟨rfl, rfl, rfl⟩
  case stopSending.stopSending | maxStreamData.maxStreamData
      | streamDataBlocked.streamDataBlocked =>
    obtain ⟨-, hv⟩ := h
    obtain ⟨-, hv'⟩ := h'
    obtain ⟨eq, rfl, rfl⟩ := varints_front hv hv' rfl same
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl, rfl, -⟩ := eq
    exact ⟨rfl, rfl, rfl⟩
  case maxData.maxData | dataBlocked.dataBlocked | retireConnectionId.retireConnectionId =>
    obtain ⟨-, hv⟩ := h
    obtain ⟨-, hv'⟩ := h'
    obtain ⟨eq, rfl, rfl⟩ := varints_front hv hv' rfl same
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    exact ⟨rfl, rfl, rfl⟩
  case maxStreams.maxStreams d n d' n' | streamsBlocked.streamsBlocked d n d' n' =>
    obtain ⟨ht, hv⟩ := h
    obtain ⟨ht', hv'⟩ := h'
    have dd : d = d' := by
      rw [ht] at ht'
      cases d <;> cases d' <;> simp_all
    subst dd
    obtain ⟨eq, rfl, rfl⟩ := varints_front hv hv' rfl same
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    exact ⟨rfl, rfl, rfl⟩
  case crypto.crypto off data off' data' =>
    obtain ⟨-, hh, hv, rfl⟩ := h
    obtain ⟨-, hh', hv', rfl⟩ := h'
    obtain ⟨eq, rfl, rfl, rfl⟩ := varints_data (vs := [off]) (ws := [off']) hv hv' rfl same
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    exact ⟨rfl, rfl, rfl⟩
  case newToken.newToken tok tok' =>
    obtain ⟨-, hh, hv, rfl⟩ := h
    obtain ⟨-, hh', hv', rfl⟩ := h'
    obtain ⟨-, rfl, rfl, rfl⟩ := varints_data (vs := []) (ws := []) hv hv' rfl same
    exact ⟨rfl, rfl, rfl⟩
  case connectionCloseQuic.connectionCloseQuic e ft reason e' ft' reason' =>
    obtain ⟨-, hh, hv, rfl⟩ := h
    obtain ⟨-, hh', hv', rfl⟩ := h'
    obtain ⟨eq, rfl, rfl, rfl⟩ := varints_data (vs := [e, ft]) (ws := [e', ft']) hv hv' rfl same
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl, rfl, -⟩ := eq
    exact ⟨rfl, rfl, rfl⟩
  case connectionCloseApp.connectionCloseApp e reason e' reason' =>
    obtain ⟨-, hh, hv, rfl⟩ := h
    obtain ⟨-, hh', hv', rfl⟩ := h'
    obtain ⟨eq, rfl, rfl, rfl⟩ := varints_data (vs := [e]) (ws := [e']) hv hv' rfl same
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl, -⟩ := eq
    exact ⟨rfl, rfl, rfl⟩
  case pathChallenge.pathChallenge d d' | pathResponse.pathResponse d d' =>
    obtain ⟨-, l, rfl⟩ := h
    obtain ⟨-, l', rfl⟩ := h'
    obtain ⟨rfl, rfl⟩ := List.append_inj same (l.trans l'.symm)
    exact ⟨rfl, rfl, rfl⟩
  case newConnectionId.newConnectionId seq rpt cid tok seq' rpt' cid' tok' =>
    obtain ⟨-, c1, c20, t16, hh, hv, rfl⟩ := h
    obtain ⟨-, c1', c20', t16', hh', hv', rfl⟩ := h'
    simp only [List.append_assoc] at same
    obtain ⟨eq, rfl, r1⟩ := varints_front hv hv' rfl same
    simp only [List.cons.injEq] at eq
    obtain ⟨rfl, rfl, -⟩ := eq
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at r1
    obtain ⟨lenByte, r2⟩ := r1
    have cl : cid.length = cid'.length := by
      have := congrArg UInt8.toNat lenByte
      simp only [UInt8.toNat_ofNat', Nat.reducePow] at this
      omega
    obtain ⟨cc, r3⟩ := List.append_inj r2 cl
    obtain ⟨tt, rr⟩ := List.append_inj r3 (t16.trans t16'.symm)
    subst cc tt rr
    exact ⟨rfl, rfl, rfl⟩
  case stream.stream s off data fin s' off' data' fin' =>
    obtain ⟨o, l, ht, ho, hl, hh, hv, rfl⟩ := h
    obtain ⟨o', l', ht', ho', hl', hh', hv', rfl⟩ := h'
    have bits : o = o' ∧ l = l' ∧ fin = fin' := by
      rw [ht] at ht'
      cases o <;> cases o' <;> cases l <;> cases l' <;> cases fin <;> cases fin' <;>
        simp at ht' <;> simp
    obtain ⟨rfl, rfl, rfl⟩ := bits
    cases l with
    | true =>
      have hv2 : VarintsEnc (([s] ++ if o = true then [off] else []) ++ [data.length]) hh := by
        simpa using hv
      have hv2' : VarintsEnc (([s'] ++ if o = true then [off'] else []) ++ [data'.length]) hh' := by
        simpa using hv'
      obtain ⟨eq, rfl, rfl, rfl⟩ := varints_data hv2 hv2' (by cases o <;> rfl) same
      cases o with
      | true =>
        simp only [List.singleton_append, ↓reduceIte, List.cons.injEq] at eq
        obtain ⟨rfl, rfl, -⟩ := eq
        exact ⟨rfl, rfl, rfl⟩
      | false =>
        simp only [List.singleton_append, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at eq
        obtain ⟨rfl, -⟩ := eq
        rw [ho rfl, ho' rfl]
        exact ⟨rfl, rfl, rfl⟩
    | false =>
      have r0 : r = [] := hl rfl
      have r0' : r' = [] := hl' rfl
      subst r0 r0'
      simp only [List.append_nil] at same
      have hv2 : VarintsEnc ([s] ++ if o = true then [off] else []) hh := by simpa using hv
      have hv2' : VarintsEnc ([s'] ++ if o = true then [off'] else []) hh' := by simpa using hv'
      obtain ⟨eq, rfl, rfl⟩ := varints_front hv2 hv2' (by cases o <;> rfl) same
      cases o with
      | true =>
        simp only [List.singleton_append, ↓reduceIte, List.cons.injEq] at eq
        obtain ⟨rfl, rfl, -⟩ := eq
        exact ⟨rfl, rfl, rfl⟩
      | false =>
        simp only [List.singleton_append, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at eq
        obtain ⟨rfl, -⟩ := eq
        rw [ho rfl, ho' rfl]
        exact ⟨rfl, rfl, rfl⟩
  all_goals omega

/-- RFC 9000 12.4 and 19: bytes that start with a frame start with one frame.
Two readings of a frame at the front of the same bytes have the same frame,
the same Frame Type encoding (so the same minimality) and the same length,
and leave the same bytes after it. -/
theorem frame_front {f f' : Frame} {m m' : Bool} {enc enc' r r' : Bytes}
    (h : FrameWire (r = []) f m enc) (h' : FrameWire (r' = []) f' m' enc')
    (same : enc ++ r = enc' ++ r') : f = f' ∧ m = m' ∧ enc = enc' ∧ r = r' := by
  obtain ⟨t, tb, body, rfl, ht, hm, hb⟩ := h
  obtain ⟨t', tb', body', rfl, ht', hm', hb'⟩ := h'
  simp only [List.append_assoc] at same
  obtain ⟨rfl, rfl, rest⟩ := varint_front ht ht' same
  obtain ⟨rfl, rfl, rfl⟩ := body_front hb hb' rest
  refine ⟨rfl, ?_, rfl, rfl⟩
  cases m <;> cases m' <;> simp_all

/-- A frame is never empty: its Frame Type takes at least one byte. -/
theorem frame_nonempty {a : Prop} {f : Frame} {m : Bool} {enc : Bytes} (h : FrameWire a f m enc) :
    0 < enc.length := by
  obtain ⟨t, tb, body, rfl, ht, -, -⟩ := h
  have := varint_nonempty ht
  simp only [List.length_append]
  omega

theorem frames_inv {gs : List Frame} {bs : Bytes} (h : FramesEnc gs bs) :
    (gs = [] ∧ bs = []) ∨ ∃ g gs' enc rest, gs = g :: gs' ∧ bs = enc ++ rest ∧
      FrameEnc (gs' = []) g enc ∧ FramesEnc gs' rest := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons hf hr => exact .inr ⟨_, _, _, _, rfl, rfl, hf, hr⟩

theorem frames_empty {fs : List Frame} {bs : Bytes} (h : FramesEnc fs bs) : fs = [] ↔ bs = [] := by
  rcases frames_inv h with ⟨rfl, rfl⟩ | ⟨g, gs, enc, rest, rfl, rfl, hf, -⟩
  · simp
  · have := frame_nonempty hf
    constructor
    · intro e; cases e
    · intro e
      have := congrArg List.length e
      simp only [List.length_append, List.length_nil] at this
      omega

/-- RFC 9000 12.4: a payload as a sender writes it (`FramesEnc`) has one
meaning: the frame sequence is fixed by the bytes. -/
theorem frames_unique {fs gs : List Frame} {bs : Bytes} (h : FramesEnc fs bs)
    (h' : FramesEnc gs bs) : fs = gs := by
  induction h generalizing gs with
  | nil =>
    rcases frames_inv h' with ⟨rfl, -⟩ | ⟨g, gs', enc, rest, -, e, hf, -⟩
    · rfl
    · have := frame_nonempty hf
      have := congrArg List.length e
      simp only [List.length_append, List.length_nil] at this
      omega
  | @cons f fs enc rest hf hfs ih =>
    rcases frames_inv h' with ⟨-, e⟩ | ⟨g, gs', enc', rest', rfl, e, hg, hgs⟩
    · have := frame_nonempty hf
      have := congrArg List.length e
      simp only [List.length_append, List.length_nil] at this
      omega
    · have a₁ : (fs = []) = (rest = []) := propext (frames_empty hfs)
      have a₂ : (gs' = []) = (rest' = []) := propext (frames_empty hgs)
      rw [a₁] at hf
      rw [a₂] at hg
      obtain ⟨rfl, -, -, rr⟩ := frame_front hf hg e
      subst rr
      rw [ih hgs]

theorem prefix_inv {bs rest : Bytes} {items : List (Frame × Bool)} (h : PrefixParse bs items rest) :
    (items = [] ∧ bs = rest) ∨ ∃ f m enc r items', items = (f, m) :: items' ∧ bs = enc ++ r ∧
      FrameWire (r = []) f m enc ∧ PrefixParse r items' rest := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | step hf hr => exact .inr ⟨_, _, _, _, _, rfl, rfl, hf, hr⟩

theorem parse_unique_to {bs rest : Bytes} {items items' : List (Frame × Bool)}
    (h : PrefixParse bs items rest) (h' : PrefixParse bs items' rest) (end_ : rest = []) :
    items = items' := by
  induction h generalizing items' with
  | here =>
    subst end_
    rcases prefix_inv h' with ⟨rfl, -⟩ | ⟨f, m, enc, r, items', -, e, hf, -⟩
    · rfl
    · have := frame_nonempty hf
      have := congrArg List.length e
      simp only [List.length_append, List.length_nil] at this
      omega
  | @step f m enc r items rest hf hr ih =>
    subst end_
    rcases prefix_inv h' with ⟨-, e⟩ | ⟨f', m', enc', r', items'', rfl, e, hf', hr'⟩
    · have := frame_nonempty hf
      have := congrArg List.length e
      simp only [List.length_append, List.length_nil] at this
      omega
    · obtain ⟨rfl, rfl, -, rr⟩ := frame_front hf hf' e
      subst rr
      rw [ih hr' rfl]

/-- RFC 9000 12.4: a payload as a receiver reads it to its end has one
reading. -/
theorem parse_unique {bs : Bytes} {items items' : List (Frame × Bool)}
    (h : PrefixParse bs items []) (h' : PrefixParse bs items' []) : items = items' :=
  parse_unique_to h h' rfl


/-- RFC 9000 12.4: what a sender writes, a receiver reads to its end as the
same frames, each with its Frame Type in the shortest encoding. -/
theorem frames_parse {fs : List Frame} {bs : Bytes} (h : FramesEnc fs bs) :
    PrefixParse bs (fs.map fun f => (f, true)) [] := by
  induction h with
  | nil => exact .here
  | @cons f fs enc rest hf hfs ih =>
    have a : (fs = []) = (rest = []) := propext (frames_empty hfs)
    rw [a] at hf
    exact .step hf ih

/-! ## An encoding for every frame -/

/- RFC 9000 §16, verbatim:

   QUIC packets and frames commonly use a variable-length encoding for
   non-negative integer values.  This encoding ensures that smaller
   integer values need fewer bytes to encode.

   The QUIC variable-length integer encoding reserves the two most
   significant bits of the first byte to encode the base-2 logarithm of
   the integer encoding length in bytes.  The integer value is encoded
   on the remaining bits, in network byte order.

   This means that integers are encoded on 1, 2, 4, or 8 bytes and can
   encode 6-, 14-, 30-, or 62-bit values, respectively.
-/
/- RFC 9000 §19.15, verbatim:

   Length:  An 8-bit unsigned integer containing the length of the
      connection ID.  Values less than 1 and greater than 20 are invalid
      and MUST be treated as a connection error of type
      FRAME_ENCODING_ERROR.

   Connection ID:  A connection ID of the specified length.

   Stateless Reset Token:  A 128-bit value that will be used for a
      stateless reset when the associated connection ID is used; see
      Section 10.3.
-/
/- RFC 9000 §19.17, verbatim:

   Data:  This 8-byte field contains arbitrary data.
-/
/-- The field formats of RFC 9000 section 19: every field marked (i) is a
variable-length integer, so at most 2^62-1 (section 16), lengths included
(the Length of CRYPTO, NEW_TOKEN, STREAM and the Reason Phrase Length of
CONNECTION_CLOSE, and the ACK Range Count); a NEW_CONNECTION_ID carries 1
to 20 bytes of connection ID and a 128-bit token (19.15); PATH_CHALLENGE and
PATH_RESPONSE carry 8 bytes (19.17, 19.18). -/
def FieldsOk : Frame → Prop
  | .padding | .ping | .handshakeDone => True
  | .ack l d first ranges ecn =>
      l ≤ varintMax ∧ d ≤ varintMax ∧ first ≤ varintMax ∧ ranges.length ≤ varintMax ∧
      (∀ r ∈ ranges, r.gap ≤ varintMax ∧ r.len ≤ varintMax) ∧
      (∀ e, ecn = some e → e.ect0 ≤ varintMax ∧ e.ect1 ≤ varintMax ∧ e.ce ≤ varintMax)
  | .resetStream s e fs => s ≤ varintMax ∧ e ≤ varintMax ∧ fs ≤ varintMax
  | .stopSending s e => s ≤ varintMax ∧ e ≤ varintMax
  | .crypto off data => off ≤ varintMax ∧ data.length ≤ varintMax
  | .newToken tok => tok.length ≤ varintMax
  | .stream s off data _ => s ≤ varintMax ∧ off ≤ varintMax ∧ data.length ≤ varintMax
  | .maxData n | .dataBlocked n | .retireConnectionId n => n ≤ varintMax
  | .maxStreams _ n | .streamsBlocked _ n => n ≤ varintMax
  | .maxStreamData s n | .streamDataBlocked s n => s ≤ varintMax ∧ n ≤ varintMax
  | .newConnectionId seq rpt cid tok =>
      seq ≤ varintMax ∧ rpt ≤ varintMax ∧ 1 ≤ cid.length ∧ cid.length ≤ 20 ∧ tok.length = 16
  | .pathChallenge d | .pathResponse d => d.length = 8
  | .connectionCloseQuic e ft reason => e ≤ varintMax ∧ ft ≤ varintMax ∧ reason.length ≤ varintMax
  | .connectionCloseApp e reason => e ≤ varintMax ∧ reason.length ≤ varintMax

/-- The type a sender writes for a frame: the STREAM frame with the OFF and
LEN bits set (19.8), which needs nothing after it. -/
def typeValue : Frame → Nat
  | .padding => 0x00 | .ping => 0x01
  | .ack _ _ _ _ ecn => if ecn.isSome then 0x03 else 0x02
  | .resetStream .. => 0x04 | .stopSending .. => 0x05 | .crypto .. => 0x06
  | .newToken .. => 0x07 | .stream _ _ _ fin => 0x0e + fin.toNat
  | .maxData .. => 0x10 | .maxStreamData .. => 0x11
  | .maxStreams d _ => if d = .bidi then 0x12 else 0x13
  | .dataBlocked .. => 0x14 | .streamDataBlocked .. => 0x15
  | .streamsBlocked d _ => if d = .bidi then 0x16 else 0x17
  | .newConnectionId .. => 0x18 | .retireConnectionId .. => 0x19
  | .pathChallenge .. => 0x1a | .pathResponse .. => 0x1b
  | .connectionCloseQuic .. => 0x1c | .connectionCloseApp .. => 0x1d
  | .handshakeDone => 0x1e

/-- The fields a sender writes after the type, each varint in its shortest
encoding. -/
def bodyBytes : Frame → Bytes
  | .padding | .ping | .handshakeDone => []
  | .ack l d first ranges ecn =>
      writeAll ([l, d, ranges.length, first] ++ (ranges.flatMap fun r => [r.gap, r.len]) ++
        (match ecn with
          | some e => [e.ect0, e.ect1, e.ce]
          | none => []))
  | .resetStream s e fs => writeAll [s, e, fs]
  | .stopSending s e => writeAll [s, e]
  | .crypto off data => writeAll [off, data.length] ++ data
  | .newToken tok => writeAll [tok.length] ++ tok
  | .stream s off data _ => writeAll [s, off, data.length] ++ data
  | .maxData n | .dataBlocked n | .retireConnectionId n => writeAll [n]
  | .maxStreams _ n | .streamsBlocked _ n => writeAll [n]
  | .maxStreamData s n | .streamDataBlocked s n => writeAll [s, n]
  | .newConnectionId seq rpt cid tok =>
      writeAll [seq, rpt] ++ [UInt8.ofNat cid.length] ++ cid ++ tok
  | .pathChallenge d | .pathResponse d => d
  | .connectionCloseQuic e ft reason => writeAll [e, ft, reason.length] ++ reason
  | .connectionCloseApp e reason => writeAll [e, reason.length] ++ reason

/-- The bytes a sender writes for a frame. -/
def frameBytes (f : Frame) : Bytes := (Wire.Varint.write (typeValue f) : Bytes) ++ bodyBytes f

theorem body_bytes {a : Prop} {f : Frame} (ok : FieldsOk f) : BodyEnc a f (typeValue f) (bodyBytes f) := by
  cases f with
  | padding | ping | handshakeDone => exact ⟨rfl, rfl⟩
  | ack l d first ranges ecn =>
    obtain ⟨hl, hd, hf, hn, hr, he⟩ := ok
    refine ⟨rfl, writeAll_enc ?_⟩
    intro v mem
    rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_append.mp mem with mem | mem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl <;> assumption
      · obtain ⟨r, mr, mv⟩ := List.mem_flatMap.mp mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mv
        rcases mv with rfl | rfl
        · exact (hr r mr).1
        · exact (hr r mr).2
    · cases ecn with
      | none => simp at mem
      | some e =>
        obtain ⟨h0, h1, hc⟩ := he e rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> assumption
  | resetStream s e fs =>
    obtain ⟨h1, h2, h3⟩ := ok
    exact ⟨rfl, writeAll_enc (by simp [*])⟩
  | stopSending s e =>
    obtain ⟨h1, h2⟩ := ok
    exact ⟨rfl, writeAll_enc (by simp [*])⟩
  | crypto off data =>
    obtain ⟨h1, h2⟩ := ok
    exact ⟨rfl, _, writeAll_enc (by simp [*]), rfl⟩
  | newToken tok => exact ⟨rfl, _, writeAll_enc (by simpa [FieldsOk] using ok), rfl⟩
  | stream s off data fin =>
    obtain ⟨h1, h2, h3⟩ := ok
    refine ⟨true, true, by simp [typeValue], by simp, by simp, _, ?_, rfl⟩
    simpa using writeAll_enc (vs := [s, off, data.length]) (by simp [*])
  | maxData n | dataBlocked n | retireConnectionId n =>
    exact ⟨rfl, writeAll_enc (by simpa [FieldsOk] using ok)⟩
  | maxStreams d n | streamsBlocked d n =>
    exact ⟨rfl, writeAll_enc (by simpa [FieldsOk] using ok)⟩
  | maxStreamData s n | streamDataBlocked s n =>
    obtain ⟨h1, h2⟩ := ok
    exact ⟨rfl, writeAll_enc (by simp [*])⟩
  | newConnectionId seq rpt cid tok =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ok
    exact ⟨rfl, h3, h4, h5, _, writeAll_enc (by simp [*]), rfl⟩
  | pathChallenge d | pathResponse d => exact ⟨rfl, ok, rfl⟩
  | connectionCloseQuic e ft reason =>
    obtain ⟨h1, h2, h3⟩ := ok
    exact ⟨rfl, _, writeAll_enc (by simp [*]), rfl⟩
  | connectionCloseApp e reason =>
    obtain ⟨h1, h2⟩ := ok
    exact ⟨rfl, _, writeAll_enc (by simp [*]), rfl⟩

theorem typeValue_small (f : Frame) : typeValue f < 64 := by
  cases f <;> simp only [typeValue] <;> (try split) <;> (try cases ‹Bool›) <;> decide

/-- RFC 9000 12.4 and 19: every frame whose fields fit the formats of
section 19 has an encoding as a sender must write it (Frame Type in the
shortest encoding, 12.4), wherever it stands in the packet. -/
theorem frame_enc_exists {f : Frame} (ok : FieldsOk f) (a : Prop) : FrameEnc a f (frameBytes f) := by
  refine ⟨typeValue f, _, _, rfl, write_enc ?_, ?_, body_bytes ok⟩
  · have := typeValue_small f
    simp only [varintMax, Wire.Varint.max]
    omega
  · simp [Wire.Varint.write_minWidth]

/-- RFC 9000 12.4: every non-empty sequence of such frames is a payload a
sender can write. -/
theorem frames_enc_exists {fs : List Frame} (ok : ∀ f ∈ fs, FieldsOk f) :
    FramesEnc fs (fs.flatMap frameBytes) := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    simp only [List.flatMap_cons]
    exact .cons (frame_enc_exists (ok f (by simp)) _) (ih fun g m => ok g (by simp [m]))

/-- A STREAM frame whose data is longer than a varint can count: it has no
Length field, so it is the last frame of its packet (19.8). -/
def LongLastStream (atEnd : Prop) : Frame → Prop
  | .stream s off data _ => s ≤ varintMax ∧ off ≤ varintMax ∧ varintMax < data.length ∧ atEnd
  | _ => False

/-- RFC 9000 19: nothing outside the field formats of section 19 reads as a
frame: every frame a receiver reads has fields that fit them, except a last
STREAM frame without a Length field, whose data the encoding does not bound.
19.8 bounds it: "The largest offset delivered on a stream -- the sum of the
offset and data length -- cannot exceed 2^62-1"; a receiver MUST close on it
(`FrameViolation.streamTooFarFE`, `long_stream_violates`). With
`frame_enc_exists`, a frame has an encoding exactly when `FieldsOk` holds or
it is such a last STREAM frame. -/
theorem frame_wire_fields {a : Prop} {f : Frame} {m : Bool} {bs : Bytes}
    (h : FrameWire a f m bs) : FieldsOk f ∨ LongLastStream a f := by
  obtain ⟨t, tb, body, -, -, -, hb⟩ := h
  have lenOk : ∀ {vs : List Nat} {b : Bytes} (n : Nat), VarintsEnc vs b → n ∈ vs → n ≤ varintMax :=
    fun n hv m => varints_bound hv n m
  cases f with
  | stream s off data fin =>
    obtain ⟨o, l, -, ho, hl, h, hv, -⟩ := hb
    have hs := lenOk s hv (by simp)
    have hoff : off ≤ varintMax := by
      cases o with
      | true => exact lenOk off hv (by simp)
      | false => rw [ho rfl]; simp [varintMax, Wire.Varint.max]
    cases l with
    | true => exact .inl ⟨hs, hoff, lenOk _ hv (by simp)⟩
    | false =>
      by_cases big : varintMax < data.length
      · exact .inr ⟨hs, hoff, big, hl rfl⟩
      · exact .inl ⟨hs, hoff, by omega⟩
  | padding | ping | handshakeDone => exact .inl trivial
  | ack l d first ranges ecn =>
    obtain ⟨-, hv⟩ := hb
    have b := varints_bound hv
    refine .inl ⟨b l (by simp), b d (by simp), b first (by simp), b _ (by simp), ?_, ?_⟩
    · intro r mr
      refine ⟨b _ ?_, b _ ?_⟩ <;>
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons] <;>
        exact .inl (.inr ⟨r, mr, by simp⟩)
    · intro e he
      subst he
      exact ⟨b _ (by simp), b _ (by simp), b _ (by simp)⟩
  | resetStream s e fs =>
    obtain ⟨-, hv⟩ := hb
    exact .inl ⟨lenOk s hv (by simp), lenOk e hv (by simp), lenOk fs hv (by simp)⟩
  | stopSending s e =>
    obtain ⟨-, hv⟩ := hb
    exact .inl ⟨lenOk s hv (by simp), lenOk e hv (by simp)⟩
  | crypto off data =>
    obtain ⟨-, h, hv, -⟩ := hb
    exact .inl ⟨lenOk off hv (by simp), lenOk _ hv (by simp)⟩
  | newToken tok =>
    obtain ⟨-, h, hv, -⟩ := hb
    exact .inl (lenOk _ hv (by simp))
  | maxData n | dataBlocked n | retireConnectionId n =>
    obtain ⟨-, hv⟩ := hb
    exact .inl (lenOk n hv (by simp))
  | maxStreams d n | streamsBlocked d n =>
    obtain ⟨-, hv⟩ := hb
    exact .inl (lenOk n hv (by simp))
  | maxStreamData s n | streamDataBlocked s n =>
    obtain ⟨-, hv⟩ := hb
    exact .inl ⟨lenOk s hv (by simp), lenOk n hv (by simp)⟩
  | newConnectionId seq rpt cid tok =>
    obtain ⟨-, c1, c20, t16, h, hv, -⟩ := hb
    exact .inl ⟨lenOk seq hv (by simp), lenOk rpt hv (by simp), c1, c20, t16⟩
  | pathChallenge d | pathResponse d =>
    obtain ⟨-, l, -⟩ := hb
    exact .inl l
  | connectionCloseQuic e ft reason =>
    obtain ⟨-, h, hv, -⟩ := hb
    exact .inl ⟨lenOk e hv (by simp), lenOk ft hv (by simp), lenOk _ hv (by simp)⟩
  | connectionCloseApp e reason =>
    obtain ⟨-, h, hv, -⟩ := hb
    exact .inl ⟨lenOk e hv (by simp), lenOk _ hv (by simp)⟩

/-- A last STREAM frame whose data no varint can count has an encoding: no
Length field. -/
theorem long_stream_enc {s off : Nat} {data : Bytes} {fin : Bool} {a : Prop}
    (h : LongLastStream a (.stream s off data fin)) :
    FrameEnc a (.stream s off data fin)
      ((Wire.Varint.write (0x0c + fin.toNat) : Bytes) ++ writeAll [s, off] ++ data) := by
  obtain ⟨hs, ho, -, ha⟩ := h
  refine ⟨0x0c + fin.toNat, _, writeAll [s, off] ++ data, by simp, write_enc ?_, ?_, ?_⟩
  · cases fin <;> simp [varintMax, Wire.Varint.max]
  · simp [Wire.Varint.write_minWidth]
  · refine ⟨true, false, by cases fin <;> rfl, by simp, fun _ => ha, _, ?_, rfl⟩
    simpa using writeAll_enc (vs := [s, off]) (by simp [hs, ho])

/-- RFC 9000 19.8: a receiver MUST close the connection on such a frame: its
offset plus length exceeds 2^62-1 (`FrameViolation.streamTooFarFE`). -/
theorem long_stream_violates {ctx : PacketCtx} {st : RecvState} {s off : Nat} {data : Bytes}
    {fin : Bool} {a : Prop} (h : LongLastStream a (.stream s off data fin)) :
    FrameViolation ctx st (.stream s off data fin) .frameEncodingError .must :=
  .streamTooFarFE (by obtain ⟨-, -, big, -⟩ := h; omega)

end QuicSpec.WireProofs
