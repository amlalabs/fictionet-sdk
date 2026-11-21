import DhcpWireProofs

/-!
# The decoder accepts exactly what the format rules allow

`decode_error_violates` (in `DhcpWireProofs`) shows every rejection names a
rule the input breaks. This file proves the converse: an input `decode` reads
breaks no rule of `Violates` (`decode_ok_no_violation`). Together they say
`decode` rejects an input exactly when some reject rule of RFC 2131 §2, §3,
§4.1 and RFC 2132 §2, §3, §9.3, §9.6 holds of it (`decode_rejects_iff`), and
a ruled decoder never rejects a conforming input
(`decoderCorrect_accepts_conforming`).
-/

namespace Dhcp

theorem overloadIs_unique {b : Bytes} {o o' : Option Overload} (h : OverloadIs b o)
    (h' : OverloadIs b o') : o = o' := by
  have := h.2.2.symm.trans h'.2.2
  cases this
  rfl

theorem extraInsts_unique {b : Bytes} {fi si fi' si' : List (UInt8 × Bytes)}
    (h : ExtraInsts b fi si) (h' : ExtraInsts b fi' si') : fi = fi' ∧ si = si' := by
  obtain ⟨o, ho, hf, hs⟩ := h
  obtain ⟨o', ho', hf', hs'⟩ := h'
  cases overloadIs_unique ho ho'
  constructor
  · by_cases u : usesFile o = true
    · rw [if_pos_eq u] at hf hf'
      obtain ⟨s, hs1, rfl⟩ := hf
      obtain ⟨s', hs1', rfl⟩ := hf'
      rw [hs1] at hs1'
      cases hs1'
      rfl
    · rw [if_neg_eq u] at hf hf'
      rw [hf, hf']
  · by_cases u : usesSname o = true
    · rw [if_pos_eq u] at hs hs'
      obtain ⟨s, hs1, rfl⟩ := hs
      obtain ⟨s', hs1', rfl⟩ := hs'
      rw [hs1] at hs1'
      cases hs1'
      rfl
    · rw [if_neg_eq u] at hs hs'
      rw [hs, hs']

theorem scanOverloaded_overrun {a : Area} {o : Reject} {bytes : Bytes}
    (h : (scan bytes).stop = .overrun) : ∃ e, scanOverloaded a o bytes = .error e := by
  unfold scanOverloaded
  dsimp only
  rw [h]
  exact ⟨o, rfl⟩

/-- The last checks of `decode` pass. -/
theorem tail_ok {b : Bytes} {fi si : List (UInt8 × Bytes)} {x : Reading}
    {K : MessageType → Reading}
    (h : (if ((fi ++ si).any fun p => p.1 == 52) = true then
        (Except.error Reject.overloadOutsideOptions : Except Reject Reading)
      else match collect ((optScan b).insts ++ fi ++ si) 53 with
        | none => Except.error Reject.noMessageType
        | some v => match Kind.messageType.decode v with
          | some (Value.messageType t) => Except.ok (K t)
          | _ => Except.error Reject.badMessageType) = Except.ok x) :
    ((fi ++ si).any fun p => p.1 == 52) = false ∧
      ∃ v, collect ((optScan b).insts ++ fi ++ si) 53 = some v ∧
        ∃ t, Kind.messageType.decode v = some (.messageType t) := by
  by_cases h52 : ((fi ++ si).any fun p => p.1 == 52) = true
  · rw [if_pos_eq h52] at h
    cases h
  rw [if_neg_eq h52] at h
  refine ⟨Bool.eq_false_iff.mpr h52, ?_⟩
  generalize hc : collect ((optScan b).insts ++ fi ++ si) 53 = c at h
  cases c with
  | none => cases h
  | some v =>
    dsimp only at h
    generalize hd : Kind.messageType.decode v = dv at h
    cases dv with
    | none => cases h
    | some y =>
      obtain ⟨t, rfl⟩ := messageType_decode_some hd
      exact ⟨v, rfl, t, hd⟩

/-- What a successful `decode` has checked: each check it makes passes. -/
theorem decode_ok_facts {b : Bytes} {rd : Reading} (h : decode b = .ok rd) :
    lenOk b ∧ ¬ 65507 < b.length ∧
      ((byteAt b 0).toNat = 1 ∨ (byteAt b 0).toNat = 2) ∧ ¬ 16 < (byteAt b 2).toNat ∧
      slice b optionsOffset 4 = cookie ∧ (optScan b).stop ≠ .overrun ∧
      ∃ o, OverloadIs b o ∧ ∃ fi si, ExtraInsts b fi si ∧
        ((fi ++ si).any fun p => p.1 == 52) = false ∧
        ∃ v, collect ((optScan b).insts ++ fi ++ si) 53 = some v ∧
          ∃ t, Kind.messageType.decode v = some (.messageType t) := by
  unfold decode at h
  by_cases h1 : b.length < optionsOffset + 4
  · simp only [h1, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    cases h
  have hl : lenOk b := by unfold lenOk; omega
  simp only [h1, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
    Except.pure] at h
  by_cases h2 : 65507 < b.length
  · simp only [h2, ↓reduceIte] at h
    cases h
  simp only [h2, ↓reduceIte] at h
  generalize hb0 : (byteAt b 0).toNat = n at h
  have hop : n = 1 ∨ n = 2 := by
    split at h
    · exact Or.inl rfl
    · exact Or.inr rfl
    · cases h
  refine ⟨hl, h2, hb0 ▸ hop, ?_⟩
  split at h
  rotate_left 2
  · cases h
  all_goals
    by_cases h3 : 16 < (byteAt b 2).toNat
    · simp only [h3, ↓reduceIte] at h
      cases h
    simp only [h3, ↓reduceIte] at h
    refine ⟨h3, ?_⟩
    by_cases h4 : slice b optionsOffset 4 = cookie
    rotate_left
    · simp only [h4, ne_eq, not_false_eq_true, ↓reduceIte] at h
      cases h
    simp only [h4, ne_eq, not_true_eq_false, ↓reduceIte] at h
    refine ⟨h4, ?_⟩
    generalize hst : (scan (List.drop (optionsOffset + 4) b)).stop = st at h
    have hst' : (optScan b).stop = st := hst
    cases st with
    | overrun => cases h
    | unterminated | ended rest =>
      have hno : (optScan b).stop ≠ .overrun := by rw [hst']; simp
      refine ⟨hno, ?_⟩
      dsimp only at h
      generalize hov : overloadOf (scan (List.drop (optionsOffset + 4) b)).insts = ov at h
      have hov' : overloadOf (optScan b).insts = ov := hov
      cases ov with
      | error e => cases h
      | ok o =>
        dsimp only at h
        have hoi : OverloadIs b o := ⟨hl, hno, hov'⟩
        refine ⟨o, hoi, ?_⟩
        have hoptScan : (scan (List.drop (optionsOffset + 4) b)).insts = (optScan b).insts := rfl
        by_cases hf : usesFile o = true
        · simp only [hf, ↓reduceIte] at h
          generalize hfs : scanOverloaded .file .fileOverrun (slice b fileOffset 128) = fsr at h
          cases fsr with
          | error e => cases h
          | ok fs =>
            dsimp only at h
            by_cases hs : usesSname o = true
            · simp only [hs, ↓reduceIte] at h
              generalize hss : scanOverloaded .sname .snameOverrun (slice b snameOffset 64) = ssr at h
              cases ssr with
              | error e => cases h
              | ok ss =>
                dsimp only at h
                rw [hoptScan] at h
                exact ⟨_, _, ⟨o, hoi, by rw [if_pos_eq hf]; exact ⟨fs, hfs, rfl⟩,
                  by rw [if_pos_eq hs]; exact ⟨ss, hss, rfl⟩⟩, tail_ok h⟩
            · simp only [hs, ↓reduceIte, Bool.false_eq_true] at h
              rw [hoptScan] at h
              exact ⟨_, _, ⟨o, hoi, by rw [if_pos_eq hf]; exact ⟨fs, hfs, rfl⟩,
                by rw [if_neg_eq hs]⟩, tail_ok h⟩
        · simp only [hf, ↓reduceIte, Bool.false_eq_true] at h
          by_cases hs : usesSname o = true
          · simp only [hs, ↓reduceIte] at h
            generalize hss : scanOverloaded .sname .snameOverrun (slice b snameOffset 64) = ssr at h
            cases ssr with
            | error e => cases h
            | ok ss =>
              dsimp only at h
              rw [hoptScan] at h
              exact ⟨_, _, ⟨o, hoi, by rw [if_neg_eq hf],
                by rw [if_pos_eq hs]; exact ⟨ss, hss, rfl⟩⟩, tail_ok h⟩
          · simp only [hs, ↓reduceIte, Bool.false_eq_true] at h
            rw [hoptScan] at h
            exact ⟨_, _, ⟨o, hoi, by rw [if_neg_eq hf], by rw [if_neg_eq hs]⟩, tail_ok h⟩

/-- An input `decode` reads breaks no reject rule: the converse of
`decode_error_violates`. -/
theorem decode_ok_no_violation {b : Bytes} {rd : Reading} (h : decode b = .ok rd) (r : Reject) :
    ¬ Violates b r := by
  obtain ⟨hl, h2, hop, h3, h4, hno, o, hoi, fi, si, hex, h52, v, hv, t, ht⟩ := decode_ok_facts h
  intro hvio
  cases r with
  | tooShort => exact hvio hl
  | tooLong => exact h2 hvio
  | badOp => obtain ⟨_, a, c⟩ := hvio; rcases hop with e | e <;> simp_all
  | badHlen => exact h3 hvio.2
  | badCookie => exact hvio.2 h4
  | optionsOverrun => exact hno hvio.2
  | badOverload =>
    obtain ⟨_, _, e, he⟩ := hvio
    have := hoi.2.2.symm.trans he
    cases this
  | fileOverrun =>
    obtain ⟨o', ho', hf, hov⟩ := hvio
    cases overloadIs_unique hoi ho'
    obtain ⟨o'', ho'', hfi, _⟩ := hex
    cases overloadIs_unique hoi ho''
    rw [if_pos_eq hf] at hfi
    obtain ⟨s, hs, _⟩ := hfi
    obtain ⟨e, he⟩ := scanOverloaded_overrun (a := .file) (o := .fileOverrun) hov
    rw [hs] at he
    cases he
  | snameOverrun =>
    obtain ⟨o', ho', hs', hov⟩ := hvio
    cases overloadIs_unique hoi ho'
    obtain ⟨o'', ho'', _, hsi⟩ := hex
    cases overloadIs_unique hoi ho''
    rw [if_pos_eq hs'] at hsi
    obtain ⟨s, hs, _⟩ := hsi
    obtain ⟨e, he⟩ := scanOverloaded_overrun (a := .sname) (o := .snameOverrun) hov
    rw [hs] at he
    cases he
  | overloadOutsideOptions =>
    obtain ⟨fi', si', hex', h52'⟩ := hvio
    obtain ⟨rfl, rfl⟩ := extraInsts_unique hex hex'
    rw [h52] at h52'
    cases h52'
  | noMessageType =>
    obtain ⟨fi', si', hex', hc⟩ := hvio
    obtain ⟨rfl, rfl⟩ := extraInsts_unique hex hex'
    rw [hv] at hc
    cases hc
  | badMessageType =>
    obtain ⟨fi', si', v', hex', hc, hd⟩ := hvio
    obtain ⟨rfl, rfl⟩ := extraInsts_unique hex hex'
    rw [hv] at hc
    cases hc
    rw [ht] at hd
    cases hd

/-- `decode` rejects an input exactly when the input breaks a reject rule. -/
theorem decode_rejects_iff (b : Bytes) : (∃ r, decode b = .error r) ↔ ∃ r, Violates b r := by
  constructor
  · rintro ⟨r, h⟩
    exact ⟨r, decode_error_violates h⟩
  · rintro ⟨r, hv⟩
    generalize hd : decode b = x
    cases x with
    | error e => exact ⟨e, rfl⟩
    | ok rd => exact absurd hv (decode_ok_no_violation hd r)

/-- A decoder that meets the contract accepts every conforming input, with
its meaning. -/
theorem decoderCorrect_accepts_conforming {dec : Bytes → Except DecodeError Message}
    (hdec : DecoderCorrect dec) {b : Bytes} {m : Message} (hc : Conforms b m) :
    dec b = .ok m := by
  obtain ⟨rd, hd, hm, hdev⟩ := hc
  have h := hdec b
  revert h
  cases dec b with
  | ok m' =>
    intro ⟨rd', hd', hm'⟩
    rw [hd] at hd'
    cases hd'
    rw [← hm', hm]
  | error e =>
    cases e with
    | reject r => intro h; exact absurd hd (h.1 rd)
    | deviation d =>
      intro ⟨rd', hd', hmem⟩
      rw [hd] at hd'
      cases hd'
      rw [hdev] at hmem
      cases hmem

/-- `decode` reads the two 'flags' octets (10 and 11) only for the BROADCAST
bit and the reserved bits (RFC 2131 Figure 2): two inputs that agree on every
other octet read the same, but for those two fields. -/
theorem decode_congr (b b' : Bytes) (rd : Reading) (hdec : decode b = .ok rd)
    (hlen : b'.length = b.length)
    (h0 : byteAt b' 0 = byteAt b 0) (h1 : byteAt b' 1 = byteAt b 1) (h2 : byteAt b' 2 = byteAt b 2)
    (h3 : byteAt b' 3 = byteAt b 3) (h8 : byteAt b' 8 = byteAt b 8) (h9 : byteAt b' 9 = byteAt b 9)
    (hw4 : word32 b' 4 = word32 b 4) (hd : b'.drop 12 = b.drop 12) :
    decode b' = .ok { rd with msg := { rd.msg with
      broadcast := decide (128 ≤ (byteAt b' 10).toNat),
      reservedFlags := UInt16.ofNat (((byteAt b' 10).toNat % 128) * 256 + (byteAt b' 11).toNat) } } := by
  have hdrop : ∀ n, 12 ≤ n → b'.drop n = b.drop n := by
    intro n hn
    rw [show n = 12 + (n - 12) by omega, ← List.drop_drop, ← List.drop_drop, hd]
  have hsl : ∀ o l, 12 ≤ o → slice b' o l = slice b o l := by
    intro o l ho; simp only [slice, hdrop o ho]
  have hbyte : ∀ i, 12 ≤ i → byteAt b' i = byteAt b i := by
    intro i hi
    have := congrArg (fun l => List.getD l (i - 12) 0) (hdrop 12 (le_refl _))
    simpa [byteAt, List.getD_eq_getElem?_getD, List.getElem?_drop, show 12 + (i - 12) = i by omega] using this
  have hw : ∀ o, 12 ≤ o → word32 b' o = word32 b o := by
    intro o ho; simp only [word32, hbyte o ho, hbyte (o+1) (by omega), hbyte (o+2) (by omega), hbyte (o+3) (by omega)]
  obtain ⟨hl, h65, hop, h16, hck, hno, o, ⟨_, _, hov⟩, fi, si, ⟨o', ⟨_, _, hov'⟩, hfi, hsi⟩, h52, v, hv, t, ht⟩ :=
    decode_ok_facts hdec
  obtain rfl : o' = o := by rw [hov] at hov'; cases hov'; rfl
  have hl' : ¬ b.length < optionsOffset + 4 := by unfold lenOk at hl; omega
  unfold decode at hdec ⊢
  simp only [hlen, h0, h1, h2, h3, h8, h9, hw4, hw 12 (by omega), hw 16 (by omega), hw 20 (by omega),
    hw 24 (by omega), hsl optionsOffset 4 (by decide), hdrop (optionsOffset + 4) (by decide),
    hsl fileOffset 128 (by decide), hsl snameOffset 64 (by decide), hsl 28 16 (by omega)]
  have hov2 : overloadOf (scan (List.drop (optionsOffset + 4) b)).insts = .ok o' := hov
  have hck' : ¬ slice b optionsOffset 4 ≠ cookie := fun h => h hck
  have hst : (scan (List.drop (optionsOffset + 4) b)).stop ≠ .overrun := hno
  simp only [hl', h65, h16, hck', ↓reduceIte, hov2, bind, Except.bind, pure, Except.pure, throw,
    throwThe, MonadExceptOf.throw] at hdec ⊢
  generalize hr : (scan (List.drop (optionsOffset + 4) b)).stop = r at hdec ⊢ hst
  rcases hop with hop | hop <;> simp only [hop] at hdec ⊢ <;>
    cases r with
    | overrun => exact absurd rfl hst
    | unterminated | ended rest =>
      simp only at hdec ⊢
      by_cases hf : usesFile o' = true <;> by_cases hs : usesSname o' = true <;>
        simp only [hf, hs, ↓reduceIte, Bool.false_eq_true] at hdec ⊢ hfi hsi <;>
        first
          | (obtain ⟨fs, hfs, rfl⟩ := hfi; obtain ⟨ss, hss, rfl⟩ := hsi
             simp only [hfs, hss] at hdec ⊢)
          | (obtain ⟨fs, hfs, rfl⟩ := hfi; subst hsi
             simp only [hfs] at hdec ⊢)
          | (subst hfi; obtain ⟨ss, hss, rfl⟩ := hsi
             simp only [hss] at hdec ⊢)
          | (subst hfi; subst hsi)
      all_goals
        unfold optScan at hv
        try simp only [List.append_nil, List.nil_append] at hv h52 hdec ⊢
        simp only [h52, Bool.false_eq_true, ↓reduceIte, hv, ht] at hdec ⊢
        cases hdec
        rfl

/-- The reserved bits of a read message are the 15 low bits of 'flags'
(RFC 2131 Figure 2: "MBZ: MUST BE ZERO (reserved for future use)" under the
B bit): below 2^15. -/
theorem decode_reserved_lt {b : Bytes} {rd : Reading} (h : decode b = .ok rd) :
    rd.msg.reservedFlags.toNat < 32768 := by
  have hc := decode_congr b b rd h rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [h] at hc
  have e := congrArg (fun r : Reading => r.msg.reservedFlags) (Except.ok.inj hc)
  simp only at e
  rw [e, UInt16.toNat_ofNat']
  have := (byteAt b 11).toNat_lt
  omega

#print axioms decode_ok_facts
#print axioms decode_ok_no_violation
#print axioms decode_rejects_iff
#print axioms decoderCorrect_accepts_conforming
#print axioms decode_congr
#print axioms decode_reserved_lt

end Dhcp
