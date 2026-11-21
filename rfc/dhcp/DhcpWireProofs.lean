import DhcpProtoSpec

/-!
# The DHCP wire format, proved about itself

Properties of the format rules of `DhcpProtoSpec` (RFC 2131 §2, §3, §4.1; RFC
2132; RFC 3396), from the rules alone.

* Every rejection of `decode` names a rule the input breaks
  (`decode_error_violates`), so the decoder built on it meets the decoder
  contract (`ruleDecoder_correct`).
* A conforming encoding of a message decodes back to that message
  (`encode_decode`), and a conforming message has one meaning
  (`conforms_unique`).
-/

namespace Dhcp

theorem scanOverloaded_error {a : Area} {o : Reject} {bytes : Bytes} {e : Reject}
    (h : scanOverloaded a o bytes = .error e) : e = o ∧ (scan bytes).stop = .overrun := by
  unfold scanOverloaded at h
  dsimp only at h
  split at h
  · rename_i hs; cases h; exact ⟨rfl, hs⟩
  · cases h
  · cases h

theorem scanOverloaded_ok {a : Area} {o : Reject} {bytes : Bytes} {s : AreaScan}
    (h : scanOverloaded a o bytes = .ok s) : s.insts = (scan bytes).insts := by
  unfold scanOverloaded at h
  dsimp only at h
  split at h
  · cases h
  · cases h; rfl
  · cases h; rfl

theorem messageType_decode_some {v : Bytes} {x : Value} (h : Kind.messageType.decode v = some x) :
    ∃ t, x = .messageType t := by
  unfold Kind.decode at h
  split at h
  · cases h
  · revert h
    cases MessageType.ofCode (byteAt v 0).toNat with
    | none => intro h; cases h
    | some t => intro h; cases h; exact ⟨t, rfl⟩

theorem if_pos_eq {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem if_neg_eq {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

/-- The last checks of `decode`, after the overloaded fields are read: an
option overload outside the options field, no message type, or a message type
that does not decode. -/
theorem tail_violates {b : Bytes} {fi si : List (UInt8 × Bytes)} {r : Reject}
    {K : MessageType → Reading} (hextra : ExtraInsts b fi si)
    (h : (if ((fi ++ si).any fun p => p.1 == 52) = true then
        (Except.error Reject.overloadOutsideOptions : Except Reject Reading)
      else match collect ((optScan b).insts ++ fi ++ si) 53 with
        | none => Except.error Reject.noMessageType
        | some v => match Kind.messageType.decode v with
          | some (Value.messageType t) => Except.ok (K t)
          | _ => Except.error Reject.badMessageType) = Except.error r) : Violates b r := by
  by_cases h52 : ((fi ++ si).any fun p => p.1 == 52) = true
  · rw [if_pos_eq h52] at h
    cases h
    exact ⟨fi, si, hextra, h52⟩
  rw [if_neg_eq h52] at h
  generalize hc : collect ((optScan b).insts ++ fi ++ si) 53 = c at h
  cases c with
  | none =>
    cases h
    exact ⟨fi, si, hextra, hc⟩
  | some v =>
    dsimp only at h
    generalize hd : Kind.messageType.decode v = dv at h
    cases dv with
    | none =>
      cases h
      exact ⟨fi, si, v, hextra, hc, hd⟩
    | some x =>
      obtain ⟨t, rfl⟩ := messageType_decode_some hd
      cases h

theorem decode_error_violates {b : Bytes} {r : Reject} (h : decode b = .error r) : Violates b r := by
  unfold decode at h
  by_cases h1 : b.length < optionsOffset + 4
  · simp only [h1, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      Except.error.injEq] at h
    subst h
    exact fun hl => absurd hl (by unfold lenOk; omega)
  have hl : lenOk b := by unfold lenOk; omega
  simp only [h1, ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure,
    Except.pure] at h
  by_cases h2 : 65507 < b.length
  · simp only [h2, ↓reduceIte, Except.error.injEq] at h
    subst h
    exact h2
  simp only [h2, ↓reduceIte] at h
  generalize hb0 : (byteAt b 0).toNat = n at h
  split at h
  rotate_left 2
  · -- not BOOTREQUEST or BOOTREPLY
    rename_i n1 n2
    cases h
    exact ⟨hl, fun e => n1 (hb0 ▸ e), fun e => n2 (hb0 ▸ e)⟩
  all_goals
    by_cases h3 : 16 < (byteAt b 2).toNat
    · simp only [h3, ↓reduceIte, Except.error.injEq] at h
      subst h
      exact ⟨hl, h3⟩
    simp only [h3, ↓reduceIte] at h
    by_cases h4 : slice b optionsOffset 4 = cookie
    rotate_left
    · simp only [h4, ne_eq, not_false_eq_true, ↓reduceIte, Except.error.injEq] at h
      subst h
      exact ⟨hl, h4⟩
    simp only [h4, ne_eq, not_true_eq_false, ↓reduceIte] at h
    generalize hst : (scan (List.drop (optionsOffset + 4) b)).stop = st at h
    have hst' : (optScan b).stop = st := hst
    cases st with
    | overrun =>
      cases h
      exact ⟨hl, hst'⟩
    | unterminated | ended rest =>
      have hno : (optScan b).stop ≠ .overrun := by rw [hst']; simp
      dsimp only at h
      generalize hov : overloadOf (scan (List.drop (optionsOffset + 4) b)).insts = ov at h
      have hov' : overloadOf (optScan b).insts = ov := hov
      cases ov with
      | error e =>
        cases h
        exact ⟨hl, hno, e, hov'⟩
      | ok o =>
        dsimp only at h
        have hoi : OverloadIs b o := ⟨hl, hno, hov'⟩
        have hoptScan : (scan (List.drop (optionsOffset + 4) b)).insts = (optScan b).insts := rfl
        by_cases hf : usesFile o = true
        · simp only [hf, ↓reduceIte] at h
          generalize hfs : scanOverloaded .file .fileOverrun (slice b fileOffset 128) = fsr at h
          cases fsr with
          | error e =>
            cases h
            obtain ⟨rfl, hov2⟩ := scanOverloaded_error hfs
            exact ⟨o, hoi, hf, hov2⟩
          | ok fs =>
            dsimp only at h
            by_cases hs : usesSname o = true
            · simp only [hs, ↓reduceIte] at h
              generalize hss : scanOverloaded .sname .snameOverrun (slice b snameOffset 64) = ssr at h
              cases ssr with
              | error e =>
                cases h
                obtain ⟨rfl, hov2⟩ := scanOverloaded_error hss
                exact ⟨o, hoi, hs, hov2⟩
              | ok ss =>
                dsimp only at h
                rw [hoptScan] at h
                exact tail_violates ⟨o, hoi, by rw [if_pos_eq hf]; exact ⟨fs, hfs, rfl⟩,
                  by rw [if_pos_eq hs]; exact ⟨ss, hss, rfl⟩⟩ h
            · simp only [hs, ↓reduceIte, Bool.false_eq_true] at h
              rw [hoptScan] at h
              exact tail_violates ⟨o, hoi, by rw [if_pos_eq hf]; exact ⟨fs, hfs, rfl⟩,
                by rw [if_neg_eq hs]⟩ h
        · simp only [hf, ↓reduceIte, Bool.false_eq_true] at h
          by_cases hs : usesSname o = true
          · simp only [hs, ↓reduceIte] at h
            generalize hss : scanOverloaded .sname .snameOverrun (slice b snameOffset 64) = ssr at h
            cases ssr with
            | error e =>
              cases h
              obtain ⟨rfl, hov2⟩ := scanOverloaded_error hss
              exact ⟨o, hoi, hs, hov2⟩
            | ok ss =>
              dsimp only at h
              rw [hoptScan] at h
              exact tail_violates ⟨o, hoi, by rw [if_neg_eq hf],
                by rw [if_pos_eq hs]; exact ⟨ss, hss, rfl⟩⟩ h
          · simp only [hs, ↓reduceIte, Bool.false_eq_true] at h
            rw [hoptScan] at h
            exact tail_violates ⟨o, hoi, by rw [if_neg_eq hf], by rw [if_neg_eq hs]⟩ h

/-- The reading of the RFCs as a decoder: the message when `decode` reads one
with no deviation, the first deviation when it reads one with deviations, and
the rule broken when it rejects. -/
def ruleDecoder (b : Bytes) : Except DecodeError Message :=
  match decode b with
  | .ok rd =>
    match rd.deviations with
    | [] => .ok rd.msg
    | d :: _ => .error (.deviation d)
  | .error r => .error (.reject r)

/-- The decoder meets the decoder contract (`DecoderCorrect`): it accepts
with the RFC reading, rejects an unreadable input naming a rule it breaks
(`decode_error_violates`), and rejects a readable one only for a deviation
it has. -/
theorem ruleDecoder_correct : DecoderCorrect ruleDecoder := by
  intro b
  unfold ruleDecoder
  generalize hd : decode b = x
  cases x with
  | error r =>
    dsimp only
    exact ⟨fun rd h => (by cases h), decode_error_violates hd⟩
  | ok rd =>
    dsimp only
    generalize hdev : rd.deviations = devs
    cases devs with
    | nil => exact ⟨rd, rfl, rfl⟩
    | cons d _ => exact ⟨rd, rfl, by rw [hdev]; exact List.mem_cons_self⟩

/-- A conforming message has one meaning. -/
theorem conforms_unique {b : Bytes} {m m' : Message} (h : Conforms b m) (h' : Conforms b m') :
    m = m' := by
  obtain ⟨rd, hd, rfl, _⟩ := h
  obtain ⟨rd', hd', rfl, _⟩ := h'
  rw [hd] at hd'
  cases hd'
  rfl

/-- What a sender writes for a message, conforming (`Conforms`), the decoder
reads back as the same message. -/
theorem encode_decode {m : Message} {b : Bytes} (he : Conforms b m) : ruleDecoder b = .ok m := by
  obtain ⟨rd, hd, hm, hdev⟩ := he
  unfold ruleDecoder
  rw [hd]
  dsimp only
  rw [hdev, hm]

#print axioms decode_error_violates
#print axioms ruleDecoder_correct
#print axioms conforms_unique
#print axioms encode_decode

end Dhcp
