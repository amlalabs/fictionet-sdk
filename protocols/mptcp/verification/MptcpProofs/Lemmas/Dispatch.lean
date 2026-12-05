import MptcpProofs.Lemmas.Subtypes

/-! # The MPTCP option decoder against `MptcpSpec.decode`

`decode_rel`: for an option whose Kind (30) and Length (3 to 40, the
octets it has) the parser has checked, the translated `decode` returns, and
`Rel` holds of what it returns: a value exactly when `MptcpSpec.decode`
accepts the octets, on the segments `Fits` names, as `abs` of it; an error
exactly when it accepts them on no segment. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp MptcpOptionBytes MptcpProofs.Effect

namespace MptcpOptionDecode

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- The spec's decoder past Kind and Length, by subtype. -/
theorem spec_frame (ctx : MptcpSpec.SegFlags) {k len b2 : U8} {rest : List U8} (hk : k.val = 30)
    (hlen : len.val = rest.length + 3) (h40 : rest.length + 3 ≤ 40) (st : Nat)
    (hst : b2.val / 16 = st) :
    MptcpSpec.decode ctx (wire (k :: len :: b2 :: rest)) =
      if st = 0 then MptcpSpec.decodeCapable ctx (b2.val % 16) (wire rest)
      else if st = 1 then MptcpSpec.decodeJoin ctx (b2.val % 16) (wire rest)
      else if st = 2 then MptcpSpec.decodeDss (wire rest)
      else if st = 3 then MptcpSpec.decodeAddAddr (b2.val % 16) (wire rest)
      else if st = 4 then
        (if (wire rest).length ≥ 1 then .ok (.removeAddr (wire rest)) else .error .removeAddrBadLength)
      else if st = 5 then
        (if (wire rest).length = 0 then .ok (.prio (b2.val % 16 % 2 == 1)) else .error .prioBadLength)
      else if st = 6 then
        (match wire rest with
          | _ :: dsn => if dsn.length = 8 then .ok (.fail (MptcpSpec.u64 dsn)) else .error .failBadLength
          | [] => .error .failBadLength)
      else if st = 7 then
        (match wire rest with
          | _ :: key =>
            if key.length = 8 then .ok (.fastClose (MptcpSpec.u64 key)) else .error .fastCloseBadLength
          | [] => .error .fastCloseBadLength)
      else if st = 8 then
        (match wire rest with
          | [r] => .ok (.tcpRst (b2.val % 16 % 2 == 1) (MptcpSpec.TcpRstReason.ofCode r))
          | _ => .error .tcpRstBadLength)
      else if st = 15 then .ok (.experimental (b2.val % 16) (wire rest))
      else .error (.unassignedSubtype st) := by
  subst hst
  simp only [wire, List.map_cons, MptcpSpec.decode]
  have e1 : (UInt8.ofBitVec k.bv).toNat = 30 := hk
  have e2 : (UInt8.ofBitVec len.bv).toNat = rest.length + 3 := hlen
  have e3 : (UInt8.ofBitVec b2.bv).toNat = b2.val := rfl
  simp only [e1, e2, e3, List.length_cons, List.length_map, MptcpSpec.mptcpKind, MptcpSpec.stCapable,
    MptcpSpec.stJoin, MptcpSpec.stDss, MptcpSpec.stAddAddr, MptcpSpec.stRemoveAddr,
    MptcpSpec.stPrio, MptcpSpec.stFail, MptcpSpec.stFastClose, MptcpSpec.stTcpRst,
    MptcpSpec.stExperimental]
  simp only [show rest.length + 1 + 1 + 1 = rest.length + 3 by omega, ne_eq, not_true_eq_false,
    ↓reduceIte, show ¬ (rest.length + 3 > 40) by omega]
  rfl

theorem decode_rel {buf : Std.Array U8 40#usize} {k len b2 : U8} {rest : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: rest)) (hk : k.val = 30) (hL : L.val = rest.length + 3)
    (hlen : len.val = rest.length + 3) (h40 : rest.length + 3 ≤ 40) :
    ∃ r, mptcp.decode buf L = ok r ∧ Rel (k :: len :: b2 :: rest) r := by
  have hfr := fun ctx st (hst : b2.val / 16 = st) => spec_frame (b2 := b2) ctx hk hlen h40 st hst
  refine ⟨decodeEval buf L, decode_effect buf L, ?_⟩
  unfold decodeEval
  rw [buf_get2 h, buf_get3 h]
  by_cases h0 : b2.val / 16 = 0
  · simp only [h0, ↓reduceIte]
    have hrel := capableEval_rel h hL h40 (b2 &&& 15#u8) (nibble_val b2)
    cases hc : capableEval buf L (b2 &&& 15#u8) (rest.headD 0#u8) with
    | Ok c =>
      rw [hc] at hrel; intro ctx o; rw [hfr ctx 0 h0]; exact hrel ctx o
    | Err e =>
      rw [hc] at hrel; intro ctx o; rw [hfr ctx 0 h0]; exact hrel ctx o
  · by_cases h1 : b2.val / 16 = 1
    · simp only [h0, h1, ↓reduceIte]
      have hrel := joinEval_rel h hL h40
      cases hj : joinEval buf L (b2.val % 16 % 2 == 1) (rest.headD 0#u8) with
      | Ok j =>
        rw [hj] at hrel; intro ctx o; rw [hfr ctx 1 h1]; exact hrel ctx o
      | Err e =>
        rw [hj] at hrel; intro ctx o; rw [hfr ctx 1 h1]; exact hrel ctx o
    · by_cases h2 : b2.val / 16 = 2
      · simp only [h0, h1, h2, ↓reduceIte]
        have hrel := dssEval_rel h hL h40
        cases hd : dssEval buf L (rest.headD 0#u8) with
        | Ok d =>
          rw [hd] at hrel; intro ctx o; rw [hfr ctx 2 h2]; exact hrel ctx o
        | Err e =>
          rw [hd] at hrel; intro ctx o; rw [hfr ctx 2 h2]; exact hrel ctx o
      · by_cases h3 : b2.val / 16 = 3
        · simp only [h0, h1, h2, h3, ↓reduceIte]
          have hrel := addAddrEval_rel h hL h40
          cases ha : addAddrEval buf L (b2.val % 16 % 2 == 1) (rest.headD 0#u8) with
          | Ok a =>
            rw [ha] at hrel; intro ctx o; rw [hfr ctx 3 h3]; exact hrel ctx o
          | Err e =>
            rw [ha] at hrel; intro ctx o; rw [hfr ctx 3 h3]; exact hrel ctx o
        · by_cases h4 : b2.val / 16 = 4
          · simp only [h0, h1, h2, h3, h4, ↓reduceIte]
            by_cases hr0 : rest.length = 0
            · simp only [show L.val < 4 by omega, ↓reduceIte, Rel]
              intro ctx o; rw [hfr ctx 4 h4]; simp [hr0]
            · simp only [show ¬ L.val < 4 by omega, ↓reduceIte, Rel]
              intro ctx o; rw [hfr ctx 4 h4]
              simp [show 1 ≤ rest.length by omega, Fits, abs, spanned,
                core.convert.num.FromUsizeU8.from_val_eq, hL, List.take_of_length_le]
              exact ⟨fun e => e.symm, fun e => e.symm⟩
          · by_cases h5 : b2.val / 16 = 5
            · simp only [h0, h1, h2, h3, h4, ↓reduceIte]
              simp only [h5, ↓reduceIte]
              by_cases hr0 : rest.length = 0
              · simp only [show ¬ L.val ≠ 3 by omega, ↓reduceIte, Rel]
                intro ctx o; rw [hfr ctx 5 h5]; simp [hr0, Fits, abs]
                exact ⟨fun e => e.symm, fun e => e.symm⟩
              · simp only [show L.val ≠ 3 by omega, ne_eq, not_false_eq_true, ↓reduceIte, Rel]
                intro ctx o; rw [hfr ctx 5 h5]; simp [hr0]
            · by_cases h6 : b2.val / 16 = 6
              · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
                simp only [h6, ↓reduceIte]
                by_cases h9 : rest.length = 9
                · obtain ⟨r0, dsn, rfl, hd⟩ := cons_of_length (show rest.length = 8 + 1 by omega)
                  simp only [show ¬ L.val ≠ 12 by omega, ↓reduceIte, Rel]
                  intro ctx o; rw [hfr ctx 6 h6]
                  simp [hd, Fits, abs, window h, List.take_of_length_le]
                  try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u64, beNat_wire,
                    and_self, and_true, true_and]
                  exact ⟨fun e => e.symm, fun e => e.symm⟩
                · simp only [show L.val ≠ 12 by omega, ne_eq, not_false_eq_true, ↓reduceIte, Rel]
                  intro ctx o; rw [hfr ctx 6 h6]
                  cases rest with
                  | nil => simp
                  | cons a l =>
                    have hl8 : l.length ≠ 8 := by simp at h9; omega
                    simp [wire, hl8]
              · by_cases h7 : b2.val / 16 = 7
                · simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
                  simp only [h7, ↓reduceIte]
                  by_cases h9 : rest.length = 9
                  · obtain ⟨r0, key, rfl, hd⟩ := cons_of_length (show rest.length = 8 + 1 by omega)
                    simp only [show ¬ L.val ≠ 12 by omega, ↓reduceIte, Rel]
                    intro ctx o; rw [hfr ctx 7 h7]
                    simp [hd, Fits, abs, window h, List.take_of_length_le]
                    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u64, beNat_wire,
                      and_self, and_true, true_and]
                    exact ⟨fun e => e.symm, fun e => e.symm⟩
                  · simp only [show L.val ≠ 12 by omega, ne_eq, not_false_eq_true, ↓reduceIte, Rel]
                    intro ctx o; rw [hfr ctx 7 h7]
                    cases rest with
                    | nil => simp
                    | cons a l =>
                      have hl8 : l.length ≠ 8 := by simp at h9; omega
                      simp [wire, hl8]
                · by_cases h8 : b2.val / 16 = 8
                  · simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
                    simp only [h8, ↓reduceIte]
                    by_cases hr1 : rest.length = 1
                    · obtain ⟨r0, tl, rfl, hd⟩ := cons_of_length (show rest.length = 0 + 1 by omega)
                      have : tl = [] := List.eq_nil_of_length_eq_zero hd
                      subst this
                      simp only [show ¬ L.val ≠ 4 by omega, ↓reduceIte, Rel]
                      intro ctx o; rw [hfr ctx 8 h8]; simp [Fits, abs]
                      exact ⟨fun e => e.symm, fun e => e.symm⟩
                    · simp only [show L.val ≠ 4 by omega, ne_eq, not_false_eq_true, ↓reduceIte, Rel]
                      intro ctx o; rw [hfr ctx 8 h8]
                      match rest, hr1 with
                      | [], _ => simp
                      | [_], hr1 => simp at hr1
                      | _ :: _ :: _, _ => simp
                  · by_cases h15 : b2.val / 16 = 15
                    · simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]
                      simp only [h15, ↓reduceIte, Rel]
                      intro ctx o; rw [hfr ctx 15 h15]
                      have hn : b2.val &&& 15 = b2.val % 16 := Nat.and_two_pow_sub_one_eq_mod b2.val 4
                      simp [Fits, abs, spanned, nibble_val, core.convert.num.FromUsizeU8.from_val_eq,
                        hL, List.take_of_length_le, hn]
                      exact ⟨fun e => e.symm, fun e => e.symm⟩
                    · simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h15, ↓reduceIte, Rel]
                      intro ctx o; rw [hfr ctx (b2.val / 16) rfl]
                      simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h15]

end MptcpOptionDecode
