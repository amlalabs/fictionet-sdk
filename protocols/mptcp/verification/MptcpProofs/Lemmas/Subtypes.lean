import MptcpProofs.Effect.Decode
import MptcpProofs.Lemmas.Decode

/-! # Each MPTCP subtype's decoder against its RFC 8684 layout

Proves `joinEval`, `addAddrEval`, `dssEval`, and `capableEval` (from
`MptcpProofs.Effect.Decode`) against `MptcpSpec.decodeJoin`,
`decodeAddAddr`, `decodeDss`, and `decodeCapable`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp MptcpOptionBytes MptcpProofs.Effect

namespace MptcpOptionDecode

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- An inner decoder's result against the spec's decoder of its subtype. -/
def RelOf {α : Type} (opt : List U8)
    (spec : MptcpSpec.SegFlags → Except MptcpSpec.DecodeError MptcpSpec.MptcpOption)
    (wrap : α → mptcp.MptcpOption) : core.result.Result α mptcp.Error → Prop
  | .Ok v => ∀ ctx o, spec ctx = .ok o ↔ (Fits ctx (wrap v) ∧ o = abs ctx opt (wrap v))
  | .Err _ => ∀ ctx o, spec ctx ≠ .ok o

/-- The fitting segments decode to the value and the others to nothing. -/
theorem iff_of {spec : MptcpSpec.SegFlags → Except MptcpSpec.DecodeError MptcpSpec.MptcpOption}
    {P : MptcpSpec.SegFlags → Prop} {val : MptcpSpec.SegFlags → MptcpSpec.MptcpOption}
    (yes : ∀ ctx, P ctx → spec ctx = .ok (val ctx)) (no : ∀ ctx, ¬ P ctx → ∀ o, spec ctx ≠ .ok o) :
    ∀ ctx o, spec ctx = .ok o ↔ (P ctx ∧ o = val ctx) := by
  intro ctx o
  by_cases hp : P ctx
  · rw [yes ctx hp]
    constructor
    · intro e; cases e; exact ⟨hp, rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  · constructor
    · intro e; exact absurd e (no ctx hp o)
    · rintro ⟨hp', _⟩; exact absurd hp' hp

theorem wire_take (l : List U8) (n : Nat) : wire (l.take n) = (wire l).take n := by
  simp [wire, List.map_take]

theorem wire_drop (l : List U8) (n : Nat) : wire (l.drop n) = (wire l).drop n := by
  simp [wire, List.map_drop]

theorem cons_of_length {rest : List U8} {n : Nat} (h : rest.length = n + 1) :
    ∃ a b, rest = a :: b ∧ b.length = n := by
  cases rest with
  | nil => simp at h
  | cons a b => exact ⟨a, b, rfl, by simpa using h⟩

theorem cast32_of {x : U64} {l : List U8} (h : x.val = Wire.beNat l) (hl : l.length = 4) :
    MptcpSpec.u32 (wire l) = UInt32.ofNat (x.val % 4294967296) := by
  have := cast32_eq h hl
  rw [UScalar.cast_val_eq] at this
  simpa using this.symm

theorem cast16_of {x : U64} {l : List U8} (h : x.val = Wire.beNat l) (hl : l.length = 2) :
    MptcpSpec.u16 (wire l) = UInt16.ofNat (x.val % 65536) := by
  have := cast16_eq h hl
  rw [UScalar.cast_val_eq] at this
  simpa using this.symm

theorem take_all {l : List U8} {n : Nat} (h : l.length = n) : l.take n = l :=
  List.take_of_length_le (by omega)

theorem drop_take {l : List U8} {j w : Nat} (h : l.length = j + w) : (l.drop j).take w = l.drop j :=
  List.take_of_length_le (by simp; omega)

/-! ## MP_JOIN (RFC 8684 §3.2) -/

theorem joinEval_rel {buf : Std.Array U8 40#usize} {k len b2 : U8} {rest : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: rest)) (hL : L.val = rest.length + 3)
    (h40 : rest.length + 3 ≤ 40) :
    RelOf (k :: len :: b2 :: rest)
      (fun ctx => MptcpSpec.decodeJoin ctx (b2.val % 16) (wire rest)) .Join
      (joinEval buf L (b2.val % 16 % 2 == 1) (rest.headD 0#u8)) := by
  unfold joinEval
  by_cases h12 : L.val = 12
  · simp only [h12, ↓reduceIte, RelOf]
    obtain ⟨aid, body, rfl, hb⟩ := cons_of_length (show rest.length = 8 + 1 by omega)
    have h4 : (buf.val.drop 4).take 4 = body.take 4 := by
      simpa using window h 4 4 (by simp; omega)
    have h8 : (buf.val.drop 8).take 4 = body.drop 4 := by
      have := window h 8 4 (by simp; omega)
      simp at this
      exact this.trans (List.take_of_length_le (by simp; omega))
    have e1 := cast32_of (x := beOf buf 4#usize 4#usize) (l := body.take 4) (by simp [h4]) (by simp; omega)
    have e2 := cast32_of (x := beOf buf 8#usize 4#usize) (l := body.drop 4) (by simp [h8]) (by simp; omega)
    rw [wire_take] at e1
    rw [wire_drop] at e2
    apply iff_of
    · rintro ⟨syn, ack, rst⟩ ⟨hs, ha⟩
      simp only at hs ha; subst hs ha
      simp [MptcpSpec.decodeJoin, hb, abs, UScalar.cast_val_eq]
      exact ⟨by simpa [wire] using e1, by simpa [wire] using e2⟩
    · rintro ⟨syn, ack, rst⟩ hn o
      cases syn <;> cases ack <;> simp_all [MptcpSpec.decodeJoin, Fits]
  · by_cases h16 : L.val = 16
    · simp only [h12, h16, ↓reduceIte, RelOf]
      obtain ⟨aid, body, rfl, hb⟩ := cons_of_length (show rest.length = 12 + 1 by omega)
      have ha : (octetsOf 8#usize buf 4#usize (by decide)).val = body.take 8 := by
        simpa using window h 4 8 (by simp; omega)
      have h12' : (buf.val.drop 12).take 4 = body.drop 8 := by
        have := window h 12 4 (by simp; omega)
        simp at this
        exact this.trans (List.take_of_length_le (by simp; omega))
      have e2 := cast32_of (x := beOf buf 12#usize 4#usize) (l := body.drop 8) (by simp [h12']) (by simp; omega)
      rw [wire_drop] at e2
      apply iff_of
      · rintro ⟨syn, ack, rst⟩ ⟨hs, ha'⟩
        simp only at hs ha'; subst hs ha'
        simp [MptcpSpec.decodeJoin, hb, abs, ha, UScalar.cast_val_eq]
        simpa [wire] using e2
      · rintro ⟨syn, ack, rst⟩ hn o
        cases syn <;> cases ack <;> simp_all [MptcpSpec.decodeJoin, Fits]
    · by_cases h24 : L.val = 24
      · simp only [h12, h16, h24, ↓reduceIte, RelOf]
        obtain ⟨r0, body, rfl, hb⟩ := cons_of_length (show rest.length = 20 + 1 by omega)
        have ha : (octetsOf 20#usize buf 4#usize (by decide)).val = body := by
          have := window h 4 20 (by simp; omega)
          simp at this ⊢
          exact this.trans (List.take_of_length_le (by omega))
        apply iff_of
        · rintro ⟨syn, ack, rst⟩ ⟨hs, ha'⟩
          simp only at hs ha'; subst hs ha'
          simp [MptcpSpec.decodeJoin, hb, abs, ha]
        · rintro ⟨syn, ack, rst⟩ hn o
          cases syn <;> cases ack <;> simp_all [MptcpSpec.decodeJoin, Fits]
      · simp only [h12, h16, h24, ↓reduceIte, RelOf]
        rintro ⟨syn, ack, rst⟩ o
        cases rest with
        | nil => cases syn <;> cases ack <;> simp [MptcpSpec.decodeJoin]
        | cons a body =>
          simp only [List.length_cons] at hL
          cases syn <;> cases ack <;> simp [MptcpSpec.decodeJoin]
          all_goals (split <;> first | omega | simp)

/-! ## ADD_ADDR (RFC 8684 §3.4.1) -/

theorem addAddrEval_rel {buf : Std.Array U8 40#usize} {k len b2 : U8} {rest : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: rest)) (hL : L.val = rest.length + 3)
    (h40 : rest.length + 3 ≤ 40) :
    RelOf (k :: len :: b2 :: rest)
      (fun _ => MptcpSpec.decodeAddAddr (b2.val % 16) (wire rest)) .AddAddr
      (addAddrEval buf L (b2.val % 16 % 2 == 1) (rest.headD 0#u8)) := by
  cases rest with
  | nil =>
    have hL3 : L.val = 3 := by simp at hL; omega
    unfold addAddrEval
    cases (b2.val % 16 % 2 == 1) <;>
    · simp only [hL3, ↓reduceIte, show (3 : Nat) < 4 by decide, show (3 : Nat) < 12 by decide,
        ↓reduceDIte, RelOf]
      intro ctx o
      simp [MptcpSpec.decodeAddAddr]
  | cons aid body =>
    simp only [List.length_cons, List.headD_cons] at hL h40 ⊢
    have hL' : L.val = body.length + 4 := by omega
    have hmod : b2.val % 16 % 2 = b2.val % 2 := Nat.mod_mod_of_dvd _ (by decide)
    generalize he : (b2.val % 16 % 2 == 1) = e
    have he2 : (b2.val % 2 == 1) = e := by rw [← hmod, he]
    unfold addAddrEval
    cases e
    · have hlo : b2.val % 2 = 0 := by
        cases h2 : b2.val % 2 with
        | zero => rfl
        | succ m =>
          have : b2.val % 2 = 1 := by omega
          simp [this] at he2
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : L.val < 12
      · simp only [hlt, ↓reduceDIte, RelOf]
        intro ctx o
        simp [MptcpSpec.decodeAddAddr, hlo]
        split_ifs <;> first | omega | simp
      · simp only [hlt, ↓reduceDIte]
        have hap : L.val - 12 = body.length - 8 := by omega
        by_cases h16 : 16 ≤ L.val - 12
        · simp only [h16, ↓reduceDIte]
          by_cases hok : L.val - 12 = 16 ∨ L.val - 12 = 18
          · simp only [hok, ↓reduceDIte, RelOf]
            apply iff_of
            · intro ctx _
              rcases hok with h16e | h18e
              · have hb : body.length = 24 := by omega
                have hwa : (octetsOf 16#usize buf 4#usize (by decide)).val = body.take 16 := by
                  simpa using window h 4 16 (by simp; omega)
                have hwh : (buf.val.drop 20).take 8 = body.drop 16 := by
                  have := window h 20 8 (by simp; omega)
                  simp at this
                  exact this.trans (List.take_of_length_le (by simp; omega))
                have hwh_w : List.take 8 (List.drop 20 (List.map (fun x : U8 => (⟨x.bv⟩ : UInt8)) buf.val)) =
                    List.drop 16 (List.map (fun x : U8 => (⟨x.bv⟩ : UInt8)) body) := by
                  rw [← List.map_drop, ← List.map_drop, ← List.map_take, hwh]
                simp [MptcpSpec.decodeAddAddr, hlo, hb, h16e, abs, hwa, wire_take, wire_drop, hwh_w]
              · have hb : body.length = 26 := by omega
                have hwa : (octetsOf 16#usize buf 4#usize (by decide)).val = body.take 16 := by
                  simpa using window h 4 16 (by simp; omega)
                have hwp : (buf.val.drop 20).take 2 = (body.drop 16).take 2 := by
                  simpa using window h 20 2 (by simp; omega)
                have hwh : (buf.val.drop 22).take 8 = body.drop 18 := by
                  have := window h 22 8 (by simp; omega)
                  simp at this
                  exact this.trans (List.take_of_length_le (by simp; omega))
                have hwh_w : List.take 8 (List.drop 22 (List.map (fun x : U8 => (⟨x.bv⟩ : UInt8)) buf.val)) =
                    List.drop 18 (List.map (fun x : U8 => (⟨x.bv⟩ : UInt8)) body) := by
                  rw [← List.map_drop, ← List.map_drop, ← List.map_take, hwh]
                have ep := cast16_of (x := beOf buf 20#usize 2#usize) (l := (body.drop 16).take 2) (by simp [hwp]) (by simp; omega)
                simp [MptcpSpec.decodeAddAddr, hlo, hb, h18e, abs, hwa, UScalar.cast_val_eq,
                  wire_take, wire_drop, hwh_w]
                refine ⟨by simp [List.take_take], ?_⟩
                rw [List.drop_take]
                simpa [wire, wire_take, wire_drop] using ep
            · intro ctx hn; simp [Fits] at hn
          · simp only [hok, ↓reduceDIte, RelOf]
            intro ctx o
            simp [MptcpSpec.decodeAddAddr, hlo]
            split_ifs <;> first | omega | simp
        · simp only [h16, ↓reduceDIte]
          by_cases hok : L.val - 12 = 4 ∨ L.val - 12 = 6
          · simp only [hok, ↓reduceDIte, RelOf]
            apply iff_of
            · intro ctx _
              rcases hok with h4e | h6e
              · have hb : body.length = 12 := by omega
                have hwa : (octetsOf 4#usize buf 4#usize (by decide)).val = body.take 4 := by
                  simpa using window h 4 4 (by simp; omega)
                have hwh : (buf.val.drop 8).take 8 = body.drop 4 := by
                  have := window h 8 8 (by simp; omega)
                  simp at this
                  exact this.trans (List.take_of_length_le (by simp; omega))
                have hwh_w : List.take 8 (List.drop 8 (List.map (fun x : U8 => (⟨x.bv⟩ : UInt8)) buf.val)) =
                    List.drop 4 (List.map (fun x : U8 => (⟨x.bv⟩ : UInt8)) body) := by
                  rw [← List.map_drop, ← List.map_drop, ← List.map_take, hwh]
                simp [MptcpSpec.decodeAddAddr, hlo, hb, h4e, abs, hwa, wire_take, wire_drop, hwh_w]
              · have hb : body.length = 14 := by omega
                have hwa : (octetsOf 4#usize buf 4#usize (by decide)).val = body.take 4 := by
                  simpa using window h 4 4 (by simp; omega)
                have hwp : (buf.val.drop 8).take 2 = (body.drop 4).take 2 := by
                  simpa using window h 8 2 (by simp; omega)
                have hwh : (buf.val.drop 10).take 8 = body.drop 6 := by
                  have := window h 10 8 (by simp; omega)
                  simp at this
                  exact this.trans (List.take_of_length_le (by simp; omega))
                have hwh_w : List.take 8 (List.drop 10 (List.map (fun x : U8 => (⟨x.bv⟩ : UInt8)) buf.val)) =
                    List.drop 6 (List.map (fun x : U8 => (⟨x.bv⟩ : UInt8)) body) := by
                  rw [← List.map_drop, ← List.map_drop, ← List.map_take, hwh]
                have ep := cast16_of (x := beOf buf 8#usize 2#usize) (l := (body.drop 4).take 2) (by simp [hwp]) (by simp; omega)
                simp [MptcpSpec.decodeAddAddr, hlo, hb, h6e, abs, hwa, UScalar.cast_val_eq,
                  wire_take, wire_drop, hwh_w]
                refine ⟨by simp [List.take_take], ?_⟩
                rw [List.drop_take]
                simpa [wire, wire_take, wire_drop] using ep
            · intro ctx hn; simp [Fits] at hn
          · simp only [hok, ↓reduceDIte, RelOf]
            intro ctx o
            simp [MptcpSpec.decodeAddAddr, hlo]
            split_ifs <;> first | omega | simp
    · have hlo : b2.val % 2 = 1 := by simpa using he2
      simp only [↓reduceIte]
      have hge4 : ¬ L.val < 4 := by omega
      simp only [hge4, ↓reduceDIte]
      have hap : L.val - 4 = body.length := by omega
      by_cases h16 : 16 ≤ L.val - 4
      · simp only [h16, ↓reduceDIte]
        by_cases hok : L.val - 4 = 16 ∨ L.val - 4 = 18
        · simp only [hok, ↓reduceDIte, RelOf]
          apply iff_of
          · intro ctx _
            rcases hok with h16e | h18e
            · have hb : body.length = 16 := by omega
              have hwa : (octetsOf 16#usize buf 4#usize (by decide)).val = body := by
                have := window h 4 16 (by simp; omega)
                simp at this ⊢
                exact this.trans (List.take_of_length_le (by omega))
              simp [MptcpSpec.decodeAddAddr, hlo, hb, h16e, abs, hwa]
            · have hb : body.length = 18 := by omega
              have hwa : (octetsOf 16#usize buf 4#usize (by decide)).val = body.take 16 := by
                simpa using window h 4 16 (by simp; omega)
              have hwp : (buf.val.drop 20).take 2 = body.drop 16 := by
                have := window h 20 2 (by simp; omega)
                simp at this
                exact this.trans (List.take_of_length_le (by simp; omega))
              have ep := cast16_of (x := beOf buf 20#usize 2#usize) (l := body.drop 16) (by simp [hwp]) (by simp; omega)
              simp [MptcpSpec.decodeAddAddr, hlo, hb, h18e, abs, hwa, UScalar.cast_val_eq, wire_take]
              refine ⟨by simp [List.take_take], ?_⟩
              rw [List.take_of_length_le (by simp [hb])]
              simpa [wire, wire_drop] using ep
          · intro ctx hn; simp [Fits] at hn
        · simp only [hok, ↓reduceDIte, RelOf]
          intro ctx o
          simp [MptcpSpec.decodeAddAddr, hlo]
          split_ifs <;> first | omega | simp
      · simp only [h16, ↓reduceDIte]
        by_cases hok : L.val - 4 = 4 ∨ L.val - 4 = 6
        · simp only [hok, ↓reduceDIte, RelOf]
          apply iff_of
          · intro ctx _
            rcases hok with h4e | h6e
            · have hb : body.length = 4 := by omega
              have hwa : (octetsOf 4#usize buf 4#usize (by decide)).val = body := by
                have := window h 4 4 (by simp; omega)
                simp at this ⊢
                exact this.trans (List.take_of_length_le (by omega))
              simp [MptcpSpec.decodeAddAddr, hlo, hb, h4e, abs, hwa]
            · have hb : body.length = 6 := by omega
              have hwa : (octetsOf 4#usize buf 4#usize (by decide)).val = body.take 4 := by
                simpa using window h 4 4 (by simp; omega)
              have hwp : (buf.val.drop 8).take 2 = body.drop 4 := by
                have := window h 8 2 (by simp; omega)
                simp at this
                exact this.trans (List.take_of_length_le (by simp; omega))
              have ep := cast16_of (x := beOf buf 8#usize 2#usize) (l := body.drop 4) (by simp [hwp]) (by simp; omega)
              simp [MptcpSpec.decodeAddAddr, hlo, hb, h6e, abs, hwa, UScalar.cast_val_eq, wire_take]
              refine ⟨by simp [List.take_take], ?_⟩
              rw [List.take_of_length_le (by simp [hb])]
              simpa [wire, wire_drop] using ep
          · intro ctx hn; simp [Fits] at hn
        · simp only [hok, ↓reduceDIte, RelOf]
          intro ctx o
          simp [MptcpSpec.decodeAddAddr, hlo]
          split_ifs <;> first | omega | simp

/-! ## DSS (RFC 8684 §3.3) -/

theorem dssEval_rel {buf : Std.Array U8 40#usize} {k len b2 : U8} {rest : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: rest)) (hL : L.val = rest.length + 3)
    (h40 : rest.length + 3 ≤ 40) :
    RelOf (k :: len :: b2 :: rest) (fun _ => MptcpSpec.decodeDss (wire rest)) .Dss
      (dssEval buf L (rest.headD 0#u8)) := by
  cases rest with
  | nil =>
    have hL3 : L.val = 3 := by simp at hL; omega
    unfold dssEval
    simp only [List.headD_nil, hL3, RelOf]
    have h0 : (0#u8 : U8).val = 0 := rfl
    simp [h0, MptcpSpec.decodeDss]
  | cons fl body =>
    simp only [List.length_cons, List.headD_cons] at hL h40 ⊢
    replace hL : L.val = body.length + 4 := by omega
    unfold dssEval
    rcases (show fl.val % 2 = 0 ∨ fl.val % 2 = 1 by omega) with hA | hA <;>
    rcases (show fl.val / 2 % 2 = 0 ∨ fl.val / 2 % 2 = 1 by omega) with ha | ha <;>
    rcases (show fl.val / 4 % 2 = 0 ∨ fl.val / 4 % 2 = 1 by omega) with hM | hM <;>
    rcases (show fl.val / 8 % 2 = 0 ∨ fl.val / 8 % 2 = 1 by omega) with hm | hm
    all_goals
      simp only [hA, ha, hM, hm, beq_self_eq_true, show ((0 : Nat) == 1) = false from rfl,
        Nat.reduceAdd, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true, sequenceVal]
    all_goals
      first
      | (by_cases hb : body.length = 0
         · simp only [show ¬ L.val ≠ 4 by omega, ↓reduceIte, RelOf]
           apply iff_of
           · intro ctx _
             simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
               MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
           · intro ctx hn; simp [Fits] at hn
         · simp only [show L.val ≠ 4 by omega, ne_eq, not_false_eq_true, ↓reduceIte, RelOf]
           intro ctx o
           simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb])
      | (by_cases hb : body.length = 4
         · simp only [show ¬ L.val ≠ 8 by omega, ↓reduceIte, RelOf]
           apply iff_of
           · intro ctx _
             simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
               MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
             try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
               MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
           · intro ctx hn; simp [Fits] at hn
         · simp only [show L.val ≠ 8 by omega, ne_eq, not_false_eq_true, ↓reduceIte, RelOf]
           intro ctx o
           simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb])
      | (by_cases hb : body.length = 8
         · simp only [show ¬ L.val ≠ 12 by omega, ↓reduceIte, RelOf]
           apply iff_of
           · intro ctx _
             simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
               MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
             try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
               MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
           · intro ctx hn; simp [Fits] at hn
         · simp only [show L.val ≠ 12 by omega, ne_eq, not_false_eq_true, ↓reduceIte, RelOf]
           intro ctx o
           simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb])
      | (by_cases hb1 : body.length = 10
         · simp only [show L.val = 14 by omega, ne_eq, not_true_eq_false, false_and, ↓reduceIte, RelOf]
           apply iff_of
           · intro ctx _
             simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb1, window h, seq, mapping,
               MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
             try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
               MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
           · intro ctx hn; simp [Fits] at hn
         · by_cases hb2 : body.length = 12
           · simp only [show L.val = 16 by omega, show (16 : Nat) ≠ 14 by decide, ne_eq,
               not_true_eq_false, and_false, ↓reduceIte, RelOf]
             apply iff_of
             · intro ctx _
               simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb2, window h, seq, mapping,
                 MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
               try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
                 MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
             · intro ctx hn; simp [Fits] at hn
           · simp only [show L.val ≠ 14 by omega, show L.val ≠ 16 by omega, ne_eq,
               not_false_eq_true, and_self, ↓reduceIte, RelOf]
             intro ctx o
             simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb1, hb2])
      | (by_cases hb1 : body.length = 14
         · simp only [show L.val = 18 by omega, ne_eq, not_true_eq_false, false_and, ↓reduceIte, RelOf]
           apply iff_of
           · intro ctx _
             simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb1, window h, seq, mapping,
               MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
             try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
               MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
           · intro ctx hn; simp [Fits] at hn
         · by_cases hb2 : body.length = 16
           · simp only [show L.val = 20 by omega, show (20 : Nat) ≠ 18 by decide, ne_eq,
               not_true_eq_false, and_false, ↓reduceIte, RelOf]
             apply iff_of
             · intro ctx _
               simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb2, window h, seq, mapping,
                 MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
               try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
                 MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
             · intro ctx hn; simp [Fits] at hn
           · simp only [show L.val ≠ 18 by omega, show L.val ≠ 20 by omega, ne_eq,
               not_false_eq_true, and_self, ↓reduceIte, RelOf]
             intro ctx o
             simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb1, hb2])
      | (by_cases hb1 : body.length = 18
         · simp only [show L.val = 22 by omega, ne_eq, not_true_eq_false, false_and, ↓reduceIte, RelOf]
           apply iff_of
           · intro ctx _
             simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb1, window h, seq, mapping,
               MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
             try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
               MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
           · intro ctx hn; simp [Fits] at hn
         · by_cases hb2 : body.length = 20
           · simp only [show L.val = 24 by omega, show (24 : Nat) ≠ 22 by decide, ne_eq,
               not_true_eq_false, and_false, ↓reduceIte, RelOf]
             apply iff_of
             · intro ctx _
               simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb2, window h, seq, mapping,
                 MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
               try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
                 MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
             · intro ctx hn; simp [Fits] at hn
           · simp only [show L.val ≠ 22 by omega, show L.val ≠ 24 by omega, ne_eq,
               not_false_eq_true, and_self, ↓reduceIte, RelOf]
             intro ctx o
             simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb1, hb2])
      | (by_cases hb1 : body.length = 22
         · simp only [show L.val = 26 by omega, ne_eq, not_true_eq_false, false_and, ↓reduceIte, RelOf]
           apply iff_of
           · intro ctx _
             simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb1, window h, seq, mapping,
               MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
             try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
               MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
           · intro ctx hn; simp [Fits] at hn
         · by_cases hb2 : body.length = 24
           · simp only [show L.val = 28 by omega, show (28 : Nat) ≠ 26 by decide, ne_eq,
               not_true_eq_false, and_false, ↓reduceIte, RelOf]
             apply iff_of
             · intro ctx _
               simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb2, window h, seq, mapping,
                 MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
               try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
                 MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
             · intro ctx hn; simp [Fits] at hn
           · simp only [show L.val ≠ 26 by omega, show L.val ≠ 28 by omega, ne_eq,
               not_false_eq_true, and_self, ↓reduceIte, RelOf]
             intro ctx o
             simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb1, hb2])

/-! ## MP_CAPABLE (RFC 8684 §3.1, RFC 6824 §3.1) -/

theorem capableEval_rel {buf : Std.Array U8 40#usize} {k len b2 : U8} {rest : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: rest)) (hL : L.val = rest.length + 3)
    (h40 : rest.length + 3 ≤ 40) (ver : U8) (hv : ver.val = b2.val % 16) :
    RelOf (k :: len :: b2 :: rest)
      (fun ctx => MptcpSpec.decodeCapable ctx (b2.val % 16) (wire rest)) .Capable
      (capableEval buf L ver (rest.headD 0#u8)) := by
  rw [← hv]
  cases rest with
  | nil =>
    have h0 : (0#u8 : U8).val = 0 := rfl
    have hA0 : (0#u8 &&& mptcp.algorithm.ALL_V0).val = 0 := by
      rw [u8_and_mod _ _ 6 (by rw [alg_all_v0_eq]; rfl)]; rfl
    have hA1 : (0#u8 &&& mptcp.algorithm.ALL).val = 0 := by
      rw [u8_and_mod _ _ 5 (by rw [alg_all_eq]; rfl)]; rfl
    unfold capableEval
    by_cases hv0 : ver.val = 0 <;>
    · simp only [List.headD_nil, hv0, ↓reduceIte, h0, hA0, hA1, RelOf]
      intro ctx o
      simp [MptcpSpec.decodeCapable]
  | cons fl body =>
    simp only [List.length_cons, List.headD_cons] at hL h40 ⊢
    replace hL : L.val = body.length + 4 := by omega
    have hAll : (fl &&& mptcp.algorithm.ALL).val = fl.val % 32 :=
      u8_and_mod fl _ 5 (by rw [alg_all_eq]; rfl)
    have hAll0 : (fl &&& mptcp.algorithm.ALL_V0).val = fl.val % 64 :=
      u8_and_mod fl _ 6 (by rw [alg_all_v0_eq]; rfl)
    unfold capableEval capableKeysEval
    by_cases hB : fl.val / 64 % 2 = 1
    · simp only [hB, ↓reduceIte, RelOf]
      rintro ⟨syn, ack, rst⟩ o
      by_cases hv0 : ver.val = 0 <;> cases syn <;> cases ack <;>
        (simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV0, MptcpSpec.flagsV1, hv0, hB];
         try (split_ifs <;> simp))
    · simp only [hB, ↓reduceIte]
      have hB0 : fl.val / 64 % 2 = 0 := by omega
      by_cases hv0 : ver.val = 0
      · simp only [hv0, ↓reduceIte, hAll0, show ¬ (1 < (0 : Nat)) by decide, false_and]
        by_cases halg : fl.val % 64 = 0
        · simp only [halg, ↓reduceIte, RelOf]
          rintro ⟨syn, ack, rst⟩ o
          cases syn <;> cases ack <;>
            simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV0, hv0, hB0, halg]
        · simp only [halg, ↓reduceIte]
          by_cases h8 : body.length = 8
          · simp only [show L.val = 12 by omega, show (12 : Nat) ≠ 4 by decide, ↓reduceIte,
              Bool.not_true, and_false, RelOf]
            apply iff_of
            · rintro ⟨syn, ack, rst⟩ hf
              simp [Fits, hv0] at hf; subst hf
              cases ack <;>
              · simp [MptcpSpec.decodeCapable, abs, capable, flags0, hv0, hB0, halg, h8, hAll0,
                  window h, MptcpSpec.flagsV0, List.take_of_length_le, u64_ofNat_mod]
                try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u64, beNat_wire,
                  and_self, and_true, true_and]
            · rintro ⟨syn, ack, rst⟩ hn o
              cases syn <;> cases ack <;> simp [Fits, hv0] at hn <;>
                simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV0, hv0, hB0, halg, h8]
          · by_cases h16 : body.length = 16
            · simp only [show L.val = 20 by omega, show (20 : Nat) ≠ 4 by decide,
                show (20 : Nat) ≠ 12 by decide, ↓reduceIte, Bool.not_true, and_false, RelOf]
              apply iff_of
              · rintro ⟨syn, ack, rst⟩ hf
                simp [Fits, hv0] at hf; obtain ⟨rfl, rfl⟩ := hf
                simp [MptcpSpec.decodeCapable, abs, capable, flags0, hv0, hB0, halg, h16, hAll0,
                  window h, MptcpSpec.flagsV0, List.take_of_length_le, u64_ofNat_mod]
                try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u64, beNat_wire,
                  and_self, and_true, true_and]
              · rintro ⟨syn, ack, rst⟩ hn o
                cases syn <;> cases ack <;> simp [Fits, hv0] at hn <;>
                  simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV0, hv0, hB0, halg, h16]
            · have hn12 : L.val ≠ 12 := by omega
              have hn20 : L.val ≠ 20 := by omega
              by_cases h0 : L.val = 4 <;> by_cases h22 : L.val = 22 <;> by_cases h24 : L.val = 24 <;>
              · simp only [h0, hn12, hn20, h22, h24, ↓reduceIte, Bool.not_false, and_true, RelOf]
                rintro ⟨syn, ack, rst⟩ o
                cases syn <;> cases ack <;>
                  simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV0, hv0, hB0, halg, h8, h16]
      · simp only [hv0, ↓reduceIte, hAll]
        by_cases halg : fl.val % 32 = 0
        · simp only [halg, ↓reduceIte, RelOf]
          rintro ⟨syn, ack, rst⟩ o
          cases syn <;> cases ack <;>
            (simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, hv0, hB0, halg];
             try (split_ifs <;> simp))
        · simp only [halg, ↓reduceIte]
          by_cases hgt : 1 < ver.val
          · by_cases h0 : body.length = 0
            · simp only [show L.val = 4 by omega, ne_self_iff_false, not_true_eq_false, and_false,
                false_and, Bool.not_false, ↓reduceIte, RelOf]
              apply iff_of
              · rintro ⟨syn, ack, rst⟩ hf
                simp [Fits, hv0] at hf; obtain ⟨rfl, rfl⟩ := hf
                simp [MptcpSpec.decodeCapable, abs, capable, flags1, hv0, hB0, halg, h0, hAll,
                  MptcpSpec.flagsV1]
              · rintro ⟨syn, ack, rst⟩ hn o
                have hv1 : ver.val ≠ 1 := by omega
                cases syn <;> cases ack <;> simp [Fits, hv0] at hn <;>
                  (simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, hv0, hv1, hB0, halg, h0];
                   try (split_ifs <;> first | omega | simp))
            · simp only [hgt, show L.val ≠ 4 by omega, ne_eq, not_false_eq_true, true_and, and_self, ↓reduceIte, RelOf]
              have hv1 : ver.val ≠ 1 := by omega
              rintro ⟨syn, ack, rst⟩ o
              cases syn <;> cases ack <;>
                (simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, hv0, hv1, hB0, halg, h0];
                 try (split_ifs <;> first | omega | simp))
          · have hv1 : ver.val = 1 := by omega
            simp only [hgt, false_and, ↓reduceIte]
            by_cases h0 : body.length = 0
            · simp only [show L.val = 4 by omega, ↓reduceIte, RelOf]
              apply iff_of
              · rintro ⟨syn, ack, rst⟩ hf
                simp [Fits, hv1] at hf; obtain ⟨rfl, rfl⟩ := hf
                simp [MptcpSpec.decodeCapable, abs, capable, flags1, hv1, hB0, halg, h0, hAll,
                  MptcpSpec.flagsV1]
              · rintro ⟨syn, ack, rst⟩ hn o
                cases syn <;> cases ack <;> simp [Fits, hv1] at hn <;>
                  simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, hv1, hB0, halg, h0]
            · by_cases h8 : body.length = 8
              · simp only [show L.val = 12 by omega, show (12 : Nat) ≠ 4 by decide, ↓reduceIte, RelOf]
                apply iff_of
                · rintro ⟨syn, ack, rst⟩ hf
                  simp [Fits, hv1] at hf; obtain ⟨rfl, rfl⟩ := hf
                  simp [MptcpSpec.decodeCapable, abs, capable, flags1, hv1, hB0, halg, h8, hAll,
                    window h, MptcpSpec.flagsV1, List.take_of_length_le, u64_ofNat_mod]
                  try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u64, beNat_wire,
                    and_self, and_true, true_and]
                · rintro ⟨syn, ack, rst⟩ hn o
                  cases syn <;> cases ack <;> simp [Fits, hv1] at hn <;>
                    simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, hv1, hB0, halg, h8]
              · by_cases h16 : body.length = 16
                · simp only [show L.val = 20 by omega, show (20 : Nat) ≠ 4 by decide,
                    show (20 : Nat) ≠ 12 by decide, ↓reduceIte, RelOf]
                  apply iff_of
                  · rintro ⟨syn, ack, rst⟩ hf
                    simp [Fits, hv1] at hf; obtain ⟨rfl, rfl⟩ := hf
                    simp [MptcpSpec.decodeCapable, abs, capable, flags1, hv1, hB0, halg, h16, hAll,
                      window h, MptcpSpec.flagsV1, List.take_of_length_le, u64_ofNat_mod]
                    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u64, beNat_wire,
                      and_self, and_true, true_and]
                  · rintro ⟨syn, ack, rst⟩ hn o
                    cases syn <;> cases ack <;> simp [Fits, hv1] at hn <;>
                      simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, hv1, hB0, halg, h16]
                · by_cases h18 : body.length = 18
                  · simp only [show L.val = 22 by omega, show (22 : Nat) ≠ 4 by decide,
                      show (22 : Nat) ≠ 12 by decide, show (22 : Nat) ≠ 20 by decide, ↓reduceIte, RelOf]
                    apply iff_of
                    · rintro ⟨syn, ack, rst⟩ hf
                      simp [Fits, hv1] at hf; obtain ⟨rfl, rfl⟩ := hf
                      simp [MptcpSpec.decodeCapable, abs, capable, flags1, hv1, hB0, halg, h18, hAll,
                        window h, MptcpSpec.flagsV1, List.take_of_length_le, u16_ofNat_mod,
                        u64_ofNat_mod]
                      try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u16, MptcpSpec.u64,
                        beNat_wire, and_self, and_true, true_and]
                    · rintro ⟨syn, ack, rst⟩ hn o
                      cases syn <;> cases ack <;> simp [Fits, hv1] at hn <;>
                        simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, hv1, hB0, halg, h18]
                  · by_cases h20 : body.length = 20
                    · simp only [show L.val = 24 by omega, show (24 : Nat) ≠ 4 by decide,
                        show (24 : Nat) ≠ 12 by decide, show (24 : Nat) ≠ 20 by decide,
                        show (24 : Nat) ≠ 22 by decide, ↓reduceIte, RelOf]
                      apply iff_of
                      · rintro ⟨syn, ack, rst⟩ hf
                        simp [Fits, hv1] at hf; obtain ⟨rfl, rfl⟩ := hf
                        simp [MptcpSpec.decodeCapable, abs, capable, flags1, hv1, hB0, halg, h20, hAll,
                          window h, MptcpSpec.flagsV1, List.take_of_length_le, u16_ofNat_mod,
                          u64_ofNat_mod]
                        try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u16, MptcpSpec.u64,
                          beNat_wire, and_self, and_true, true_and]
                      · rintro ⟨syn, ack, rst⟩ hn o
                        cases syn <;> cases ack <;> simp [Fits, hv1] at hn <;>
                          simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, hv1, hB0, halg, h20]
                    · simp only [show L.val ≠ 4 by omega, show L.val ≠ 12 by omega,
                        show L.val ≠ 20 by omega, show L.val ≠ 22 by omega, show L.val ≠ 24 by omega,
                        ↓reduceIte, RelOf]
                      rintro ⟨syn, ack, rst⟩ o
                      cases syn <;> cases ack <;>
                        simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, hv1, hB0, halg, h0, h8, h16, h18, h20]

end MptcpOptionDecode
