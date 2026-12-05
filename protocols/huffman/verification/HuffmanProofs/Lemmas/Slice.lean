module

public import HuffmanProofs.Lemmas.DecodeCodec

@[expose] public section

/-! # The slice decoder

`huffman::decode_into coded to` decodes the octets `coded` into the front
of `to` with the same table steps as `Decode::byte`, a nibble at a time,
but writes each symbol as it completes instead of holding it for `next`.

`decode_into_spec` says what it gives, in the terms of `Holds` (the bits of
the octets are the codes of the symbols, then the bits of the state):

- `Ok n`: the octets decode to the `n` symbols now at the front of `to`, in
  a padded state, and the octets of `to` after them are as they were;
- `Coding PaddingTooLong` or `Coding PaddingNotEos`: the octets end in an
  unpadded state, the error `padErr` of it;
- `Coding Code`: EOS is among the bits;
- `Room`: the bits start with the codes of more symbols than `to` holds.

`decode_into_decodeWith` then says it is the machine: whenever it does not
stop for room, it gives what `decodeWith` (`new`, every octet through
`byte` and its symbols through `next`, then `end`) gives on the same octets.
`decode_into_room` says it stops for room only when the string the octets
decode to is longer than `to`.

`huffman::decoded_len` takes the same table steps and writes nothing:
`decoded_len_decodeWith` says it gives the length of `decodeWith`'s symbols,
or `decodeWith`'s error. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts

namespace HuffmanRefines

/-- The octets of a slice as spec octets. -/
def octsOf (l : List U8) : List UInt8 := l.map oct

/-- What `decode_into` gives on the octets `data`, with `to0` the room it
was given. -/
def SliceIs (data : List UInt8) (room0 : List U8) :
    core.result.Result Usize huffman.Refusal × Slice U8 → Prop
  | (.Ok n, room) => ∃ w s, Holds data (octsOf w) s ∧ Padded s ∧ n.val = w.length ∧
      room.val = w ++ room0.drop w.length
  | (.Err (.Coding .PaddingTooLong), _) =>
      ∃ out s, Holds data out s ∧ ¬ Padded s ∧ padErr s = .PaddingTooLong
  | (.Err (.Coding .PaddingNotEos), _) =>
      ∃ out s, Holds data out s ∧ ¬ Padded s ∧ padErr s = .PaddingNotEos
  | (.Err (.Coding .Code), _) =>
      ∃ out r more, octetsBits data = huffBits out ++ (symBits eos ++ r) ++ more
  | (.Err .Room, _) =>
      ∃ out rest, out.length = room0.length + 1 ∧ octetsBits data = huffBits out ++ rest

theorem octsOf_append (a b : List U8) : octsOf (a ++ b) = octsOf a ++ octsOf b := by
  simp [octsOf]

theorem octsOf_length (a : List U8) : (octsOf a).length = a.length := by simp [octsOf]

/-- The bits of a slice around its octet `k`. -/
theorem bits_around (l : List U8) (k : Nat) (hk : k < l.length) :
    octetsBits (octsOf l) =
      octetsBits (octsOf (l.take k)) ++ bitsOf (l[k].val / 16) 4 ++ bitsOf (l[k].val % 16) 4 ++
        octetsBits (octsOf (l.drop (k + 1))) := by
  have hl : l = l.take k ++ l[k] :: l.drop (k + 1) := by simp
  conv => lhs; rw [hl]
  rw [octsOf_append, octetsBits_append]
  simp only [octsOf, List.map_cons]
  rw [octetsBits_cons, byteBits_nibbles, oct_toNat]
  simp [List.append_assoc]

theorem take_succ_octs (l : List U8) (k : Nat) (hk : k < l.length) :
    octsOf (l.take (k + 1)) = octsOf (l.take k) ++ [oct l[k]] := by
  unfold octsOf
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]

/-- Writing the next symbol: the written front grows by it, the rest of the
room is as it was. -/
theorem write_next (room0 : List U8) (room : Slice U8) (w : List U8) (x : U8) (put : Usize)
    (hto : room.val = w ++ room0.drop w.length) (hput : put.val = w.length)
    (hroom : w.length < room0.length) :
    (room.set put x).val = (w ++ [x]) ++ room0.drop (w ++ [x]).length := by
  have hd : room0.drop w.length = room0[w.length] :: room0.drop (w.length + 1) := by
    rw [List.drop_eq_getElem_cons hroom]
  rw [Slice.set_val_eq, hto, hput, List.set_append_right _ _ (by simp), Nat.sub_self, hd]
  simp only [List.set_cons_zero, List.length_append, List.length_singleton, List.append_assoc,
    List.singleton_append]

/-- The symbol a row (not 65535, below 15) completed, as the translation
reads it. -/
theorem emitted_some (r : U16) (i : U16) (hi : i.val = r.val / 2 ^ 8) (hs : r.val % 256 < 15) :
    emitted r.val = [oct (UScalar.cast .U8 i)] := by
  simp only [emitted, hs, ↓reduceIte, oct, cast_u8_of_u16, hi]
  rfl

theorem emitted_none (r : U16) (hs : ¬ r.val % 256 < 15) : emitted r.val = [] := by
  simp [emitted, hs]

/-- What one nibble does from state `st`, with the symbols `w` written in
room `room0`: the state reached and the symbols written then, EOS, or a
symbol that does not fit. -/
def NibbleIs (room0 : List U8) (w : List U8) (st n : Nat) :
    core.result.Result U8 huffman.Refusal × Slice U8 × Usize → Prop
  | (.Ok st', room', put') => ∃ w', put'.val = w'.length ∧ w'.length ≤ room0.length ∧
      room'.val = w' ++ room0.drop w'.length ∧
      huffBits (octsOf w) ++ pre st ++ bitsOf n 4 = huffBits (octsOf w') ++ pre st'.val
  | (.Err (.Coding .Code), _, _) => ∃ r, pre st ++ bitsOf n 4 = symBits eos ++ r
  | (.Err .Room, _, _) => ∃ out rest, out.length = room0.length + 1 ∧
      huffBits (octsOf w) ++ pre st ++ bitsOf n 4 = huffBits out ++ rest
  | _ => False

/-- `put_nibble` is one row of the table, its symbol written at `put`. -/
theorem put_nibble_spec (st nib : U8) (hn : nib.val < 16) (room0 : List U8) (room : Slice U8)
    (w : List U8) (put : Usize) (hput : put.val = w.length) (hw : w.length ≤ room0.length)
    (hto : room.val = w ++ room0.drop w.length) :
    ∃ r, huffman.put_nibble st nib room put = ok r ∧ NibbleIs room0 w st.val nib.val r := by
  have hs := u8_lt st
  unfold huffman.put_nibble
  obtain ⟨reached, hrow, hrv⟩ := row_spec st nib hn
  simp only [hrow, bind_ok]
  by_cases hr : row st.val nib.val = 65535
  · have : reached = huffman.FAIL := by
      rw [fail_eq]; exact UScalar.val_eq_imp _ _ (by rw [hrv, hr]; rfl)
    simp only [this, ↓reduceIte]
    obtain ⟨r, hre⟩ := nibble_eos (octsOf w) st.val nib.val hs hn hr
    exact ⟨_, rfl, r, hre⟩
  have hgo := nibble_go (octsOf w) st.val nib.val hs hn hr
  rw [← hrv] at hgo hr
  have hne : reached ≠ huffman.FAIL := by
    rw [fail_eq]; intro h; apply hr; rw [h]; rfl
  simp only [hne, ↓reduceIte]
  obtain ⟨e, he, hev⟩ := emits_spec reached
  simp only [he, bind_ok]
  have hst' : (UScalar.cast .U8 reached).val = reached.val % 256 := cast_u8_of_u16 reached
  have hlen : room.val.length = room0.length := by rw [hto]; simp; omega
  by_cases hs1 : reached.val % 256 < 15
  · have hne0 : (e != 0#usize) = true := by
      simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at hev; simp [hs1] at hev
    simp only [hne0, ↓reduceIte]
    obtain ⟨i2, hi2, hi2v, _⟩ := ok_of_spec (U16.ShiftRight_IScalar_spec reached 8#i32 (by decide)
      (by decide))
    have h8 : (8#i32).toNat = 8 := rfl
    rw [h8, Nat.shiftRight_eq_div_pow] at hi2v
    by_cases hfull : put ≥ Slice.len room
    · have hfv : room.val.length ≤ put.val := by
        have := (UScalar.le_equiv _ _).mp hfull; simpa using this
      simp only [hfull, ↓reduceIte]
      refine ⟨_, rfl, octsOf w ++ emitted reached.val, pre (reached.val % 256), ?_, hgo⟩
      rw [emitted_some reached i2 hi2v hs1]
      simp [octsOf_length]
      omega
    · have hfv : put.val < room.val.length := by
        have h := fun h => hfull ((UScalar.le_equiv _ _).mpr h)
        simp at h; omega
      simp only [hfull, ↓reduceIte, hi2, bind_ok, lift]
      obtain ⟨s, hsu, hsv⟩ := ok_of_spec (Slice.update_spec room put (UScalar.cast .U8 i2)
        (by simpa using hfv))
      obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Usize.add_spec (x := put) (y := 1#usize)
        (by have h := room.property; have h1 : (1#usize).val = 1 := rfl; omega))
      simp only [hsu, hp1, bind_ok]
      refine ⟨_, rfl, w ++ [UScalar.cast .U8 i2], ?_, ?_, ?_, ?_⟩
      · rw [hp1v]; simp [hput]
      · simp; omega
      · rw [hsv]; exact write_next room0 room w _ put hto hput (by omega)
      · rw [hgo, hst', octsOf_append, emitted_some reached i2 hi2v hs1]
        simp [octsOf]
  · have he0 : (e != 0#usize) = false := by
      simp only [bne_eq_false_iff_eq]; apply UScalar.val_eq_imp; rw [hev]; simp [hs1]
    simp only [he0, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    refine ⟨_, rfl, w, hput, hw, hto, ?_⟩
    rw [hgo, hst', emitted_none reached hs1, List.append_nil]

/-- The loop, from octet `at` with the symbols `w` written and state `st`. -/
theorem decode_into_loop_spec (coded room0 : Slice U8) :
    ∀ (k : Nat) (at_ put : Usize) (st : U8) (room : Slice U8) (w : List U8),
      coded.val.length - at_.val ≤ k → at_.val ≤ coded.val.length →
      Holds (octsOf (coded.val.take at_.val)) (octsOf w) st.val →
      put.val = w.length → w.length ≤ room0.val.length → room.val = w ++ room0.val.drop w.length →
      ∃ r, huffman.decode_into_loop coded room st put at_ = ok r ∧
        SliceIs (octsOf coded.val) room0.val r := by
  intro k
  induction k with
  | zero =>
    intro at_ put st room w hk hat hh hput hw hto
    have hend : at_.val = coded.val.length := by omega
    rw [huffman.decode_into_loop]
    have hlt : ¬ at_ < Slice.len coded := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    simp only [hlt, ↓reduceIte, padding_state_spec, bind_ok]
    rw [hend, List.take_length] at hh
    by_cases hp : Padded st.val
    · simp only [hp, ↓reduceIte]
      exact ⟨_, rfl, w, st.val, hh, hp, hput, hto⟩
    · simp only [hp, ↓reduceIte]
      rcases padErr_cases st.val with he | he <;> rw [he] <;>
        exact ⟨_, rfl, octsOf w, st.val, hh, hp, he⟩
  | succ k ih =>
    intro at_ put st room w hk hat hh hput hw hto
    rw [huffman.decode_into_loop]
    by_cases hlt' : at_.val < coded.val.length
    swap
    · have hend : at_.val = coded.val.length := by omega
      have hlt : ¬ at_ < Slice.len coded := by
        intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
      simp only [hlt, ↓reduceIte, padding_state_spec, bind_ok]
      rw [hend, List.take_length] at hh
      by_cases hp : Padded st.val
      · simp only [hp, ↓reduceIte]
        exact ⟨_, rfl, w, st.val, hh, hp, hput, hto⟩
      · simp only [hp, ↓reduceIte]
        rcases padErr_cases st.val with he | he <;> rw [he] <;>
          exact ⟨_, rfl, octsOf w, st.val, hh, hp, he⟩
    have hlt : at_ < Slice.len coded := (UScalar.lt_equiv _ _).mpr (by simpa using hlt')
    simp only [hlt, ↓reduceIte]
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec coded at_ (by simpa using hlt'))
    have hbl := u8_lt b
    obtain ⟨hst, hhb⟩ := hh
    have hbits := bits_around coded.val at_.val hlt'
    rw [← hbv, hhb] at hbits
    have hpfx : octetsBits (octsOf (coded.val.take (at_.val + 1))) =
        huffBits (octsOf w) ++ pre st.val ++ bitsOf (b.val / 16) 4 ++ bitsOf (b.val % 16) 4 := by
      rw [take_succ_octs coded.val at_.val hlt', octetsBits_append, hhb, octetsBits_cons,
        byteBits_nibbles, oct_toNat, ← hbv]
      simp [octetsBits, List.append_assoc]
    obtain ⟨n1, hn1, hn1v, _⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec b 4#i32 (by decide)
      (by decide))
    have h4 : (4#i32).toNat = 4 := rfl
    rw [h4, Nat.shiftRight_eq_div_pow] at hn1v
    have hn1v' : n1.val = b.val / 16 := by rw [hn1v]
    have hlo : (b &&& 15#u8).val = b.val % 16 := by
      rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod b.val 4
    obtain ⟨⟨res1, room1, half⟩, hp1, hs1⟩ :=
      put_nibble_spec st n1 (by rw [hn1v']; omega) room0.val room w put hput hw hto
    rw [hn1v'] at hs1
    rcases res1 with mid | e1
    · obtain ⟨w1, hhalf, hw1, hto1, hstep1⟩ := hs1
      obtain ⟨⟨res2, room2, whole⟩, hp2, hs2⟩ :=
        put_nibble_spec mid (b &&& 15#u8) (by rw [hlo]; omega) room0.val room1 w1 half hhalf hw1 hto1
      rw [hlo] at hs2
      simp only [hb, hn1, hp1, lift, bind_ok]
      change ∃ r, (Aeneas.Std.bind (huffman.put_nibble mid (b &&& 15#u8) room1 half) _) = ok r ∧ _
      rw [hp2, bind_ok]
      rcases res2 with next | e2
      · obtain ⟨w2, hwhole, hw2, hto2, hstep2⟩ := hs2
        obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize)
          (by have h := coded.property; have h1 : (1#usize).val = 1 := rfl; omega))
        have hat1v' : at1.val = at_.val + 1 := by rw [hat1v]; rfl
        change ∃ r, (Aeneas.Std.bind (at_ + 1#usize) _) = ok r ∧ _
        rw [hat1, bind_ok]
        refine ih at1 whole next room2 w2 (by omega) (by omega) ⟨u8_lt next, ?_⟩ hwhole hw2 hto2
        rw [hat1v', hpfx, hstep1, hstep2]
      · cases e2 with
        | Coding c =>
          cases c with
          | Code =>
            obtain ⟨r, hre⟩ := hs2
            refine ⟨_, rfl, octsOf w1, r, octetsBits (octsOf (coded.val.drop (at_.val + 1))), ?_⟩
            rw [hbits, hstep1, List.append_assoc (huffBits _) (pre _), hre]
          | PaddingTooLong => exact hs2.elim
          | PaddingNotEos => exact hs2.elim
        | Room =>
          obtain ⟨out, rest, hlen, hre⟩ := hs2
          refine ⟨_, rfl, out, rest ++ octetsBits (octsOf (coded.val.drop (at_.val + 1))), hlen, ?_⟩
          rw [hbits, hstep1, hre, List.append_assoc]
    · simp only [hb, hn1, hp1, bind_ok]
      cases e1 with
      | Coding c =>
        cases c with
        | Code =>
          obtain ⟨r, hre⟩ := hs1
          refine ⟨_, rfl, octsOf w, r,
            bitsOf (b.val % 16) 4 ++ octetsBits (octsOf (coded.val.drop (at_.val + 1))), ?_⟩
          rw [hbits, List.append_assoc (huffBits _) (pre _), hre]
          simp [List.append_assoc]
        | PaddingTooLong => exact hs1.elim
        | PaddingNotEos => exact hs1.elim
      | Room =>
        obtain ⟨out, rest, hlen, hre⟩ := hs1
        refine ⟨_, rfl, out,
          rest ++ bitsOf (b.val % 16) 4 ++ octetsBits (octsOf (coded.val.drop (at_.val + 1))),
          hlen, ?_⟩
        rw [hbits, hre]
        simp [List.append_assoc]

/-- What `decode_into` gives, in the terms of `Holds`. -/
theorem decode_into_spec (coded room : Slice U8) :
    ∃ r, huffman.decode_into coded room = ok r ∧ SliceIs (octsOf coded.val) room.val r := by
  unfold huffman.decode_into
  exact decode_into_loop_spec coded room _ 0#usize 0#usize 0#u8 room [] le_rfl (by simp)
    (by simpa [octsOf] using holds_nil) rfl (by simp) (by simp)

/-- Two readings of the same bits as codes then a state are the same. -/
theorem holds_unique {data out out' : List UInt8} {s s' : Nat} (h : Holds data out s)
    (h' : Holds data out' s') : out = out' ∧ pre s = pre s' := by
  have := segment_unique (out.map octetSym) (out'.map octetSym) (pre s) (pre s')
    (pre_incomplete s h.1) (pre_incomplete s' h'.1) (h.2.symm.trans h'.2)
  refine ⟨?_, this.2⟩
  have hinj : Function.Injective octetSym := by
    intro x y hxy
    have := congrArg Fin.val hxy
    simp [octetSym] at this
    exact UInt8.toNat_inj.mp this
  exact map_inj hinj this.1

/-- EOS among the bits never reads as codes then a state. -/
theorem holds_not_eos {data out out' : List UInt8} {s : Nat} {r more : Bits}
    (h : Holds data out s) (he : octetsBits data = huffBits out' ++ (symBits eos ++ r) ++ more) :
    False := by
  apply eos_not_octets (out'.map octetSym) (out.map octetSym) (r ++ more) (pre s)
    (eos_not_mem_octets out) (pre_incomplete s h.1)
  have e := he.symm.trans h.2
  simp only [huffBits, List.append_assoc] at e
  exact e

/-- Unless it stops for room, `decode_into` is the machine: on the octets
`coded` it gives `decodeWith`'s symbols, at the front of `to`, or
`decodeWith`'s error. -/
theorem decode_into_decodeWith (coded room : Slice U8) :
    ∃ r, huffman.decode_into coded room = ok r ∧
      (r.1 = .Err .Room ∨
        (∃ n w, r.1 = .Ok n ∧ n.val = w.length ∧ r.2.val = w ++ room.val.drop w.length ∧
          decodeWith (octsOf coded.val) = .ok (octsOf w)) ∨
        (∃ e, r.1 = .Err (.Coding e) ∧ decodeWith (octsOf coded.val) = .error (errorOf e))) := by
  obtain ⟨⟨res, room'⟩, hr, hs⟩ := decode_into_spec coded room
  refine ⟨_, hr, ?_⟩
  rcases decodeWith_cases (octsOf coded.val) with ⟨out, st, hd, hh⟩ | ⟨hd, out', r', more, hb⟩
  · rcases res with n | (e | _)
    · obtain ⟨w, s, hw, hp, hn, hto⟩ := hs
      obtain ⟨ho, hpre⟩ := holds_unique hh hw
      have hp' : Padded st := (pre_padding st hh.1).2 (hpre ▸ (pre_padding s hw.1).1 hp)
      refine Or.inr (Or.inl ⟨n, w, rfl, hn, hto, ?_⟩)
      rw [hd, ← ho]; simp [hp']
    · cases e with
      | Code =>
        obtain ⟨o, r, m, he⟩ := hs
        exact (holds_not_eos hh he).elim
      | PaddingTooLong =>
        obtain ⟨o, s, hw, hp, he⟩ := hs
        obtain ⟨_, hpre⟩ := holds_unique hh hw
        have hp' : ¬ Padded st := fun h =>
          hp ((pre_padding s hw.1).2 (hpre ▸ (pre_padding st hh.1).1 h))
        refine Or.inr (Or.inr ⟨.PaddingTooLong, rfl, ?_⟩)
        rw [hd, ← he, padErr_of_pre hh.1 hw.1 hpre]; simp [hp']
      | PaddingNotEos =>
        obtain ⟨o, s, hw, hp, he⟩ := hs
        obtain ⟨_, hpre⟩ := holds_unique hh hw
        have hp' : ¬ Padded st := fun h =>
          hp ((pre_padding s hw.1).2 (hpre ▸ (pre_padding st hh.1).1 h))
        refine Or.inr (Or.inr ⟨.PaddingNotEos, rfl, ?_⟩)
        rw [hd, ← he, padErr_of_pre hh.1 hw.1 hpre]; simp [hp']
    · exact Or.inl rfl
  · rcases res with n | (e | _)
    · obtain ⟨w, s, hw, _, _, _⟩ := hs
      exact (holds_not_eos hw hb).elim
    · cases e with
      | Code => exact Or.inr (Or.inr ⟨.Code, rfl, by rw [hd]; rfl⟩)
      | PaddingTooLong =>
        obtain ⟨o, s, hw, _⟩ := hs
        exact (holds_not_eos hw hb).elim
      | PaddingNotEos =>
        obtain ⟨o, s, hw, _⟩ := hs
        exact (holds_not_eos hw hb).elim
    · exact Or.inl rfl

/-- `decode_into` stops for room only when the octets decode to a string
longer than the room. -/
theorem decode_into_room (coded room : Slice U8) (out : List UInt8)
    (hd : decodeWith (octsOf coded.val) = .ok out) (hroom : out.length ≤ room.val.length) :
    ∃ r, huffman.decode_into coded room = ok r ∧ r.1 ≠ .Err .Room := by
  obtain ⟨⟨res, room'⟩, hr, hs⟩ := decode_into_spec coded room
  refine ⟨_, hr, ?_⟩
  rcases res with n | (e | _)
  · simp
  · simp
  · obtain ⟨o, rest, hlen, hbits⟩ := hs
    exfalso
    have hdec := (decode_obligation _ out).mp hd
    obtain ⟨p, hp, hv⟩ := hdec
    -- the codes of `o` are a prefix of the codes of `out` then valid padding
    have hpre : huffBits o ++ rest = huffBits out ++ p := hbits.symm.trans hp
    have hlt : out.length < o.length := by omega
    have hsplit : o = o.take out.length ++ o.drop out.length := (List.take_append_drop _ _).symm
    have hne : o.drop out.length ≠ [] := by simp; omega
    obtain ⟨y, ys, hys⟩ := List.exists_cons_of_ne_nil hne
    rw [hsplit, hys, huffBits_append] at hpre
    -- the first `out.length` codes are the same symbols
    have hcodes : huffBits (o.take out.length) ++ (huffBits (y :: ys) ++ rest) =
        huffBits out ++ p := by simpa [List.append_assoc] using hpre
    have hlen' : (o.take out.length).length = out.length := by simp; omega
    have heq : ∀ (a b : List UInt8) (x y : Bits), a.length = b.length →
        huffBits a ++ x = huffBits b ++ y → a = b ∧ x = y := by
      intro a
      induction a with
      | nil => intro b x y hl h; cases b with
        | nil => simpa using h
        | cons _ _ => simp at hl
      | cons c a ih =>
        intro b x y hl h
        cases b with
        | nil => simp at hl
        | cons d b =>
          simp only [huffBits, List.map_cons, symsBits_cons, List.append_assoc] at h
          obtain ⟨hcd, h'⟩ := head_code h
          have hcd' : c = d := by
            have := congrArg Fin.val hcd
            simp [octetSym] at this
            exact UInt8.toNat_inj.mp this
          obtain ⟨rfl, hxy⟩ := ih b x y (by simpa using hl) h'
          exact ⟨by rw [hcd'], hxy⟩
    obtain ⟨_, hrest⟩ := heq _ _ _ _ hlen' hcodes
    -- then a whole code is a prefix of the padding, which is shorter than any code
    have hpad : symBits (octetSym y) <+: symBits eos := by
      have h1 : symBits (octetSym y) <+: p := by
        rw [← hrest]; simp [huffBits, symsBits_cons, List.append_assoc]
      exact h1.trans hv.2
    have := prefix_free (octetSym y) eos hpad
    exact octetSym_ne_eos y this

#print axioms decode_into_spec
#print axioms decode_into_decodeWith
#print axioms decode_into_room

/-! ## The decoded length -/

/-- What `decoded_len` gives on the octets `data`. -/
def LenIs (data : List UInt8) : core.result.Result Usize huffman.Error → Prop
  | .Ok n => ∃ out s, Holds data out s ∧ Padded s ∧ n.val = out.length
  | .Err .PaddingTooLong => ∃ out s, Holds data out s ∧ ¬ Padded s ∧ padErr s = .PaddingTooLong
  | .Err .PaddingNotEos => ∃ out s, Holds data out s ∧ ¬ Padded s ∧ padErr s = .PaddingNotEos
  | .Err .Code => ∃ out r more, octetsBits data = huffBits out ++ (symBits eos ++ r) ++ more

theorem emitted_length (r : U16) (e : Usize) (hev : e.val = if r.val % 256 < 15 then 1 else 0) :
    (emitted r.val).length = e.val := by
  rw [hev]; unfold emitted; split <;> simp

/-- The loop of `decoded_len`, from octet `at` with `out` decoded in state
`st`; `hroom`: two symbols an octet still fit in a `usize`. -/
theorem decoded_len_loop_spec (coded : Slice U8) :
    ∀ (k : Nat) (at_ count : Usize) (st : U8) (out : List UInt8),
      coded.val.length - at_.val ≤ k → at_.val ≤ coded.val.length →
      Holds (octsOf (coded.val.take at_.val)) out st.val → count.val = out.length →
      count.val + 2 * (coded.val.length - at_.val) ≤ Usize.max →
      ∃ r, huffman.decoded_len_loop coded st count at_ = ok r ∧ LenIs (octsOf coded.val) r := by
  intro k
  induction k with
  | zero =>
    intro at_ count st out hk hat hh hc hroom
    have hend : at_.val = coded.val.length := by omega
    rw [huffman.decoded_len_loop]
    have hlt : ¬ at_ < Slice.len coded := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    simp only [hlt, ↓reduceIte, padding_state_spec, bind_ok]
    rw [hend, List.take_length] at hh
    by_cases hp : Padded st.val
    · simp only [hp, ↓reduceIte]
      exact ⟨_, rfl, out, st.val, hh, hp, hc⟩
    · simp only [hp, ↓reduceIte]
      rcases padErr_cases st.val with he | he <;> rw [he] <;>
        exact ⟨_, rfl, out, st.val, hh, hp, he⟩
  | succ k ih =>
    intro at_ count st out hk hat hh hc hroom
    rw [huffman.decoded_len_loop]
    by_cases hlt' : at_.val < coded.val.length
    swap
    · have hend : at_.val = coded.val.length := by omega
      have hlt : ¬ at_ < Slice.len coded := by
        intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
      simp only [hlt, ↓reduceIte, padding_state_spec, bind_ok]
      rw [hend, List.take_length] at hh
      by_cases hp : Padded st.val
      · simp only [hp, ↓reduceIte]
        exact ⟨_, rfl, out, st.val, hh, hp, hc⟩
      · simp only [hp, ↓reduceIte]
        rcases padErr_cases st.val with he | he <;> rw [he] <;>
          exact ⟨_, rfl, out, st.val, hh, hp, he⟩
    have hlt : at_ < Slice.len coded := (UScalar.lt_equiv _ _).mpr (by simpa using hlt')
    simp only [hlt, ↓reduceIte]
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec coded at_ (by simpa using hlt'))
    have hbl := u8_lt b
    obtain ⟨hst, hhb⟩ := hh
    have hbits := bits_around coded.val at_.val hlt'
    rw [← hbv, hhb] at hbits
    have hpfx : octetsBits (octsOf (coded.val.take (at_.val + 1))) =
        huffBits out ++ pre st.val ++ bitsOf (b.val / 16) 4 ++ bitsOf (b.val % 16) 4 := by
      rw [take_succ_octs coded.val at_.val hlt', octetsBits_append, hhb, octetsBits_cons,
        byteBits_nibbles, oct_toNat, ← hbv]
      simp [octetsBits, List.append_assoc]
    obtain ⟨n1, hn1, hn1v, _⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec b 4#i32 (by decide)
      (by decide))
    have h4 : (4#i32).toNat = 4 := rfl
    rw [h4, Nat.shiftRight_eq_div_pow] at hn1v
    obtain ⟨high, hhigh, hhv⟩ := row_spec st n1 (by rw [hn1v]; simp; omega)
    rw [hn1v] at hhv
    simp only [Nat.reducePow] at hhv
    simp only [hb, hn1, hhigh, bind_ok]
    by_cases hr : row st.val (b.val / 16) = 65535
    · -- EOS in the high nibble
      obtain ⟨r, hre⟩ := nibble_eos out st.val (b.val / 16) hst (by omega) hr
      have : high = huffman.FAIL := by
        rw [fail_eq]; exact UScalar.val_eq_imp _ _ (by rw [hhv, hr]; rfl)
      simp only [this, ↓reduceIte]
      refine ⟨_, rfl, out, r,
        bitsOf (b.val % 16) 4 ++ octetsBits (octsOf (coded.val.drop (at_.val + 1))), ?_⟩
      rw [hbits, List.append_assoc (huffBits _) (pre _), hre]
      simp [List.append_assoc]
    have hgo := nibble_go out st.val (b.val / 16) hst (by omega) hr
    rw [← hhv] at hgo hr
    have hne : high ≠ huffman.FAIL := by
      rw [fail_eq]; intro h; apply hr; rw [h]; rfl
    simp only [hne, ↓reduceIte, lift, bind_ok]
    have hlo : (b &&& 15#u8).val = b.val % 16 := by
      rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod b.val 4
    have hmid : (UScalar.cast .U8 high).val = high.val % 256 := cast_u8_of_u16 high
    have hmidlt : high.val % 256 < 256 := Nat.mod_lt _ (by decide)
    obtain ⟨low, hlow, hlv⟩ := row_spec (UScalar.cast .U8 high) (b &&& 15#u8) (by rw [hlo]; omega)
    rw [hmid, hlo] at hlv
    simp only [hlow, bind_ok]
    by_cases hr2 : row (high.val % 256) (b.val % 16) = 65535
    · -- EOS in the low nibble
      obtain ⟨r2, hre2⟩ := nibble_eos (out ++ emitted high.val) (high.val % 256) (b.val % 16)
        hmidlt (by omega) hr2
      have : low = huffman.FAIL := by
        rw [fail_eq]; exact UScalar.val_eq_imp _ _ (by rw [hlv, hr2]; rfl)
      simp only [this, ↓reduceIte]
      refine ⟨_, rfl, out ++ emitted high.val, r2,
        octetsBits (octsOf (coded.val.drop (at_.val + 1))), ?_⟩
      rw [hbits, hgo, List.append_assoc (huffBits _) (pre _), hre2]
    have hgo2 := nibble_go (out ++ emitted high.val) (high.val % 256) (b.val % 16) hmidlt
      (by omega) hr2
    rw [← hlv] at hgo2 hr2
    have hne2 : low ≠ huffman.FAIL := by
      rw [fail_eq]; intro h; apply hr2; rw [h]; rfl
    simp only [hne2, ↓reduceIte]
    obtain ⟨e, he, hev⟩ := emits_spec high
    obtain ⟨e2, he2, he2v⟩ := emits_spec low
    have hel := emitted_length high e hev
    have hel2 := emitted_length low e2 he2v
    have hle1 : e.val ≤ 1 := by rw [hev]; split <;> omega
    have hle2 : e2.val ≤ 1 := by rw [he2v]; split <;> omega
    obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Usize.add_spec (x := e) (y := e2)
      (by omega))
    obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Usize.add_spec (x := count) (y := i6) (by omega))
    have hst1 : (UScalar.cast .U8 low).val = low.val % 256 := cast_u8_of_u16 low
    obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize)
      (by have h := coded.property; have h1 : (1#usize).val = 1 := rfl; omega))
    have hat1v' : at1.val = at_.val + 1 := by rw [hat1v]; rfl
    simp only [he, he2, hi6, hc1, hat1, bind_ok]
    refine ih at1 c1 (UScalar.cast .U8 low) (out ++ emitted high.val ++ emitted low.val)
      (by omega) (by omega) ⟨u8_lt _, ?_⟩ ?_ ?_
    · rw [hat1v', hpfx, hgo, hgo2, hst1]
    · rw [hc1v, hi6v, hc]; simp [hel, hel2]
    · rw [hc1v, hi6v, hat1v']; omega

/-- What `decoded_len` gives, in the terms of `Holds`, for octets of which
twice the count fits in a `usize`. -/
theorem decoded_len_spec (coded : Slice U8) (hroom : 2 * coded.val.length ≤ Usize.max) :
    ∃ r, huffman.decoded_len coded = ok r ∧ LenIs (octsOf coded.val) r := by
  unfold huffman.decoded_len
  exact decoded_len_loop_spec coded _ 0#usize 0#usize 0#u8 [] le_rfl (by simp)
    (by simpa [octsOf] using holds_nil) rfl (by simp; omega)

/-- `decoded_len` is the machine's count: on the octets `coded` it gives the
length of `decodeWith`'s symbols, or `decodeWith`'s error. -/
theorem decoded_len_decodeWith (coded : Slice U8) (hroom : 2 * coded.val.length ≤ Usize.max) :
    ∃ r, huffman.decoded_len coded = ok r ∧
      ((∃ n out, r = .Ok n ∧ n.val = out.length ∧ decodeWith (octsOf coded.val) = .ok out) ∨
        (∃ e, r = .Err e ∧ decodeWith (octsOf coded.val) = .error (errorOf e))) := by
  obtain ⟨res, hr, hs⟩ := decoded_len_spec coded hroom
  refine ⟨_, hr, ?_⟩
  rcases decodeWith_cases (octsOf coded.val) with ⟨out, st, hd, hh⟩ | ⟨hd, out', r', more, hb⟩
  · rcases res with n | e
    · obtain ⟨o, s, hw, hp, hn⟩ := hs
      obtain ⟨ho, hpre⟩ := holds_unique hh hw
      have hp' : Padded st := (pre_padding st hh.1).2 (hpre ▸ (pre_padding s hw.1).1 hp)
      refine Or.inl ⟨n, o, rfl, hn, ?_⟩
      rw [hd, ← ho]; simp [hp']
    · cases e with
      | Code =>
        obtain ⟨o, r, m, he⟩ := hs
        exact (holds_not_eos hh he).elim
      | PaddingTooLong =>
        obtain ⟨o, s, hw, hp, he⟩ := hs
        obtain ⟨_, hpre⟩ := holds_unique hh hw
        have hp' : ¬ Padded st := fun h =>
          hp ((pre_padding s hw.1).2 (hpre ▸ (pre_padding st hh.1).1 h))
        refine Or.inr ⟨.PaddingTooLong, rfl, ?_⟩
        rw [hd, ← he, padErr_of_pre hh.1 hw.1 hpre]; simp [hp']
      | PaddingNotEos =>
        obtain ⟨o, s, hw, hp, he⟩ := hs
        obtain ⟨_, hpre⟩ := holds_unique hh hw
        have hp' : ¬ Padded st := fun h =>
          hp ((pre_padding s hw.1).2 (hpre ▸ (pre_padding st hh.1).1 h))
        refine Or.inr ⟨.PaddingNotEos, rfl, ?_⟩
        rw [hd, ← he, padErr_of_pre hh.1 hw.1 hpre]; simp [hp']
  · rcases res with n | e
    · obtain ⟨o, s, hw, _, _⟩ := hs
      exact (holds_not_eos hw hb).elim
    · cases e with
      | Code => exact Or.inr ⟨.Code, rfl, by rw [hd]; rfl⟩
      | PaddingTooLong =>
        obtain ⟨o, s, hw, _⟩ := hs
        exact (holds_not_eos hw hb).elim
      | PaddingNotEos =>
        obtain ⟨o, s, hw, _⟩ := hs
        exact (holds_not_eos hw hb).elim

#print axioms decoded_len_spec
#print axioms decoded_len_decodeWith

end HuffmanRefines
