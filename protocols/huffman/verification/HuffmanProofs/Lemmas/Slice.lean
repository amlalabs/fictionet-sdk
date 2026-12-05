module

public import HuffmanProofs.Effect.Slice
public import HuffmanProofs.Lemmas.DecodeCodec

@[expose] public section

/-! # The slice decoder

`huffman::decode_into coded to` decodes the octets `coded` into the front
of `to` with the same table steps as `Decode::byte`, a nibble at a time,
but writes each symbol as it completes instead of holding it for `next`.

`decode_into_decodeWith` says it is the machine: whenever it does not
stop for room, it gives what `decodeWith` gives on the same octets.
`decode_into_room` says it stops for room only when the string the octets
decode to is longer than `to`.
`decoded_len_decodeWith` says `huffman::decoded_len` gives the length of
`decodeWith`'s symbols, or `decodeWith`'s error. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_huffman
open Fictionet.Spec.Huffman Fictionet.Spec.Huffman.Facts
open HuffmanProofs.Effect

namespace HuffmanRefines

/-- The octets of a slice as spec octets. -/
def octsOf (l : List U8) : List UInt8 := l.map oct

/-- Witness for a successful `decode_into` result. -/
structure SliceOk (data : List UInt8) (room0 : List U8) (n : Usize) (room : Slice U8) where
  written : List U8
  state : Nat
  holds : Holds data (octsOf written) state
  padded : Padded state
  lenEq : n.val = written.length
  roomEq : room.val = written ++ room0.drop written.length

/-- Witness for a padding error at the end of `data`. -/
structure PadErrState (data : List UInt8) (e : huffman.Error) where
  out : List UInt8
  state : Nat
  holds : Holds data out state
  notPadded : ¬ Padded state
  errEq : padErr state = e

/-- Witness that `data` decodes to more symbols than `room0` can hold. -/
structure RoomExceeded (data : List UInt8) (room0 : List U8) where
  out : List UInt8
  rest : Bits
  lenEq : out.length = room0.length + 1
  bitsEq : octetsBits data = huffBits out ++ rest

/-- What `decode_into` gives on the octets `data`, with `room0` the room it was given. -/
def SliceIs (data : List UInt8) (room0 : List U8) :
    core.result.Result Usize huffman.Refusal × Slice U8 → Prop
  | (.Ok n, room) => Nonempty (SliceOk data room0 n room)
  | (.Err (.Coding .PaddingTooLong), _) => Nonempty (PadErrState data .PaddingTooLong)
  | (.Err (.Coding .PaddingNotEos), _) => Nonempty (PadErrState data .PaddingNotEos)
  | (.Err (.Coding .Code), _) => Nonempty (EosInBits data)
  | (.Err .Room, _) => Nonempty (RoomExceeded data room0)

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

/-- Writing the next symbol: the written front grows by it, the rest of the room is as it was. -/
theorem write_next (room0 : List U8) (room : Slice U8) (w : List U8) (x : U8) (put : Usize)
    (hto : room.val = w ++ room0.drop w.length) (hput : put.val = w.length)
    (hroom : w.length < room0.length) :
    (room.set put x).val = (w ++ [x]) ++ room0.drop (w ++ [x]).length := by
  have hd : room0.drop w.length = room0[w.length] :: room0.drop (w.length + 1) := by
    rw [List.drop_eq_getElem_cons hroom]
  rw [Slice.set_val_eq, hto, hput, List.set_append_right _ _ (by simp), Nat.sub_self, hd]
  simp only [List.set_cons_zero, List.length_append, List.length_singleton, List.append_assoc,
    List.singleton_append]

/-- Invariant carried across iterations of `decode_into_loop`. -/
structure DecodeIntoInv (coded room0 : Slice U8) (at_ : Nat) (st : U8)
    (room : Slice U8) (put : Usize) where
  written : List U8
  holds : Holds (octsOf (coded.val.take at_)) (octsOf written) st.val
  putEq : put.val = written.length
  lenLe : written.length ≤ room0.val.length
  roomEq : room.val = written ++ room0.val.drop written.length

/-- Result of advancing `DecodeIntoInv` by one nibble. -/
structure NibbleOk (room0 : List U8) (w : List U8) (st n : Nat)
    (st' : U8) (room' : Slice U8) (put' : Usize) where
  written : List U8
  putEq : put'.val = written.length
  lenLe : written.length ≤ room0.length
  roomEq : room'.val = written ++ room0.drop written.length
  bitsEq : huffBits (octsOf w) ++ pre st ++ bitsOf n 4 = huffBits (octsOf written) ++ pre st'.val

/-- Result of a nibble stopping for room. -/
structure NibbleRoom (room0 : List U8) (w : List U8) (st n : Nat) where
  out : List UInt8
  rest : Bits
  lenEq : out.length = room0.length + 1
  bitsEq : huffBits (octsOf w) ++ pre st ++ bitsOf n 4 = huffBits out ++ rest

/-- Interpret `PutNibbleStep` on a valid buffer prefix for `.Ok`. -/
theorem nibble_step_ok {room0 : List U8} {w : List U8} {st nib mid : U8}
    {room room1 : Slice U8} {put put1 : Usize}
    (hn : nib.val < 16) (hput : put.val = w.length) (hw : w.length ≤ room0.length)
    (hto : room.val = w ++ room0.drop w.length)
    (hstep : PutNibbleStep st nib room put (.Ok mid, room1, put1)) :
    Nonempty (NibbleOk room0 w st.val nib.val mid room1 put1) := by
  have hs := u8_lt st
  have hrow : ∀ s n, rowNat s n = row s n := fun _ _ => rfl
  have hlen : room.val.length = room0.length := by rw [hto]; simp; omega
  rcases hstep with heos | hroom | ⟨nextState, sym, hemit⟩ | ⟨nextState, hstay⟩
  · exact absurd heos.errEq (by simp)
  · exact absurd hroom.errEq (by simp)
  · have hres : mid = nextState := by simpa using hemit.resEq
    have hroomEq : room1 = room.set put sym := hemit.roomEq
    have hputVal : put1.val = put.val + 1 := hemit.putVal
    have hemits := hemit.emits
    have hsymVal := hemit.symVal
    have hstVal := hemit.stateVal
    rw [hrow] at hemits hsymVal hstVal
    have hgo := nibble_go (octsOf w) st.val nib.val hs hn hemit.notFail
    have hsym : emitted (row st.val nib.val) = [oct sym] := by
      simp only [emitted, hemits, ↓reduceIte, oct, hsymVal]
    refine ⟨{
      written := w ++ [sym]
      putEq := by rw [hputVal, hput]; simp
      lenLe := by have := hemit.hasRoom; simp at this ⊢; omega
      roomEq := by
        rw [hroomEq]
        exact write_next room0 room w sym put hto hput (by have := hemit.hasRoom; simp at this ⊢; omega)
      bitsEq := by
        rw [hgo, hres, hstVal, octsOf_append, hsym]
        simp [octsOf]
    }⟩
  · have hres : mid = nextState := by simpa using hstay.resEq
    have hputEq : put1 = put := hstay.putEq
    have hroomEq : room1 = room := hstay.roomEq
    have hnoEmit := hstay.noEmit
    have hstVal := hstay.stateVal
    rw [hrow] at hnoEmit hstVal
    have hgo := nibble_go (octsOf w) st.val nib.val hs hn hstay.notFail
    have hno : emitted (row st.val nib.val) = [] := by
      simp [emitted, hnoEmit]
    refine ⟨{
      written := w
      putEq := by rw [hputEq, hput]
      lenLe := hw
      roomEq := by rw [hroomEq, hto]
      bitsEq := by rw [hgo, hres, hstVal, hno, List.append_nil]
    }⟩

/-- Interpret `PutNibbleStep` on a valid buffer prefix for `.Err`. -/
theorem nibble_step_err {room0 : List U8} {w : List U8} {st nib : U8}
    {room room1 : Slice U8} {put put1 : Usize} {e : huffman.Refusal}
    (hn : nib.val < 16) (hput : put.val = w.length) (hw : w.length ≤ room0.length)
    (hto : room.val = w ++ room0.drop w.length)
    (hstep : PutNibbleStep st nib room put (.Err e, room1, put1)) :
    (e = .Coding .Code ∧ ∃ r, pre st.val ++ bitsOf nib.val 4 = symBits eos ++ r) ∨
      (e = .Room ∧ Nonempty (NibbleRoom room0 w st.val nib.val)) := by
  have hs := u8_lt st
  have hrow : ∀ s n, rowNat s n = row s n := fun _ _ => rfl
  have hlen : room.val.length = room0.length := by rw [hto]; simp; omega
  rcases hstep with heos | hroom | ⟨_, _, hemit⟩ | ⟨_, hstay⟩
  · have hres : e = .Coding .Code := by simpa using heos.errEq
    exact Or.inl ⟨hres, nibble_eos (octsOf w) st.val nib.val hs hn heos.isFail⟩
  · have hres : e = .Room := by simpa using hroom.errEq
    have hemits := hroom.emits
    rw [hrow] at hemits
    have hgo := nibble_go (octsOf w) st.val nib.val hs hn hroom.notFail
    refine Or.inr ⟨hres, ⟨{
      out := octsOf w ++ emitted (row st.val nib.val)
      rest := pre (row st.val nib.val % 256)
      lenEq := by
        have hfull := hroom.full
        simp only [emitted, hemits, ↓reduceIte, List.length_append, octsOf_length,
          List.length_singleton]
        simp at hfull
        omega
      bitsEq := hgo
    }⟩⟩
  · exact absurd hemit.resEq (by simp)
  · exact absurd hstay.resEq (by simp)

/-- What `decode_into` gives, in the terms of `Holds`. -/
theorem decode_into_spec (coded room : Slice U8) :
    ∃ r, huffman.decode_into coded room = ok r ∧ SliceIs (octsOf coded.val) room.val r := by
  apply decode_into_effect coded room
    (fun at_ st r put => Nonempty (DecodeIntoInv coded room at_ st r put))
    (SliceIs (octsOf coded.val) room.val)
  · refine {
      doneOk := ?_
      doneErr := ?_
      highErr := ?_
      lowErr := ?_
      bothOk := ?_
    }
    · intro st r put ⟨inv⟩ hp
      have hh : Holds (octsOf coded.val) (octsOf inv.written) st.val := by
        simpa only [Slice.length, List.take_length] using inv.holds
      exact ⟨{
        written := inv.written
        state := st.val
        holds := hh
        padded := hp
        lenEq := inv.putEq
        roomEq := inv.roomEq
      }⟩
    · intro st r put ⟨inv⟩ hnp
      have hh : Holds (octsOf coded.val) (octsOf inv.written) st.val := by
        simpa only [Slice.length, List.take_length] using inv.holds
      change SliceIs (octsOf coded.val) room.val (.Err (.Coding (padErr st.val)), r)
      rcases padErr_cases st.val with he | he <;> rw [he] <;>
        exact ⟨{
          out := octsOf inv.written
          state := st.val
          holds := hh
          notPadded := hnp
          errEq := he
        }⟩
    · intro at_ hlt st nib1 r put e1 room1 put1 ⟨inv⟩ hn1 hstep1
      have hbl := u8_lt coded.val[at_]
      have hbits := bits_around coded.val at_ hlt
      rw [inv.holds.2] at hbits
      rcases nibble_step_err (by rw [hn1]; omega) inv.putEq inv.lenLe inv.roomEq hstep1 with
        ⟨rfl, res, hre⟩ | ⟨rfl, ⟨nr⟩⟩
      · rw [hn1] at hre
        refine ⟨{
          out := octsOf inv.written
          rem := res
          more := bitsOf (coded.val[at_].val % 16) 4 ++ octetsBits (octsOf (coded.val.drop (at_ + 1)))
          bitsEq := by
            rw [hbits, List.append_assoc (huffBits _) (pre _), hre]
            simp [List.append_assoc]
        }⟩
      · have hnb := nr.bitsEq
        rw [← hn1] at hbits
        refine ⟨{
          out := nr.out
          rest := nr.rest ++ bitsOf (coded.val[at_].val % 16) 4 ++
            octetsBits (octsOf (coded.val.drop (at_ + 1)))
          lenEq := nr.lenEq
          bitsEq := by
            rw [hbits, hnb]
            simp [List.append_assoc]
        }⟩
    · intro at_ hlt st nib1 mid nib2 r room1 put put1 e2 room2 put2 ⟨inv⟩ hn1 hn2 hstep1 hstep2
      have hbl := u8_lt coded.val[at_]
      have hbits := bits_around coded.val at_ hlt
      rw [inv.holds.2] at hbits
      obtain ⟨ok1⟩ := nibble_step_ok (by rw [hn1]; omega) inv.putEq inv.lenLe inv.roomEq hstep1
      have hb1 := ok1.bitsEq
      rw [← hn1] at hbits
      rcases nibble_step_err (by rw [hn2]; omega) ok1.putEq ok1.lenLe ok1.roomEq hstep2 with
        ⟨rfl, res, hre⟩ | ⟨rfl, ⟨nr⟩⟩
      · rw [hn2] at hre
        refine ⟨{
          out := octsOf ok1.written
          rem := res
          more := octetsBits (octsOf (coded.val.drop (at_ + 1)))
          bitsEq := by rw [hbits, hb1, List.append_assoc (huffBits _) (pre _), hre]
        }⟩
      · have hnb := nr.bitsEq
        rw [← hn2] at hbits
        refine ⟨{
          out := nr.out
          rest := nr.rest ++ octetsBits (octsOf (coded.val.drop (at_ + 1)))
          lenEq := nr.lenEq
          bitsEq := by rw [hbits, hb1, hnb, List.append_assoc]
        }⟩
    · intro at_ hlt st nib1 mid nib2 next r room1 room2 put put1 put2 ⟨inv⟩ hn1 hn2 hstep1 hstep2
      have hbl := u8_lt coded.val[at_]
      obtain ⟨ok1⟩ := nibble_step_ok (by rw [hn1]; omega) inv.putEq inv.lenLe inv.roomEq hstep1
      obtain ⟨ok2⟩ := nibble_step_ok (by rw [hn2]; omega) ok1.putEq ok1.lenLe ok1.roomEq hstep2
      have hb1 := ok1.bitsEq
      have hb2 := ok2.bitsEq
      have hpfx : octetsBits (octsOf (coded.val.take (at_ + 1))) =
          huffBits (octsOf inv.written) ++ pre st.val ++ bitsOf nib1.val 4 ++
            bitsOf nib2.val 4 := by
        rw [hn1, hn2, take_succ_octs coded.val at_ hlt, octetsBits_append, inv.holds.2, octetsBits_cons,
          byteBits_nibbles, oct_toNat]
        simp [octetsBits, List.append_assoc]
      exact ⟨{
        written := ok2.written
        holds := ⟨u8_lt next, by rw [hpfx, hb1, hb2]⟩
        putEq := ok2.putEq
        lenLe := ok2.lenLe
        roomEq := ok2.roomEq
      }⟩
  · exact ⟨{
      written := []
      holds := by simpa [octsOf] using holds_nil
      putEq := rfl
      lenLe := by simp
      roomEq := by simp
    }⟩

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

/-- Outcome of `decode_into` compared with `decodeWith`. -/
structure DecodeIntoOk (coded room : Slice U8)
    (r : core.result.Result Usize huffman.Refusal × Slice U8) where
  n : Usize
  written : List U8
  resEq : r.1 = .Ok n
  lenEq : n.val = written.length
  roomEq : r.2.val = written ++ room.val.drop written.length
  decodeEq : decodeWith (octsOf coded.val) = .ok (octsOf written)

/-- Named case split for `decode_into` vs `decodeWith`. -/
inductive DecodeIntoWithCase (coded room : Slice U8)
    (r : core.result.Result Usize huffman.Refusal × Slice U8) : Prop where
  | room (h : r.1 = .Err .Room)
  | ok (h : Nonempty (DecodeIntoOk coded room r))
  | err (e : huffman.Error) (resEq : r.1 = .Err (.Coding e))
      (decodeEq : decodeWith (octsOf coded.val) = .error (errorOf e))

theorem decode_into_outcome (coded room : Slice U8) :
    ∃ r, huffman.decode_into coded room = ok r ∧ DecodeIntoWithCase coded room r := by
  obtain ⟨⟨res, room'⟩, hr, hs⟩ := decode_into_spec coded room
  refine ⟨_, hr, ?_⟩
  rcases decodeWith_outcome (octsOf coded.val) with ⟨out, st, hd, hh⟩ | ⟨hd, ⟨tr⟩⟩
  · rcases res with n | (e | _)
    · obtain ⟨okw⟩ := hs
      obtain ⟨ho, hpre⟩ := holds_unique hh okw.holds
      have hp' : Padded st := (pre_padding st hh.1).2 (hpre ▸ (pre_padding okw.state okw.holds.1).1 okw.padded)
      exact .ok ⟨{
        n := n
        written := okw.written
        resEq := rfl
        lenEq := okw.lenEq
        roomEq := okw.roomEq
        decodeEq := by rw [hd, ← ho]; simp [hp']
      }⟩
    · cases e with
      | Code =>
        obtain ⟨eosw⟩ := hs
        exact (holds_not_eos hh eosw.bitsEq).elim
      | PaddingTooLong =>
        obtain ⟨pw⟩ := hs
        obtain ⟨_, hpre⟩ := holds_unique hh pw.holds
        have hp' : ¬ Padded st := fun h =>
          pw.notPadded ((pre_padding pw.state pw.holds.1).2 (hpre ▸ (pre_padding st hh.1).1 h))
        exact .err .PaddingTooLong rfl (by rw [hd, ← pw.errEq, padErr_of_pre hh.1 pw.holds.1 hpre]; simp [hp'])
      | PaddingNotEos =>
        obtain ⟨pw⟩ := hs
        obtain ⟨_, hpre⟩ := holds_unique hh pw.holds
        have hp' : ¬ Padded st := fun h =>
          pw.notPadded ((pre_padding pw.state pw.holds.1).2 (hpre ▸ (pre_padding st hh.1).1 h))
        exact .err .PaddingNotEos rfl (by rw [hd, ← pw.errEq, padErr_of_pre hh.1 pw.holds.1 hpre]; simp [hp'])
    · exact .room rfl
  · rcases res with n | (e | _)
    · obtain ⟨okw⟩ := hs
      exact (holds_not_eos okw.holds tr.bitsEq).elim
    · cases e with
      | Code => exact .err .Code rfl (by rw [hd]; rfl)
      | PaddingTooLong =>
        obtain ⟨pw⟩ := hs
        exact (holds_not_eos pw.holds tr.bitsEq).elim
      | PaddingNotEos =>
        obtain ⟨pw⟩ := hs
        exact (holds_not_eos pw.holds tr.bitsEq).elim
    · exact .room rfl

/-- Unless it stops for room, `decode_into` is the machine: on the octets
`coded` it gives `decodeWith`'s symbols, at the front of `to`, or
`decodeWith`'s error. -/
theorem decode_into_decodeWith (coded room : Slice U8) :
    ∃ r, huffman.decode_into coded room = ok r ∧
      (r.1 = .Err .Room ∨
        (∃ n w, r.1 = .Ok n ∧ n.val = w.length ∧ r.2.val = w ++ room.val.drop w.length ∧
          decodeWith (octsOf coded.val) = .ok (octsOf w)) ∨
        (∃ e, r.1 = .Err (.Coding e) ∧ decodeWith (octsOf coded.val) = .error (errorOf e))) := by
  obtain ⟨r, hr, hcase⟩ := decode_into_outcome coded room
  refine ⟨r, hr, ?_⟩
  rcases hcase with hroom | ⟨⟨okw⟩⟩ | ⟨e, hres, hdec⟩
  · left; exact hroom
  · right; left
    exists okw.n, okw.written
    exact ⟨okw.resEq, okw.lenEq, okw.roomEq, okw.decodeEq⟩
  · right; right; exact ⟨e, hres, hdec⟩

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
  · obtain ⟨rw_⟩ := hs
    exfalso
    have hdec := (decode_obligation _ out).mp hd
    obtain ⟨p, hp, hv⟩ := hdec
    have hpre : huffBits rw_.out ++ rw_.rest = huffBits out ++ p := rw_.bitsEq.symm.trans hp
    have hlt : out.length < rw_.out.length := by have := rw_.lenEq; omega
    have hsplit : rw_.out = rw_.out.take out.length ++ rw_.out.drop out.length :=
      (List.take_append_drop _ _).symm
    have hne : rw_.out.drop out.length ≠ [] := by simp; omega
    obtain ⟨y, ys, hys⟩ := List.exists_cons_of_ne_nil hne
    rw [hsplit, hys, huffBits_append] at hpre
    have hcodes : huffBits (rw_.out.take out.length) ++ (huffBits (y :: ys) ++ rw_.rest) =
        huffBits out ++ p := by simpa [List.append_assoc] using hpre
    have hlen' : (rw_.out.take out.length).length = out.length := by simp; omega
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

/-- Witness for a successful `decoded_len` result. -/
structure LenOk (data : List UInt8) (n : Usize) where
  out : List UInt8
  state : Nat
  holds : Holds data out state
  padded : Padded state
  lenEq : n.val = out.length

/-- What `decoded_len` gives on the octets `data`. -/
def LenIs (data : List UInt8) : core.result.Result Usize huffman.Error → Prop
  | .Ok n => Nonempty (LenOk data n)
  | .Err .PaddingTooLong => Nonempty (PadErrState data .PaddingTooLong)
  | .Err .PaddingNotEos => Nonempty (PadErrState data .PaddingNotEos)
  | .Err .Code => Nonempty (EosInBits data)

/-- Invariant carried across iterations of `decoded_len_loop`. -/
structure DecodedLenInv (coded : Slice U8) (at_ : Nat) (st : U8) (count : Usize) where
  out : List UInt8
  holds : Holds (octsOf (coded.val.take at_)) out st.val
  countEq : count.val = out.length
  roomBound : count.val + 2 * (coded.val.length - at_) ≤ Usize.max

/-- What `decoded_len` gives, in the terms of `Holds`, for octets of which
twice the count fits in a `usize`. -/
theorem decoded_len_spec (coded : Slice U8) (hroom : 2 * coded.val.length ≤ Usize.max) :
    ∃ r, huffman.decoded_len coded = ok r ∧ LenIs (octsOf coded.val) r := by
  apply decoded_len_effect coded
    (fun at_ st count => Nonempty (DecodedLenInv coded at_ st count))
    (LenIs (octsOf coded.val))
  · refine {
      doneOk := ?_
      doneErr := ?_
      highFail := ?_
      lowFail := ?_
      stepBound := ?_
      bothOk := ?_
    }
    · intro st count ⟨inv⟩ hp
      have hh : Holds (octsOf coded.val) inv.out st.val := by
        simpa only [Slice.length, List.take_length] using inv.holds
      exact ⟨{
        out := inv.out
        state := st.val
        holds := hh
        padded := hp
        lenEq := inv.countEq
      }⟩
    · intro st count ⟨inv⟩ hnp
      have hh : Holds (octsOf coded.val) inv.out st.val := by
        simpa only [Slice.length, List.take_length] using inv.holds
      change LenIs (octsOf coded.val) (.Err (padErr st.val))
      rcases padErr_cases st.val with he | he <;> rw [he] <;>
        exact ⟨{
          out := inv.out
          state := st.val
          holds := hh
          notPadded := hnp
          errEq := he
        }⟩
    · intro at_ hlt st count ⟨inv⟩ hr
      have hbl := u8_lt coded.val[at_]
      have hbits := bits_around coded.val at_ hlt
      rw [inv.holds.2] at hbits
      obtain ⟨r, hre⟩ := nibble_eos inv.out st.val (coded.val[at_].val / 16) inv.holds.1 (by omega) hr
      exact ⟨{
        out := inv.out
        rem := r
        more := bitsOf (coded.val[at_].val % 16) 4 ++ octetsBits (octsOf (coded.val.drop (at_ + 1)))
        bitsEq := by
          rw [hbits, List.append_assoc (huffBits _) (pre _), hre]
          simp [List.append_assoc]
      }⟩
    · intro at_ hlt st count ⟨inv⟩ hr1 hr2
      have hbl := u8_lt coded.val[at_]
      have hbits := bits_around coded.val at_ hlt
      rw [inv.holds.2] at hbits
      have hgo := nibble_go inv.out st.val (coded.val[at_].val / 16) inv.holds.1 (by omega) hr1
      have hmidlt : row st.val (coded.val[at_].val / 16) % 256 < 256 := Nat.mod_lt _ (by decide)
      obtain ⟨r2, hre2⟩ := nibble_eos (inv.out ++ emitted (row st.val (coded.val[at_].val / 16)))
        (row st.val (coded.val[at_].val / 16) % 256) (coded.val[at_].val % 16) hmidlt (by omega) hr2
      exact ⟨{
        out := inv.out ++ emitted (row st.val (coded.val[at_].val / 16))
        rem := r2
        more := octetsBits (octsOf (coded.val.drop (at_ + 1)))
        bitsEq := by rw [hbits, hgo, List.append_assoc (huffBits _) (pre _), hre2]
      }⟩
    · intro at_ hlt st count ⟨inv⟩
      have := inv.roomBound
      simp only [Slice.length] at hlt
      omega
    · intro at_ hlt st next count count1 ⟨inv⟩ hr1 hr2 hnext hc1
      have hbl := u8_lt coded.val[at_]
      have hgo := nibble_go inv.out st.val (coded.val[at_].val / 16) inv.holds.1 (by omega) hr1
      have hmidlt : row st.val (coded.val[at_].val / 16) % 256 < 256 := Nat.mod_lt _ (by decide)
      have hgo2 := nibble_go (inv.out ++ emitted (row st.val (coded.val[at_].val / 16)))
        (row st.val (coded.val[at_].val / 16) % 256) (coded.val[at_].val % 16) hmidlt (by omega) hr2
      have hpfx : octetsBits (octsOf (coded.val.take (at_ + 1))) =
          huffBits inv.out ++ pre st.val ++ bitsOf (coded.val[at_].val / 16) 4 ++
            bitsOf (coded.val[at_].val % 16) 4 := by
        rw [take_succ_octs coded.val at_ hlt, octetsBits_append, inv.holds.2, octetsBits_cons,
          byteBits_nibbles, oct_toNat]
        simp [octetsBits, List.append_assoc]
      have hel1 : (emitted (row st.val (coded.val[at_].val / 16))).length =
          if row st.val (coded.val[at_].val / 16) % 256 < 15 then 1 else 0 := by
        unfold emitted; split <;> simp
      have hel2 : (emitted (row (row st.val (coded.val[at_].val / 16) % 256) (coded.val[at_].val % 16))).length =
          if row (row st.val (coded.val[at_].val / 16) % 256) (coded.val[at_].val % 16) % 256 < 15 then 1 else 0 := by
        unfold emitted; split <;> simp
      have hrow : ∀ s n, rowNat s n = row s n := fun _ _ => rfl
      exact ⟨{
        out := inv.out ++ emitted (row st.val (coded.val[at_].val / 16)) ++
          emitted (row (row st.val (coded.val[at_].val / 16) % 256) (coded.val[at_].val % 16))
        holds := ⟨u8_lt next, by rw [hpfx, hgo, hgo2, hnext, hrow, hrow]⟩
        countEq := by
          simp only [List.length_append, hel1, hel2, hc1, inv.countEq, hrow]
        roomBound := by
          have := inv.roomBound
          simp only [Slice.length] at hlt
          rw [hc1, hrow, hrow]
          split <;> split <;> omega
      }⟩
  · exact ⟨{
      out := []
      holds := by simpa [octsOf] using holds_nil
      countEq := rfl
      roomBound := by simp; omega
    }⟩

/-- Named case split for `decoded_len` vs `decodeWith`. -/
inductive DecodedLenWithCase (coded : Slice U8) (r : core.result.Result Usize huffman.Error) : Prop where
  | ok (n : Usize) (out : List UInt8) (resEq : r = .Ok n) (lenEq : n.val = out.length)
      (decodeEq : decodeWith (octsOf coded.val) = .ok out)
  | err (e : huffman.Error) (resEq : r = .Err e)
      (decodeEq : decodeWith (octsOf coded.val) = .error (errorOf e))

theorem decoded_len_outcome (coded : Slice U8) (hroom : 2 * coded.val.length ≤ Usize.max) :
    ∃ r, huffman.decoded_len coded = ok r ∧ DecodedLenWithCase coded r := by
  obtain ⟨res, hr, hs⟩ := decoded_len_spec coded hroom
  refine ⟨res, hr, ?_⟩
  rcases decodeWith_outcome (octsOf coded.val) with ⟨out, st, hd, hh⟩ | ⟨hd, ⟨tr⟩⟩
  · rcases res with n | e
    · obtain ⟨lw⟩ := hs
      obtain ⟨ho, hpre⟩ := holds_unique hh lw.holds
      have hp' : Padded st := (pre_padding st hh.1).2 (hpre ▸ (pre_padding lw.state lw.holds.1).1 lw.padded)
      exact .ok n lw.out rfl lw.lenEq (by rw [hd, ← ho]; simp [hp'])
    · cases e with
      | Code =>
        obtain ⟨eosw⟩ := hs
        exact (holds_not_eos hh eosw.bitsEq).elim
      | PaddingTooLong =>
        obtain ⟨pw⟩ := hs
        obtain ⟨_, hpre⟩ := holds_unique hh pw.holds
        have hp' : ¬ Padded st := fun h =>
          pw.notPadded ((pre_padding pw.state pw.holds.1).2 (hpre ▸ (pre_padding st hh.1).1 h))
        exact .err .PaddingTooLong rfl (by rw [hd, ← pw.errEq, padErr_of_pre hh.1 pw.holds.1 hpre]; simp [hp'])
      | PaddingNotEos =>
        obtain ⟨pw⟩ := hs
        obtain ⟨_, hpre⟩ := holds_unique hh pw.holds
        have hp' : ¬ Padded st := fun h =>
          pw.notPadded ((pre_padding pw.state pw.holds.1).2 (hpre ▸ (pre_padding st hh.1).1 h))
        exact .err .PaddingNotEos rfl (by rw [hd, ← pw.errEq, padErr_of_pre hh.1 pw.holds.1 hpre]; simp [hp'])
  · rcases res with n | e
    · obtain ⟨lw⟩ := hs
      exact (holds_not_eos lw.holds tr.bitsEq).elim
    · cases e with
      | Code => exact .err .Code rfl (by rw [hd]; rfl)
      | PaddingTooLong =>
        obtain ⟨pw⟩ := hs
        exact (holds_not_eos pw.holds tr.bitsEq).elim
      | PaddingNotEos =>
        obtain ⟨pw⟩ := hs
        exact (holds_not_eos pw.holds tr.bitsEq).elim

/-- `decoded_len` is the machine's count: on the octets `coded` it gives the
length of `decodeWith`'s symbols, or `decodeWith`'s error. -/
theorem decoded_len_decodeWith (coded : Slice U8) (hroom : 2 * coded.val.length ≤ Usize.max) :
    ∃ r, huffman.decoded_len coded = ok r ∧
      ((∃ n out, r = .Ok n ∧ n.val = out.length ∧ decodeWith (octsOf coded.val) = .ok out) ∨
        (∃ e, r = .Err e ∧ decodeWith (octsOf coded.val) = .error (errorOf e))) := by
  obtain ⟨r, hr, hcase⟩ := decoded_len_outcome coded hroom
  refine ⟨r, hr, ?_⟩
  cases hcase with
  | ok n out hres hlen hdec =>
    refine Or.inl ⟨n, out, ?_⟩
    exact ⟨hres, hlen, hdec⟩
  | err e hres hdec => exact Or.inr ⟨e, hres, hdec⟩

#print axioms decoded_len_spec
#print axioms decoded_len_decodeWith

end HuffmanRefines
