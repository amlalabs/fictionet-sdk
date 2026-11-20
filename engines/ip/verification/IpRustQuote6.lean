import IpRustFinish6Walk
import IpRustIcmpArms4c
import IpReassemblyPrefix6

/-! # The packet an IPv6 Packet Too Big names (RFC 8201 4)

`pmtu::Ip::sent_named6` looks for the oldest kept sent packet an ICMPv6
Packet Too Big's quote names, as `IpSpec.receivedPmtu` does with
`s.sent.find? (quoteMatches true q)`.

* `quoteMatches6`: the IPv6 clause of `IpSpec.quoteMatches`, on a quote cut
  to the room the history keeps (`quoteMatches_true`).
* `quoted_protocol6_spec`, `same_after_spec`, `quote_matches6_spec`:
  `quote_matches6` of two slices is `quoteMatches6` of their octets.
* `fixed_match6_spec`: the fixed-header check `sent_matches6` makes first
  passes whenever `quoteMatches6` holds.
* `sent_octets6_spec`: the octets the engine copies out of a kept packet
  are the spec's, when the packet is within the history's room.
* `sent_named6_spec`: the row `sent_named6` returns is the spec's
  `find?`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

open FictionetSpec.Ip (byteAt)

section Quote6

variable {B : Type} (bytes : B → List U8)

/-- The IPv6 clause of `IpSpec.quoteMatches` (RFC 8201 4): the quote `q`,
already cut to the room the history keeps, names the kept octets `p` by the
Version 6, both addresses, the Payload Length, the Next Header and the
quoted upper-layer octets. -/
def quoteMatches6 (q p : List UInt8) : Bool :=
  40 ≤ q.length && byteAt q 0 / 16 == 6 &&
    IpSpec.source6 q == IpSpec.source6 p && IpSpec.destination6 q == IpSpec.destination6 p &&
    IpSpec.payloadLength6 q == IpSpec.payloadLength6 p && byteAt q 6 == byteAt p 6 &&
    (match IpSpec.quotedProtocol6 q, IpSpec.quotedProtocol6 p with
     | some (pr, pos), some (original, start) =>
         pr == original && q.drop pos == (p.drop start).take (q.length - pos)
     | _, _ => true)

theorem quoteMatches_true (quote : List UInt8) (sp : IpSpec.SentPacket) :
    IpSpec.quoteMatches true quote sp = (sp.ipv6 == true && quoteMatches6 (quote.take 1232) sp.bytes) := by
  rfl

/-- `quoted_protocol6` is `IpSpec.quotedProtocol6` of the slice's octets. -/
theorem quoted_protocol6_spec (x : Slice U8) :
    ∃ o, pmtu.quoted_protocol6 x = ok o ∧
      o.map (fun p => (p.1.val, p.2.val)) = IpSpec.quotedProtocol6 (octets x.val) := by
  have xl : (octets x.val).length = x.val.length := octets_length _
  unfold pmtu.quoted_protocol6
  by_cases short : Slice.len x < 40#usize
  · have s' : x.val.length < 40 := short
    refine ⟨none, by simp only [short, ↓reduceIte], ?_⟩
    simp only [IpSpec.quotedProtocol6, xl, Option.map_none]
    rw [ite_eq_right (by omega)]
  · have long : 40 ≤ x.val.length := by
      have : ¬ x.val.length < 40 := short
      omega
    obtain ⟨b0, hb0, b0v⟩ := ok_of_spec (Slice.index_usize_spec x 0#usize
      (by change 0 < x.val.length; omega))
    change b0 = x.val[0] at b0v
    obtain ⟨ver, hver, verv⟩ := ok_of_spec
      (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    have b0' : b0.val = byteAt (octets x.val) 0 := by
      rw [b0v]; exact val_of_octets x.val 0 (by omega)
    have vv : ver.val = byteAt (octets x.val) 0 / 16 := by
      rw [verv.1, Nat.shiftRight_eq_div_pow, b0']; rfl
    by_cases bad : ver != 6#u8
    · have no : byteAt (octets x.val) 0 / 16 ≠ 6 := by
        have : ver.val ≠ 6 := by simpa [u_eq] using bad
        omega
      refine ⟨none, by simp only [short, ↓reduceIte, hb0, hver, bind_ok, bad], ?_⟩
      simp only [IpSpec.quotedProtocol6, Option.map_none]
      rw [ite_eq_right (fun h => no h.2)]
    · have six : byteAt (octets x.val) 0 / 16 = 6 := by
        have : ver.val = 6 := by simpa [u_eq] using bad
        omega
      obtain ⟨first, hf, fv⟩ := ok_of_spec (Slice.index_usize_spec x 6#usize
        (by change 6 < x.val.length; omega))
      change first = x.val[6] at fv
      have first' : first.val = byteAt (octets x.val) 6 := by
        rw [fv]; exact val_of_octets x.val 6 (by omega)
      obtain ⟨parsed, hp, pv⟩ := quoted_upper_spec x first 40#usize
      refine ⟨parsed, by simp only [short, ↓reduceIte, hb0, hver, bind_ok, bad,
        Bool.false_eq_true, hf, hp], ?_⟩
      rw [pv]
      unfold IpSpec.quotedProtocol6
      rw [ite_eq_left ⟨by rw [xl]; exact long, six⟩, first', xl]
      simp only [show (40#usize).val = 40 from rfl]
      apply quotedUpper_fuel <;> simp only [xl] <;> omega

/-- `same_after`'s loop from `k`: the octets compared so far, and those from
`k` to `wanted`. -/
theorem same_after_loop_spec (q sent : Slice U8) (fr start wanted : Usize)
    (inQ : 0 < wanted.val → fr.val + wanted.val ≤ q.val.length)
    (inS : 0 < wanted.val → start.val + wanted.val ≤ sent.val.length) :
    ∀ n (k : Usize) (same : Bool), wanted.val - k.val = n → k.val ≤ wanted.val →
      pmtu.same_after_loop q fr sent start wanted k same =
        ok (same && (List.range' k.val (wanted.val - k.val)).all (fun j =>
          byteAt (octets q.val) (fr.val + j) == byteAt (octets sent.val) (start.val + j)))
  | n, k, same, hn, hk => by
    rw [pmtu.same_after_loop]
    by_cases lt : k < wanted
    · have lt' : k.val < wanted.val := (UScalar.lt_equiv _ _).mp lt
      have inQ' := inQ (by omega)
      have inS' := inS (by omega)
      obtain ⟨i, hi, iv⟩ := ok_of_spec (Usize.add_spec (x := fr) (y := k) (by scalar_tac))
      obtain ⟨x, hx, xv⟩ := ok_of_spec (Slice.index_usize_spec q i (by
        simp [Slice.length]; omega))
      obtain ⟨i2, hi2, i2v⟩ := ok_of_spec (Usize.add_spec (x := start) (y := k) (by scalar_tac))
      obtain ⟨y, hy, yv⟩ := ok_of_spec (Slice.index_usize_spec sent i2 (by
        simp [Slice.length]; omega))
      obtain ⟨k1, hk1, k1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize)
        (by scalar_tac))
      simp at k1v
      have rest := same_after_loop_spec q sent fr start wanted inQ inS (n - 1) k1
        (same && decide (x = y)) (by omega) (by omega)
      simp only [lt, ↓reduceIte, hi, hx, hi2, hy, bind_ok, hk1, rest]
      congr 1
      have r : List.range' k.val (wanted.val - k.val) =
          k.val :: List.range' k1.val (wanted.val - k1.val) := by
        rw [k1v, show wanted.val - k.val = (wanted.val - (k.val + 1)) + 1 by omega,
          List.range'_succ]
      rw [r, List.all_cons, ← Bool.and_assoc]
      congr 2
      have xval : x.val = byteAt (octets q.val) (fr.val + k.val) := by
        rw [xv, ← iv]; exact val_of_octets _ _ (by simp at *; omega)
      have yval : y.val = byteAt (octets sent.val) (start.val + k.val) := by
        rw [yv, ← i2v]; exact val_of_octets _ _ (by simp at *; omega)
      rw [← xval, ← yval]
      by_cases e : x = y
      · simp [e]
      · have : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
        simp [e, this]
    · have ge : wanted.val ≤ k.val := by
        have := (UScalar.lt_equiv _ _).not.mp lt; omega
      simp only [lt, ↓reduceIte]
      simp [show wanted.val - k.val = 0 by omega]
  termination_by n => n
  decreasing_by omega

/-- `same_after`: the quote from `fr` is the kept octets from `start`, as far
as the quote goes (`quoteMatches`'s last clause). -/
theorem same_after_spec (q sent : Slice U8) (fr start : Usize) :
    pmtu.same_after q fr sent start =
      ok ((octets q.val).drop fr.val ==
        ((octets sent.val).drop start.val).take ((octets q.val).length - fr.val)) := by
  have ql : (octets q.val).length = q.val.length := octets_length _
  have sl : (octets sent.val).length = sent.val.length := octets_length _
  unfold pmtu.same_after
  obtain ⟨wanted, hw, wv⟩ : ∃ w : Usize, (if fr < Slice.len q then Slice.len q - fr
      else ok 0#usize) = ok w ∧ w.val = q.val.length - fr.val := by
    by_cases lt : fr < Slice.len q
    · have lt' : fr.val < q.val.length := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨d, hd, dv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len q) (y := fr)
        (by change fr.val ≤ q.val.length; omega))
      exact ⟨d, by simp only [lt, ↓reduceIte, hd], by rw [dv.1]; rfl⟩
    · have ge : q.val.length ≤ fr.val := by
        have := (UScalar.lt_equiv _ _).not.mp lt; change ¬ fr.val < q.val.length at this; omega
      exact ⟨0#usize, by simp only [lt, ↓reduceIte], by rw [show (0#usize : Usize).val = 0 from rfl]; omega⟩
  obtain ⟨avail, ha, av⟩ : ∃ w : Usize, (if start < Slice.len sent then Slice.len sent - start
      else ok 0#usize) = ok w ∧ w.val = sent.val.length - start.val := by
    by_cases lt : start < Slice.len sent
    · have lt' : start.val < sent.val.length := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨d, hd, dv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len sent) (y := start)
        (by change start.val ≤ sent.val.length; omega))
      exact ⟨d, by simp only [lt, ↓reduceIte, hd], by rw [dv.1]; rfl⟩
    · have ge : sent.val.length ≤ start.val := by
        have := (UScalar.lt_equiv _ _).not.mp lt; change ¬ start.val < sent.val.length at this
        omega
      exact ⟨0#usize, by simp only [lt, ↓reduceIte], by rw [show (0#usize : Usize).val = 0 from rfl]; omega⟩
  simp only [hw, ha, bind_ok]
  by_cases short : avail < wanted
  · have s' : avail.val < wanted.val := (UScalar.lt_equiv _ _).mp short
    simp only [short, ↓reduceIte]
    congr 1
    symm
    apply Bool.eq_false_iff.mpr
    intro e
    have len := congrArg List.length (beq_iff_eq.mp e)
    simp only [List.length_drop, List.length_take, ql, sl] at len
    omega
  · have s' : wanted.val ≤ avail.val := by
      have := (UScalar.lt_equiv _ _).not.mp short; omega
    simp only [short, ↓reduceIte]
    by_cases inside : fr.val ≤ q.val.length
    · rw [same_after_loop_spec q sent fr start wanted (fun _ => by omega) (fun _ => by omega) _ 0#usize true
        rfl (by simp)]
      simp only [Bool.true_and, show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
      have pc := payload_clause (octets q.val) (octets sent.val) fr.val start.val
        (sent.val.length - start.val) (by rw [ql]; exact inside)
      rw [List.take_of_length_le (l := (octets sent.val).drop start.val)
        (by simp only [List.length_drop, sl]; omega)] at pc
      rw [pc, wv, ql, sl]
      have room : q.val.length - fr.val ≤ min (start.val + (sent.val.length - start.val))
          sent.val.length - start.val := by omega
      simp only [room, decide_true, Bool.true_and]
    · have z : ¬ (0#usize : Usize) < wanted := by
        intro h
        have := (UScalar.lt_equiv _ _).mp h
        simp at this
        omega
      rw [pmtu.same_after_loop]
      simp only [z, ↓reduceIte]
      congr 1
      symm
      apply beq_iff_eq.mpr
      rw [List.drop_eq_nil_of_le (by rw [ql]; omega), ql, show q.val.length - fr.val = 0 by omega,
        List.take_zero]

/-- `quote_matches6`'s loop over octets 8 to 39 (both addresses). -/
theorem quote_matches6_loop_spec (q sent : Slice U8) (hq : 40 ≤ q.val.length)
    (hs : 40 ≤ sent.val.length) :
    ∀ n (k : Usize) (same : Bool), 40 - k.val = n → k.val ≤ 40 →
      pmtu.quote_matches6_loop q sent k same =
        ok (same && (List.range' k.val (40 - k.val)).all (fun j =>
          byteAt (octets q.val) j == byteAt (octets sent.val) j))
  | n, k, same, hn, hk => by
    rw [pmtu.quote_matches6_loop]
    by_cases lt : k < 40#usize
    · have lt' : k.val < 40 := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨x, hx, xv⟩ := ok_of_spec (Slice.index_usize_spec q k (by
        simp [Slice.length]; omega))
      obtain ⟨y, hy, yv⟩ := ok_of_spec (Slice.index_usize_spec sent k (by
        simp [Slice.length]; omega))
      obtain ⟨k1, hk1, k1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize)
        (by scalar_tac))
      simp at k1v
      have rest := quote_matches6_loop_spec q sent hq hs (n - 1) k1
        (same && decide (x = y)) (by omega) (by omega)
      simp only [lt, ↓reduceIte, hx, hy, bind_ok, hk1, rest]
      congr 1
      have r : List.range' k.val (40 - k.val) = k.val :: List.range' k1.val (40 - k1.val) := by
        rw [k1v, show 40 - k.val = (40 - (k.val + 1)) + 1 by omega, List.range'_succ]
      rw [r, List.all_cons, ← Bool.and_assoc]
      congr 2
      have xval : x.val = byteAt (octets q.val) k.val := by
        rw [xv]; exact val_of_octets _ _ (by omega)
      have yval : y.val = byteAt (octets sent.val) k.val := by
        rw [yv]; exact val_of_octets _ _ (by omega)
      rw [← xval, ← yval]
      by_cases e : x = y
      · simp [e]
      · have : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
        simp [e, this]
    · have ge : 40 ≤ k.val := by
        have := (UScalar.lt_equiv _ _).not.mp lt; simp at this; omega
      simp only [lt, ↓reduceIte]
      simp [show 40 - k.val = 0 by omega]
  termination_by n => n
  decreasing_by omega

theorem byteAt_slice (p : List UInt8) (off n j : Nat) (hj : j < n) :
    byteAt (FictionetSpec.Ip.slice p off n) j = byteAt p (off + j) := by
  unfold byteAt FictionetSpec.Ip.slice
  rw [List.getElem?_take_of_lt hj, List.getElem?_drop]

theorem slice_length (p : List UInt8) (off n : Nat) :
    (FictionetSpec.Ip.slice p off n).length = min n (p.length - off) := by
  simp [FictionetSpec.Ip.slice, Nat.min_comm]

/-- Octets 8 to 39 agree exactly when both addresses do. -/
theorem addresses_iff (Q P : List UInt8) (hq : 40 ≤ Q.length) (hp : 40 ≤ P.length) :
    (List.range' 8 32).all (fun j => byteAt Q j == byteAt P j) =
      (IpSpec.source6 Q == IpSpec.source6 P && IpSpec.destination6 Q == IpSpec.destination6 P) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range'_1, beq_iff_eq, Bool.and_eq_true]
  constructor
  · intro all
    refine ⟨IpSpec.Interface.slice_eq_of_byteAt_eq Q P 8 16 (by omega) (by omega)
        (fun i hi => all (8 + i) ⟨by omega, by omega⟩),
      IpSpec.Interface.slice_eq_of_byteAt_eq Q P 24 16 (by omega) (by omega)
        (fun i hi => all (24 + i) ⟨by omega, by omega⟩)⟩
  · rintro ⟨s, d⟩ j ⟨lo, hi⟩
    by_cases low : j < 24
    · have := congrArg (fun l => byteAt l (j - 8)) s
      simp only [IpSpec.source6] at this
      rwa [byteAt_slice _ _ _ _ (by omega), byteAt_slice _ _ _ _ (by omega),
        show 8 + (j - 8) = j by omega] at this
    · have := congrArg (fun l => byteAt l (j - 24)) d
      simp only [IpSpec.destination6] at this
      rwa [byteAt_slice _ _ _ _ (by omega), byteAt_slice _ _ _ _ (by omega),
        show 24 + (j - 24) = j by omega] at this

/-- A kept packet shorter than a fixed header has addresses no quote of a
fixed header has. -/
theorem short_no_match (Q P : List UInt8) (hq : 40 ≤ Q.length) (hp : P.length < 40) :
    (IpSpec.source6 Q == IpSpec.source6 P && IpSpec.destination6 Q == IpSpec.destination6 P) =
      false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨s, d⟩ := h
  have ls := congrArg List.length s
  have ld := congrArg List.length d
  simp only [IpSpec.source6, IpSpec.destination6, slice_length] at ls ld
  omega

/-- `quote_matches6` of two slices is `quoteMatches6` of their octets. -/
theorem quote_matches6_spec (q sent : Slice U8) :
    pmtu.quote_matches6 q sent = ok (quoteMatches6 (octets q.val) (octets sent.val)) := by
  have ql : (octets q.val).length = q.val.length := octets_length _
  have sl : (octets sent.val).length = sent.val.length := octets_length _
  unfold pmtu.quote_matches6
  by_cases short : (Slice.len q < 40#usize || Slice.len sent < 40#usize) = true
  · simp only [short, ↓reduceIte]
    congr 1
    symm
    simp only [Bool.or_eq_true, decide_eq_true_eq] at short
    by_cases lq : 40 ≤ q.val.length
    · have sp : sent.val.length < 40 := by
        rcases short with s | s
        · have : q.val.length < 40 := s
          omega
        · exact s
      have nm := short_no_match (octets q.val) (octets sent.val) (by rw [ql]; exact lq)
        (by rw [sl]; exact sp)
      have h : (IpSpec.source6 (octets q.val) == IpSpec.source6 (octets sent.val)) = false ∨
          (IpSpec.destination6 (octets q.val) == IpSpec.destination6 (octets sent.val)) =
            false := by
        cases hs : (IpSpec.source6 (octets q.val) == IpSpec.source6 (octets sent.val)) <;>
          cases hd : (IpSpec.destination6 (octets q.val) == IpSpec.destination6 (octets sent.val)) <;>
          simp_all
      rcases h with h | h <;>
        simp only [quoteMatches6, h, Bool.and_false, Bool.false_and]
    · have l : decide (40 ≤ (octets q.val).length) = false := by
        simp only [ql, decide_eq_false_iff_not]; exact lq
      simp only [quoteMatches6, l, Bool.false_and]
  have notShort : 40 ≤ q.val.length ∧ 40 ≤ sent.val.length := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at short
    exact ⟨by have := short.1; change ¬ q.val.length < 40 at this; omega,
      by have := short.2; change ¬ sent.val.length < 40 at this; omega⟩
  simp only [short, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨b0, hb0, b0v⟩ := ok_of_spec (Slice.index_usize_spec q 0#usize
    (by change 0 < q.val.length; omega))
  change b0 = q.val[0] at b0v
  obtain ⟨ver, hver, verv⟩ := ok_of_spec
    (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
  have b0' : b0.val = byteAt (octets q.val) 0 := by
    rw [b0v]; exact val_of_octets q.val 0 (by omega)
  have vv : ver.val = byteAt (octets q.val) 0 / 16 := by
    rw [verv.1, Nat.shiftRight_eq_div_pow, b0']; rfl
  simp only [hb0, hver, bind_ok]
  have l40 : decide (40 ≤ (octets q.val).length) = true := by
    simp only [ql, decide_eq_true_eq]; exact notShort.1
  by_cases bad : ver != 6#u8
  · have no : (byteAt (octets q.val) 0 / 16 == 6) = false := by
      have : ver.val ≠ 6 := by simpa [u_eq] using bad
      simp only [beq_eq_false_iff_ne, ne_eq]; omega
    simp only [bad, ↓reduceIte]
    simp only [quoteMatches6, no, Bool.and_false, Bool.false_and]
  have six : (byteAt (octets q.val) 0 / 16 == 6) = true := by
    have : ver.val = 6 := by simpa [u_eq] using bad
    simp only [beq_iff_eq]; omega
  simp only [bad, Bool.false_eq_true, ↓reduceIte]
  rw [quote_matches6_loop_spec q sent notShort.1 notShort.2 _ 8#usize true rfl (by simp)]
  have addr := addresses_iff (octets q.val) (octets sent.val) (by rw [ql]; exact notShort.1)
    (by rw [sl]; exact notShort.2)
  simp only [Bool.true_and, show (8#usize : Usize).val = 8 from rfl,
    show 40 - 8 = 32 from rfl, addr]
  by_cases same : (IpSpec.source6 (octets q.val) == IpSpec.source6 (octets sent.val) &&
      IpSpec.destination6 (octets q.val) == IpSpec.destination6 (octets sent.val)) = true
  swap
  · simp only [same, Bool.false_eq_true, ↓reduceIte, bind_ok]
    have h : (IpSpec.source6 (octets q.val) == IpSpec.source6 (octets sent.val)) = false ∨
        (IpSpec.destination6 (octets q.val) == IpSpec.destination6 (octets sent.val)) = false := by
      cases hs : (IpSpec.source6 (octets q.val) == IpSpec.source6 (octets sent.val)) <;>
        cases hd : (IpSpec.destination6 (octets q.val) == IpSpec.destination6 (octets sent.val)) <;>
        simp_all
    rcases h with h | h <;>
      simp only [quoteMatches6, h, Bool.and_false, Bool.false_and]
  have hs : (IpSpec.source6 (octets q.val) == IpSpec.source6 (octets sent.val)) = true := by
    simp only [Bool.and_eq_true] at same; exact same.1
  have hd : (IpSpec.destination6 (octets q.val) == IpSpec.destination6 (octets sent.val)) =
      true := by
    simp only [Bool.and_eq_true] at same; exact same.2
  simp only [same, ↓reduceIte, bind_ok]
  obtain ⟨i4, hi4, i4v⟩ := ok_of_spec (Slice.index_usize_spec q 6#usize
    (by change 6 < q.val.length; omega))
  change i4 = q.val[6] at i4v
  obtain ⟨i5, hi5, i5v⟩ := ok_of_spec (Slice.index_usize_spec sent 6#usize
    (by change 6 < sent.val.length; omega))
  change i5 = sent.val[6] at i5v
  have i4' : i4.val = byteAt (octets q.val) 6 := by
    rw [i4v]; exact val_of_octets q.val 6 (by omega)
  have i5' : i5.val = byteAt (octets sent.val) 6 := by
    rw [i5v]; exact val_of_octets sent.val 6 (by omega)
  simp only [hi4, hi5, bind_ok]
  by_cases d6 : i4 != i5
  · have hF : (byteAt (octets q.val) 6 == byteAt (octets sent.val) 6) = false := by
      have : i4.val ≠ i5.val := fun h => by
        have := UScalar.eq_of_val_eq h; simp [this] at d6
      simp only [beq_eq_false_iff_ne, ne_eq]; omega
    simp only [d6, ↓reduceIte]
    simp only [quoteMatches6, hF, Bool.and_false, Bool.false_and]
  have hF : (byteAt (octets q.val) 6 == byteAt (octets sent.val) 6) = true := by
    have : i4.val = i5.val := by simpa using d6
    simp only [beq_iff_eq]; rw [← i4', ← i5', this]
  simp only [d6, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨i6, hi6, i6v⟩ := payload_length6_spec q
  obtain ⟨i7, hi7, i7v⟩ := payload_length6_spec sent
  simp only [hi6, hi7, bind_ok]
  by_cases dl : i6 != i7
  · have hE : (IpSpec.payloadLength6 (octets q.val) == IpSpec.payloadLength6 (octets sent.val)) =
        false := by
      have : i6.val ≠ i7.val := fun h => by
        have := UScalar.eq_of_val_eq h; simp [this] at dl
      simp only [beq_eq_false_iff_ne, ne_eq]; omega
    simp only [dl, ↓reduceIte]
    simp only [quoteMatches6, hE, Bool.and_false, Bool.false_and]
  have hE : (IpSpec.payloadLength6 (octets q.val) == IpSpec.payloadLength6 (octets sent.val)) =
      true := by
    have : i6.val = i7.val := by simpa using dl
    simp only [beq_iff_eq]; rw [← i6v, ← i7v, this]
  simp only [dl, Bool.false_eq_true, ↓reduceIte]
  have reduce : quoteMatches6 (octets q.val) (octets sent.val) =
      (match IpSpec.quotedProtocol6 (octets q.val), IpSpec.quotedProtocol6 (octets sent.val) with
       | some (pr, pos), some (original, start) =>
           pr == original && (octets q.val).drop pos ==
             ((octets sent.val).drop start).take ((octets q.val).length - pos)
       | _, _ => true) := by
    simp only [quoteMatches6, l40, six, hs, hd, hE, hF, Bool.true_and]
  rw [reduce]
  obtain ⟨o, ho, ov⟩ := quoted_protocol6_spec q
  simp only [ho, bind_ok]
  cases o with
  | none =>
    rw [Option.map_none] at ov
    rw [← ov]
  | some found =>
    obtain ⟨o1, ho1, o1v⟩ := quoted_protocol6_spec sent
    simp only [ho1, bind_ok]
    rw [Option.map_some] at ov
    rw [← ov]
    cases o1 with
    | none =>
      rw [Option.map_none] at o1v
      rw [← o1v]
    | some found1 =>
      rw [Option.map_some] at o1v
      rw [← o1v]
      obtain ⟨i8, i9⟩ := found
      obtain ⟨i10, i11⟩ := found1
      show (if (i8 != i10) = true then ok false else pmtu.same_after q i9 sent i11) = _
      dsimp only
      by_cases dp : i8 != i10
      · have : (i8.val == i10.val) = false := by
          have : i8.val ≠ i10.val := fun h => by
            have := UScalar.eq_of_val_eq h; simp [this] at dp
          simpa using this
        simp only [dp, ↓reduceIte, this, Bool.false_and]
      · have ep : (i8.val == i10.val) = true := by
          have : i8.val = i10.val := by simpa using dp
          simp [this]
        simp only [dp, Bool.false_eq_true, ↓reduceIte, ep, Bool.true_and]
        exact same_after_spec q sent i9 i11

/-- `fixed_match6`'s loop over octets `k` to 39. -/
theorem fixed_match6_loop_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) (p : engine.Sent B)
    (pin : SentIn bytes p) (q : Slice U8) (hq : 40 ≤ q.val.length) :
    ∀ n (k : Usize) (same : Bool), 40 - k.val = n → k.val ≤ 40 →
      pmtu.fixed_match6_loop inst.coreconvertAsRefSelfSliceU8Inst q p same k =
        ok (same && (List.range' k.val (40 - k.val)).all (fun j =>
          byteAt (octets q.val) j == byteAt (sentBytes bytes p) j))
  | n, k, same, hn, hk => by
    rw [pmtu.fixed_match6_loop]
    by_cases lt : k < 40#usize
    · have lt' : k.val < 40 := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨x, hx, xv⟩ := ok_of_spec (Slice.index_usize_spec q k (by
        simp [Slice.length]; omega))
      obtain ⟨y, hy, yv⟩ := sent_at_spec bytes laws p pin k
      obtain ⟨k1, hk1, k1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize)
        (by scalar_tac))
      simp at k1v
      have rest := fixed_match6_loop_spec laws p pin q hq (n - 1) k1
        (same && decide (x = y)) (by omega) (by omega)
      simp only [lt, ↓reduceIte, hx, hy, bind_ok, hk1, rest]
      congr 1
      have r : List.range' k.val (40 - k.val) = k.val :: List.range' k1.val (40 - k1.val) := by
        rw [k1v, show 40 - k.val = (40 - (k.val + 1)) + 1 by omega, List.range'_succ]
      rw [r, List.all_cons, ← Bool.and_assoc]
      congr 2
      have xval : x.val = byteAt (octets q.val) k.val := by
        rw [xv]; exact val_of_octets _ _ (by omega)
      rw [← xval, ← yv]
      by_cases e : x = y
      · simp [e]
      · have : x.val ≠ y.val := fun h => e (UScalar.eq_of_val_eq h)
        simp [e, this]
    · have ge : 40 ≤ k.val := by
        have := (UScalar.lt_equiv _ _).not.mp lt; simp at this; omega
      simp only [lt, ↓reduceIte]
      simp [show 40 - k.val = 0 by omega]
  termination_by n => n
  decreasing_by omega

/-- The fixed-header check `sent_matches6` makes before copying a kept packet
out passes whenever the quote names the packet. -/
theorem fixed_match6_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) (p : engine.Sent B)
    (pin : SentIn bytes p) (short : (sentBytes bytes p).length < 2 ^ 32) (q : Slice U8) :
    ∃ b, pmtu.fixed_match6 inst.coreconvertAsRefSelfSliceU8Inst q p = ok b ∧
      (quoteMatches6 (octets q.val) (sentBytes bytes p) = true → b = true) := by
  have ql : (octets q.val).length = q.val.length := octets_length _
  obtain ⟨n, hn, nv⟩ := sent_len_spec (inst := inst) bytes p pin short
  unfold pmtu.fixed_match6
  simp only [hn, bind_ok]
  by_cases sh : (Slice.len q < 40#usize || n < 40#usize) = true
  · refine ⟨false, by simp only [sh, ↓reduceIte], fun hm => ?_⟩
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at sh
    unfold quoteMatches6 at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
    obtain ⟨⟨⟨⟨⟨⟨l40, -⟩, s⟩, d⟩, -⟩, -⟩, -⟩ := hm
    rcases sh with sq | sp
    · have : q.val.length < 40 := sq
      omega
    · have : n.val < 40 := (UScalar.lt_equiv _ _).mp sp
      have := (short_no_match (octets q.val) (sentBytes bytes p) l40 (by omega))
      simp [s, d] at this
  have notShort : 40 ≤ q.val.length ∧ 40 ≤ (sentBytes bytes p).length := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at sh
    have a := sh.1
    change ¬ q.val.length < 40 at a
    have b := (UScalar.lt_equiv _ _).not.mp sh.2
    simp only [show (40#usize : Usize).val = 40 from rfl] at b
    omega
  simp only [sh, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨b0, hb0, b0v⟩ := ok_of_spec (Slice.index_usize_spec q 0#usize
    (by change 0 < q.val.length; omega))
  change b0 = q.val[0] at b0v
  obtain ⟨ver, hver, verv⟩ := ok_of_spec
    (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
  have b0' : b0.val = byteAt (octets q.val) 0 := by
    rw [b0v]; exact val_of_octets q.val 0 (by omega)
  have vv : ver.val = byteAt (octets q.val) 0 / 16 := by
    rw [verv.1, Nat.shiftRight_eq_div_pow, b0']; rfl
  simp only [hb0, hver, bind_ok]
  by_cases bad : ver != 6#u8
  · refine ⟨false, by simp only [bad, ↓reduceIte], fun hm => ?_⟩
    exfalso
    have : ver.val ≠ 6 := by simpa [u_eq] using bad
    unfold quoteMatches6 at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
    omega
  simp only [bad, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨i4, hi4, i4v⟩ := ok_of_spec (Slice.index_usize_spec q 6#usize
    (by change 6 < q.val.length; omega))
  change i4 = q.val[6] at i4v
  obtain ⟨i5, hi5, i5v⟩ := sent_at_spec bytes laws p pin 6#usize
  have loop := fixed_match6_loop_spec bytes laws p pin q notShort.1 _ 8#usize (decide (i4 = i5))
    rfl (by simp)
  refine ⟨decide (i4 = i5) && (List.range' (8#usize : Usize).val (40 - (8#usize : Usize).val)).all
    (fun j => byteAt (octets q.val) j == byteAt (sentBytes bytes p) j),
    by simp only [hi4, hi5, bind_ok, loop], fun hm => ?_⟩
  unfold quoteMatches6 at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, s⟩, d⟩, -⟩, b6⟩, -⟩ := hm
  have addr := addresses_iff (octets q.val) (sentBytes bytes p) (by rw [ql]; exact notShort.1)
    notShort.2
  have i4' : i4.val = byteAt (octets q.val) 6 := by
    rw [i4v]; exact val_of_octets q.val 6 (by omega)
  have e45 : i4 = i5 := UScalar.eq_of_val_eq (by rw [i4', i5v, b6]; rfl)
  simp only [show (8#usize : Usize).val = 8 from rfl, show 40 - 8 = 32 from rfl, addr, s, d,
    beq_self_eq_true, Bool.and_self, e45, decide_true, Bool.true_and]

theorem usize_pow32 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits :=
  Nat.pow_le_pow_right (by norm_num)
    (by simp only [UScalarTy.numBits]; cases System.Platform.numBits_eq <;> simp_all)

theorem usize_max_big : 4294967295 ≤ Usize.max := by scalar_tac

/-- Writing a part of the length of `mid` over it. -/
theorem setSlice_mid {α : Type} (pre mid post s' : List α) (h : s'.length = mid.length) :
    (pre ++ mid ++ post).setSlice! pre.length s' = pre ++ s' ++ post := by
  apply List.ext_getElem?
  intro j
  by_cases a : j < pre.length
  · rw [List.setSlice!_getElem?_prefix _ _ _ _ a,
      List.getElem?_append_left (l₁ := pre ++ mid) (by simp only [List.length_append]; omega),
      List.getElem?_append_left (l₁ := pre ++ s') (by simp only [List.length_append]; omega),
      List.getElem?_append_left (l₁ := pre) a, List.getElem?_append_left (l₁ := pre) a]
  · by_cases b : j < pre.length + mid.length
    · rw [List.setSlice!_getElem?_middle _ _ _ _
          ⟨by omega, by omega, by simp only [List.length_append]; omega⟩,
        List.getElem?_append_left (l₁ := pre ++ s') (by simp only [List.length_append]; omega),
        List.getElem?_append_right (l₁ := pre) (by omega)]
    · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega),
        List.getElem?_append_right (l₁ := pre ++ mid) (by simp only [List.length_append]; omega),
        List.getElem?_append_right (l₁ := pre ++ s') (by simp only [List.length_append]; omega)]
      simp only [List.length_append, h]

/-- The octets `sent_octets6` copies out of a kept packet within the
history's room: the packet's kept octets, all of them. -/
theorem sent_octets6_spec {Draft : Type} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft) (p : engine.Sent B)
    (pin : SentIn bytes p) (room : (sentBytes bytes p).length ≤ 1232) :
    ∃ (a : Array U8 1232#usize) (n : Usize),
      pmtu.sent_octets6 inst.coreconvertAsRefSelfSliceU8Inst p = ok (a, n) ∧
      n.val = (sentBytes bytes p).length ∧ octets (a.val.take n.val) = sentBytes bytes p := by
  have head72 : p.head.val.length = 72 := by simp
  have hl72 := pin.1
  have tl : (octets (p.head.val.take p.head_len.val)).length = p.head_len.val := by
    rw [octets_length, List.length_take, head72]; omega
  have total : (sentBytes bytes p).length = p.head_len.val + (held bytes p.body).length := by
    simp only [sentBytes, List.length_append, tl]
  obtain ⟨hld, hheld, heldv⟩ := sent_len_spec (inst := inst) bytes p pin (by omega)
  have qv : pmtu.QUOTE_ROOM6.val = 1232 := by unfold pmtu.QUOTE_ROOM6; rfl
  obtain ⟨n, hn, nv⟩ : ∃ n : Usize, (if hld < pmtu.QUOTE_ROOM6 then ok hld
      else ok pmtu.QUOTE_ROOM6 : Result Usize) = ok n ∧ n.val = (sentBytes bytes p).length := by
    by_cases lt : hld < pmtu.QUOTE_ROOM6
    · exact ⟨hld, by simp only [lt, ↓reduceIte], heldv⟩
    · refine ⟨pmtu.QUOTE_ROOM6, by simp only [lt, ↓reduceIte], ?_⟩
      have := (UScalar.lt_equiv _ _).not.mp lt
      omega
  have hlv : (UScalar.cast .Usize p.head_len).val = p.head_len.val := by simp
  obtain ⟨first, hfirst, firstv⟩ : ∃ f : Usize, (if UScalar.cast .Usize p.head_len < n then
      ok (UScalar.cast .Usize p.head_len) else ok n : Result Usize) = ok f ∧
      f.val = p.head_len.val := by
    by_cases lt : UScalar.cast .Usize p.head_len < n
    · exact ⟨_, by simp only [lt, ↓reduceIte], hlv⟩
    · refine ⟨n, by simp only [lt, ↓reduceIte], ?_⟩
      have := (UScalar.lt_equiv _ _).not.mp lt
      omega
  have outv : (Array.repeat 1232#usize 0#u8).val = List.replicate 1232 0#u8 := by simp
  obtain ⟨⟨s, back⟩, hs, -, hsl, hback⟩ := ok_of_spec
    (Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 1232#usize 0#u8)
      { «end» := first } (by simp only; scalar_tac))
  obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := first }
      p.head.to_slice (by simp only; rw [Array.length_to_slice]; scalar_tac))
  have copy1 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s1 := by
    obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s s1 (by
        rw [hsl, hs1l]))
    rw [hs2, hs2v]
  obtain ⟨i, hi, iv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst p.body pin.2
  have keptv : (UScalar.cast .Usize i).val = (held bytes p.body).length := by
    rw [UScalar.cast_val_eq, iv]
    apply Nat.mod_eq_of_lt
    have := usize_pow32
    omega
  obtain ⟨rest, hrest, restv⟩ := ok_of_spec
    (Usize.sub_spec (x := n) (y := first) (by omega))
  have restv' : rest.val = (held bytes p.body).length := by rw [restv.1]; omega
  have notLt : ¬ rest < UScalar.cast .Usize i := by
    intro h; have := (UScalar.lt_equiv _ _).mp h; omega
  obtain ⟨i1, hi1, i1v⟩ := ok_of_spec
    (Usize.add_spec (x := first) (y := UScalar.cast .Usize i) (by rw [firstv, keptv]; have := usize_max_big; omega))
  have backLen : (back s1).val.length = 1232 := by
    rw [hback, List.length_setSlice!, outv, List.length_replicate]
  have back1v : (back s1).val = p.head.val.take p.head_len.val ++
      List.replicate (held bytes p.body).length 0#u8 ++
      List.replicate (1232 - p.head_len.val - (held bytes p.body).length) 0#u8 := by
    rw [hback, outv, hs1v, Array.val_to_slice, List.slice_zero_j, firstv]
    have split : List.replicate 1232 (0#u8) = List.replicate p.head_len.val 0#u8 ++
        List.replicate (1232 - p.head_len.val) 0#u8 := by
      rw [← List.replicate_add, Nat.add_sub_cancel' (by omega : p.head_len.val ≤ 1232)]
    have front := setSlice_mid [] (List.replicate p.head_len.val 0#u8)
      (List.replicate (1232 - p.head_len.val) 0#u8) (p.head.val.take p.head_len.val)
      (by rw [List.length_take, head72, List.length_replicate]; omega)
    simp only [List.nil_append, List.length_nil] at front
    have rest : List.replicate (1232 - p.head_len.val) (0#u8) =
        List.replicate (held bytes p.body).length 0#u8 ++
          List.replicate (1232 - p.head_len.val - (held bytes p.body).length) 0#u8 := by
      rw [← List.replicate_add, Nat.add_sub_cancel' (by omega)]
    rw [split, front, rest, List.append_assoc]
  obtain ⟨⟨s3, back1⟩, hs3, -, hs3l, hback1⟩ := ok_of_spec
    (Array.index_mut_SliceIndexRangeUsizeSlice.step (back s1) { start := first, «end» := i1 }
      (by simp only; rw [UScalar.le_equiv, i1v]; omega)
      (by simp only; rw [UScalar.le_equiv, i1v, firstv, keptv, show (1232#usize : Usize).val = 1232 from rfl]; omega))
  obtain ⟨s4, hs4, s4v⟩ := held_bytes bytes laws p.body pin.2
  have s4len : s4.val.length = (held bytes p.body).length := by rw [← s4v, octets_length]
  obtain ⟨s5, hs5, hs5v, hs5l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := UScalar.cast .Usize i }
      s4 (by simp only [Slice.length]; exact le_of_eq (by rw [keptv, s4len])))
  have s5v : s5.val = s4.val := by
    rw [hs5v, List.slice_zero_j, keptv, ← s4len, List.take_length]
  have copy2 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s5 = ok s5 := by
    obtain ⟨s6, hs6, hs6v⟩ := ok_of_spec
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 s5 (by
        rw [hs3l, hs5l]; simp only; rw [i1v, keptv]; omega))
    rw [hs6, hs6v]
  have outFinal : (back1 s5).val = p.head.val.take p.head_len.val ++ s4.val ++
      List.replicate (1232 - p.head_len.val - (held bytes p.body).length) 0#u8 := by
    rw [hback1, back1v, firstv, s5v]
    have lpre : (p.head.val.take p.head_len.val).length = p.head_len.val := by
      rw [List.length_take, head72]; omega
    have mid := setSlice_mid (p.head.val.take p.head_len.val)
      (List.replicate (held bytes p.body).length 0#u8)
      (List.replicate (1232 - p.head_len.val - (held bytes p.body).length) 0#u8) s4.val
      (by rw [s4len, List.length_replicate])
    rw [lpre] at mid
    exact mid
  refine ⟨back1 s5, n, ?_, nv, ?_⟩
  · unfold pmtu.sent_octets6
    simp only [hheld, bind_ok, bind_tc_ok, hn, lift, hfirst, hs, uncurry_apply_pair,
      Array.index_SliceIndexRangeToUsizeSlice, hs1, copy1, hi, hrest, notLt, ↓reduceIte, hi1, hs3,
      hs4, Slice.index_SliceIndexRangeToUsizeSliceInst, hs5, copy2]
  · rw [outFinal, nv, total, List.take_left' (by
      rw [List.length_append, List.length_take, head72, s4len]; omega)]
    simp only [sentBytes, octets, List.map_append]
    rw [show List.map octet s4.val = octets s4.val from rfl, s4v]

/-- Whether the kept packet at `i` is one the quote `q` names: an IPv6 one
whose kept octets `quoteMatches6` accepts, for a packet the history keeps
within its room. -/
theorem sent_matches6_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) {xs : List (engine.Sent B)} (h : DequeProofs.Holds s.sent xs)
    (sin : ∀ p ∈ xs, SentIn bytes p)
    (room : ∀ p ∈ xs, p.ipv6 = true → (sentBytes bytes p).length ≤ 1232)
    (q : Slice U8) (i : Usize) (lt : i.val < xs.length) :
    pmtu.Ip.sent_matches6 inst s i q =
      ok (xs[i.val].ipv6 && quoteMatches6 (octets q.val) (sentBytes bytes xs[i.val])) := by
  have get := DequeProofs.get_spec s.sent xs h i
  rw [List.getElem?_eq_getElem lt] at get
  have pin := sin _ (List.getElem_mem lt)
  unfold pmtu.Ip.sent_matches6
  simp only [get, bind_ok]
  cases v6 : xs[i.val].ipv6 with
  | false => simp
  | true =>
    have rm := room _ (List.getElem_mem lt) v6
    obtain ⟨b, hb, bv⟩ := fixed_match6_spec bytes laws xs[i.val] pin (by omega) q
    simp only [↓reduceIte, hb, bind_ok, Bool.true_and]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      symm
      cases hm : quoteMatches6 (octets q.val) (sentBytes bytes xs[i.val])
      · rfl
      · exact absurd (bv hm) (by simp)
    | true =>
      obtain ⟨a, n, ho, nv, av⟩ := sent_octets6_spec bytes laws xs[i.val] pin rm
      obtain ⟨sl, hsl, hslv, -⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } a.to_slice
          (by simp only [Array.length_to_slice]
              have : (1232#usize : Usize).val = 1232 := rfl
              omega))
      have slv : octets sl.val = sentBytes bytes xs[i.val] := by
        rw [hslv, Array.val_to_slice, List.slice_zero_j]; exact av
      simp only [↓reduceIte, ho, bind_ok, Array.index_SliceIndexRangeToUsizeSlice]
      show (do
        let s ← core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := n } a.to_slice
        pmtu.quote_matches6 q s) = _
      rw [hsl]
      simp only [bind_tc_ok, quote_matches6_spec, slv]

/-- Once a packet is found, `sent_named6`'s loop keeps it. -/
theorem sent_named6_loop_found {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (q : Slice U8) (found : Usize) (ne : found ≠ H) :
    ∀ n (i : Usize), s.sent.len.val - i.val = n →
      pmtu.Ip.sent_named6_loop inst s q i found = ok found
  | n, i, hn => by
    rw [pmtu.Ip.sent_named6_loop]
    by_cases lt : i < s.sent.len
    · have lt' : i.val < s.sent.len.val := (UScalar.lt_equiv _ _).mp lt
      obtain ⟨i2, hi2, hv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      simp at hv
      have := sent_named6_loop_found inst s q found ne (n - 1) i2 (by omega)
      simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte, ne, hi2, this]
    · simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte]
  termination_by n => n
  decreasing_by omega

/-- `sent_named6`'s loop from `i` with nothing found yet: the first kept
packet from `i` on that `sent_matches6` accepts, or `H` when none is. -/
theorem sent_named6_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) {xs : List (engine.Sent B)} (h : DequeProofs.Holds s.sent xs)
    (q : Slice U8) (P : engine.Sent B → Bool)
    (qm : ∀ i : Usize, (hi : i.val < xs.length) → pmtu.Ip.sent_matches6 inst s i q = ok (P xs[i.val])) :
    ∀ n (i : Usize), xs.length - i.val = n → i.val ≤ xs.length →
      ∃ named, pmtu.Ip.sent_named6_loop inst s q i H = ok named ∧
        ((i.val ≤ named.val ∧ ∃ lt : named.val < xs.length, P xs[named.val] = true) ∨
          (named = H ∧ ∀ k (hk : k < xs.length), i.val ≤ k → P xs[k] = false))
  | n, i, hn, hi => by
    rw [pmtu.Ip.sent_named6_loop]
    have hl := h.1
    have hN := h.2.1
    by_cases lt : i < s.sent.len
    · have lt' : i.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      obtain ⟨i2, hi2, hv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      simp at hv
      by_cases hit : P xs[i.val] = true
      · have neH : i ≠ H := fun e => by
          have : i.val = H.val := by rw [e]
          omega
        have keep := sent_named6_loop_found inst s q i neH (s.sent.len.val - i2.val) i2 rfl
        refine ⟨i, ?_, .inl ⟨le_refl _, lt', hit⟩⟩
        simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte, qm i lt', hit,
          hi2, keep]
      · have miss : P xs[i.val] = false := by simpa using hit
        obtain ⟨named, run, out⟩ := sent_named6_loop_spec inst s h q P qm (n - 1) i2
          (by omega) (by omega)
        refine ⟨named, ?_, ?_⟩
        · simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte, qm i lt',
            miss, Bool.false_eq_true, hi2, run]
        · rcases out with ⟨le, lt2, on⟩ | ⟨eq, none⟩
          · exact .inl ⟨by omega, lt2, on⟩
          · refine .inr ⟨eq, fun k hk hik => ?_⟩
            by_cases e : k = i.val
            · subst e; exact miss
            · exact none k hk (by omega)
    · have ge : xs.length ≤ i.val := by
        have : ¬ s.sent.len.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [fictionet_core.deque.Deque.impl.len, bind_ok, lt, ↓reduceIte]
      exact ⟨H, rfl, .inr ⟨rfl, fun k hk hik => by omega⟩⟩
  termination_by n => n
  decreasing_by omega

/-- RFC 8201 4 (`receivedPmtu`'s `s.sent.find? (quoteMatches true q)`):
`sent_named6` finds a kept packet the quote names, at a row below `H`,
exactly when the spec finds one. -/
theorem sent_named6_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (q : Slice U8)
    (sentLength : ∀ p ∈ m.sent, p.bytes.length ≤ IpSpec.quoteRoom p.ipv6) :
    ∃ named, pmtu.Ip.sent_named6 inst s q = ok named ∧
      ((named < H ∧ m.sent.find? (IpSpec.quoteMatches true (octets q.val)) ≠ none) ∨
        (named = H ∧ m.sent.find? (IpSpec.quoteMatches true (octets q.val)) = none)) := by
  obtain ⟨xs, h, hm, -, sin, -⟩ := rel.sent
  have room : ∀ p ∈ xs, p.ipv6 = true → (sentBytes bytes p).length ≤ 1232 := by
    intro p hp v6
    have mem : sentRow bytes (2 * (conf s.config Q S F H).mdl) p ∈ m.sent := by
      rw [hm]; exact List.mem_map_of_mem hp
    have := sentLength _ mem
    simpa [sentRow, v6, IpSpec.quoteRoom] using this
  have qv : pmtu.QUOTE_ROOM6.val = 1232 := by unfold pmtu.QUOTE_ROOM6; rfl
  obtain ⟨cut, hcut, cutv⟩ : ∃ cut : Slice U8, (if Slice.len q > pmtu.QUOTE_ROOM6 then
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) q
        { «end» := pmtu.QUOTE_ROOM6 }
    else ok q) = ok cut ∧ octets cut.val = (octets q.val).take 1232 := by
    by_cases big : Slice.len q > pmtu.QUOTE_ROOM6
    · have big' : 1232 < q.val.length := by
        have := (UScalar.lt_equiv _ _).mp big; rw [qv] at this; exact this
      obtain ⟨c, hc, hcv, -⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
          { «end» := pmtu.QUOTE_ROOM6 } q (by simp only [Slice.length]; omega))
      refine ⟨c, by simp only [big, ↓reduceIte, Slice.index_SliceIndexRangeToUsizeSliceInst, hc], ?_⟩
      rw [hcv, List.slice_zero_j, qv]
      simp [octets, List.map_take]
    · have small : q.val.length ≤ 1232 := by
        have := (UScalar.lt_equiv _ _).not.mp big; rw [qv] at this; change ¬ 1232 < q.val.length at this
        omega
      refine ⟨q, by simp only [big, ↓reduceIte], ?_⟩
      rw [List.take_of_length_le (by rw [octets_length]; exact small)]
  have qm : ∀ i : Usize, (hi : i.val < xs.length) → pmtu.Ip.sent_matches6 inst s i cut =
      ok (IpSpec.quoteMatches true (octets q.val)
        (sentRow bytes (2 * (conf s.config Q S F H).mdl) xs[i.val])) := by
    intro i lt
    rw [sent_matches6_spec bytes laws s h sin room cut i lt, quoteMatches_true, cutv]
    simp [sentRow]
  obtain ⟨named, run, out⟩ := sent_named6_loop_spec inst s h cut
    (fun p => IpSpec.quoteMatches true (octets q.val) (sentRow bytes (2 * (conf s.config Q S F H).mdl) p))
    qm _ 0#usize rfl (by simp)
  refine ⟨named, by unfold pmtu.Ip.sent_named6; simp only [hcut, bind_ok, run], ?_⟩
  rcases out with ⟨-, lt, hit⟩ | ⟨eq, none⟩
  · refine .inl ⟨(UScalar.lt_equiv _ _).mpr (by have := h.2.1; omega), ?_⟩
    rw [hm]
    intro e
    rw [List.find?_eq_none] at e
    exact absurd hit (by simpa using e _ (List.mem_map_of_mem (List.getElem_mem lt)))
  · refine .inr ⟨eq, ?_⟩
    rw [hm, List.find?_eq_none]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    simpa using none k hk (by simp)

end Quote6

end IpRust

#print axioms IpRust.quoteMatches_true
#print axioms IpRust.quoted_protocol6_spec
#print axioms IpRust.same_after_spec
#print axioms IpRust.quote_matches6_spec
#print axioms IpRust.fixed_match6_spec
#print axioms IpRust.sent_octets6_spec
#print axioms IpRust.sent_matches6_spec
#print axioms IpRust.sent_named6_spec
