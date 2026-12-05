module

public import HpackProofs.Lemmas.Decode

@[expose] public section

set_option autoImplicit false

/-! # Loop iterations

Each translated loop the decoder runs gets an inductive relation that
mirrors it, one constructor per way an iteration can go, with the number of
iterations including the final check (as `HpackParserWork` does for its
loop). `realizes` says a derivation is a run of the translated loop;
`of_ok` says every run that returns has one; the bound says how many
iterations it takes:

* `read_integer_loop`: exactly the octets it reads plus one.
* `drain_loop`: at most the symbols the Huffman decoder holds plus one.
* `put_huffman_loop`: at most 258 per coded octet, drains included, plus one.
* `evict_to_loop` (the table's): exactly the entries it evicts plus one.

A `copy_from_slice` and every other step outside these loops is not
counted. -/

open Aeneas Aeneas.Std Result
open Library
open fictionet_proto_hpack
open fictionet_proto_huffman

namespace HpackRefines.Work

variable {O R : Type} [so : Store O U8] [sr : Store R table.Row]

theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {r : β}
    (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa only [bind_tc_ok] using h⟩
  | vis e k => simp only [bind_tc_vis] at h; exact absurd h (by simp)
  | div => simp only [bind_tc_div] at h; exact absurd h (by simp)

/-! ## `read_integer_loop` -/

abbrev intFull := fictionet_proto_prefix_int.prefix_int.Integer.Insts.Fictionet_codecParseBytewise.full
abbrev intByte := fictionet_proto_prefix_int.prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte

/-- The iterations of `read_integer_loop`, the final check included. -/
inductive IntRun (block : Slice U8) :
    fictionet_proto_prefix_int.prefix_int.Integer → Usize → Nat →
      fictionet_proto_prefix_int.prefix_int.Integer × Usize → Prop
  | ended (s : fictionet_proto_prefix_int.prefix_int.Integer) (pos : Usize)
      (h : ¬ pos < Slice.len block) : IntRun block s pos 1 (s, pos)
  | full (s : fictionet_proto_prefix_int.prefix_int.Integer) (pos : Usize)
      (h : pos < Slice.len block) (hf : intFull s = ok true) : IntRun block s pos 1 (s, pos)
  | step {s s1 : fictionet_proto_prefix_int.prefix_int.Integer} {pos p1 : Usize} {b : U8} {n : Nat}
      {r : fictionet_proto_prefix_int.prefix_int.Integer × Usize}
      (h : pos < Slice.len block) (hf : intFull s = ok false)
      (hb : Slice.index_usize block pos = ok b) (hs : intByte s b = ok s1)
      (hp : pos + 1#usize = ok p1) (rest : IntRun block s1 p1 n r) :
      IntRun block s pos (n + 1) r

theorem IntRun.realizes {block : Slice U8} {s : fictionet_proto_prefix_int.prefix_int.Integer}
    {pos : Usize} {n : Nat} {r : fictionet_proto_prefix_int.prefix_int.Integer × Usize}
    (run : IntRun block s pos n r) : decoder.read_integer_loop block s pos = ok r := by
  induction run with
  | ended s pos h => rw [decoder.read_integer_loop]; simp [h]
  | full s pos h hf => rw [decoder.read_integer_loop]; simp [h, hf]
  | step h hf hb hs hp rest ih => rw [decoder.read_integer_loop]; simp [h, hf, hb, hs, hp, ih]

/-- Each iteration but the last reads one octet. -/
theorem IntRun.count {block : Slice U8} {s : fictionet_proto_prefix_int.prefix_int.Integer}
    {pos : Usize} {n : Nat} {r : fictionet_proto_prefix_int.prefix_int.Integer × Usize}
    (run : IntRun block s pos n r) : pos.val ≤ r.2.val ∧ n = r.2.val - pos.val + 1 := by
  induction run with
  | ended => simp
  | full => simp
  | @step s s1 pos p1 b n r h hf hb hs hp rest ih =>
    obtain ⟨p1', hp1, hv⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
      (by have := (UScalar.lt_equiv _ _).mp h; have := block.property; simp at *; scalar_tac))
    rw [hp1] at hp
    have := Result.ok_injective hp
    subst this
    have h1 : (1#usize).val = 1 := rfl
    rw [h1] at hv
    omega

theorem IntRun.of_ok (block : Slice U8) : ∀ (k : Nat) (s : fictionet_proto_prefix_int.prefix_int.Integer)
    (pos : Usize) (r : fictionet_proto_prefix_int.prefix_int.Integer × Usize),
    block.length - pos.val = k → decoder.read_integer_loop block s pos = ok r →
    ∃ n, IntRun block s pos n r := by
  intro k
  induction k with
  | zero =>
    intro s pos r hk h
    have c : ¬ pos < Slice.len block := fun c => by
      have := (UScalar.lt_equiv _ _).mp c; simp at this; simp only [Slice.length] at hk; omega
    rw [decoder.read_integer_loop] at h
    simp only [c, ↓reduceIte] at h
    exact ⟨1, Result.ok_injective h ▸ IntRun.ended s pos c⟩
  | succ k ih =>
    intro s pos r hk h
    by_cases c : pos < Slice.len block
    · rw [decoder.read_integer_loop] at h
      simp only [c, ↓reduceIte] at h
      obtain ⟨b, hf, h⟩ := bind_ok_inv h
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        exact ⟨1, Result.ok_injective h ▸ IntRun.full s pos c hf⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨x, hx, h⟩ := bind_ok_inv h
        obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
        obtain ⟨p1, hp1, h⟩ := bind_ok_inv h
        obtain ⟨p1', hp1', hv⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
          (by have := (UScalar.lt_equiv _ _).mp c; have := block.property; simp at *; scalar_tac))
        rw [hp1'] at hp1
        have := Result.ok_injective hp1
        subst this
        have h1 : (1#usize).val = 1 := rfl
        rw [h1] at hv
        obtain ⟨n, run⟩ := ih s1 p1' r (by
          have := (UScalar.lt_equiv _ _).mp c; simp at this; simp only [Slice.length] at hk ⊢
          omega) h
        exact ⟨n + 1, IntRun.step c hf hx hs1 hp1' run⟩
    · rw [decoder.read_integer_loop] at h
      simp only [c, ↓reduceIte] at h
      exact ⟨1, Result.ok_injective h ▸ IntRun.ended s pos c⟩

/-! ## The table's `evict_to_loop` -/

/-- The iterations of `evict_to_loop`, the final check included. -/
inductive EvictRun (max : Usize) : table.Table O R → Nat →
    (O × R × Usize × Usize × Usize) → Prop
  | done (t : table.Table O R) (h : ¬ t.size > max) :
      EvictRun max t 1 (t.octets, t.rows, t.oldest, t.count, t.size)
  | step {t t1 : table.Table O R} {n : Nat}
      {r : O × R × Usize × Usize × Usize}
      (h : t.size > max) (he : table.Table.evict_oldest so.r so.m sr.r sr.m t = ok t1) (rest : EvictRun max t1 n r) :
      EvictRun max t (n + 1) r

theorem EvictRun.realizes {max : Usize} {t : table.Table O R} {n : Nat}
    {r : O × R × Usize × Usize × Usize}
    (run : EvictRun max t n r) : table.Table.evict_to_loop so.r so.m sr.r sr.m t max = ok r := by
  induction run with
  | done t h => rw [table.Table.evict_to_loop]; simp [h]
  | step h he rest ih => rw [table.Table.evict_to_loop]; simp [h, he, ih]


/-- Evicting from an empty table changes nothing. -/
theorem evict_oldest_empty (t t1 : table.Table O R) (hc : t.count = 0#usize)
    (he : table.Table.evict_oldest so.r so.m sr.r sr.m t = ok t1) : t1 = t := by
  unfold table.Table.evict_oldest at he
  simp only [hc, ↓reduceIte] at he
  exact (Result.ok_injective he).symm

/-- Evicting from a table with entries drops one. -/
theorem evict_oldest_count (t t1 : table.Table O R) (hc : t.count ≠ 0#usize)
    (he : table.Table.evict_oldest so.r so.m sr.r sr.m t = ok t1) : t1.count.val + 1 = t.count.val := by
  unfold table.Table.evict_oldest at he
  simp only [hc, ↓reduceIte] at he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨_, -, he⟩ := bind_ok_inv he
  obtain ⟨c, hcs, he⟩ := bind_ok_inv he
  have hpos : 1 ≤ t.count.val := by
    have : t.count.val ≠ 0 := fun h => hc (UScalar.val_eq_imp _ _ (by rw [h]; rfl))
    omega
  obtain ⟨c', hc', hcv, -⟩ := ok_of_spec (Usize.sub_spec (x := t.count) (y := 1#usize)
    (by show 1 ≤ _; exact hpos))
  rw [hc'] at hcs
  have := Result.ok_injective hcs
  subst this
  have := Result.ok_injective he
  subst this
  show c'.val + 1 = _
  have h1 : (1#usize).val = 1 := rfl
  rw [hcv, h1]
  omega

/-- A run never reaches an empty table that is over the maximum: evicting
from it would change nothing, forever. -/
theorem EvictRun.stops {max : Usize} {t : table.Table O R} {n : Nat}
    {r : O × R × Usize × Usize × Usize}
    (run : EvictRun max t n r) (hc : t.count = 0#usize) : ¬ t.size > max := by
  induction run with
  | done t h => exact h
  | @step t t1 n r h he rest ih =>
    have := evict_oldest_empty t t1 hc he
    subst this
    exact absurd h (ih hc)

/-- Each iteration but the last evicts one entry. -/
theorem EvictRun.count {max : Usize} {t : table.Table O R} {n : Nat}
    {r : O × R × Usize × Usize × Usize}
    (run : EvictRun max t n r) : r.2.2.2.1.val ≤ t.count.val ∧
      n = t.count.val - r.2.2.2.1.val + 1 := by
  induction run with
  | done => simp
  | @step t t1 n r h he rest ih =>
    by_cases hc : t.count = 0#usize
    · have := evict_oldest_empty t t1 hc he
      subst this
      exact absurd h (rest.stops hc)
    · have := evict_oldest_count t t1 hc he
      omega

theorem EvictRun.of_ok (max : Usize) : ∀ (k : Nat) (t : table.Table O R) (es : List Hpack.Field)
    (r : O × R × Usize × Usize × Usize),
    es.length = k → TableHolds t es → table.Table.evict_to_loop so.r so.m sr.r sr.m t max = ok r →
    ∃ n, EvictRun max t n r := by
  intro k
  induction k with
  | zero =>
    intro t es r hk ht h
    have hes : es = [] := List.eq_nil_of_length_eq_zero hk
    have c : ¬ t.size > max := by
      intro c
      have := ht.size
      rw [hes] at this
      have := (UScalar.lt_equiv _ _).mp c
      simp [Hpack.tableSize] at *
      omega
    rw [table.Table.evict_to_loop] at h
    simp only [c, ↓reduceIte] at h
    exact ⟨1, Result.ok_injective h ▸ EvictRun.done t c⟩
  | succ k ih =>
    intro t es r hk ht h
    rw [table.Table.evict_to_loop] at h
    by_cases c : t.size > max
    · simp only [c, ↓reduceIte] at h
      obtain ⟨t1, he, h⟩ := bind_ok_inv h
      have hne : es ≠ [] := fun e => by rw [e] at hk; cases hk
      obtain ⟨t', he', ht', -⟩ := evict_oldest_ok ht hne
      rw [he'] at he
      have := Result.ok_injective he
      subst this
      obtain ⟨n, run⟩ := ih t' es.dropLast r (by simp [hk]) ht' h
      exact ⟨n + 1, EvictRun.step c he' run⟩
    · simp only [c, ↓reduceIte] at h
      exact ⟨1, Result.ok_injective h ▸ EvictRun.done t c⟩


/-! ## `drain_loop` -/

abbrev hnext := huffman.Decode.Insts.Fictionet_codecMachineSourceResultU8Error.next
abbrev hbyte := huffman.Decode.Insts.Fictionet_codecParseBytewise.byte
abbrev Status := core.result.Result Unit decoder.DecodeError

/-- The iterations of `drain_loop`, the final one included. -/
inductive DrainRun : huffman.Decode → decoder.Fields → Nat →
    Status × huffman.Decode × decoder.Fields → Prop
  | stop {d d1 : huffman.Decode} (out : decoder.Fields) (hn : hnext d = ok (none, d1)) :
      DrainRun d out 1 (.Ok (), d1, out)
  | bad {d d1 : huffman.Decode} (out : decoder.Fields) {e : huffman.Error}
      (hn : hnext d = ok (some (.Err e), d1)) :
      DrainRun d out 1 (.Err .Compression, d1, out)
  | full {d d1 : huffman.Decode} {out out1 : decoder.Fields} {sym : U8} {x : decoder.DecodeError}
      (hn : hnext d = ok (some (.Ok sym), d1)) (hp : decoder.Fields.push out sym = ok (.Err x, out1)) :
      DrainRun d out 1 (.Err x, d1, out1)
  | step {d d1 : huffman.Decode} {out out1 : decoder.Fields} {sym : U8} {n : Nat}
      {r : Status × huffman.Decode × decoder.Fields}
      (hn : hnext d = ok (some (.Ok sym), d1)) (hp : decoder.Fields.push out sym = ok (.Ok (), out1))
      (rest : DrainRun d1 out1 n r) : DrainRun d out (n + 1) r

theorem DrainRun.realizes {d : huffman.Decode} {out : decoder.Fields} {n : Nat}
    {r : Status × huffman.Decode × decoder.Fields} (run : DrainRun d out n r) :
    decoder.drain_loop d out = ok r := by
  induction run with
  | stop out hn => rw [decoder.drain_loop]; simp [hn]
  | bad out hn => rw [decoder.drain_loop]; simp [hn]
  | full hn hp => rw [decoder.drain_loop]; simp [hn, hp]
  | step hn hp rest ih => rw [decoder.drain_loop]; simp [hn, hp, ih]

/-- Each iteration but the last takes one held symbol. -/
theorem DrainRun.count {d : huffman.Decode} {out : decoder.Fields} {n : Nat}
    {r : Status × huffman.Decode × decoder.Fields} (run : DrainRun d out n r) :
    n ≤ d.count.val + 1 := by
  induction run with
  | stop => omega
  | bad => omega
  | full => omega
  | step hn hp rest ih =>
    have := HpackParserWork.symbol_decreases hn
    omega

theorem DrainRun.of_ok : ∀ (k : Nat) (d : huffman.Decode) (out : decoder.Fields)
    (r : Status × huffman.Decode × decoder.Fields),
    d.count.val = k → decoder.drain_loop d out = ok r → ∃ n, DrainRun d out n r := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d out r hk h
    obtain ⟨o, d1, hn, hcase⟩ := HuffmanRefines.next_progress d
    rw [decoder.drain_loop, hn] at h
    simp only [bind_ok, uncurry_apply_pair] at h
    rcases hcase with ⟨rfl, hc⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp only at h
      obtain ⟨q, hp, h⟩ := bind_ok_inv h
      obtain ⟨r1, out1⟩ := q
      rcases r1 with ⟨⟩ | x
      · simp only [uncurry_apply_pair] at h
        obtain ⟨n, run⟩ := ih d1.count.val (by omega) d1 out1 r rfl h
        exact ⟨n + 1, DrainRun.step hn hp run⟩
      · simp only [uncurry_apply_pair] at h
        exact ⟨1, Result.ok_injective h ▸ DrainRun.full hn hp⟩
    · simp only at h
      exact ⟨1, Result.ok_injective h ▸ DrainRun.bad out hn⟩
    · simp only at h
      exact ⟨1, Result.ok_injective h ▸ DrainRun.stop out hn⟩

/-! ## `put_huffman_loop` -/

/-- The iterations of `put_huffman_loop` and of the drains it runs, the
final check included. -/
inductive HufRun (block : Slice U8) (e : Usize) : decoder.Fields → huffman.Decode → Usize → Nat →
    Status × decoder.Fields → Prop
  | ended {out : decoder.Fields} {dec d1 : huffman.Decode} {pos : Usize}
      (h : ¬ pos < e) (he : huffman.Decode.end dec = ok (.Ok (), d1)) :
      HufRun block e out dec pos 1 (.Ok (), out)
  | unpadded {out : decoder.Fields} {dec d1 : huffman.Decode} {pos : Usize} {x : huffman.Error}
      (h : ¬ pos < e) (he : huffman.Decode.end dec = ok (.Err x, d1)) :
      HufRun block e out dec pos 1 (.Err .Compression, out)
  | bad {out out1 : decoder.Fields} {dec d1 d2 : huffman.Decode} {pos : Usize} {b : U8} {m : Nat}
      {x : decoder.DecodeError} (h : pos < e) (hb : Slice.index_usize block pos = ok b)
      (hy : hbyte dec b = ok d1) (hd : DrainRun d1 out m (.Err x, d2, out1)) :
      HufRun block e out dec pos (m + 1) (.Err x, out1)
  | step {out out1 : decoder.Fields} {dec d1 d2 : huffman.Decode} {pos p1 : Usize} {b : U8}
      {m n : Nat} {r : Status × decoder.Fields} (h : pos < e)
      (hb : Slice.index_usize block pos = ok b) (hy : hbyte dec b = ok d1)
      (hd : DrainRun d1 out m (.Ok (), d2, out1)) (hp : pos + 1#usize = ok p1)
      (rest : HufRun block e out1 d2 p1 n r) : HufRun block e out dec pos (m + 1 + n) r

theorem HufRun.realizes {block : Slice U8} {e : Usize} {out : decoder.Fields} {dec : huffman.Decode}
    {pos : Usize} {n : Nat} {r : Status × decoder.Fields} (run : HufRun block e out dec pos n r) :
    decoder.put_huffman_loop block e out dec pos = ok r := by
  induction run with
  | ended h he => rw [decoder.put_huffman_loop]; simp [h, he]
  | unpadded h he => rw [decoder.put_huffman_loop]; simp [h, he]
  | bad h hb hy hd => rw [decoder.put_huffman_loop]; simp [h, hb, hy, hd.realizes]
  | step h hb hy hd hp rest ih =>
    rw [decoder.put_huffman_loop]; simp [h, hb, hy, hd.realizes, hp, ih]

/-- At most 258 iterations per coded octet (one, and at most 257 of a drain),
plus one. -/
theorem HufRun.count {block : Slice U8} {e : Usize} {out : decoder.Fields} {dec : huffman.Decode}
    {pos : Usize} {n : Nat} {r : Status × decoder.Fields} (run : HufRun block e out dec pos n r) :
    n ≤ 258 * (e.val - pos.val) + 1 := by
  induction run with
  | ended => omega
  | unpadded => omega
  | @bad out out1 dec d1 d2 pos b m x h hb hy hd =>
    have := hd.count
    have := u8_lt d1.count
    have := (UScalar.lt_equiv _ _).mp h
    omega
  | @step out out1 dec d1 d2 pos p1 b m n r h hb hy hd hp rest ih =>
    have := hd.count
    have := u8_lt d1.count
    have hlt := (UScalar.lt_equiv _ _).mp h
    obtain ⟨p1', hp1, hv⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
      (by have := e.hmax; scalar_tac))
    rw [hp1] at hp
    have := Result.ok_injective hp
    subst this
    have h1 : (1#usize).val = 1 := rfl
    rw [h1] at hv
    omega

theorem HufRun.of_ok (block : Slice U8) (e : Usize) : ∀ (k : Nat) (out : decoder.Fields)
    (dec : huffman.Decode) (pos : Usize) (r : Status × decoder.Fields),
    e.val - pos.val = k → decoder.put_huffman_loop block e out dec pos = ok r →
    ∃ n, HufRun block e out dec pos n r := by
  intro k
  induction k with
  | zero =>
    intro out dec pos r hk h
    have c : ¬ pos < e := fun c => by have := (UScalar.lt_equiv _ _).mp c; omega
    rw [decoder.put_huffman_loop] at h
    simp only [c, ↓reduceIte] at h
    obtain ⟨q, he, h⟩ := bind_ok_inv h
    obtain ⟨st, d1⟩ := q
    rcases st with ⟨⟩ | x
    · simp only [uncurry_apply_pair] at h
      exact ⟨1, Result.ok_injective h ▸ HufRun.ended c he⟩
    · simp only [uncurry_apply_pair] at h
      exact ⟨1, Result.ok_injective h ▸ HufRun.unpadded c he⟩
  | succ k ih =>
    intro out dec pos r hk h
    have c : pos < e := (UScalar.lt_equiv _ _).mpr (by omega)
    rw [decoder.put_huffman_loop] at h
    simp only [c, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    obtain ⟨d1, hy, h⟩ := bind_ok_inv h
    obtain ⟨q, hd, h⟩ := bind_ok_inv h
    obtain ⟨st, d2, out1⟩ := q
    obtain ⟨m, drun⟩ := DrainRun.of_ok d1.count.val d1 out _ rfl hd
    rcases st with ⟨⟩ | x
    · simp only [uncurry_apply_pair] at h
      obtain ⟨p1, hp, h⟩ := bind_ok_inv h
      obtain ⟨p1', hp1, hv⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := 1#usize)
        (by have := e.hmax; have := (UScalar.lt_equiv _ _).mp c; scalar_tac))
      rw [hp1] at hp
      have := Result.ok_injective hp
      subst this
      have h1 : (1#usize).val = 1 := rfl
      rw [h1] at hv
      obtain ⟨n, run⟩ := ih out1 d2 p1' r (by omega) h
      exact ⟨m + 1 + n, HufRun.step c hb hy drun hp1 run⟩
    · simp only [uncurry_apply_pair] at h
      exact ⟨m + 1, Result.ok_injective h ▸ HufRun.bad c hb hy drun⟩


/-! ## `decode_loop` -/

/-- The iterations of `decode_loop`, the final check included. -/
inductive DecodeIter (block : Slice U8) : decoder.Decoder O R → decoder.Fields → decoder.Cursor → Nat →
    Status × decoder.Decoder O R × decoder.Fields → Prop
  | met {d : decoder.Decoder O R} {out : decoder.Fields} {c : decoder.Cursor}
      (h : ¬ c.at < Slice.len block) (hm : c.met = true) :
      DecodeIter block d out c 1 (.Ok (), { d with pending_min := none }, out)
  | unmet {d : decoder.Decoder O R} {out : decoder.Fields} {c : decoder.Cursor}
      (h : ¬ c.at < Slice.len block) (hm : c.met = false) :
      DecodeIter block d out c 1 (.Err .Compression, d, out)
  | fail {d d1 : decoder.Decoder O R} {out o1 : decoder.Fields} {c c1 : decoder.Cursor}
      {x : decoder.DecodeError} (h : c.at < Slice.len block)
      (hr : decoder.Decoder.representation so.r so.m sr.r sr.m d block c out = ok (.Err x, d1, c1, o1)) :
      DecodeIter block d out c 1 (.Err x, d1, o1)
  | step {d d1 : decoder.Decoder O R} {out o1 : decoder.Fields} {c c1 : decoder.Cursor} {n : Nat}
      {r : Status × decoder.Decoder O R × decoder.Fields} (h : c.at < Slice.len block)
      (hr : decoder.Decoder.representation so.r so.m sr.r sr.m d block c out = ok (.Ok (), d1, c1, o1))
      (rest : DecodeIter block d1 o1 c1 n r) : DecodeIter block d out c (n + 1) r

theorem DecodeIter.realizes {block : Slice U8} {d : decoder.Decoder O R} {out : decoder.Fields}
    {c : decoder.Cursor} {n : Nat} {r : Status × decoder.Decoder O R × decoder.Fields}
    (run : DecodeIter block d out c n r) : decoder.Decoder.decode_loop so.r so.m sr.r sr.m d block out c = ok r := by
  induction run with
  | met h hm => rw [decoder.Decoder.decode_loop]; simp [h, hm]
  | unmet h hm => rw [decoder.Decoder.decode_loop]; simp [h, hm]
  | fail h hr => rw [decoder.Decoder.decode_loop]; simp [h, hr]
  | step h hr rest ih => rw [decoder.Decoder.decode_loop]; simp [h, hr, ih]

/-- The decoding loop iterates at most once per octet of the block, plus
one: every representation reads at least one octet. -/
theorem decode_iterations (block : Slice U8) : ∀ (k : Nat) (d : decoder.Decoder O R)
    (cursor : decoder.Cursor) (out : decoder.Fields) (done : List Hpack.Decoded),
    block.length - cursor.at.val = k → cursor.at.val ≤ block.length → BlockHolds d →
    (cursor.met = true → d.max_size.val ≤ d.limit.val) → Arena out done [] →
    ∃ n r, DecodeIter block d out cursor n r ∧ n ≤ block.length - cursor.at.val + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d cursor out done hk hle hd hmet ha
    by_cases hlt : cursor.at.val < block.length
    · have c : cursor.at < Slice.len block := (UScalar.lt_equiv _ _).mpr (by simpa using hlt)
      obtain ⟨r, d', c', o', hrep, -, -, hres, hok⟩ := representation_spec d hd block cursor out ha hlt hmet
      rcases r with ⟨⟩ | x
      · obtain ⟨rep, o, -, -, ha', -, -⟩ := hres
        obtain ⟨hd', -, -, -, hat', hle', hmet'⟩ := hok rfl
        obtain ⟨n, r, run, hn⟩ := ih (block.length - c'.at.val) (by omega) d' c' o' _ rfl hle'
          hd' hmet' ha'
        exact ⟨n + 1, r, DecodeIter.step c hrep run, by omega⟩
      · exact ⟨1, _, DecodeIter.fail c hrep, by omega⟩
    · have c : ¬ cursor.at < Slice.len block := fun c => hlt (by
        have := (UScalar.lt_equiv _ _).mp c; simpa using this)
      cases hm : cursor.met with
      | true => exact ⟨1, _, DecodeIter.met c hm, by omega⟩
      | false => exact ⟨1, _, DecodeIter.unmet c hm, by omega⟩

end HpackRefines.Work
