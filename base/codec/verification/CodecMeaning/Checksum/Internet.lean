module

public import CodecMeaning.Checksum.Short
public import CodecMeaning.Effect.Complement
public import CodecMeaning.Effect.Internet
public import CodecMeaning.Effect.InternetLong
public import CodecMeaning.Effect.InternetOfTotal
import all FictionetCodec.Groups.checksum_Internet
import all FictionetCodec.Groups.checksum_Internet_Insts_CoreDefaultDefault_default
import all FictionetCodec.Groups.checksum_Internet_Insts_Fictionet_codecParseBytewise_full
import all FictionetCodec.Groups.checksum_Internet_Insts_Fictionet_codecParseBytewise_run
import all FictionetCodec.Groups.checksum_Internet_new
import all FictionetCodec.Groups.checksum_Internet_take
import all FictionetCodec.Groups.checksum_Internet_take_long
import all FictionetCodec.Groups.checksum_SHORT_BYTES

@[expose] public section

/-! # `checksum::Internet`: bytewise, runwise, and one-shot specifications -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-- `byte` keeps a byte with nothing pending as the high byte of the next
word, and adds a word made with the pending high byte to the sum. -/
theorem byte_spec (s : checksum.Internet) (b : U8) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.byte s b ⦃ t =>
      match s.odd with
      | none => t = { s with odd := some b }
      | some h => t.odd = none ∧ t.sum.val = foldCarries (s.sum.val + (h.val * 256 + b.val)) ⦄ := by
  unfold checksum.Internet.Insts.Fictionet_codecParseBytewise.byte
  rcases s with ⟨sum, odd⟩
  cases odd with
  | none => simp [core.option.Option.take]
  | some h =>
    simp only [core.option.Option.take, lift, bind_ok]
    step with add_spec
    rw [t_post, u16_from_be_bytes]
    simp [Array.make, beNat]

/-! ## Byte at a time -/

/-- The translated `Bytewise` instance. -/
abbrev internetBytes := checksum.Internet.Insts.Fictionet_codecParseBytewise

/-- The state after one byte. -/
noncomputable abbrev ibyte : checksum.Internet → U8 → checksum.Internet := byteMeaning internetBytes

theorem byte_ok (s : checksum.Internet) (b : U8) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.byte s b = ok (ibyte s b) := by
  obtain ⟨t, ht, _⟩ := ok_of_spec (byte_spec s b)
  have he : ibyte s b = t := byteMeaning_of_eq _ _ _ _ ht
  rw [ht, he]

theorem ibyte_none (s : checksum.Internet) (b : U8) (h : s.odd = none) :
    ibyte s b = { s with odd := some b } := by
  obtain ⟨t, ht, hp⟩ := ok_of_spec (byte_spec s b)
  have he : ibyte s b = t := byteMeaning_of_eq _ _ _ _ ht
  rw [he]
  rw [h] at hp
  exact hp

theorem ibyte_some (s : checksum.Internet) (b h : U8) (hs : s.odd = some h) :
    (ibyte s b).odd = none ∧
      (ibyte s b).sum.val = foldCarries (s.sum.val + (h.val * 256 + b.val)) := by
  obtain ⟨t, ht, hp⟩ := ok_of_spec (byte_spec s b)
  have he : ibyte s b = t := byteMeaning_of_eq _ _ _ _ ht
  rw [he]
  rw [hs] at hp
  exact hp

theorem internet_ext {s t : checksum.Internet} (h1 : s.sum.val = t.sum.val) (h2 : s.odd = t.odd) :
    s = t := by
  rcases s with ⟨a, o⟩
  rcases t with ⟨b, p⟩
  simp only at h1 h2
  subst h2
  have : a = b := UScalar.eq_of_val_eq h1
  subst this
  rfl

/-- Whole words a byte at a time, from a state with nothing pending: the sum
grows by the words, and nothing is pending after. -/
theorem foldl_words : ∀ (l : List U8) (s : checksum.Internet), s.odd = none →
    l.length % 2 = 0 →
    (l.foldl ibyte s).odd = none ∧
      (l.foldl ibyte s).sum.val = foldCarries (s.sum.val + (words16 l).sum)
  | [], s, hs, _ => by
    have : s.sum.val < 65536 := by scalar_tac
    simp [hs, words16, foldCarries_of_lt this]
  | [_], _, _, h => by simp at h
  | a :: b :: l, s, hs, h => by
    have h1 := ibyte_none s a hs
    have h2 := ibyte_some (ibyte s a) b a (by rw [h1])
    rw [h1] at h2
    obtain ⟨ho, hv⟩ := foldl_words l (ibyte (ibyte s a) b) (by rw [h1]; exact h2.1)
      (by simp only [List.length_cons] at h; omega)
    simp only [List.foldl_cons]
    refine ⟨ho, ?_⟩
    rw [hv, h1, h2.2, foldCarries_add_left]
    simp only [words16, List.sum_cons]
    congr 1
    omega

/-! ## Run at a time -/

/-- The big-endian sum of bytes from the little-endian total of
`total_le`: folded, then its two bytes swapped. -/
theorem fold_swap (t : Nat) (l : Bytes) (ht : foldCarries t = foldCarries (leSum l))
    (v : U16) (hv : v.val = foldCarries t) :
    (core.num.U16.rotate_left v 8#u32).val = foldCarries (words16 l).sum := by
  rw [(swapped_spec v).2, hv, ← leSum_be]
  exact foldCarries_mul256 ((foldCarries_of_lt (foldCarries_lt t)).trans ht)

/-- A list of odd length is its even part and its last byte. -/
theorem evenPart_last (l : Bytes) (h : l.length % 2 = 1) :
    l = evenPart l ++ [l[l.length - 1]'(by omega)] := by
  unfold evenPart
  rw [show l.length - l.length % 2 = l.length - 1 by omega]
  conv_lhs => rw [← List.take_append_drop (l.length - 1) l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

/-- What `run` does once a pending byte is paired: the little-endian sum of
the rest's whole words, folded and swapped and added to the sum, then an
odd last byte kept pending. It takes every byte from `i` as `byte` would,
provided nothing is pending or no byte is left. -/
theorem run_tail (s1 : checksum.Internet) (bytes : Slice U8) (i : Usize) (how : checksum.Run)
    (fits : RunFits bytes how)
    (hi : i.val ≤ bytes.val.length) (hs : s1.odd = none ∨ bytes.val.length ≤ i.val) :
    (do
      let rest ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes { start := i }
      let i ← checksum.total_le rest how
      let i1 ← checksum.fold_to_16 i
      let i2 ← checksum.swapped i1
      let i3 ← checksum.add s1.sum i2
      let i4 := Slice.len rest
      let i5 := Slice.len rest
      let i6 ← i5 % 2#usize
      let i7 ← i4 - i6
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) rest i7
      let self2 ←
        match o with
        | none => ok { s1 with sum := i3 }
        | some byte =>
          checksum.Internet.Insts.Fictionet_codecParseBytewise.byte { s1 with sum := i3 } byte
      let i8 := Slice.len bytes
      ok (i8, self2)) ⦃ p =>
        p.1.val = bytes.val.length ∧ p.2 = (bytes.val.drop i.val).foldl ibyte s1 ⦄ := by
  have hindex : core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes { start := i } =
      ok (bytes.drop i) := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
    split
    · rfl
    · rename_i hn
      exact absurd (by simpa using hi) hn
  have hdrop : (bytes.drop i).val = bytes.val.drop i.val := by simp [Slice.drop]
  have hfits : RunFits (bytes.drop i) how :=
    RunFits.of_le (by rw [hdrop]; simp) fits
  simp only [hindex, bind_ok]
  generalize hL : bytes.drop i = rest at *
  step with total_le_spec rest how hfits as ⟨t, ht⟩
  step with fold_to_16_spec as ⟨f, hf⟩
  rw [(swapped_spec f).1, bind_ok]
  have hrot := fold_swap t.val (evenPart rest.val) ht f hf
  step with add_spec as ⟨a, ha⟩
  have hlen : rest.val.length ≤ Usize.max := by scalar_tac
  step as ⟨m, hm⟩
  step as ⟨e, he⟩
  rw [get_usize]
  have h16 : s1.sum.val < 65536 := by scalar_tac
  rcases Nat.mod_two_eq_zero_or_one rest.val.length with heven | hodd
  · rw [List.getElem?_eq_none (by simp at hm he ⊢; omega), bind_ok]
    simp only [bind_ok, WP.spec_ok, Slice.len, ← hdrop]
    refine ⟨by simp, ?_⟩
    rw [evenPart_even _ heven] at hrot
    rcases hs with hs | hs
    · obtain ⟨ho, hv⟩ := foldl_words rest.val s1 hs heven
      apply internet_ext
      · simp only [hv, ha, hrot, foldCarries_add_fold]
      · rw [ho, hs]
    · have hnil : rest.val = [] := by rw [hdrop]; exact List.drop_eq_nil_of_le hs
      rw [hnil] at hrot ⊢
      apply internet_ext
      · simp only [words16, List.sum_nil, foldCarries_of_lt (show 0 < 65536 by norm_num)] at hrot
        simp only [List.foldl_nil]
        rw [ha, hrot, Nat.add_zero, foldCarries_of_lt h16]
      · rfl
  · have hlast : e.val < rest.val.length := by simp at hm he; omega
    rw [List.getElem?_eq_getElem hlast, bind_ok]
    have hs1 : s1.odd = none := by
      rcases hs with hs | hs
      · exact hs
      · exfalso
        have : rest.val = [] := by rw [hdrop]; exact List.drop_eq_nil_of_le hs
        rw [this] at hodd; simp at hodd
    have hev := evenPart_last rest.val hodd
    have hevl : (evenPart rest.val).length % 2 = 0 := by
      unfold evenPart; simp; omega
    obtain ⟨ho, hv⟩ := foldl_words (evenPart rest.val) s1 hs1 hevl
    have hmid : (evenPart rest.val).foldl ibyte s1 = { s1 with sum := a } := by
      apply internet_ext
      · simp only [hv, ha, hrot, foldCarries_add_fold]
      · rw [ho, hs1]
    have he' : e.val = rest.val.length - 1 := by simp at hm he; omega
    simp only [byte_ok, bind_ok, WP.spec_ok, Slice.len]
    refine ⟨by simp, ?_⟩
    rw [← hdrop]
    conv_rhs => rw [hev]
    rw [List.foldl_append, hmid]
    simp only [List.foldl_cons, List.foldl_nil]
    congr 2

/-- `take`, its whole words summed either way that fits the run, takes
every byte it is given, and leaves the state that `byte` leaves taking
them one at a time. -/
theorem take_spec (s : checksum.Internet) (r : Slice U8) (how : checksum.Run)
    (fits : RunFits r how) :
    checksum.Internet.take s r how ⦃ p =>
      p.1.val = r.val.length ∧ p.2 = r.val.foldl ibyte s ⦄ := by
  unfold checksum.Internet.take
  rcases hs : s.odd with _ | h
  · simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      bind_ok]
    apply WP.spec_mono (run_tail s r 0#usize how fits (by simp) (Or.inl hs))
    rintro ⟨n, t⟩ ⟨hn, ht⟩
    exact ⟨hn, by rw [ht]; rfl⟩
  · simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
    rw [get_usize, bind_ok]
    rcases hr : r.val with _ | ⟨x, rest⟩
    · have h0 : (0#usize).val = 0 := by simp
      simp only [h0, List.getElem?_nil, bind_ok]
      apply WP.spec_mono (run_tail s r 0#usize how fits (by simp) (Or.inr (by simp [hr])))
      rintro ⟨n, t⟩ ⟨hn, ht⟩
      exact ⟨by rw [hn, hr], by rw [ht, hr]; rfl⟩
    · have h0 : (0#usize).val = 0 := by simp
      simp only [h0, List.getElem?_cons_zero]
      rw [byte_ok, bind_ok, bind_ok]
      apply WP.spec_mono (run_tail (ibyte s x) r 1#usize how fits (by simp [hr])
        (Or.inl (ibyte_some s x h hs).1))
      rintro ⟨n, t⟩ ⟨hn, ht⟩
      exact ⟨by rw [hn, hr], by rw [ht, hr]; rfl⟩

/-- `run` takes every byte it is given, and leaves the state that `byte`
leaves taking them one at a time: a run below `SHORT_BYTES` by `sum_short`,
a longer one in blocks. -/
theorem run_spec (s : checksum.Internet) (r : Slice U8) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.run s r ⦃ p =>
      p.1.val = r.val.length ∧ p.2 = r.val.foldl ibyte s ⦄ := by
  unfold checksum.Internet.Insts.Fictionet_codecParseBytewise.run
  by_cases hshort : Slice.len r < checksum.SHORT_BYTES
  · simp only [hshort, ↓reduceIte]
    exact take_spec s r .Short (by
      simp only [RunFits]
      simp [checksum.SHORT_BYTES] at hshort
      scalar_tac)
  · simp only [hshort, ↓reduceIte]
    unfold checksum.Internet.take_long
    exact take_spec s r .Blocks trivial

/-- `Default::default` is `new`. -/
theorem default_spec :
    checksum.Internet.Insts.CoreDefaultDefault.default = ok { sum := 0#u16, odd := none } := by rfl

/-- The checksum is never full: it takes every byte. -/
theorem full_spec (s : checksum.Internet) :
    checksum.Internet.Insts.Fictionet_codecParseBytewise.full s = ok false := by rfl

theorem full_eq_false (s : checksum.Internet) : fullMeaning internetBytes s = false :=
  fullMeaning_of_eq _ _ _ (full_spec s)

theorem internet_feed (s : checksum.Internet) (l : List U8) :
    feed (fullMeaning internetBytes) ibyte s l = (l.foldl ibyte s, []) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    simp only [feed, full_eq_false, Bool.false_eq_true, ↓reduceIte, ih, List.foldl_cons]

/-! ## Byte and run agree -/

/-- `Internet`'s three transitions agree: it is never full, `byte` is total,
and `run` takes every byte and leaves the state `byte` leaves. So the driver
gives the same state whatever cuts the input comes in (`pull_refines`). -/
theorem internet_lawful : Lawful internetBytes (fullMeaning internetBytes) ibyte where
  full_eq s := by rw [full_eq_false]; rfl
  byte_eq s b := byte_ok s b
  run_eq s r _ := by
    obtain ⟨⟨n, t⟩, hrun, hn, ht⟩ := ok_of_spec (run_spec s r)
    refine ⟨n, t, hrun, by simp only at hn; omega, ?_⟩
    simp only at hn ht
    rw [hn, List.take_length, internet_feed, ht]

/-! ## What the state holds -/

/-- The state holds the bytes `l` taken so far: `sum` is the one's-complement
sum of their whole words, and `odd` is the last byte while its word waits
for a low byte. -/
def Holds (t : checksum.Internet) (l : Bytes) : Prop :=
  match t.odd with
  | none => l.length % 2 = 0 ∧ t.sum.val = onesSum l
  | some h => ∃ front, l = front ++ [h] ∧ front.length % 2 = 0 ∧ t.sum.val = onesSum front

theorem holds_new : Holds { sum := 0#u16, odd := none } [] := by
  simp [Holds, onesSum, words16, foldCarries_of_lt]

theorem holds_byte (t : checksum.Internet) (l : Bytes) (b : U8) (h : Holds t l) :
    Holds (ibyte t b) (l ++ [b]) := by
  unfold Holds at h
  rcases ht : t.odd with _ | x
  · rw [ht] at h
    obtain ⟨he, hs⟩ := h
    unfold Holds
    rw [ibyte_none t b ht]
    exact ⟨l, rfl, he, hs⟩
  · rw [ht] at h
    obtain ⟨front, rfl, he, hs⟩ := h
    obtain ⟨ho, hv⟩ := ibyte_some t b x ht
    unfold Holds
    rw [ho]
    refine ⟨by simp; omega, ?_⟩
    rw [hv, hs, onesSum, onesSum, foldCarries_add_left, List.append_assoc,
      List.singleton_append, words16_sum_append _ _ he]
    simp [words16]

theorem holds_foldl (m : List U8) : ∀ (t : checksum.Internet) (l : Bytes), Holds t l →
    Holds (m.foldl ibyte t) (l ++ m) := by
  induction m with
  | nil => intro t l h; simpa using h
  | cons b m ih =>
    intro t l h
    rw [List.foldl_cons, show l ++ b :: m = (l ++ [b]) ++ m by simp]
    exact ih _ _ (holds_byte t l b h)

/-- `value` of a state holding `l` is the Internet checksum of `l`. -/
theorem value_holds (t : checksum.Internet) (l : Bytes) (h : Holds t l) :
    checksum.Internet.value t ⦃ v => v.val = internetChecksum l ⦄ := by
  apply WP.spec_mono (value_spec t)
  intro v hv
  rw [hv, internetChecksum]
  congr 1
  unfold Holds at h
  unfold pendingSum
  rcases ht : t.odd with _ | x
  · rw [ht] at h
    exact h.2
  · rw [ht] at h
    obtain ⟨front, rfl, he, hs⟩ := h
    simp only
    rw [hs, onesSum, onesSum, foldCarries_add_left, words16_sum_append _ _ he]
    simp [words16]

/-- `of_total` holds its total with every carry folded back in, and no
pending byte. -/
theorem of_total_spec (t : U64) :
    checksum.Internet.of_total t ⦃ s => s.odd = none ∧ s.sum.val = foldCarries t.val ⦄ := by
  have hf := fold_to_16_spec t
  rw [CodecEffect.fold_to_16_eq, WP.spec_ok] at hf
  rw [CodecEffect.internet_of_total_eq, WP.spec_ok]
  exact ⟨rfl, hf⟩

/-- The state `of_total` makes holds any even run of bytes whose words
fold as the total does. -/
theorem holds_of_total (t : U64) (l : Bytes) (he : l.length % 2 = 0)
    (h : foldCarries t.val = foldCarries (words16 l).sum) :
    checksum.Internet.of_total t ⦃ s => Holds s l ⦄ := by
  apply WP.spec_mono (of_total_spec t)
  rintro s ⟨ho, hs⟩
  unfold Holds
  rw [ho]
  exact ⟨he, by rw [hs, h]; rfl⟩

/-! ## The Internet checksum -/

/-- From `Internet::new()`, after taking any bytes, `value` is their Internet
checksum (RFC 1071). By `internet_lawful`, the bytes may come in any cuts,
each a byte or a run. -/
theorem internet_checksum (l : Bytes) :
    (do
      let s ← checksum.Internet.new
      checksum.Internet.value (feed (fullMeaning internetBytes) ibyte s l).1) ⦃ v =>
        v.val = internetChecksum l ⦄ := by
  rw [new_spec, bind_ok, internet_feed]
  exact value_holds _ _ (by simpa using holds_foldl l _ [] holds_new)

/-- `feed` takes every byte a `Piece` holds in order, as `byte` would one
at a time, and leaves the piece empty. -/
theorem feed_spec {B : Type} (asRef : core.convert.AsRef B (Slice U8))
    (held : fictionet_core.piece.Piece B → List U8) (valid : fictionet_core.piece.Piece B → Prop)
    (hI : Fifo asRef held valid) (s : checksum.Internet) (i : fictionet_core.piece.Piece B)
    (hi : valid i) :
    ∃ did s1 i1, parse.Feed.Blanket.feed internetBytes asRef s i =
      ok (did, s1, i1) ∧ valid i1 ∧ held i1 = [] ∧ s1 = (held i).foldl ibyte s := by
  obtain ⟨did, s1, i1, hfeed, hv, hf⟩ :=
    feed_refines internetBytes asRef (fullMeaning internetBytes) ibyte held valid
      internet_lawful hI s i hi
  rw [internet_feed] at hf
  exact ⟨did, s1, i1, hfeed, hv, (Prod.mk.inj hf).2.symm, (Prod.mk.inj hf).1.symm⟩

/-- Constructing a piece and feeding the checksum consumes its whole buffer.
The state is the same byte fold used for arbitrary chunk boundaries. -/
theorem feed_buffer {B : Type} (view : B → Slice U8)
    (asRef : core.convert.AsRef B (Slice U8))
    (hv : ∀ b, asRef.as_ref b = ok (view b)) (s : checksum.Internet) (b : B) :
    ∃ p did rest,
      fictionet_core.piece.Piece.new asRef b = ok p ∧
      parse.Feed.Blanket.feed internetBytes asRef s p =
        ok (did, (view b).val.foldl ibyte s, rest) := by
  let p : fictionet_core.piece.Piece B := ⟨b, 0#usize, Slice.len (view b)⟩
  have hp : pieceValid view p := by simp [pieceValid, p]
  obtain ⟨did, next, rest, hs, _, _, he⟩ := feed_spec asRef
    (pieceHeld view) (pieceValid view) (piece_fifo view asRef hv) s p hp
  have held : pieceHeld view p = (view b).val := by simp [pieceHeld, p, List.slice]
  rw [held] at he
  subst next
  exact ⟨p, did, rest, piece_new asRef b (view b) (hv b), hs⟩

/-- From `Internet::new()`, one `feed` over any `Piece` that holds its bytes
in order, then `value`: the Internet checksum of the bytes the piece held. -/
theorem feed_checksum {B : Type} (asRef : core.convert.AsRef B (Slice U8))
    (held : fictionet_core.piece.Piece B → List U8) (valid : fictionet_core.piece.Piece B → Prop)
    (hI : Fifo asRef held valid) (i : fictionet_core.piece.Piece B) (hi : valid i) :
    (do
      let s ← checksum.Internet.new
      let (_, s1, _) ← parse.Feed.Blanket.feed internetBytes asRef s i
      checksum.Internet.value s1) ⦃ v => v.val = internetChecksum (held i) ⦄ := by
  obtain ⟨did, s1, i1, hstep, _, _, hs1⟩ := feed_spec asRef held valid hI _ i hi
  rw [new_spec, bind_ok, hstep, bind_ok]
  subst hs1
  exact value_holds _ _ (by simpa using holds_foldl (held i) _ [] holds_new)

/-- One call into the checksum: `byte` with one byte, or `run` with a run of
bytes. -/
inductive Call where
  | byte (b : U8)
  | run (r : Slice U8)

/-- The bytes a call gives. -/
def Call.bytes : Call → Bytes
  | .byte b => [b]
  | .run r => r.val

/-- The translated call. -/
def Call.apply (s : checksum.Internet) : Call → Result checksum.Internet
  | .byte b => checksum.Internet.Insts.Fictionet_codecParseBytewise.byte s b
  | .run r => do
    let p ← checksum.Internet.Insts.Fictionet_codecParseBytewise.run s r
    ok p.2

/-- The translated calls, in order. -/
def applyCalls : checksum.Internet → List Call → Result checksum.Internet
  | s, [] => ok s
  | s, c :: cs => do
    let t ← c.apply s
    applyCalls t cs

theorem apply_calls (cs : List Call) : ∀ s : checksum.Internet,
    applyCalls s cs ⦃ t => t = (cs.flatMap Call.bytes).foldl ibyte s ⦄ := by
  induction cs with
  | nil => intro s; simp [applyCalls]
  | cons c cs ih =>
    intro s
    cases c with
    | byte b =>
      simp only [applyCalls, Call.apply, byte_ok, bind_ok, List.flatMap_cons, Call.bytes,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ih _
    | run r =>
      obtain ⟨⟨n, t⟩, hrun, _, ht⟩ := ok_of_spec (run_spec s r)
      simp only at ht
      simp only [applyCalls, Call.apply, hrun, bind_ok, List.flatMap_cons, Call.bytes,
        List.foldl_append]
      rw [← ht]
      exact ih t

/-- From `Internet::new()`, after any `byte` and `run` calls, `value` is the
Internet checksum (RFC 1071) of all the bytes given, in order. -/
theorem calls_checksum (cs : List Call) :
    (do
      let s ← checksum.Internet.new
      let t ← applyCalls s cs
      checksum.Internet.value t) ⦃ v => v.val = internetChecksum (cs.flatMap Call.bytes) ⦄ := by
  rw [new_spec, bind_ok]
  obtain ⟨t, ht, he⟩ := ok_of_spec (apply_calls cs { sum := 0#u16, odd := none })
  rw [ht, bind_ok, he]
  exact value_holds _ _ (by simpa using holds_foldl (cs.flatMap Call.bytes) _ [] holds_new)


/-- `complement` gives the Internet checksum of `bytes` from a number that
folds as the little-endian sum of their even part: an odd last byte
added, then folded, swapped and complemented. -/
theorem complement_spec (bytes : Slice U8) (t : U64)
    (ht : foldCarries t.val = foldCarries (leSum (evenPart bytes.val))) :
    checksum.complement bytes t ⦃ v => v.val = internetChecksum bytes.val ⦄ := by
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨m, hmok, hm⟩ := ok_of_spec (Usize.rem_spec (x := Slice.len bytes) (y := 2#usize) (by scalar_tac))
  obtain ⟨e, heok, he⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len bytes) (y := m) (by scalar_tac))
  have hnot : ∀ x : U16, (~~~x).val = 65535 - x.val := by
    intro x
    show (~~~x.bv).toNat = _
    rw [BitVec.toNat_not]; rfl
  suffices key : ∀ (opt : Option U8) (t1 : U64) (wo : Nat),
      CodecEffect.ComplementOddByte bytes opt →
      CodecEffect.ComplementOddAdd t opt t1 →
      foldCarries t1.val = foldCarries (leSum bytes.val) →
      checksum.complement bytes t ⦃ v => v.val = internetChecksum bytes.val ⦄ by
    rcases Nat.mod_two_eq_zero_or_one bytes.val.length with heven | hodd
    · have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes e =
          ok none := by
        rw [get_usize, List.getElem?_eq_none (by simp at hm he ⊢; omega)]
      rw [evenPart_even _ heven] at ht
      exact key none t 0 (.mk hmok heok hget) .none ht
    · have hlast : e.val < bytes.val.length := by simp at hm he; omega
      have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes e =
          ok (some bytes.val[e.val]) := by
        rw [get_usize, List.getElem?_eq_getElem hlast]
      have hc := core.convert.num.FromU64U8.from_val_eq bytes.val[e.val]
      obtain ⟨t1, ht1ok, ht1⟩ := ok_of_spec
        (add_wide_spec t (core.convert.num.FromU64U8.from bytes.val[e.val]))
      have hrw := CodecEffect.add_wide_to_run ht1ok
      apply key (some bytes.val[e.val]) t1 1 (.mk hmok heok hget) (.some hrw)
      have he' : e.val = bytes.val.length - 1 := by simp at hm he; omega
      have hev := evenPart_last bytes.val hodd
      have hevl : (evenPart bytes.val).length % 2 = 0 := by
        unfold evenPart; simp; omega
      conv_rhs => rw [hev]
      rw [ht1, hc, leSum_append _ _ hevl]
      simp only [leSum, he']
      exact foldCarries_add_congr ht rfl
  intro opt t1 wo hoddByte hoddAdd ht1
  have hf := fold_to_16_spec t1
  rw [CodecEffect.fold_to_16_eq, WP.spec_ok] at hf
  have hok := CodecEffect.complement_of_run (.mk hoddByte hoddAdd)
  rw [hok, WP.spec_ok, hnot, fold_swap t1.val bytes.val ht1 (CodecEffect.foldTo16Value t1) hf]
  rfl

/-- `internet` gives the Internet checksum (RFC 1071) of any bytes: the
16-bit one's complement of the one's-complement sum of their big-endian
16-bit words, an odd last byte padded with a zero low byte. -/
theorem internet_spec (bytes : Slice U8) :
    checksum.internet bytes ⦃ v => v.val = internetChecksum bytes.val ⦄ := by
  by_cases hs : Slice.len bytes < checksum.SHORT_BYTES
  · obtain ⟨t, htok, ht⟩ := ok_of_spec
      (sum_short_spec bytes (by simp [checksum.SHORT_BYTES] at hs; scalar_tac))
    have hrs := CodecEffect.sum_short_to_run htok
    obtain ⟨v, hvok, hv⟩ := ok_of_spec (complement_spec bytes t ht)
    have hrc := CodecEffect.complement_to_run hvok
    have hok := CodecEffect.internet_of_run (.short hs hrs hrc)
    rw [hok, WP.spec_ok]
    exact hv
  · obtain ⟨t, htok, ht, _⟩ := ok_of_spec (total_blocks_spec bytes)
    have hrt := CodecEffect.total_blocks_to_run htok
    obtain ⟨v, hvok, hv⟩ := ok_of_spec (complement_spec bytes t ht)
    have hrc := CodecEffect.complement_to_run hvok
    have hok := CodecEffect.internet_of_run (.long hs hrt hrc)
    rw [hok, WP.spec_ok]
    exact hv

end CodecMeaning
