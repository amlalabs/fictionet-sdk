module

public import FictionetCodec
public import Library
import all FictionetCodec.Groups.parse_Bytewise
import all FictionetCodec.Groups.parse_Feed_Blanket_feed_loop

/-! The translated driver refines the bytewise specification on ordered
sources. The specification is independent of input cuts. -/

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_codec

@[expose] public section

namespace CodecInputProofs

/-! ## What a parser means -/

section Meaning

variable {P : Type}

/-- A parser takes bytes one at a time until it is full. Gives the parser
and the bytes it left. -/
def feed (full : P → Bool) (byte : P → U8 → P) : P → List U8 → P × List U8
  | s, [] => (s, [])
  | s, b :: l => if full s then (s, b :: l) else feed full byte (byte s b) l

theorem feed_full (full : P → Bool) (byte : P → U8 → P) (s : P) (l : List U8)
    (h : full s = true) : feed full byte s l = (s, l) := by
  cases l <;> simp [feed, h]

/-- Bytes cut into two pieces: the second piece goes to the parser the first
piece left, unless the parser stopped inside the first piece. -/
theorem feed_cut (full : P → Bool) (byte : P → U8 → P) (s : P) (a b : List U8) :
    feed full byte s (a ++ b) =
      if (feed full byte s a).2 = [] then feed full byte (feed full byte s a).1 b
      else ((feed full byte s a).1, (feed full byte s a).2 ++ b) := by
  induction a generalizing s with
  | nil => simp [feed]
  | cons x a ih =>
    by_cases hf : full s = true
    · simp [feed, hf]
    · simp only [List.cons_append, feed, hf, Bool.false_eq_true, ↓reduceIte]
      exact ih (byte s x)

/-- A first piece taken whole leaves the rest to the parser it left. -/
theorem feed_append (full : P → Bool) (byte : P → U8 → P) (s s1 : P) (a b : List U8)
    (h : feed full byte s a = (s1, [])) :
    feed full byte s (a ++ b) = feed full byte s1 b := by
  rw [feed_cut, h]
  simp

/-- Feeding pieces in order: each piece goes to the parser the piece before
it left, until the parser stops inside a piece. -/
def feedPieces (full : P → Bool) (byte : P → U8 → P) : P → List (List U8) → P × List U8
  | s, [] => (s, [])
  | s, a :: rest =>
    if (feed full byte s a).2 = [] then feedPieces full byte (feed full byte s a).1 rest
    else ((feed full byte s a).1, (feed full byte s a).2 ++ rest.flatten)

/-- However the bytes are cut into pieces, feeding the pieces in order gives
what feeding all the bytes at once gives. -/
theorem feed_any_cut (full : P → Bool) (byte : P → U8 → P) (s : P) (pieces : List (List U8)) :
    feedPieces full byte s pieces = feed full byte s pieces.flatten := by
  induction pieces generalizing s with
  | nil => simp [feedPieces, feed]
  | cons a rest ih =>
    simp only [feedPieces, List.flatten_cons]
    rw [feed_cut]
    split
    · exact ih _
    · rfl

end Meaning

theorem feed_open {P : Type} (full : P → Bool) (byte : P → U8 → P)
    (s t : P) (l : List U8) (h : feed full byte s l = (t, [])) (ht : full t = false) :
    full s = false := by
  by_cases hs : full s = true
  · rw [feed_full full byte s l hs] at h
    have he := (Prod.mk.inj h).1
    rw [he] at hs
    simp [ht] at hs
  · simpa using hs

theorem feed_last {P : Type} (full : P → Bool) (byte : P → U8 → P)
    (s t : P) (front : List U8) (b : U8)
    (h : feed full byte s (front ++ [b]) = (t, [])) :
    ∃ mid, feed full byte s front = (mid, []) ∧ full mid = false ∧ byte mid b = t := by
  rw [feed_cut] at h
  cases he : feed full byte s front with
  | mk mid rest =>
    simp only [he] at h
    by_cases hr : rest = []
    · subst rest
      simp only [↓reduceIte] at h
      have hm : full mid = false := by
        by_cases hm : full mid = true
        · simp [feed, hm] at h
        · simpa using hm
      simp only [feed, hm, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      exact ⟨mid, rfl, hm, h.1⟩
    · simp [hr] at h

/-! ## The laws the two sides keep -/

/-- A parser's three functions agree with one meaning: `full` and `byte` are
total, and `run`, on a parser that is not full, takes some leading bytes and
leaves the parser as `byte` on each of them would. This is all a parser has
to prove about `run`. -/
structure Lawful {P : Type} (PI : parse.Bytewise P) (full : P → Bool) (byte : P → U8 → P) : Prop where
  full_eq : ∀ s, PI.full s = ok (full s)
  byte_eq : ∀ s b, PI.byte s b = ok (byte s b)
  run_eq : ∀ s (r : Slice U8), full s = false →
    ∃ n s1, PI.run s r = ok (n, s1) ∧ n.val ≤ r.val.length ∧
      feed full byte s (r.val.take n.val) = (s1, [])

/-- The state returned by the translated byte transition. Totality proofs
rule out the other cases before this interpretation is used. -/
noncomputable def byteMeaning {P : Type} (PI : parse.Bytewise P) (s : P) (b : U8) : P :=
  match (PI.byte s b).match with
  | .ok t => t
  | _ => s

noncomputable def fullMeaning {P : Type} (PI : parse.Bytewise P) (s : P) : Bool :=
  match (PI.full s).match with
  | .ok b => b
  | _ => false

theorem fullMeaning_of_eq {P : Type} (PI : parse.Bytewise P) (s : P) (b : Bool)
    (h : PI.full s = ok b) : fullMeaning PI s = b := by
  simp [fullMeaning, h]

theorem fullMeaning_spec {P : Type} (PI : parse.Bytewise P)
    (total : ∀ s, ∃ b, PI.full s = ok b) (s : P) :
    PI.full s = ok (fullMeaning PI s) := by
  obtain ⟨b, hb⟩ := total s
  simp [fullMeaning, hb]

theorem bind_total {A B : Type} (m : Result A) (f : A → Result B)
    (hm : ∃ a, m = ok a) (hf : ∀ a, ∃ b, f a = ok b) :
    ∃ b, Std.bind m f = ok b := by
  obtain ⟨a, ha⟩ := hm
  simpa [ha] using hf a

theorem byteMeaning_of_eq {P : Type} (PI : parse.Bytewise P) (s t : P) (b : U8)
    (h : PI.byte s b = ok t) : byteMeaning PI s b = t := by
  simp [byteMeaning, h]

theorem byteMeaning_spec {P : Type} (PI : parse.Bytewise P)
    (total : ∀ s b, ∃ t, PI.byte s b = ok t) (s : P) (b : U8) :
    PI.byte s b = ok (byteMeaning PI s b) := by
  obtain ⟨t, ht⟩ := total s b
  rw [byteMeaning_of_eq PI s t b ht]
  exact ht

theorem default_run_eq_byte {P : Type} (full : P → Bool) (byte : P → U8 → P)
    (s : P) (r : Slice U8) :
    ∃ n t, parse.Bytewise.run.default s r = ok (n, t) ∧ n.val ≤ r.val.length ∧
      feed full byte s (r.val.take n.val) = (t, []) := by
  exact ⟨0#usize, s, rfl, by simp, by simp [feed]⟩

theorem lawful_default {P : Type} (PI : parse.Bytewise P) (full : P → Bool)
    (full_eq : ∀ s, PI.full s = ok (full s))
    (byte_total : ∀ s b, ∃ t, PI.byte s b = ok t)
    (run_default : PI.run = parse.Bytewise.run.default) :
    Lawful PI full (byteMeaning PI) where
  full_eq := full_eq
  byte_eq := byteMeaning_spec PI byte_total
  run_eq s r _ := by
    rw [run_default]
    exact default_run_eq_byte full (byteMeaning PI) s r

/-- A `run` written as a loop that gives the parser one byte at a time
while it is not full and bytes are left, as `Uint` and `ReadArray` have it,
takes a prefix and leaves the parser as `byte` on each byte would. `loop` is
the loop the translation writes, given by its unfolding equation. -/
theorem byte_loop_run_eq {P : Type} (fullF : P → Result Bool) (byteF : P → U8 → Result P)
    (full : P → Bool) (byte : P → U8 → P)
    (hfull : ∀ s, fullF s = ok (full s)) (hbyte : ∀ s b, byteF s b = ok (byte s b))
    (loop : P → Slice U8 → Usize → Bool → Result (Usize × P))
    (hloop : ∀ s r t g, loop s r t g =
      if g then do
        let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) r t
        match o with
        | none => loop s r t false
        | some b => do
          let s1 ← byteF s b
          let t1 ← t + 1#usize
          let c ← fullF s1
          loop s1 r t1 (¬ c)
      else ok (t, s))
    (s : P) (r : Slice U8) :
    ∃ n s1, (do let c ← fullF s; loop s r 0#usize (¬ c)) = ok (n, s1) ∧
      n.val ≤ r.val.length ∧ feed full byte s (r.val.take n.val) = (s1, []) := by
  have hr := r.property
  have key : ∀ k (t : Usize) (s' : P), r.val.length - t.val = k → t.val ≤ r.val.length →
      feed full byte s (r.val.take t.val) = (s', []) →
      ∃ n s1, loop s' r t (¬ full s') = ok (n, s1) ∧
        n.val ≤ r.val.length ∧ feed full byte s (r.val.take n.val) = (s1, []) := by
    intro k
    induction k with
    | zero =>
      intro t s' hk ht hf
      by_cases hs' : full s' = true
      · exact ⟨t, s', by rw [hloop]; simp [hs'], ht, hf⟩
      · have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) r t =
            ok none := by
          simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
          omega
        refine ⟨t, s', ?_, ht, hf⟩
        rw [hloop]
        simp only [hs', Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte, hget,
          bind_ok]
        rw [hloop]
        simp
    | succ k ih =>
      intro t s' hk ht hf
      by_cases hs' : full s' = true
      · exact ⟨t, s', by rw [hloop]; simp [hs'], ht, hf⟩
      · have hlt : t.val < r.val.length := by omega
        have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) r t =
            ok (some r.val[t.val]) := by
          simp [core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq,
            List.getElem?_eq_getElem hlt]
        obtain ⟨t1, ht1, ht1v⟩ : ∃ t1 : Usize, t + 1#usize = ok t1 ∧ t1.val = t.val + 1 := by
          have h1 : t.val + (1#usize).val ≤ Usize.max := by scalar_tac
          obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.add_spec h1)
          exact ⟨z, hz, by rw [hzv]; simp⟩
        have hf1 : feed full byte s (r.val.take t1.val) = (byte s' r.val[t.val], []) := by
          rw [ht1v, List.take_succ_eq_append_getElem hlt]
          rw [feed_append full byte s s' _ _ hf]
          simp [feed, hs']
        obtain ⟨n, s1, hl, hn, hfn⟩ :=
          ih t1 (byte s' r.val[t.val]) (by omega) (by omega) hf1
        refine ⟨n, s1, ?_, hn, hfn⟩
        rw [hloop]
        simp only [hs', Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte, hget,
          bind_ok, hbyte, ht1, hfull]
        exact hl
  obtain ⟨n, s1, hl, hn, hfn⟩ := key _ 0#usize s rfl (by simp) (by simp [feed])
  exact ⟨n, s1, by simp only [hfull, bind_ok]; exact hl, hn, hfn⟩

/-- `Lawful`, on the states `inv` holds of, which bytes keep. A parser that
is lawful only on the states its input can reach (a `Record`) is lawful on
those states. -/
structure LawfulOn {P : Type} (PI : parse.Bytewise P) (full : P → Bool) (byte : P → U8 → P)
    (inv : P → Prop) : Prop where
  full_eq : ∀ s, inv s → PI.full s = ok (full s)
  byte_eq : ∀ s, inv s → ∀ b, PI.byte s b = ok (byte s b)
  run_eq : ∀ s, inv s → ∀ (r : Slice U8), full s = false →
    ∃ n s1, PI.run s r = ok (n, s1) ∧ n.val ≤ r.val.length ∧
      feed full byte s (r.val.take n.val) = (s1, [])
  byte_inv : ∀ s, inv s → ∀ b, inv (byte s b)

theorem Lawful.on {P : Type} {PI : parse.Bytewise P} {full : P → Bool} {byte : P → U8 → P}
    (h : Lawful PI full byte) : LawfulOn PI full byte (fun _ => True) :=
  ⟨fun s _ => h.full_eq s, fun s _ => h.byte_eq s, fun s _ => h.run_eq s, fun _ _ _ => trivial⟩

/-- Feeding keeps an invariant that bytes keep. -/
theorem feed_inv {P : Type} (full : P → Bool) (byte : P → U8 → P) (inv : P → Prop)
    (hb : ∀ s, inv s → ∀ b, inv (byte s b)) (s : P) (l : List U8) (hs : inv s) :
    inv (feed full byte s l).1 := by
  induction l generalizing s with
  | nil => simpa [feed] using hs
  | cons b l ih =>
    by_cases hf : full s = true
    · simpa [feed, hf] using hs
    · simpa [feed, hf] using ih (byte s b) (hb s hs b)

/-- A `Piece` holds bytes in order: `take_byte` gives the first, `as_ref`
shows some of the first ones, and `skip` takes that many. -/
structure Fifo {B : Type} (asRef : core.convert.AsRef B (Slice U8))
    (held : fictionet_core.piece.Piece B → List U8)
    (valid : fictionet_core.piece.Piece B → Prop) : Prop where
  next_eq : ∀ i, valid i → match held i with
    | [] => ∃ i1, fictionet_core.piece.Piece.take_byte asRef i = ok (none, i1) ∧ valid i1 ∧
        held i1 = []
    | b :: tail => ∃ i1, fictionet_core.piece.Piece.take_byte asRef i = ok (some b, i1) ∧
        valid i1 ∧ held i1 = tail
  ready_eq : ∀ i, valid i → ∃ r,
    fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref asRef i = ok r ∧
      r.val <+: held i
  skip_eq : ∀ i, valid i → ∀ r,
    fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref asRef i = ok r →
    ∀ n : Usize, n.val ≤ r.val.length →
    ∃ i1, fictionet_core.piece.Piece.skip asRef i n = ok i1 ∧ valid i1 ∧
      held i1 = (held i).drop n.val

section Driver

variable {P B : Type} (PI : parse.Bytewise P) (asRef : core.convert.AsRef B (Slice U8))
variable (full : P → Bool) (byte : P → U8 → P)
  (held : fictionet_core.piece.Piece B → List U8) (valid : fictionet_core.piece.Piece B → Prop)

theorem feed_loop_stop (s : P) (i : fictionet_core.piece.Piece B) (did : Bool) :
    parse.Feed.Blanket.feed_loop PI asRef s i did false = ok (did, s, i) := by
  rw [parse.Feed.Blanket.feed_loop]
  rfl

theorem feed_loop_refines (inv : P → Prop) (hP : LawfulOn PI full byte inv)
    (hI : Fifo asRef held valid)
    (s : P) (i : fictionet_core.piece.Piece B) (did going : Bool) (hi : valid i) (hs : inv s)
    (hg : going = !full s ∨ (going = false ∧ held i = [])) :
    ∃ s1 i1 did1, parse.Feed.Blanket.feed_loop PI asRef s i did going = ok (did1, s1, i1) ∧
      valid i1 ∧ feed full byte s (held i) = (s1, held i1) := by
  generalize hk : (held i).length = k
  induction k using Nat.strong_induction_on generalizing s i did going with
  | _ k ih =>
    cases going with
    | false =>
      refine ⟨s, i, did, feed_loop_stop PI asRef s i did, hi, ?_⟩
      rcases hg with hg | ⟨_, hg⟩
      · exact feed_full full byte s _ (by simpa using hg.symm)
      · simp [hg, feed]
    | true =>
      have hfs : full s = false := by
        rcases hg with hg | ⟨hg, _⟩
        · simpa using hg.symm
        · simp at hg
      obtain ⟨r, hr, hpre⟩ := hI.ready_eq i hi
      have after (s2 : P) (i2 : fictionet_core.piece.Piece B) (did2 : Bool) (hv2 : valid i2)
          (hs2 : inv s2) (hle : (held i2).length ≤ k) :
          ∃ s1 i1 did1,
            (do
              let b1 ← PI.full s2
              if b1 then parse.Feed.Blanket.feed_loop PI asRef s2 i2 did2 false
              else
                let (o, i3) ← fictionet_core.piece.Piece.take_byte asRef i2
                match o with
                | none => parse.Feed.Blanket.feed_loop PI asRef s2 i3 did2 false
                | some b =>
                  let s3 ← PI.byte s2 b
                  let b2 ← PI.full s3
                  parse.Feed.Blanket.feed_loop PI asRef s3 i3 true (¬ b2)) =
              ok (did1, s1, i1) ∧
            valid i1 ∧ feed full byte s2 (held i2) = (s1, held i1) := by
        by_cases hf2 : full s2 = true
        · refine ⟨s2, i2, did2, ?_, hv2, feed_full full byte s2 _ hf2⟩
          simp [hP.full_eq s2 hs2, hf2, feed_loop_stop]
        · have hf2n : full s2 = false := by simpa using hf2
          have hn := hI.next_eq i2 hv2
          cases he : held i2 with
          | nil =>
            rw [he] at hn
            obtain ⟨i3, hn, hv3, hh3⟩ := hn
            refine ⟨s2, i3, did2, ?_, hv3, ?_⟩
            · simp [hP.full_eq s2 hs2, hf2n, hn, feed_loop_stop]
            · simp [hh3, feed]
          | cons b rest =>
            rw [he] at hn
            obtain ⟨i3, hn, hv3, hh3⟩ := hn
            have hlen : (held i3).length < k := by
              rw [hh3]
              rw [he, List.length_cons] at hle
              omega
            have hs3 := hP.byte_inv s2 hs2 b
            obtain ⟨s1, i1, did1, hloop, hv1, hf1⟩ :=
              ih (held i3).length hlen (byte s2 b) i3 true (!full (byte s2 b))
                hv3 hs3 (Or.inl rfl) rfl
            refine ⟨s1, i1, did1, ?_, hv1, ?_⟩
            · simp [hP.full_eq s2 hs2, hf2n, hn, hP.byte_eq s2 hs2, hP.full_eq _ hs3, hloop]
            · simpa [feed, hf2n, hh3] using hf1
      by_cases hre : r.val = []
      · obtain ⟨s1, i1, did1, hloop, hv1, hf1⟩ := after s i did hi hs (le_of_eq hk)
        refine ⟨s1, i1, did1, ?_, hv1, hf1⟩
        rw [parse.Feed.Blanket.feed_loop]
        simp [hr, core.slice.Slice.is_empty, Slice.length, hre, hP.full_eq s hs,
          hP.byte_eq s hs, hfs] at hloop ⊢
        apply Eq.trans _ hloop
        apply congrArg (Std.bind (fictionet_core.piece.Piece.take_byte asRef i))
        funext p
        rcases p with ⟨o, j⟩
        cases o <;> rfl
      · obtain ⟨n, s2, hrun, hn, hfeed⟩ := hP.run_eq s hs r hfs
        have hs2 : inv s2 := by
          have h2 := feed_inv full byte inv hP.byte_inv s (r.val.take n.val) hs
          rwa [hfeed] at h2
        obtain ⟨i2, hskip, hv2, hh2⟩ := hI.skip_eq i hi r hr n hn
        obtain ⟨rest, hrest⟩ := hpre
        have htake : (held i).take n.val = r.val.take n.val := by
          rw [← hrest, List.take_append_of_le_length hn]
        have hsplit : feed full byte s (held i) = feed full byte s2 (held i2) := by
          rw [hh2]
          conv_lhs => rw [← List.take_append_drop n.val (held i)]
          rw [htake]
          exact feed_append full byte s s2 _ _ hfeed
        have hle : (held i2).length ≤ k := by
          rw [hh2, List.length_drop]
          omega
        obtain ⟨s1, i1, did1, hloop, hv1, hf1⟩ :=
          after s2 i2 (did || (n != 0#usize)) hv2 hs2 hle
        refine ⟨s1, i1, did1, ?_, hv1, by rw [hsplit]; exact hf1⟩
        rw [parse.Feed.Blanket.feed_loop]
        cases did <;>
          simp [hr, core.slice.Slice.is_empty, Slice.length, hre, hrun, hskip,
            hP.full_eq s2 hs2] at hloop ⊢ <;>
          by_cases hf : full s2 = true
        all_goals simp [hf] at hloop ⊢
        all_goals exact hloop

/-- The translated `feed` agrees with individual byte transitions on any
`Piece` that holds its bytes in order, however `as_ref` cuts them, from a
state of an invariant on which the parser is lawful. -/
theorem feed_refines_on (inv : P → Prop) (hP : LawfulOn PI full byte inv)
    (hI : Fifo asRef held valid) (s : P) (hs : inv s) (i : fictionet_core.piece.Piece B)
    (hi : valid i) :
    ∃ did s1 i1, parse.Feed.Blanket.feed PI asRef s i = ok (did, s1, i1) ∧
      valid i1 ∧ feed full byte s (held i) = (s1, held i1) := by
  obtain ⟨s1, i1, did, hloop, hv1, hf1⟩ :=
    feed_loop_refines PI asRef full byte held valid inv hP hI s i false (!full s) hi hs
      (Or.inl rfl)
  refine ⟨did, s1, i1, ?_, hv1, hf1⟩
  simp only [parse.Feed.Blanket.feed, hP.full_eq s hs, bind_ok]
  simpa using hloop

/-- The translated `feed` agrees with individual byte transitions on any
`Piece` that holds its bytes in order. -/
theorem feed_refines (hP : Lawful PI full byte) (hI : Fifo asRef held valid)
    (s : P) (i : fictionet_core.piece.Piece B) (hi : valid i) :
    ∃ did s1 i1, parse.Feed.Blanket.feed PI asRef s i = ok (did, s1, i1) ∧
      valid i1 ∧ feed full byte s (held i) = (s1, held i1) :=
  feed_refines_on PI asRef full byte held valid _ hP.on hI s trivial i hi

end Driver

/-- Two pieces holding the same bytes leave the same parser and unconsumed
bytes, whatever runs either shows. -/
theorem feed_cut_independent {P B C : Type} (PI : parse.Bytewise P)
    (left : core.convert.AsRef B (Slice U8)) (right : core.convert.AsRef C (Slice U8))
    (full : P → Bool) (byte : P → U8 → P)
    (heldLeft : fictionet_core.piece.Piece B → List U8)
    (heldRight : fictionet_core.piece.Piece C → List U8)
    (validLeft : fictionet_core.piece.Piece B → Prop)
    (validRight : fictionet_core.piece.Piece C → Prop)
    (hP : Lawful PI full byte) (hL : Fifo left heldLeft validLeft)
    (hR : Fifo right heldRight validRight) (s : P)
    (i : fictionet_core.piece.Piece B) (j : fictionet_core.piece.Piece C)
    (hi : validLeft i) (hj : validRight j)
    (same : heldLeft i = heldRight j) :
    ∃ di dj si sj i1 j1,
      parse.Feed.Blanket.feed PI left s i = ok (di, si, i1) ∧
      parse.Feed.Blanket.feed PI right s j = ok (dj, sj, j1) ∧
      si = sj ∧ heldLeft i1 = heldRight j1 := by
  obtain ⟨di, si, i1, hli, _, hfi⟩ :=
    feed_refines PI left full byte heldLeft validLeft hP hL s i hi
  obtain ⟨dj, sj, j1, hrj, _, hfj⟩ :=
    feed_refines PI right full byte heldRight validRight hP hR s j hj
  have he : (si, heldLeft i1) = (sj, heldRight j1) := by
    rw [← hfi, ← hfj, same]
  exact ⟨di, dj, si, sj, i1, j1, hli, hrj, (Prod.mk.inj he).1, (Prod.mk.inj he).2⟩

#print axioms feed_refines_on
#print axioms feed_refines
#print axioms feed_cut_independent
#print axioms feed_any_cut

end CodecInputProofs
