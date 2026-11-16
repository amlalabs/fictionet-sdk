import CodecMeaning.Counted
import Proofs

/-! # `ListOf`: one value after another

`Listed`, the parser of `ListOf<T>` (`list(T)` and, with a count,
`list(T; count)`), reads values of `T` one after another, each from the
item parser's start (its `reset`), and counts them. It gives one value, the
`List`: the span `[0, used)` of the bytes it took and the count of values.

* With a count, it gives the list as soon as that many values are read.
* Without one, it reads values until the input ends: the list is what
  ending the input gives, when it ends between values.
* An item parser's refusal is the list's, through the error's `into`; a
  value from no bytes refuses `Empty`; past `usize::MAX` bytes it refuses
  `Long`.
* Ending the input inside a value gives the item parser's refusal, or
  `Cut`; with a count not yet reached, ending between values refuses `Cut`,
  unless no byte came.

One condition on the item parser, stated in `listed_reads`: its verdicts
are flat, never `more` (`Verdict.Flat`). `Listed` takes a `Fed::More` from
its item and drops it, which no verdict here describes. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-- A verdict that never gives `more`: one value, a refusal, or wanting
more. -/
def Verdict.Flat {α ε : Type} : Verdict α ε → Prop
  | .more .. => False
  | _ => True

/-- A verdict on the bytes after the first `k`, as a verdict on all of
them. -/
def Verdict.after {α ε : Type} (k : Nat) : Verdict α ε → Verdict α ε
  | .last v n => .last v (k + n)
  | .refuse e n => .refuse e (k + n)
  | v => v

theorem uintOf_usize (u : Usize) : uintOf .Usize u.val = u := by
  cases u with
  | mk bv => simp [uintOf, UScalar.val]

theorem usize_add_one_none (n : Usize) (h : n.val = Usize.max) :
    Usize.checked_add n 1#usize = none := by
  have hs := Usize.checked_add_bv_spec n 1#usize
  cases he : Usize.checked_add n 1#usize with
  | none => rfl
  | some m => rw [he] at hs; scalar_tac

section Verdicts

variable {T V C E : Type}

/-- The list of the first `used` bytes, holding `done` values. -/
def listOf (used done : Nat) : layout.List T :=
  { span := { start := 0#usize, «end» := uintOf .Usize used }, count := uintOf .Usize done,
    item := () }

/-- What ending the input gives `Listed` after it has read `done` values
from `used` bytes, when the bytes of the value it is reading are `rest` and
the item parser's ending there is `e`. -/
def listEnding (into : C → E) (flaw : error.Flaw → E) (cnt : Option Nat) (done used : Nat)
    (rest : Bytes) (e : Ending V C) : Ending (layout.List T) E :=
  if rest = [] then
    match cnt with
    | none => .value (listOf used done)
    | some _ => if used = 0 then .nothing else .refuse (flaw .Cut)
  else
    match e with
    | .refuse e => .refuse (into e)
    | .refuseAfter e => .refuse (into e)
    | .nothing => .refuse (flaw .Cut)
    | .value _ =>
      match cnt with
      | some c =>
        if done + 1 < c then .refuse (flaw .Cut)
        else .value (listOf (used + rest.length) (done + 1))
      | none => .value (listOf (used + rest.length) (done + 1))

/-- What `Listed` reads after it has read `done` values from `used` bytes,
on the bytes `rest` after them, when the item parser reads `D`. Positions
count from the start of `rest`. -/
def listGo (D : Bytes → Verdict V C) (into : C → E) (flaw : error.Flaw → E) (cnt : Option Nat)
    (done used : Nat) (rest : Bytes) : Verdict (layout.List T) E :=
  if cnt.any (fun c => decide (c ≤ done)) then .last (listOf used done) 0
  else
    match D rest with
    | .last _ k =>
      if k = 0 then .refuse (flaw .Empty) 0
      else if Usize.max < used + k then .refuse (flaw .Long) (Usize.max + 1 - used)
      else if k ≤ rest.length then
        (listGo D into flaw cnt (done + 1) (used + k) (rest.drop k)).after k
      -- Not reached: a verdict's bytes are bytes of its input.
      else .refuse (flaw .Empty) 0
    | .refuse e k =>
      if Usize.max < used + k then .refuse (flaw .Long) (Usize.max + 1 - used)
      else .refuse (into e) k
    | .short e =>
      if Usize.max < used + rest.length then .refuse (flaw .Long) (Usize.max + 1 - used)
      else .short (listEnding into flaw cnt done used rest e)
    -- Not covered: `listed_reads` asks for flat item verdicts.
    | .more .. => .refuse (flaw .Empty) 0
termination_by rest.length
decreasing_by
  all_goals (simp only [List.length_drop]; omega)

/-- What `Listed` reads: `listGo` from no values and no bytes. -/
def listReads (D : Bytes → Verdict V C) (into : C → E) (flaw : error.Flaw → E)
    (cnt : Option Nat) (l : Bytes) : Verdict (layout.List T) E :=
  listGo D into flaw cnt 0 0 l

end Verdicts

theorem listGo_flat {T V C E : Type} (D : Bytes → Verdict V C) (into : C → E)
    (flaw : error.Flaw → E) (cnt : Option Nat) :
    ∀ n (rest : Bytes), rest.length = n → ∀ done used,
      (listGo (T := T) D into flaw cnt done used rest).Flat := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro rest hn done used
    rw [listGo]
    split
    · trivial
    · split
      · split
        · trivial
        · split
          · trivial
          · split
            · rename_i k _ _ _ hk
              have := ih (rest.drop k).length (by simp only [List.length_drop]; omega) _ rfl
                (done + 1) (used + k)
              revert this
              cases listGo D into flaw cnt (done + 1) (used + k) (rest.drop k) <;>
                simp [Verdict.after, Verdict.Flat]
            · trivial
      · split <;> trivial
      · split <;> trivial
      · trivial

/-- Feeding never leaves more bytes than it was given. -/
theorem feed_left_le {P : Type} (full : P → Bool) (byte : P → U8 → P) (s : P) (l : Bytes) :
    (CodecInputProofs.feed full byte s l).2.length ≤ l.length := by
  induction l generalizing s with
  | nil => simp [CodecInputProofs.feed]
  | cons b l ih =>
    by_cases hf : full s = true
    · simp [CodecInputProofs.feed, hf]
    · simp only [CodecInputProofs.feed, hf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have := ih (byte s b)
      omega

section Feed

variable {P α ε : Type} (m : Parser P α ε)

/-- A parser that takes bytes until it is full: while fewer than all bytes
are left, every prefix of the bytes it took leaves it wanting more. -/
theorem feed_take_open (l : Bytes) : ∀ (s : P) (i : Nat),
    i + (m.feed s l).2.length < l.length →
    ∃ σ, m.feed s (l.take i) = (σ, []) ∧ m.full σ = false := by
  induction l with
  | nil => intro s i h; simp at h
  | cons b l ih =>
    intro s i h
    by_cases hf : m.full s = true
    · simp [Parser.feed, CodecInputProofs.feed, hf] at h
      omega
    · have hf' : m.full s = false := by simpa using hf
      cases i with
      | zero => exact ⟨s, by simp [Parser.feed, CodecInputProofs.feed], hf'⟩
      | succ i =>
        have h' : i + (m.feed (m.byte s b) l).2.length < l.length := by
          simp only [Parser.feed, CodecInputProofs.feed, hf', Bool.false_eq_true, ↓reduceIte,
            List.length_cons] at h ⊢
          omega
        obtain ⟨σ, hσ, hfσ⟩ := ih _ i h'
        refine ⟨σ, ?_, hfσ⟩
        simpa [Parser.feed, CodecInputProofs.feed, hf'] using hσ

/-- Feeding stops as soon as the parser is full: the bytes it took, fed
alone, leave it the same. -/
theorem feed_prefix (s t : P) (l : Bytes) (k : Nat)
    (h : m.feed s l = (t, l.drop k)) : m.feed s (l.take k) = (t, []) := by
  have hcut := feed_cut m.full m.byte s (l.take k) (l.drop k)
  rw [List.take_append_drop] at hcut
  change m.feed s l = _ at hcut
  rw [h] at hcut
  cases he : m.feed s (l.take k) with
  | mk σ r =>
    change CodecInputProofs.feed m.full m.byte s (l.take k) = (σ, r) at he
    rw [he] at hcut
    by_cases hr : r = []
    · subst hr
      simp only [↓reduceIte] at hcut
      cases hd : l.drop k with
      | nil =>
        rw [hd] at hcut
        simp [CodecInputProofs.feed] at hcut
        simp_all
      | cons b rest =>
        rw [hd] at hcut
        by_cases hfσ : m.full σ = true
        · simp [CodecInputProofs.feed, hfσ] at hcut
          simp_all
        · exfalso
          have hfσ' : m.full σ = false := by simpa using hfσ
          have hlen := congrArg (fun p => p.2.length) hcut
          simp only [CodecInputProofs.feed, hfσ', Bool.false_eq_true, ↓reduceIte] at hlen
          have := feed_left_le m.full m.byte (m.byte σ b) rest
          simp only [List.length_cons] at hlen
          omega
    · exfalso
      simp only [hr, ↓reduceIte] at hcut
      have hlen := congrArg (fun p => p.2.length) hcut
      simp only [List.length_append] at hlen
      have : r.length ≠ 0 := by simpa using hr
      omega

/-- A verdict on the bytes after a first piece the parser takes whole,
shifted to a verdict on all of them. -/
theorem meets_after (s s1 : P) (l : Bytes) (k : Nat) (hk : k ≤ l.length)
    (hf : m.feed s (l.take k) = (s1, [])) (v : Verdict α ε) (hv : v.Flat)
    (h : m.MeetsAt s1 (l.drop k) v) : m.MeetsAt s l (v.after k) := by
  have hfeed : m.feed s l = m.feed s1 (l.drop k) := by
    conv_lhs => rw [← List.take_append_drop k l]
    exact feed_append m.full m.byte s s1 _ _ hf
  cases v with
  | last v n =>
    obtain ⟨hn, t1, t2, h1, h2, h3⟩ := h
    simp only [List.length_drop] at hn
    refine ⟨by omega, t1, t2, ?_, h2, h3⟩
    rw [hfeed, h1, List.drop_drop, Nat.add_comm]
  | refuse e n =>
    obtain ⟨hn, t1, t2, h1, h2, h3⟩ := h
    simp only [List.length_drop] at hn
    refine ⟨by omega, t1, t2, ?_, h2, h3⟩
    rw [hfeed, h1, List.drop_drop, Nat.add_comm]
  | short e =>
    obtain ⟨t1, h1, h2⟩ := h
    exact ⟨t1, by rw [hfeed, h1], h2⟩
  | more => exact hv.elim

end Feed

section Parser

variable {T V E R W C : Type} (L : layout.Layout T V E R W C)

/-- The translated `Listed`, the parser of `ListOf<T>`: its byte
transitions, `next` and `end`. (Its `Parse` instance also holds `show`,
which reads the list's values through a `fictionet_core::Piece`, whose `?`
on `Option` translates to axioms; reading does not use it.) -/
def listedParser : Parser (layout.Listed T R E) (layout.List T) E where
  bytes := layout.Listed.Insts.Fictionet_codecParseBytewise L
  next := layout.Listed.Insts.Fictionet_coreSourceResultFedListClause0_Error.next L
  stop := layout.Listed.Insts.Fictionet_codecParseParseListClause0_Error.end L

local notation "PM" => layoutParser L
local notation "LM" => listedParser L

/-- Whether a `Listed` has read its count of values. -/
def reached (s : layout.Listed T R E) : Bool := s.count.any (fun n => decide (s.done >= n))

/-- The `Listed` that has given its list. -/
def finished (s : layout.Listed T R E) : layout.Listed T R E :=
  let list : layout.List T := ⟨⟨0#usize, s.used⟩, s.done, ()⟩
  { s with given := true, out := some (.Ok (.Last list)) }

/-- A `Listed` after `settle`, as `byte` and `next` leave it. -/
def listedPost (x : Result (core.result.Result Unit E × layout.Listed T R E)) :
    Result (layout.Listed T R E) :=
  x >>= fun p => match p.1 with
    | .Ok _ => ok p.2
    | .Err e => ok { p.2 with given := true, out := some (.Err e) }

variable {s0 : R} (hlaw : (layoutParser L).LawfulFrom s0)
  {into : C → E} {flaw : error.Flaw → E}
  (hi : ∀ e, L.coreconvertIntoInst.into e = ok (into e))
  (hf : ∀ f, L.coreconvertFromSelf_ErrorFlawInst.from f = ok (flaw f))

include hlaw in
/-- The item parser's laws on the states it reaches from `s0`, as
`Proofs`' `Listed` lemmas take them. -/
theorem item_steps : StepsOn L.parseBytewiseInst (PM).full (PM).byte ((PM).Reach s0) :=
  ⟨fun t ht => hlaw.full_eq t ht, fun t ht => hlaw.byte_eq t ht, fun _ b ht => ht.byte b⟩

include hlaw in
theorem listed_full (s : layout.Listed T R E) (hq : (PM).Reach s0 s.part) :
    (LM).full s = (s.given || reached s || (PM).full s.part) :=
  fullMeaning_of_eq _ _ _ (by
    simp only [reached, Bool.or_assoc]
    exact listed_full_eq L (PM).full s (hlaw.full_eq _ hq))

/-- A `Listed` that has given its value or refusal is full. -/
theorem listed_full_given_eq (s : layout.Listed T R E) (hg : s.given = true) :
    layout.Listed.Insts.Fictionet_codecParseBytewise.full L s = ok true := by
  simp [layout.Listed.Insts.Fictionet_codecParseBytewise.full, hg]

theorem listed_full_given (s : layout.Listed T R E) (hg : s.given = true) :
    (LM).full s = true :=
  fullMeaning_of_eq _ _ _ (listed_full_given_eq L s hg)

theorem listed_settle_reached (s : layout.Listed T R E) (hc : reached s = true) :
    layout.Listed.settle_loop L s true (.Ok ()) = ok (.Ok (), finished s) := by
  rw [layout.Listed.settle_loop]
  cases s with
  | mk part count done used inside given out =>
    cases count with
    | none => simp [reached] at hc
    | some n =>
      simp only [reached, Option.any_some, decide_eq_true_eq] at hc
      simp [core.result.Result.is_ok, core.option.Option.is_some_and,
        layout.Listed.settle.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once, hc,
        layout.Listed.finish, layout.List.new, listed_loop_stop, finished]

include hlaw in
theorem listed_settle_open2 (s : layout.Listed T R E) (hq : (PM).Reach s0 s.part)
    (hc : reached s = false)
    (hfp : (PM).full s.part = false) :
    layout.Listed.settle_loop L s true (.Ok ()) = ok (.Ok (), s) :=
  listed_settle_open L (PM).full s hc ((item_steps L hlaw).full_eq _ hq) hfp

include hlaw in
theorem listed_settle_step (s : layout.Listed T R E) (hq : (PM).Reach s0 s.part)
    (hc : reached s = false)
    (hfp : (PM).full s.part = true) :
    layout.Listed.settle_loop L s true (.Ok ()) = (do
      let (o, t) ← (PM).next s.part
      match o with
      | none => layout.Listed.settle_loop L { s with part := t } false (.Ok ())
      | some found =>
        match found with
        | .Ok fed =>
          match fed with
          | .More _ => layout.Listed.settle_loop L { s with part := t } false (.Ok ())
          | .Last _ =>
            if s.inside = 0#usize then do
              let t1 ← core.convert.IntoFrom.into L.coreconvertFromSelf_ErrorFlawInst .Empty
              layout.Listed.settle_loop L { s with part := t } true (.Err t1)
            else do
              let o1 ← lift (Usize.checked_add s.done 1#usize)
              match o1 with
              | none => do
                let t1 ← core.convert.IntoFrom.into L.coreconvertFromSelf_ErrorFlawInst .Long
                layout.Listed.settle_loop L { s with part := t } true (.Err t1)
              | some done1 => do
                let t1 ← L.parseParseInst.reset t
                layout.Listed.settle_loop L { s with part := t1, done := done1, inside := 0#usize }
                  true (.Ok ())
        | .Err failure => do
          let t1 ← L.coreconvertIntoInst.into failure
          layout.Listed.settle_loop L { s with part := t } true (.Err t1)) := by
  rw [layout.Listed.settle_loop]
  have hc' : core.option.Option.is_some_and
      (layout.Listed.settle.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool L) s.count s.done =
      ok false := by
    cases hs : s.count with
    | none => rfl
    | some n =>
      simp only [reached, hs, Option.any_some, decide_eq_false_iff_not] at hc
      simp [core.option.Option.is_some_and,
        layout.Listed.settle.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once, hc]
  simp only [core.result.Result.is_ok, bind_ok, ↓reduceIte, hc', Bool.false_eq_true,
    (item_steps L hlaw).full_eq _ hq, hfp]
  rfl

include hlaw in
/-- A byte into a `Listed` that is reading a value: the item parser takes
it, and `settle` runs. -/
theorem listed_byte_open (s : layout.Listed T R E) (hq : (PM).Reach s0 s.part)
    (b : U8) (hg : s.given = false)
    (hc : reached s = false) (hfp : (PM).full s.part = false) (u i : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u)
    (hin : Usize.checked_add s.inside 1#usize = some i) :
    (LM).bytes.byte s b = listedPost (layout.Listed.settle_loop L
      { s with part := (PM).byte s.part b, used := u, inside := i } true (.Ok ())) := by
  have hfull : layout.Listed.Insts.Fictionet_codecParseBytewise.full L s = ok false := by
    have := listed_full_eq L (PM).full s ((item_steps L hlaw).full_eq _ hq)
    simp only [reached] at hc
    rw [this, hg, hc, hfp]
    rfl
  show layout.Listed.Insts.Fictionet_codecParseBytewise.byte L s b = _
  rw [layout.Listed.Insts.Fictionet_codecParseBytewise.byte, hfull]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, (item_steps L hlaw).byte_eq _ hq, hu, hin,
    lift, listedPost,
    layout.Listed.settle]
  rfl

include hlaw hf in
/-- A byte past `usize::MAX` bytes: the list refuses `Long`. -/
theorem listed_byte_long (s : layout.Listed T R E) (hq : (PM).Reach s0 s.part)
    (b : U8) (hg : s.given = false)
    (hc : reached s = false) (hfp : (PM).full s.part = false) (hu : s.used.val = Usize.max) :
    (LM).bytes.byte s b =
      ok { s with part := (PM).byte s.part b, given := true, out := some (.Err (flaw .Long)) } := by
  have hfull : layout.Listed.Insts.Fictionet_codecParseBytewise.full L s = ok false := by
    have := listed_full_eq L (PM).full s ((item_steps L hlaw).full_eq _ hq)
    simp only [reached] at hc
    rw [this, hg, hc, hfp]
    rfl
  show layout.Listed.Insts.Fictionet_codecParseBytewise.byte L s b = _
  rw [layout.Listed.Insts.Fictionet_codecParseBytewise.byte, hfull]
  simp [(item_steps L hlaw).byte_eq _ hq, usize_add_one_none s.used hu, lift,
    core.convert.IntoFrom.into, hf]

/-- `next` on a `Listed` that has given its value or refusal. -/
theorem listed_next_given (s : layout.Listed T R E) (hg : s.given = true) :
    (LM).next s = ok (s.out, { s with out := none }) := by
  show layout.Listed.Insts.Fictionet_coreSourceResultFedListClause0_Error.next L s = _
  simp [layout.Listed.Insts.Fictionet_coreSourceResultFedListClause0_Error.next, hg,
    core.option.Option.take]

/-- `next` on a `Listed` that has not: `settle` runs first. -/
theorem listed_next_open (s : layout.Listed T R E) (hg : s.given = false) :
    (LM).next s = listedPost (layout.Listed.settle_loop L s true (.Ok ())) >>=
      fun s1 => ok (s1.out, { s1 with out := none }) := by
  show layout.Listed.Insts.Fictionet_coreSourceResultFedListClause0_Error.next L s = _
  simp only [layout.Listed.Insts.Fictionet_coreSourceResultFedListClause0_Error.next, hg,
    Bool.false_eq_true, ↓reduceIte, listedPost, layout.Listed.settle, core.option.Option.take]
  rfl

include hlaw in
/-- `next` on a `Listed` reading a value that wants more: nothing. -/
theorem listed_next_wait (s : layout.Listed T R E) (hq : (PM).Reach s0 s.part)
    (hg : s.given = false)
    (hc : reached s = false) (hfp : (PM).full s.part = false) (ho : s.out = none) :
    (LM).next s = ok (none, s) := by
  rw [listed_next_open L s hg, listed_settle_open2 L hlaw s hq hc hfp]
  simp only [listedPost]
  cases s; simp_all

include hlaw in
/-- Bytes into a `Listed` that keep its item parser wanting more: the item
parser takes them, and they count. -/
theorem listed_prefix (s : layout.Listed T R E) (hq : (PM).Reach s0 s.part)
    (p : Bytes) (σ : R) (hg : s.given = false)
    (hc : reached s = false) (hfeed : (PM).feed s.part p = (σ, []))
    (hfσ : (PM).full σ = false) (hu : s.used.val + p.length ≤ Usize.max)
    (hin : s.inside.val + p.length ≤ Usize.max) :
    ∃ u i : Usize, (LM).feed s p = ({ s with part := σ, used := u, inside := i }, []) ∧
      u.val = s.used.val + p.length ∧ i.val = s.inside.val + p.length := by
  have hnv : (uintOf .Usize p.length).val = p.length := usize_of_val _ (by omega)
  have h := listed_feed_open L (PM).full (PM).byte (item_steps L hlaw) s p σ
    (uintOf .Usize p.length) hq hg
    (by simpa [reached] using hc) hfeed hfσ hnv (by omega) (by omega)
  refine ⟨_, _, h, ?_, ?_⟩
  · have := usize_sat_add_val s.used (uintOf .Usize p.length)
    rw [hnv] at this
    rw [this]
    have := UScalar.max_USize_eq
    omega
  · have := usize_sat_add_val s.inside (uintOf .Usize p.length)
    rw [hnv] at this
    rw [this]
    have := UScalar.max_USize_eq
    omega

include hlaw hi hf in
/-- What ending the input gives a `Listed` that is reading a value and wants
more, when the value's bytes so far are `rest`: `listEnding`. -/
theorem listed_ends (S : layout.Listed T R E) (hq : (PM).Reach s0 S.part)
    (hg : S.given = false) (hc : reached S = false)
    (hfp : (PM).full S.part = false) (ho : S.out = none) (rest : Bytes) (e : Ending V C)
    (used0 : Nat) (hused : S.used.val = used0 + rest.length) (hin : S.inside.val = rest.length)
    (hdone : S.done.val ≤ used0) (hmax : S.used.val ≤ Usize.max)
    (hends : rest ≠ [] → (PM).Ends S.part e) :
    (LM).Ends S (listEnding into flaw (S.count.map (·.val)) S.done.val used0 rest e) := by
  have hset : layout.Listed.settle L S = ok (.Ok (), S) :=
    listed_settle_open2 L hlaw S hq hc hfp
  have hstop : (LM).stop S = layout.Listed.Insts.Fictionet_codecParseParseListClause0_Error.end L S :=
    rfl
  by_cases hr : rest = []
  · subst hr
    have hin0 : S.inside = 0#usize := by
      simp only [List.length_nil] at hin
      exact UScalar.eq_of_val_eq hin
    have hin0v : S.inside.val = 0 := by simpa using hin
    have hu : S.used.val = used0 := by simpa using hused
    cases hcount : S.count with
    | none =>
      simp only [listEnding, ↓reduceIte, Option.map_none, Parser.Ends]
      refine ⟨finished S, { finished S with out := none }, ?_, ?_⟩
      · rw [hstop]
        simp [layout.Listed.Insts.Fictionet_codecParseParseListClause0_Error.end, hg, hset,
          core.result.Result.Insts.CoreOpsTry.branch, hin0, hcount, layout.Listed.finish,
          layout.List.new, finished]
      · rw [listed_next_given L _ rfl]
        simp only [finished, listOf, ← hu, uintOf_usize]
    | some c =>
      have hlt : ¬ c.val ≤ S.done.val := by
        have h := hc
        simp only [reached, hcount, Option.any_some] at h
        intro h2
        have : S.done ≥ c := h2
        simp [this] at h
      have hltv := hlt
      by_cases hu0 : used0 = 0
      · have hu0' : S.used = 0#usize := UScalar.eq_of_val_eq (by rw [hu, hu0]; rfl)
        simp only [listEnding, ↓reduceIte, Option.map_some, hu0, Parser.Ends]
        refine ⟨S, S, ?_, listed_next_wait L hlaw S hq hg hc hfp ho⟩
        rw [hstop]
        simp [layout.Listed.Insts.Fictionet_codecParseParseListClause0_Error.end, hg, hset,
          core.result.Result.Insts.CoreOpsTry.branch, hin0, hcount, hltv, hu0']
      · have hu0' : S.used ≠ 0#usize := by
          intro h; apply hu0; rw [← hu, h]; rfl
        simp only [listEnding, ↓reduceIte, Option.map_some, hu0, Parser.Ends]
        refine ⟨S, ?_⟩
        rw [hstop]
        simp [layout.Listed.Insts.Fictionet_codecParseParseListClause0_Error.end, hg, hset,
          core.result.Result.Insts.CoreOpsTry.branch, hin0, hcount, hltv, hu0',
          core.convert.IntoFrom.into, hf]
  · have hin0 : S.inside ≠ 0#usize := by
      intro h
      apply hr
      rw [h] at hin
      exact List.eq_nil_of_length_eq_zero (by simpa using hin.symm)
    have hin0v : ¬ S.inside.val = 0 := by
      intro h; apply hin0; exact UScalar.eq_of_val_eq h
    have he := hends hr
    cases e with
    | refuse e =>
      obtain ⟨σ2, hst⟩ := he
      simp only [layoutParser] at hst
      simp only [listEnding, hr, ↓reduceIte, Parser.Ends]
      refine ⟨{ S with part := σ2 }, ?_⟩
      rw [hstop]
      simp [layout.Listed.Insts.Fictionet_codecParseParseListClause0_Error.end, hg, hset,
        core.result.Result.Insts.CoreOpsTry.branch, hin0v, hst, core.result.Result.map_err,
        layout.ParseListedListClause0_Error.end.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_Clause2_ErrorClause0_Error.call_once,
        hi, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | refuseAfter e =>
      obtain ⟨σ2, σ3, hst, hnx⟩ := he
      simp only [layoutParser] at hst hnx
      simp only [listEnding, hr, ↓reduceIte, Parser.Ends]
      refine ⟨{ S with part := σ3 }, ?_⟩
      rw [hstop]
      simp [layout.Listed.Insts.Fictionet_codecParseParseListClause0_Error.end, hg, hset,
        core.result.Result.Insts.CoreOpsTry.branch, hin0v, hst, hnx, hi]
    | nothing =>
      obtain ⟨σ2, σ3, hst, hnx⟩ := he
      simp only [layoutParser] at hst hnx
      simp only [listEnding, hr, ↓reduceIte, Parser.Ends]
      refine ⟨{ S with part := σ3 }, ?_⟩
      rw [hstop]
      simp [layout.Listed.Insts.Fictionet_codecParseParseListClause0_Error.end, hg, hset,
        core.result.Result.Insts.CoreOpsTry.branch, hin0v, hst, hnx, core.convert.IntoFrom.into,
        hf]
    | value v =>
      obtain ⟨σ2, σ3, hst, hnx⟩ := he
      simp only [layoutParser] at hst hnx
      have hlen : rest.length ≠ 0 := by simpa using hr
      obtain ⟨d, hd, hdv⟩ := usize_add_one S.done (by omega)
      have hu0' : S.used ≠ 0#usize := by
        intro h; rw [h] at hused; have : (0#usize : Usize).val = 0 := rfl; omega
      let F : layout.Listed T R E :=
        finished { S with part := σ3, done := d, inside := 0#usize }
      have hval : (listOf (used0 + rest.length) (S.done.val + 1) : layout.List T) =
          ⟨⟨0#usize, S.used⟩, d, ()⟩ := by

        simp [listOf, ← hused, ← hdv, uintOf_usize]
      cases hcount : S.count with
      | none =>
        simp only [listEnding, hr, ↓reduceIte, Option.map_none, Parser.Ends]
        refine ⟨F, { F with out := none }, ?_, ?_⟩
        · rw [hstop]
          simp [layout.Listed.Insts.Fictionet_codecParseParseListClause0_Error.end, hg, hset,
            core.result.Result.Insts.CoreOpsTry.branch, hin0v, hst, hnx, lift, hd,
            core.option.Option.ok_or, hcount, layout.Listed.finish, layout.List.new, F, finished]
        · rw [listed_next_given L _ rfl]
          simp [F, finished, hval]
      | some c =>
        by_cases hlt : S.done.val + 1 < c.val
        · have hdcv : ¬ c.val ≤ d.val := by omega
          simp only [listEnding, hr, ↓reduceIte, Option.map_some, hlt, Parser.Ends]
          refine ⟨{ S with part := σ3, done := d, inside := 0#usize }, ?_⟩
          rw [hstop]
          simp [layout.Listed.Insts.Fictionet_codecParseParseListClause0_Error.end, hg, hset,
            core.result.Result.Insts.CoreOpsTry.branch, hin0v, hst, hnx, lift, hd,
            core.option.Option.ok_or, hcount, hdcv, hu0', core.convert.IntoFrom.into, hf]
        · have hdcv : c.val ≤ d.val := by omega
          simp only [listEnding, hr, ↓reduceIte, Option.map_some, hlt, Parser.Ends]
          refine ⟨F, { F with out := none }, ?_, ?_⟩
          · rw [hstop]
            simp [layout.Listed.Insts.Fictionet_codecParseParseListClause0_Error.end, hg, hset,
              core.result.Result.Insts.CoreOpsTry.branch, hin0v, hst, hnx, lift, hd,
              core.option.Option.ok_or, hcount, hdcv, layout.Listed.finish, layout.List.new, F,
              finished]
          · rw [listed_next_given L _ rfl]
            simp [F, finished, hval]

/-- A `Listed` between values: the item parser at its start `s0`, nothing
of the next value taken. -/
def bnd (s0 : R) (cnt : Option Usize) (done used : Usize) : layout.Listed T R E :=
  { part := s0, count := cnt, done, used, inside := 0#usize, given := false, out := none }

theorem reached_bnd (s0 : R) (cnt : Option Usize) (done used : Usize) :
    reached (bnd (T := T) (E := E) s0 cnt done used) =
      (cnt.map (·.val)).any (fun c => decide (c ≤ done.val)) := by
  cases cnt with
  | none => rfl
  | some c =>
    simp only [reached, bnd, Option.any_some, Option.map_some]
    rfl

theorem list_value (s : layout.Listed T R E) :
    (⟨⟨0#usize, s.used⟩, s.done, ()⟩ : layout.List T) = listOf s.used.val s.done.val := by
  simp [listOf, uintOf_usize]

/-- A parser that wants more takes the first byte. -/
theorem feed_moves {P α ε : Type} (m : Parser P α ε) (s : P) (l : Bytes) (hf : m.full s = false)
    (hl : l ≠ []) : (m.feed s l).2.length < l.length := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l =>
    simp only [Parser.feed, CodecInputProofs.feed, hf, Bool.false_eq_true, ↓reduceIte,
      List.length_cons]
    have := feed_left_le m.full m.byte (m.byte s b) l
    omega

include hlaw in
/-- A `Listed` that has read its count gives its list at once. -/
theorem listed_meets_reached (S : layout.Listed T R E) (hq : (PM).Reach s0 S.part)
    (hg : S.given = false)
    (hc : reached S = true) (rest : Bytes) :
    (LM).MeetsAt S rest (.last (listOf S.used.val S.done.val) 0) ∧
      (LM).MeetsAt (finished S) rest (.last (listOf S.used.val S.done.val) 0) := by
  have hfull : (LM).full S = true := by rw [listed_full L hlaw S hq, hc]; simp
  have hfull2 : (LM).full (finished S) = true := listed_full_given L _ rfl
  refine ⟨⟨by simp, S, { finished S with out := none }, by simp [Parser.feed, feed_full _ _ _ _ hfull],
    hfull, ?_⟩, ⟨by simp, finished S, { finished S with out := none },
      by simp [Parser.feed, feed_full _ _ _ _ hfull2], hfull2, ?_⟩⟩
  · rw [listed_next_open L S hg, listed_settle_reached L S hc]
    simp [listedPost, finished, list_value]
  · rw [listed_next_given L _ rfl]
    simp [finished, list_value]

include hlaw in
/-- A `Listed` whose next step is a refusal `err`, before it has taken a
byte more: unsettled, and after `settle`. -/
theorem listed_meets_err (S : layout.Listed T R E) (hq : (PM).Reach s0 S.part)
    (hg : S.given = false)
    (hfp : (PM).full S.part = true) (err : E) (t : R)
    (hs : layout.Listed.settle_loop L S true (.Ok ()) = ok (.Err err, { S with part := t }))
    (rest : Bytes) :
    (LM).MeetsAt S rest (.refuse err 0) ∧
      (LM).MeetsAt { S with part := t, given := true, out := some (.Err err) } rest
        (.refuse err 0) := by
  have hfull : (LM).full S = true := by rw [listed_full L hlaw S hq, hfp]; simp
  have hfull2 : (LM).full { S with part := t, given := true, out := some (.Err err) } = true :=
    listed_full_given L _ rfl
  refine ⟨⟨by simp, S, { S with part := t, given := true, out := none },
    by simp [Parser.feed, feed_full _ _ _ _ hfull], hfull, ?_⟩,
    ⟨by simp, _, { S with part := t, given := true, out := none },
      by simp [Parser.feed, feed_full _ _ _ _ hfull2], hfull2, ?_⟩⟩
  · rw [listed_next_open L S hg, hs]
    simp [listedPost]
  · rw [listed_next_given L _ rfl]

include hi hf in
/-- Between values, with the item parser full at its start: its first
output decides, and it is a refusal. -/
theorem listed_full_start {D : Bytes → Verdict V C} (s0 : R) (hR : (PM).ReadsFrom s0 D)
    (hflat : ∀ l, (D l).Flat) (hs0 : (PM).full s0 = true) (cnt : Option Usize) (done used : Usize)
    (hc : reached (bnd (T := T) (E := E) s0 cnt done used) = false) (rest : Bytes) :
    ∃ err t, layout.Listed.settle_loop L (bnd s0 cnt done used) true (.Ok ()) =
        ok (.Err err, { bnd s0 cnt done used with part := t }) ∧
      listGo (T := T) D into flaw (cnt.map (·.val)) done.val used.val rest = .refuse err 0 := by
  have hm := hR.meets rest
  have hfeed0 : (PM).feed s0 rest = (s0, rest) := feed_full _ _ _ _ hs0
  have hcv := hc
  rw [reached_bnd] at hcv
  have hstep := listed_settle_step L hR.lawful (bnd s0 cnt done used) .start hc hs0
  rw [listGo]
  simp only [hcv, Bool.false_eq_true, ↓reduceIte]
  cases hD : D rest with
  | last v k =>
    rw [hD] at hm
    obtain ⟨hk, s1, t, hf1, hfull1, hnext⟩ := hm
    rw [hfeed0] at hf1
    have hk0 : k = 0 := by
      have := congrArg (fun p => p.2.length) hf1
      simp only [List.length_drop] at this
      omega
    have hs1 : s0 = s1 := (Prod.mk.inj hf1).1
    rw [← hs1] at hnext
    have hn' : (PM).next (bnd (T := T) (E := E) s0 cnt done used).part =
        ok (some (.Ok (.Last v)), t) := hnext
    refine ⟨flaw .Empty, t, ?_, by simp [hk0]⟩
    rw [hstep, hn']
    simp [bnd, core.convert.IntoFrom.into, hf, listed_loop_error]
  | refuse e k =>
    rw [hD] at hm
    obtain ⟨hk, s1, t, hf1, hfull1, hnext⟩ := hm
    rw [hfeed0] at hf1
    have hk0 : k = 0 := by
      have := congrArg (fun p => p.2.length) hf1
      simp only [List.length_drop] at this
      omega
    have hs1 : s0 = s1 := (Prod.mk.inj hf1).1
    rw [← hs1] at hnext
    have hn' : (PM).next (bnd (T := T) (E := E) s0 cnt done used).part =
        ok (some (.Err e), t) := hnext

    refine ⟨into e, t, ?_, by subst hk0; have := usize_le_max used; simp; omega⟩
    rw [hstep, hn']
    simp [hi, listed_loop_error]
  | short e =>
    rw [hD] at hm
    obtain ⟨s1, hf1, hfull1, _⟩ := hm
    rw [hfeed0] at hf1
    have hs1 : s1 = s0 := (Prod.mk.inj hf1).1.symm
    rw [hs1, hs0] at hfull1
    cases hfull1
  | more v k r =>
    have := hflat rest
    rw [hD] at this
    exact this.elim

include hlaw hf in
/-- Past `usize::MAX` bytes while a value is read: `Long`, at the byte that
would count past it. -/
theorem listed_overflow (S : layout.Listed T R E) (hq : (PM).Reach s0 S.part)
    (hg : S.given = false) (hc : reached S = false)
    (rest : Bytes) (j : Nat) (hj : j < rest.length) (σ : R)
    (hσ : (PM).feed S.part (rest.take j) = (σ, [])) (hfσ : (PM).full σ = false)
    (hu : S.used.val + j = Usize.max) (hin : S.inside.val + j ≤ Usize.max) :
    (LM).MeetsAt S rest (.refuse (flaw .Long) (j + 1)) := by
  obtain ⟨u, i, hL, huv, hiv⟩ := listed_prefix L hlaw S hq (rest.take j) σ hg hc hσ hfσ
    (by simp; omega) (by simp; omega)
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)] at huv hiv
  let Sj : layout.Listed T R E := { S with part := σ, used := u, inside := i }
  have hcj : reached Sj = false := hc
  have hfj : (LM).full Sj = false := by
    rw [listed_full L hlaw Sj (Parser.reach_of_feed _ hq hσ)]
    show (Sj.given || reached Sj || (PM).full σ) = false
    rw [hcj]; simp [Sj, hg, hfσ]
  have hbyte := listed_byte_long L hlaw hf Sj (Parser.reach_of_feed _ hq hσ) rest[j] hg hcj hfσ
    (by simp [Sj]; omega)
  let Sj' : layout.Listed T R E :=
    { Sj with part := (PM).byte σ rest[j], given := true, out := some (.Err (flaw .Long)) }
  have hfj' : (LM).full Sj' = true := listed_full_given L _ rfl
  have hfeed : (LM).feed S rest = (Sj', rest.drop (j + 1)) := by
    conv_lhs => rw [← List.take_append_drop j rest]
    rw [Parser.feed, feed_append _ _ S Sj _ _ hL, List.drop_eq_getElem_cons hj]
    simp only [CodecInputProofs.feed, hfj, Bool.false_eq_true, ↓reduceIte]
    rw [show (LM).byte Sj rest[j] = Sj' from byteMeaning_of_eq _ _ _ _ hbyte]
    exact feed_full _ _ _ _ hfj'
  refine ⟨by omega, Sj', { Sj' with out := none }, hfeed, hfj', ?_⟩
  rw [listed_next_given L _ rfl]

include hi hf in
/-- Between values, after `done` values from `used` bytes, a `Listed` does
what `listGo` says on the bytes after them. -/
theorem listed_meets {D : Bytes → Verdict V C} (s0 : R) (hR : (PM).ReadsFrom s0 D)
    (hflat : ∀ l, (D l).Flat) (keep : R → Prop)
    (hk : Keeps L.parseParseInst L.parseBytewiseInst s0 keep) (cnt : Option Usize) :
    ∀ n (rest : Bytes), rest.length = n → ∀ (done used : Usize), done.val ≤ used.val →
      (LM).MeetsAt (bnd s0 cnt done used) rest
        (listGo (T := T) D into flaw (cnt.map (·.val)) done.val used.val rest) := by
  have hlaw := hR.lawful
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro rest hn done used hdu
  -- After a value: the boundary as `settle` leaves it.
  have post : ∀ (rest' : Bytes), rest'.length < n → ∀ (done' used' : Usize),
      done'.val ≤ used'.val →
      ∃ P, listedPost (layout.Listed.settle_loop L (bnd s0 cnt done' used') true (.Ok ())) =
          ok P ∧
        (LM).MeetsAt P rest'
          (listGo (T := T) D into flaw (cnt.map (·.val)) done'.val used'.val rest') := by
    intro rest' hlt done' used' hdu'
    by_cases hc : reached (bnd (T := T) (E := E) s0 cnt done' used') = true
    · refine ⟨finished (bnd s0 cnt done' used'), by
        rw [listed_settle_reached L _ hc]; simp [listedPost], ?_⟩
      have hcv := hc
      rw [reached_bnd] at hcv
      rw [listGo]
      simp only [hcv, ↓reduceIte]
      exact (listed_meets_reached L hlaw _ .start rfl hc rest').2
    · have hc' : reached (bnd (T := T) (E := E) s0 cnt done' used') = false := by simpa using hc
      by_cases hs0 : (PM).full s0 = true
      · obtain ⟨err, t, hs, hgo⟩ :=
          listed_full_start L hi hf s0 hR hflat hs0 cnt done' used' hc' rest'
        refine ⟨{ bnd (T := T) (E := E) s0 cnt done' used' with part := t, given := true, out := some (.Err err) },
          by rw [hs]; simp [listedPost, bnd], ?_⟩
        rw [hgo]
        exact (listed_meets_err L hlaw (bnd s0 cnt done' used') .start rfl hs0 err t hs rest').2
      · have hs0' : (PM).full s0 = false := by simpa using hs0
        refine ⟨bnd s0 cnt done' used', by
          rw [listed_settle_open2 L hlaw _ .start hc' hs0']; simp [listedPost], ?_⟩
        exact ih _ hlt rest' rfl done' used' hdu'
  have hum := usize_le_max used
  by_cases hc : reached (bnd (T := T) (E := E) s0 cnt done used) = true
  · have hcv := hc
    rw [reached_bnd] at hcv
    rw [listGo]
    simp only [hcv, ↓reduceIte]
    exact (listed_meets_reached L hlaw _ .start rfl hc rest).1
  have hc' : reached (bnd (T := T) (E := E) s0 cnt done used) = false := by simpa using hc
  by_cases hs0 : (PM).full s0 = true
  · obtain ⟨err, t, hs, hgo⟩ := listed_full_start L hi hf s0 hR hflat hs0 cnt done used hc' rest
    rw [hgo]
    exact (listed_meets_err L hlaw (bnd s0 cnt done used) .start rfl hs0 err t hs rest).1
  have hs0' : (PM).full s0 = false := by simpa using hs0
  have hcv := hc'
  rw [reached_bnd] at hcv
  have hm := hR.meets rest
  rw [listGo]
  simp only [hcv, Bool.false_eq_true, ↓reduceIte]
  cases hD : D rest with
  | last v k =>
    rw [hD] at hm
    obtain ⟨hkl, σk, σk', hfeed, hfull, hnext⟩ := hm
    have hk0 : k ≠ 0 := by
      intro h0
      subst h0
      by_cases hr : rest = []
      · subst hr
        simp only [Parser.feed, CodecInputProofs.feed, Prod.mk.injEq] at hfeed
        rw [← hfeed.1, hs0'] at hfull
        cases hfull
      · have := feed_moves (PM) s0 rest hs0' hr
        rw [hfeed] at this
        simp at this
    simp only [hk0, ↓reduceIte]
    by_cases hov : Usize.max < used.val + k
    · simp only [hov, ↓reduceIte]
      obtain ⟨σj, hσj, hfσj⟩ := feed_take_open (PM) rest s0 (Usize.max - used.val)
        (by rw [hfeed]; simp; omega)
      have := listed_overflow L hlaw hf (bnd s0 cnt done used) .start rfl hc' rest
        (Usize.max - used.val)
        (by omega) σj hσj hfσj (by simp [bnd]; omega) (by simp [bnd])
      rwa [show Usize.max - used.val + 1 = Usize.max + 1 - used.val by omega] at this
    simp only [hov, ↓reduceIte, hkl]
    have hpre := feed_prefix (PM) s0 σk rest k hfeed
    have htk : rest.take k = rest.take (k - 1) ++ [rest[k - 1]] := by
      rw [← List.take_succ_eq_append_getElem (by omega)]
      congr 1
      omega
    obtain ⟨mid, hmid, hfmid, hbyte⟩ := feed_last (PM).full (PM).byte s0 σk (rest.take (k - 1))
      rest[k - 1] (by rw [← htk]; exact hpre)
    obtain ⟨u1, i1, hL1, hu1, hi1⟩ := listed_prefix L hlaw (bnd s0 cnt done used) .start
      (rest.take (k - 1)) mid rfl hc' hmid hfmid (by simp [bnd]; omega) (by simp [bnd]; omega)
    simp only [List.length_take, bnd] at hu1 hi1
    have hkm : min (k - 1) rest.length = k - 1 := by omega
    rw [hkm] at hu1 hi1
    obtain ⟨u, hu, huv⟩ := usize_add_one u1 (by omega)
    obtain ⟨i, hi', hiv⟩ := usize_add_one i1 (by have : (0#usize : Usize).val = 0 := rfl; omega)
    obtain ⟨d, hd, hdv⟩ := usize_add_one done (by omega)
    let S1 : layout.Listed T R E := { bnd s0 cnt done used with part := mid, used := u1, inside := i1 }
    have hc1 : reached S1 = false := hc'
    have hbo := listed_byte_open L hlaw S1 (Parser.reach_of_feed _ .start hmid) rest[k - 1] rfl hc1
      hfmid u i hu hi'
    have hkeep : keep σk' := hk.after_feed s0 rest σk (rest.drop k) σk' _ hk.start hfeed hnext
    have hn' : (PM).next ((PM).byte mid rest[k - 1]) = ok (some (.Ok (.Last v)), σk') := by
      rw [hbyte]; exact hnext
    have hXfull : (PM).full ((PM).byte mid rest[k - 1]) = true := by rw [hbyte]; exact hfull
    have hstep := listed_settle_step L hlaw
      { S1 with part := (PM).byte mid rest[k - 1], used := u, inside := i }
      ((Parser.reach_of_feed _ .start hmid).byte _) hc1 hXfull
    have hi0 : i ≠ 0#usize := by
      intro h; rw [h] at hiv; have : (0#usize : Usize).val = 0 := rfl; omega
    have hX : layout.Listed.settle_loop L
        { S1 with part := (PM).byte mid rest[k - 1], used := u, inside := i } true (.Ok ()) =
        layout.Listed.settle_loop L (bnd s0 cnt d u) true (.Ok ()) := by
      rw [hstep]
      have hd' : Usize.checked_add S1.done 1#usize = some d := hd
      simp only [hn', bind_ok, uncurry_apply_pair, hi0, ↓reduceIte, lift, hd', hk.reset σk' hkeep]
      rfl
    have hu' : u.val = used.val + k := by omega
    obtain ⟨P, hP, hmP⟩ := post (rest.drop k) (by simp; omega) d u (by omega)
    have hbyteP : (LM).byte S1 rest[k - 1] = P := byteMeaning_of_eq _ _ _ _ (by rw [hbo, hX, hP])
    have hfS1 : (LM).full S1 = false := by
      rw [listed_full L hlaw S1 (Parser.reach_of_feed _ .start hmid)]
      show (S1.given || reached S1 || (PM).full mid) = false
      rw [hc1]
      simp [S1, bnd, hfmid]
    have hfeedB : (LM).feed (bnd s0 cnt done used) (rest.take k) = (P, []) := by
      rw [htk, Parser.feed, feed_append _ _ _ S1 _ _ hL1]
      simp [CodecInputProofs.feed, hfS1, hbyteP]
    have := meets_after (LM) _ P rest k hkl hfeedB _
      (listGo_flat D into flaw _ _ _ rfl _ _) hmP
    rwa [hdv, hu'] at this
  | refuse e k =>
    rw [hD] at hm
    obtain ⟨hkl, σk, σk', hfeed, hfull, hnext⟩ := hm
    have hk0 : k ≠ 0 := by
      intro h0
      subst h0
      by_cases hr : rest = []
      · subst hr
        simp only [Parser.feed, CodecInputProofs.feed, Prod.mk.injEq] at hfeed
        rw [← hfeed.1, hs0'] at hfull
        cases hfull
      · have := feed_moves (PM) s0 rest hs0' hr
        rw [hfeed] at this
        simp at this
    by_cases hov : Usize.max < used.val + k
    · simp only [hov, ↓reduceIte]
      obtain ⟨σj, hσj, hfσj⟩ := feed_take_open (PM) rest s0 (Usize.max - used.val)
        (by rw [hfeed]; simp; omega)
      have := listed_overflow L hlaw hf (bnd s0 cnt done used) .start rfl hc' rest
        (Usize.max - used.val)
        (by omega) σj hσj hfσj (by simp [bnd]; omega) (by simp [bnd])
      rwa [show Usize.max - used.val + 1 = Usize.max + 1 - used.val by omega] at this
    simp only [hov, ↓reduceIte]
    have hpre := feed_prefix (PM) s0 σk rest k hfeed
    have htk : rest.take k = rest.take (k - 1) ++ [rest[k - 1]] := by
      rw [← List.take_succ_eq_append_getElem (by omega)]
      congr 1
      omega
    obtain ⟨mid, hmid, hfmid, hbyte⟩ := feed_last (PM).full (PM).byte s0 σk (rest.take (k - 1))
      rest[k - 1] (by rw [← htk]; exact hpre)
    obtain ⟨u1, i1, hL1, hu1, hi1⟩ := listed_prefix L hlaw (bnd s0 cnt done used) .start
      (rest.take (k - 1)) mid rfl hc' hmid hfmid (by simp [bnd]; omega) (by simp [bnd]; omega)
    simp only [List.length_take, bnd] at hu1 hi1
    have hkm : min (k - 1) rest.length = k - 1 := by omega
    rw [hkm] at hu1 hi1
    obtain ⟨u, hu, huv⟩ := usize_add_one u1 (by omega)
    obtain ⟨i, hi', hiv⟩ := usize_add_one i1 (by have : (0#usize : Usize).val = 0 := rfl; omega)
    let S1 : layout.Listed T R E := { bnd s0 cnt done used with part := mid, used := u1, inside := i1 }
    have hc1 : reached S1 = false := hc'
    have hbo := listed_byte_open L hlaw S1 (Parser.reach_of_feed _ .start hmid) rest[k - 1] rfl hc1
      hfmid u i hu hi'
    have hn' : (PM).next ((PM).byte mid rest[k - 1]) = ok (some (.Err e), σk') := by
      rw [hbyte]; exact hnext
    have hXfull : (PM).full ((PM).byte mid rest[k - 1]) = true := by rw [hbyte]; exact hfull
    have hstep := listed_settle_step L hlaw
      { S1 with part := (PM).byte mid rest[k - 1], used := u, inside := i }
      ((Parser.reach_of_feed _ .start hmid).byte _) hc1 hXfull
    let Sk : layout.Listed T R E :=
      { S1 with part := σk', used := u, inside := i, given := true, out := some (.Err (into e)) }
    have hX : listedPost (layout.Listed.settle_loop L
        { S1 with part := (PM).byte mid rest[k - 1], used := u, inside := i } true (.Ok ())) =
        ok Sk := by
      rw [hstep]
      simp [hn', hi, listed_loop_error, listedPost, Sk]
    have hbyteK : (LM).byte S1 rest[k - 1] = Sk := byteMeaning_of_eq _ _ _ _ (by rw [hbo, hX])
    have hfS1 : (LM).full S1 = false := by
      rw [listed_full L hlaw S1 (Parser.reach_of_feed _ .start hmid)]
      show (S1.given || reached S1 || (PM).full mid) = false
      rw [hc1]
      simp [S1, bnd, hfmid]
    have hfK : (LM).full Sk = true := listed_full_given L _ rfl
    have hfeedB : (LM).feed (bnd s0 cnt done used) rest = (Sk, rest.drop k) := by
      conv_lhs => rw [← List.take_append_drop k rest]
      have h1 : (LM).feed (bnd s0 cnt done used) (rest.take k) = (Sk, []) := by
        rw [htk, Parser.feed, feed_append _ _ _ S1 _ _ hL1]
        simp [CodecInputProofs.feed, hfS1, hbyteK]
      rw [Parser.feed, feed_append _ _ _ Sk _ _ h1]
      exact feed_full _ _ _ _ hfK
    refine ⟨hkl, Sk, { Sk with out := none }, hfeedB, hfK, ?_⟩
    rw [listed_next_given L _ rfl]
  | short e =>
    rw [hD] at hm
    obtain ⟨σ, hfeed, hfσ, _, hends⟩ := hm
    by_cases hov : Usize.max < used.val + rest.length
    · simp only [hov, ↓reduceIte]
      obtain ⟨σj, hσj, hfσj⟩ := feed_take_open (PM) rest s0 (Usize.max - used.val)
        (by rw [hfeed]; simp; omega)
      have := listed_overflow L hlaw hf (bnd s0 cnt done used) .start rfl hc' rest
        (Usize.max - used.val)
        (by omega) σj hσj hfσj (by simp [bnd]; omega) (by simp [bnd])
      rwa [show Usize.max - used.val + 1 = Usize.max + 1 - used.val by omega] at this
    simp only [hov, ↓reduceIte]
    obtain ⟨u, i, hL, hu, hi'⟩ := listed_prefix L hlaw (bnd s0 cnt done used) .start rest σ rfl hc'
      hfeed hfσ (by simp [bnd]; omega) (by simp [bnd]; omega)
    simp only [bnd] at hu hi'
    let S : layout.Listed T R E := { bnd s0 cnt done used with part := σ, used := u, inside := i }
    have hcS : reached S = false := hc'
    have hfS : (LM).full S = false := by
      rw [listed_full L hlaw S (Parser.reach_of_feed _ .start hfeed)]
      show (S.given || reached S || (PM).full σ) = false
      rw [hcS]
      simp [S, bnd, hfσ]
    refine ⟨S, hL, hfS,
      listed_next_wait L hlaw S (Parser.reach_of_feed _ .start hfeed) rfl hcS hfσ rfl, ?_⟩
    exact listed_ends L hlaw hi hf S (Parser.reach_of_feed _ .start hfeed) rfl hcS hfσ rfl rest e
      used.val hu
      (by show i.val = rest.length; have : (0#usize : Usize).val = 0 := rfl; omega) hdu (by show u.val ≤ Usize.max; omega) (fun _ => hends)
  | more v k r =>
    have := hflat rest
    rw [hD] at this
    exact this.elim

/-! ### The states `Listed` reaches -/

/-- The states `Listed` reaches from its start, with its item parser
starting at `s0`: a verdict was given (never a list with more to follow);
or none is held yet and the item parser is at the state the bytes of the
value being read leave it from `s0`. -/
def ListedReached (s0 : R) (s : layout.Listed T R E) : Prop :=
  (s.given = true ∧ ∀ v, s.out ≠ some (.Ok (.More v))) ∨
    (s.given = false ∧ s.out = none ∧ ∃ p, (PM).feed s0 p = (s.part, []))

theorem flat_no_more {D : Bytes → Verdict V C} (hflat : ∀ l, (D l).Flat) :
    ∀ l v n rest, D l ≠ .more v n rest := by
  intro l v n rest h
  have := hflat l
  rw [h] at this
  exact this

include hi hf in
/-- `settle` from a state `Listed` reaches, with nothing held, stays among
the states it reaches: the item parser gives nothing until it is full and
then a value or a refusal (its verdicts are flat), and after a value its
`reset` gives `s0` (`Keeps`). -/
theorem listed_settle_reach {D : Bytes → Verdict V C} (hR : (PM).ReadsFrom s0 D)
    (hflat : ∀ l, (D l).Flat) {keep : R → Prop}
    (hk : Keeps L.parseParseInst L.parseBytewiseInst s0 keep) :
    ∀ (s : layout.Listed T R E) (p : Bytes), s.given = false → s.out = none →
      (PM).feed s0 p = (s.part, []) →
      ∃ t, listedPost (layout.Listed.settle_loop L s true (.Ok ())) = ok t ∧
        ListedReached L s0 t := by
  suffices h : ∀ m (s : layout.Listed T R E) (p : Bytes), s.inside.val = m → s.given = false →
      s.out = none → (PM).feed s0 p = (s.part, []) →
      ∃ t, listedPost (layout.Listed.settle_loop L s true (.Ok ())) = ok t ∧
        ListedReached L s0 t from fun s p => h _ s p rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro s p hm hg ho hp
  have hq := Parser.reach_of_feed _ .start hp
  by_cases hc : reached s = true
  · refine ⟨finished s, by rw [listed_settle_reached L s hc]; simp [listedPost],
      Or.inl ⟨rfl, ?_⟩⟩
    intro v
    simp [finished]
  have hc' : reached s = false := by simpa using hc
  cases hfp : (PM).full s.part
  · exact ⟨s, by rw [listed_settle_open2 L hR.lawful s hq hc' hfp]; simp [listedPost],
      Or.inr ⟨hg, ho, p, hp⟩⟩
  rw [listed_settle_step L hR.lawful s hq hc' hfp]
  rcases (PM).next_of_full hR.meets (flat_no_more hflat) p hp hfp with ⟨v, t, hn⟩ | ⟨e, t, hn⟩
  · rw [hn]
    by_cases hz : s.inside = 0#usize
    · refine ⟨{ s with part := t, given := true, out := some (.Err (flaw .Empty)) }, ?_,
        Or.inl ⟨rfl, by simp⟩⟩
      simp [hz, core.convert.IntoFrom.into, hf, listed_loop_error, listedPost]
    · cases hd : Usize.checked_add s.done 1#usize with
      | none =>
        refine ⟨{ s with part := t, given := true, out := some (.Err (flaw .Long)) }, ?_,
          Or.inl ⟨rfl, by simp⟩⟩
        simp [hz, lift, core.convert.IntoFrom.into, hf, listed_loop_error, listedPost]
      | some d =>
        have hkt : keep t := hk.next _ _ _ (hk.reach hq) hn
        have hm0 : 0 < m := by
          rw [← hm]
          have : s.inside.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
          omega
        obtain ⟨t', ht', hr'⟩ := ih 0 hm0 { s with part := s0, done := d, inside := 0#usize } []
          rfl hg ho rfl
        refine ⟨t', ?_, hr'⟩
        simp [hz, lift, hk.reset t hkt]
        exact ht'
  · rw [hn]
    refine ⟨{ s with part := t, given := true, out := some (.Err (into e)) }, ?_,
      Or.inl ⟨rfl, by simp⟩⟩
    simp [hi, listed_loop_error, listedPost]

include hi hf in
/-- On the states it reaches, `Listed`'s `full` returns, and its `byte`
returns and stays among them. -/
theorem listed_reached_byte {D : Bytes → Verdict V C} (hR : (PM).ReadsFrom s0 D)
    (hflat : ∀ l, (D l).Flat) {keep : R → Prop}
    (hk : Keeps L.parseParseInst L.parseBytewiseInst s0 keep) (s : layout.Listed T R E)
    (hs : ListedReached L s0 s) :
    (∃ v, (LM).bytes.full s = ok v) ∧
      ∀ b, ∃ s', (LM).bytes.byte s b = ok s' ∧ ListedReached L s0 s' := by
  rcases hs with ⟨hg, hno⟩ | ⟨hg, ho, p, hp⟩
  · refine ⟨⟨true, listed_full_given_eq L s hg⟩, fun b => ⟨s, ?_, Or.inl ⟨hg, hno⟩⟩⟩
    show layout.Listed.Insts.Fictionet_codecParseBytewise.byte L s b = ok s
    rw [layout.Listed.Insts.Fictionet_codecParseBytewise.byte, listed_full_given_eq L s hg]
    simp
  have hq := Parser.reach_of_feed _ .start hp
  have hfe := listed_full_eq L (PM).full s ((item_steps L hR.lawful).full_eq _ hq)
  refine ⟨⟨_, hfe⟩, fun b => ?_⟩
  by_cases hfull : (s.given ||
      (s.count.any (fun n => decide (s.done >= n)) || (PM).full s.part)) = true
  · refine ⟨s, ?_, Or.inr ⟨hg, ho, p, hp⟩⟩
    show layout.Listed.Insts.Fictionet_codecParseBytewise.byte L s b = ok s
    rw [layout.Listed.Insts.Fictionet_codecParseBytewise.byte, hfe, hfull]
    simp
  have hfalse : (s.given ||
      (s.count.any (fun n => decide (s.done >= n)) || (PM).full s.part)) = false := by
    simpa using hfull
  have hparts := Bool.or_eq_false_iff.mp hfalse
  have hc : reached s = false := (Bool.or_eq_false_iff.mp hparts.2).1
  have hfp : (PM).full s.part = false := (Bool.or_eq_false_iff.mp hparts.2).2
  have hfull0 : layout.Listed.Insts.Fictionet_codecParseBytewise.full L s = ok false := by
    rw [hfe, hfalse]
  have hb := (item_steps L hR.lawful).byte_eq _ hq b
  let X : layout.Listed T R E :=
    { s with part := (PM).byte s.part b, given := true, out := some (.Err (flaw .Long)) }
  have hX : ListedReached L s0 X := Or.inl ⟨rfl, by simp [X]⟩
  cases hu : Usize.checked_add s.used 1#usize with
  | none =>
    refine ⟨X, ?_, hX⟩
    show layout.Listed.Insts.Fictionet_codecParseBytewise.byte L s b = _
    rw [layout.Listed.Insts.Fictionet_codecParseBytewise.byte, hfull0]
    simp [hb, hu, lift, core.convert.IntoFrom.into, hf, X]
  | some u =>
    cases hin : Usize.checked_add s.inside 1#usize with
    | none =>
      refine ⟨X, ?_, hX⟩
      show layout.Listed.Insts.Fictionet_codecParseBytewise.byte L s b = _
      rw [layout.Listed.Insts.Fictionet_codecParseBytewise.byte, hfull0]
      simp [hb, hu, hin, lift, core.convert.IntoFrom.into, hf, X]
    | some i =>
      have hp' : (PM).feed s0 (p ++ [b]) = ((PM).byte s.part b, []) := by
        rw [(PM).feed_append_eq p [b] hp]
        simp [Parser.feed, CodecInputProofs.feed, hfp]
      obtain ⟨t, ht, htr⟩ := listed_settle_reach L hi hf hR hflat hk
        { s with part := (PM).byte s.part b, used := u, inside := i } (p ++ [b]) hg ho hp'
      exact ⟨t, (listed_byte_open L hR.lawful s hq b hg hc hfp u i hu hin).trans ht, htr⟩

include hi hf in
/-- `Listed` gives no list with more to follow from a state it reaches. -/
theorem listed_reached_more {D : Bytes → Verdict V C} (hR : (PM).ReadsFrom s0 D)
    (hflat : ∀ l, (D l).Flat) {keep : R → Prop}
    (hk : Keeps L.parseParseInst L.parseBytewiseInst s0 keep) (s s' : layout.Listed T R E)
    (v : layout.List T) (hs : ListedReached L s0 s)
    (hn : (LM).next s = ok (some (.Ok (.More v)), s')) : False := by
  rcases hs with ⟨hg, hno⟩ | ⟨hg, ho, p, hp⟩
  · rw [listed_next_given L s hg] at hn
    simp only [ok.injEq, Prod.mk.injEq] at hn
    exact hno v hn.1
  · obtain ⟨t, ht, htr⟩ := listed_settle_reach L hi hf hR hflat hk s p hg ho hp
    rw [listed_next_open L s hg, ht] at hn
    simp at hn
    rcases htr with ⟨_, htno⟩ | ⟨_, hto, _⟩
    · exact htno v hn.1
    · rw [hto] at hn
      cases hn.1

include hi hf in
/-- `Listed` keeps the laws on every state it reaches, when its item
parser reads flat verdicts from `s0` and its `reset` gives `s0` after a
value (`Keeps`). -/
theorem listed_lawful_from {D : Bytes → Verdict V C} (hR : (PM).ReadsFrom s0 D)
    (hflat : ∀ l, (D l).Flat) {keep : R → Prop}
    (hk : Keeps L.parseParseInst L.parseBytewiseInst s0 keep) (s : layout.Listed T R E)
    (hs : ListedReached L s0 s) : (LM).LawfulFrom s := by
  apply Parser.lawfulFrom_of_inv _ (ListedReached L s0) hs
  · intro t b ht
    obtain ⟨t', hb, ht'⟩ := (listed_reached_byte L hi hf hR hflat hk t ht).2 b
    change ListedReached L s0 (byteMeaning (LM).bytes t b)
    rw [byteMeaning_of_eq _ _ _ _ hb]
    exact ht'
  · intro t t' v ht hn
    exact (listed_reached_more L hi hf hR hflat hk t t' v ht hn).elim
  · intro t ht
    obtain ⟨v, hv⟩ := (listed_reached_byte L hi hf hR hflat hk t ht).1
    change _ = ok (fullMeaning (LM).bytes t)
    rw [fullMeaning_of_eq _ _ _ hv]
    exact hv
  · intro t ht b
    obtain ⟨t', hb, _⟩ := (listed_reached_byte L hi hf hR hflat hk t ht).2 b
    change _ = ok (byteMeaning (LM).bytes t b)
    rw [byteMeaning_of_eq _ _ _ _ hb]
    exact hb
  · intro t ht hfull r
    rcases ht with ⟨hg, _⟩ | ⟨hg, ho, p, hp⟩
    · rw [listed_full_given L t hg] at hfull
      cases hfull
    have hq := Parser.reach_of_feed _ .start hp
    refine listed_run_eq_byte L (PM).full (PM).byte (item_steps L hR.lawful) t hq
      (fun r hf => hR.lawful.run_eq _ hq hf r) ?_ r
    intro l part used inside hl
    obtain ⟨x, hx, _⟩ := listed_settle_reach L hi hf hR hflat hk
      { t with part := part, used := used, inside := inside } (p ++ l) hg ho
      (((PM).feed_append_eq p l hp).trans hl)
    obtain ⟨v, hv, _⟩ := bind_eq_ok hx
    exact ⟨v, hv⟩

include hi hf in
/-- `ListOf<T>` (`list(T)`), from its parser, reads `listReads D into flaw
none`: values of `T` one after another until the input ends, given that
`T`'s parser, from its start `s0`, reads `D` with flat verdicts; that its
`reset` gives `s0` on the states it keeps (`Keeps`); and that an item
refusal `e` becomes `into e` and a flaw `f` becomes `flaw f`. -/
theorem listed_reads {D : Bytes → Verdict V C} (s0 : R) (hpar : L.parser = ok s0)
    (hR : (PM).ReadsFrom s0 D) (hflat : ∀ l, (D l).Flat) (keep : R → Prop)
    (hk : Keeps L.parseParseInst L.parseBytewiseInst s0 keep)
    (s : layout.Listed T R E) (hs : layout.ListOf.Insts.Fictionet_codecLayoutLayoutAListClause0_ErrorListedPutBytesClause0_Error.parser L = ok s) :
    (LM).ReadsFrom s (listReads D into flaw none) := by
  simp only [layout.ListOf.Insts.Fictionet_codecLayoutLayoutAListClause0_ErrorListedPutBytesClause0_Error.parser,
    hpar, bind_ok, ok.injEq] at hs
  subst hs
  refine ⟨listed_lawful_from L hi hf hR hflat hk _ (Or.inr ⟨rfl, rfl, [], rfl⟩), fun l => ?_⟩
  exact listed_meets L hi hf s0 hR hflat keep hk none l.length l rfl 0#usize 0#usize (le_refl _)

include hi hf in
/-- `ListOf<T>` with a count (`list(T; count)`), from its parser and
`set_count`, reads `listReads D into flaw (some count)`: `count` values of
`T`, then the list. -/
theorem listed_count_reads {D : Bytes → Verdict V C} (s0 : R) (hpar : L.parser = ok s0)
    (hR : (PM).ReadsFrom s0 D) (hflat : ∀ l, (D l).Flat) (keep : R → Prop)
    (hk : Keeps L.parseParseInst L.parseBytewiseInst s0 keep)
    (count : Usize) (s1 s : layout.Listed T R E) (hs1 : layout.ListOf.Insts.Fictionet_codecLayoutLayoutAListClause0_ErrorListedPutBytesClause0_Error.parser L = ok s1)
    (hs : layout.Listed.set_count L s1 count = ok s) :
    (LM).ReadsFrom s (listReads D into flaw (some count.val)) := by
  simp only [layout.ListOf.Insts.Fictionet_codecLayoutLayoutAListClause0_ErrorListedPutBytesClause0_Error.parser,
    hpar, bind_ok, ok.injEq] at hs1
  subst hs1
  simp only [layout.Listed.set_count, ok.injEq] at hs
  subst hs
  refine ⟨listed_lawful_from L hi hf hR hflat hk _ (Or.inr ⟨rfl, rfl, [], rfl⟩), fun l => ?_⟩
  exact listed_meets L hi hf s0 hR hflat keep hk (some count) l.length l rfl 0#usize 0#usize
    (le_refl _)

end Parser

/-! ## Closing: lists of big-endian `u16` -/

/-- A fixed-width number's verdicts are flat. -/
theorem uint_flat {T : Type} (N : Usize) (wire : Bytes → Nat) (max : Nat) (ofNat : Nat → T)
    (l : Bytes) : (uintReads N wire max ofNat l).Flat := by
  unfold uintReads
  repeat' first | trivial | split

local notation "U16BE" =>
  layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
    parse.Be.Insts.Fictionet_codecParseEndian

theorem u16_be_start : (U16BE).parser =
    ok { so_far := 0#u64, «have» := 0#usize, given := false, out := none, kind := () } := rfl

/-- `ListOf<Int<u16, Be>>` (`list(u16 be)`) reads big-endian `u16`s two
bytes each until the input ends, and gives their span and count. -/
theorem list_u16_be_reads (s : layout.Listed _ _ error.Flaw) (hs : layout.ListOf.Insts.Fictionet_codecLayoutLayoutAListClause0_ErrorListedPutBytesClause0_Error.parser U16BE = ok s) :
    (listedParser U16BE).ReadsFrom s
      (listReads (uintReads 2#usize beNat 65535 (uintOf .U16)) uintFlaw id none) :=
  listed_reads U16BE (fun e => by cases e <;> rfl) (fun _ => rfl) _ u16_be_start
    (u16_be_reads _ u16_be_start).reads_from (uint_flat _ _ _ _) _
    (Keeps.always _ _ _ (fun _ => rfl)) s hs

/-- `list(u16 be; count)` reads `count` big-endian `u16`s, then gives
their span and count. -/
theorem list_u16_be_count_reads (count : Usize) (s1 s : layout.Listed _ _ error.Flaw)
    (hs1 : layout.ListOf.Insts.Fictionet_codecLayoutLayoutAListClause0_ErrorListedPutBytesClause0_Error.parser U16BE = ok s1) (hs : layout.Listed.set_count U16BE s1 count = ok s) :
    (listedParser U16BE).ReadsFrom s
      (listReads (uintReads 2#usize beNat 65535 (uintOf .U16)) uintFlaw id (some count.val)) :=
  listed_count_reads U16BE (fun e => by cases e <;> rfl) (fun _ => rfl) _ u16_be_start
    (u16_be_reads _ u16_be_start).reads_from (uint_flat _ _ _ _) _
    (Keeps.always _ _ _ (fun _ => rfl)) count
    s1 s hs1 hs

#print axioms listed_lawful_from
#print axioms listed_reads
#print axioms listed_count_reads
#print axioms list_u16_be_reads
#print axioms list_u16_be_count_reads

end CodecMeaning
