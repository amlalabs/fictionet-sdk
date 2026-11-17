import PrefixIntProtoSpec

/-! A plain model of the incremental integer codec, including its stopping
position. The model chooses the outcome allowed by the protocol relation;
the proofs show that choice is unique and is stable once decided. -/

namespace PrefixInt.Interface.Satisfiable

theorem must_unique {N : PrefixSize} {L : Limits} {bs : List UInt8} {a b : Outcome}
    (ha : DecoderMust N L bs a) (hb : DecoderMust N L bs b) : a = b := by
  classical
  by_cases hr : HasRep N bs
  · obtain ⟨rep, v, rest, he, hw⟩ := hr
    by_cases hl : Within L rep v
    · exact (ha.1 _ _ _ he hw).1 hl |>.trans ((hb.1 _ _ _ he hw).1 hl).symm
    · exact (ha.1 _ _ _ he hw).2 hl |>.trans ((hb.1 _ _ _ he hw).2 hl).symm
  · by_cases hc : ∃ ext v, Represents N (bs ++ ext) v ∧ Within L (bs ++ ext) v
    · exact (ha.2 hr).1 hc |>.trans ((hb.2 hr).1 hc).symm
    · have hn : ∀ ext v, Represents N (bs ++ ext) v → ¬ Within L (bs ++ ext) v :=
        fun ext v hw hl => hc ⟨ext, v, hw, hl⟩
      exact (ha.2 hr).2 hn |>.trans ((hb.2 hr).2 hn).symm

noncomputable def outcome (N : PrefixSize) (L : Limits) (bs : List UInt8) : Outcome :=
  Classical.choose (decoderMust_satisfiable N L bs)

theorem outcome_spec (N : PrefixSize) (L : Limits) (bs : List UInt8) :
    DecoderMust N L bs (outcome N L bs) :=
  Classical.choose_spec (decoderMust_satisfiable N L bs)

theorem outcome_eq {N : PrefixSize} {L : Limits} {bs : List UInt8} {o : Outcome}
    (h : DecoderMust N L bs o) : outcome N L bs = o :=
  must_unique (outcome_spec N L bs) h

theorem needMore_noRep {N : PrefixSize} {L : Limits} {bs : List UInt8}
    (h : outcome N L bs = .needMore) : ¬ HasRep N bs := by
  classical
  rintro ⟨rep, v, rest, he, hw⟩
  have hs := (outcome_spec N L bs).1 rep v rest he hw
  by_cases hl : Within L rep v
  · have := hs.1 hl; simp [h] at this
  · have := hs.2 hl; simp [h] at this

theorem outcome_terminal (N : PrefixSize) (L : Limits) (bs tail : List UInt8)
    (ht : outcome N L bs ≠ .needMore) :
    outcome N L (bs ++ tail) = outcome N L bs := by
  classical
  by_cases hr : HasRep N bs
  · obtain ⟨rep, v, rest, he, hw⟩ := hr
    have he' : bs ++ tail = rep ++ (rest ++ tail) := by rw [he, List.append_assoc]
    have ha := (outcome_spec N L bs).1 rep v rest he hw
    have hb := (outcome_spec N L (bs ++ tail)).1 rep v (rest ++ tail) he' hw
    by_cases hl : Within L rep v
    · exact (hb.1 hl).trans (ha.1 hl).symm
    · exact (hb.2 hl).trans (ha.2 hl).symm
  · have hc : ¬ ∃ ext v, Represents N (bs ++ ext) v ∧ Within L (bs ++ ext) v := by
      intro hc
      exact ht ((outcome_spec N L bs).2 hr |>.1 hc)
    have herr : outcome N L bs = .decodingError :=
      (outcome_spec N L bs).2 hr |>.2 (fun ext v hw hl => hc ⟨ext, v, hw, hl⟩)
    rw [herr]
    apply outcome_eq
    constructor
    · intro rep v rest he hw
      refine ⟨?_, fun _ => rfl⟩
      intro hl
      rcases List.append_eq_append_iff.mp he with ⟨ext, hre, _⟩ | ⟨ext, hbe, _⟩
      · exact False.elim (hc ⟨ext, v, hre ▸ hw, hre ▸ hl⟩)
      · exact False.elim (hr ⟨rep, v, ext, hbe, hw⟩)
    · intro _
      refine ⟨?_, fun _ => rfl⟩
      rintro ⟨ext, v, hw, hl⟩
      exact False.elim (hc ⟨tail ++ ext, v,
        by simpa only [List.append_assoc] using hw,
        by simpa only [List.append_assoc] using hl⟩)

structure State where
  width : PrefixSize
  limits : Limits
  bytes : List UInt8

noncomputable def reader : Reader State where
  start N L := ⟨N, L, []⟩
  byte s b := { s with bytes := s.bytes ++ [b] }
  full s := decide (outcome s.width s.limits s.bytes ≠ .needMore)
  result s := outcome s.width s.limits s.bytes

theorem feed_spec (s : State) (input : List UInt8) :
    DecoderMust s.width s.limits (s.bytes ++ input)
      (reader.result (reader.feed s input).1) := by
  induction input generalizing s with
  | nil => simpa only [Reader.feed, List.append_nil, reader] using outcome_spec s.width s.limits s.bytes
  | cons b input ih =>
    by_cases hf : reader.full s = true
    · simp only [Reader.feed, hf, ↓reduceIte]
      have ht : outcome s.width s.limits s.bytes ≠ .needMore := by
        simpa only [reader, decide_eq_true_eq] using hf
      have hs := outcome_spec s.width s.limits (s.bytes ++ b :: input)
      rw [outcome_terminal _ _ _ _ ht] at hs
      exact hs
    · simp only [Reader.feed, hf, Bool.false_eq_true, ↓reduceIte]
      simpa only [reader, List.append_assoc, List.singleton_append] using ih (reader.byte s b)

def ValueFits (s : State) : Prop :=
  ∀ v used, outcome s.width s.limits s.bytes = .value v used → used = s.bytes.length

theorem valueFits_start (N : PrefixSize) (L : Limits) : ValueFits (reader.start N L) := by
  intro v used hv
  have hs := outcome_spec N L []
  have hn : ¬ HasRep N [] := by
    rintro ⟨rep, _, rest, he, hw⟩
    cases hw <;> simp at he
  classical
  by_cases hc : ∃ ext v, Represents N ([] ++ ext) v ∧ Within L ([] ++ ext) v
  · have := (hs.2 hn).1 hc; simp only [reader] at hv; rw [hv] at this; cases this
  · have := (hs.2 hn).2 (fun ext v hw hl => hc ⟨ext, v, hw, hl⟩)
    simp only [reader] at hv; rw [hv] at this; cases this

theorem valueFits_byte (s : State) (b : UInt8) (hf : reader.full s ≠ true) :
    ValueFits (reader.byte s b) := by
  classical
  have hn : outcome s.width s.limits s.bytes = .needMore := by
    by_cases hn : outcome s.width s.limits s.bytes = .needMore
    · exact hn
    · exact False.elim (hf (by simpa only [reader, decide_eq_true_eq] using hn))
  have hnr := needMore_noRep hn
  intro v used hv
  change outcome s.width s.limits (s.bytes ++ [b]) = .value v used at hv
  have hs := outcome_spec s.width s.limits (s.bytes ++ [b])
  by_cases hr : HasRep s.width (s.bytes ++ [b])
  · obtain ⟨rep, w, rest, he, hw⟩ := hr
    have hl : Within s.limits rep w := by
      by_cases hl : Within s.limits rep w
      · exact hl
      · have hh := (hs.1 _ _ _ he hw).2 hl
        rw [hv] at hh; cases hh
    have heq := (hs.1 _ _ _ he hw).1 hl
    rw [hv] at heq
    have hu : used = rep.length := (Outcome.value.inj heq).2
    rcases List.append_eq_append_iff.mp he with ⟨ext, hre, hb⟩ | ⟨ext, hbe, _⟩
    · have hne : ext ≠ [] := by
        intro hext; rw [hext, List.append_nil] at hre
        exact hnr ⟨rep, w, [], by simpa using hre.symm, hw⟩
      have hlen := congrArg List.length hb
      have hpos : 0 < ext.length := by cases ext <;> simp_all
      simp only [List.length_singleton, List.length_append] at hlen
      have hr0 : rest = [] := by cases rest <;> simp_all <;> omega
      rw [hr0, List.append_nil] at he
      simp only [reader]
      rw [hu, he]
    · exact False.elim (hnr ⟨rep, w, ext, hbe, hw⟩)
  · by_cases hc : ∃ ext v, Represents s.width ((s.bytes ++ [b]) ++ ext) v ∧
        Within s.limits ((s.bytes ++ [b]) ++ ext) v
    · have := (hs.2 hr).1 hc; rw [hv] at this; cases this
    · have := (hs.2 hr).2 (fun ext v hw hl => hc ⟨ext, v, hw, hl⟩)
      rw [hv] at this; cases this

theorem feed_valueFits (s : State) (input : List UInt8) (hs : ValueFits s) :
    ValueFits (reader.feed s input).1 := by
  induction input generalizing s with
  | nil => exact hs
  | cons b input ih =>
    by_cases hf : reader.full s = true
    · simpa only [Reader.feed, hf, ↓reduceIte] using hs
    · simpa only [Reader.feed, hf, Bool.false_eq_true, ↓reduceIte] using
        ih (reader.byte s b) (valueFits_byte s b hf)

theorem feed_length (s : State) (input : List UInt8) :
    (reader.feed s input).1.bytes.length = s.bytes.length + (reader.feed s input).2 := by
  induction input generalizing s with
  | nil => simp only [Reader.feed, Nat.add_zero]
  | cons b input ih =>
    by_cases hf : reader.full s = true
    · simp only [Reader.feed, hf, ↓reduceIte, Nat.add_zero]
    · simp only [Reader.feed, hf, Bool.false_eq_true, ↓reduceIte]
      have hi := ih (reader.byte s b)
      change (reader.feed (reader.byte s b) input).1.bytes.length =
        (s.bytes ++ [b]).length + (reader.feed (reader.byte s b) input).2 at hi
      simp only [List.length_append, List.length_singleton] at hi
      omega

theorem obligations (valueBound octetBound : Nat) :
    Obligations reader rfcWriter valueBound octetBound where
  reader := {
    decode := fun N L input _ _ => by
      simpa only [reader, List.nil_append] using feed_spec (reader.start N L) input
    used := fun N L input v used _ _ hv => by
      have hf := feed_valueFits (reader.start N L) input (valueFits_start N L)
      have hu := hf v used hv
      have hl := feed_length (reader.start N L) input
      change (reader.feed (reader.start N L) input).1.bytes.length =
        0 + (reader.feed (reader.start N L) input).2 at hl
      omega
    full := fun _ _ _ _ _ => by simp only [reader, decide_eq_true_eq]
  }
  writer := rfcWriter_obligations valueBound

def exampleLimits : Limits := ⟨2 ^ 64 - 1, 16⟩

theorem reads_extended :
    reader.result (reader.feed (reader.start N5 exampleLimits) [0x1f, 0x9a, 0x0a, 0xff]).1 =
      .value 1337 3 ∧
    (reader.feed (reader.start N5 exampleLimits) [0x1f, 0x9a, 0x0a, 0xff]).2 = 3 := by
  have hw : Represents N5 [0x1f, 0x9a, 0x0a] 1337 :=
    Represents.extended 0x1f [0x9a, 0x0a] (by decide) (by decide)
  have hs := (obligations (2 ^ 64 - 1) 16).reader.decode N5 exampleLimits
    [0x1f, 0x9a, 0x0a, 0xff] (by decide) (by decide)
  have hv := (hs.1 [0x1f, 0x9a, 0x0a] 1337 [0xff] rfl hw).1 (by
    unfold Within exampleLimits; decide +kernel)
  exact ⟨hv, (obligations (2 ^ 64 - 1) 16).reader.used _ _ _ _ _
    (by decide) (by decide) hv⟩

theorem writes_extended : rfcWriter.encode N5 0 1337 = some [0x1f, 0x9a, 0x0a] := by
  decide +kernel

theorem reads_in_pieces :
    reader.result
      (reader.feed (reader.feed (reader.start N5 exampleLimits) [0x1f]).1
        [0x9a, 0x0a, 0xff]).1 = .value 1337 3 := by
  have h := Reader.feed_append reader (reader.start N5 exampleLimits) [0x1f] [0x9a, 0x0a, 0xff]
  have hh := congrArg (fun p => reader.result p.1) h
  exact hh.symm.trans reads_extended.1

theorem rejects_unfinished_overlong :
    reader.result (reader.feed (reader.start N5 ⟨2 ^ 64 - 1, 2⟩) [0x1f, 0x80]).1 =
      .decodingError ∧
    reader.full (reader.feed (reader.start N5 ⟨2 ^ 64 - 1, 2⟩) [0x1f, 0x80]).1 = true := by
  have hn : ¬ HasRep N5 [0x1f, 0x80] := by
    rintro ⟨rep, v, rest, he, hw⟩
    cases hw with
    | inPrefix b hb =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, _⟩ := he
      exact absurd hb (by decide +kernel)
    | extended b cs _ hc =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      cases cs with
      | nil => simp only [isContList, Bool.false_eq_true] at hc
      | cons c cs =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, he⟩ := he
        cases cs with
        | nil => exact absurd hc (by decide +kernel)
        | cons d cs => simp only [List.cons_append] at he; cases he
  have hs := (obligations (2 ^ 64 - 1) 2).reader.decode N5 ⟨2 ^ 64 - 1, 2⟩
    [0x1f, 0x80] (by decide) (by decide)
  have herr := (hs.2 hn).2 (by
    intro ext v hw hl
    have hlen := hl.2
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hext : ext = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hext
    exact hn ⟨[0x1f, 0x80], v, [], rfl, hw⟩)
  refine ⟨herr, ?_⟩
  have hh := (obligations (2 ^ 64 - 1) 2).reader.full N5 ⟨2 ^ 64 - 1, 2⟩
    [0x1f, 0x80] (by decide) (by decide)
  exact hh.mpr (by rw [herr]; decide)

theorem reads_padded :
    reader.result (reader.feed (reader.start N5 exampleLimits) [0x1f, 0x80, 0x80, 0]).1 =
      .value 31 4 := by
  have hw : Represents N5 [0x1f, 0x80, 0x80, 0] 31 :=
    Represents.extended 0x1f [0x80, 0x80, 0] (by decide) (by decide)
  have hs := (obligations (2 ^ 64 - 1) 16).reader.decode N5 exampleLimits
    [0x1f, 0x80, 0x80, 0] (by decide) (by decide)
  exact (hs.1 [0x1f, 0x80, 0x80, 0] 31 [] rfl hw).1 (by
    unfold Within exampleLimits; decide +kernel)

#print axioms obligations
#print axioms reads_extended
#print axioms writes_extended
#print axioms reads_in_pieces
#print axioms rejects_unfinished_overlong
#print axioms reads_padded

end PrefixInt.Interface.Satisfiable
