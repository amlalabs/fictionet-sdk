module

public import Refines.WriterObligations

@[expose] public section

open Aeneas Aeneas.Std Result Library CodecInputProofs
open fictionet_proto_prefix_int PrefixInt PrefixIntFacts PrefixIntRefines

namespace PrefixIntObligations

/-- Additional count postconditions for the translated reader helpers.
    The existing refinement invariant already proves their wire meanings. -/
theorem first_count (s : prefix_int.Integer) (b : U8) :
    ∃ t, prefix_int.Integer.first s b = ok t ∧ t.octets = 1#usize := by
  obtain ⟨m, q, hm, _, _⟩ := mask_spec s.prefix
  unfold prefix_int.Integer.first
  simp only [hm, lift, bind_ok, fail_spec, give_spec]
  split
  · exact ⟨_, rfl, rfl⟩
  · split
    · exact ⟨_, rfl, rfl⟩
    · split <;> exact ⟨_, rfl, rfl⟩

theorem group_count (s : prefix_int.Integer) (b : U8) :
    ∃ t, prefix_int.Integer.group s b = ok t ∧
      t.octets = core.num.Usize.saturating_add s.octets 1#usize := by
  obtain ⟨o, ho⟩ := added_total
    { s with octets := core.num.Usize.saturating_add s.octets 1#usize }
    (core.convert.num.FromU64U8.from (b &&& 127#u8))
  unfold prefix_int.Integer.group
  simp only [lift, bind_ok, ho, fail_spec, give_spec]
  cases o with
  | none => exact ⟨_, rfl, rfl⟩
  | some w =>
    simp only
    split
    · exact ⟨_, rfl, rfl⟩
    · split
      · exact ⟨_, rfl, rfl⟩
      · split
        · exact ⟨_, rfl, rfl⟩
        · split
          · rename_i positive
            have small : s.shift.val < 64 := (UScalar.lt_equiv _ _).mp positive
            obtain ⟨z, hz, _⟩ := ok_of_spec (U32.add_spec (x := s.shift) (y := 7#u32)
              (by scalar_tac))
            simp only [hz, bind_ok]
            exact ⟨_, rfl, rfl⟩
          · exact ⟨_, rfl, rfl⟩

theorem initial_count (p : U8) (mv : U64) (mo : Usize) :
    ∃ s, prefix_int.Integer.with_limits p mv mo = ok s ∧ s.octets = 0#usize := by
  obtain ⟨q, hq, _, _, _⟩ := prefix_size_spec p
  unfold prefix_int.Integer.with_limits
  simp only [hq, bind_ok]
  split <;> exact ⟨_, rfl, rfl⟩

/-- One consumed byte advances the native count exactly once. -/
theorem byte_count (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize)
    (s : prefix_int.Integer) (done : List UInt8) (b : U8)
    (inv : Inv N p mv mo s done) (count : s.octets.val = done.length)
    (isOpen : fullF s = false) : (byteF s b).octets.val = done.length + 1 := by
  obtain ⟨_, _, _, phased⟩ := inv
  cases phase : s.phase with
  | Prefix =>
    obtain ⟨t, ht, hc⟩ := first_count s b
    have step : BI.byte s b = ok t := by
      simp only [prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte, phase]
      exact ht
    have eq : byteF s b = t := Result.ok_injective ((byte_eq' s b).symm.trans step)
    have ph : done = [] ∧ s.out = none ∧ 1 ≤ mo.val := by
      simpa only [Phased, phase] using phased
    have empty : done = [] := ph.1
    rw [eq, hc, empty]
    rfl
  | Rest =>
    have ph : s.out = none ∧ RestInv N mv mo s done := by
      simpa only [Phased, phase] using phased
    have rest := ph.2
    obtain ⟨_, cs, _, _, _, _, below, _, _, _⟩ := rest
    obtain ⟨t, ht, hc⟩ := group_count s b
    have step : BI.byte s b = ok t := by
      simp only [prefix_int.Integer.Insts.Fictionet_codecParseBytewise.byte, phase]
      exact ht
    have eq : byteF s b = t := Result.ok_injective ((byte_eq' s b).symm.trans step)
    rw [eq, hc, usize_sat_add_val]
    have bound := mo.hmax
    have one : (1#usize).val = 1 := rfl
    rw [one, count]
    scalar_tac
  | Done => simp [fullF, phase] at isOpen

def nativeOctets (n : Nat) : Usize :=
  Usize.ofNatCore (n % 2 ^ UScalarTy.Usize.numBits) (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem nativeOctets_val (n : Nat) (h : n ≤ Usize.max) : (nativeOctets n).val = n := by
  simp only [nativeOctets, Usize.ofNatCore, UScalar.ofNatCore_val_eq]
  apply Nat.mod_eq_of_lt
  scalar_tac

theorem oct_nativeByte (b : UInt8) : oct (nativeByte b) = b := by
  simp only [oct, nativeByte_val, UInt8.ofNat_toNat]

theorem start_total (N : PrefixSize) (L : Limits) :
    ∃ s, prefix_int.Integer.with_limits (nativePrefix N) (nativeValue L.maxValue)
      (nativeOctets L.maxOctets) = ok s := by
  obtain ⟨s, hs, _⟩ := initial_count (nativePrefix N) (nativeValue L.maxValue)
    (nativeOctets L.maxOctets)
  exact ⟨s, hs⟩

/-- Eliminate a proved-total translated constructor result. -/
noncomputable def readerStart (N : PrefixSize) (L : Limits) : prefix_int.Integer :=
  Classical.choose (start_total N L)

theorem readerStart_eq (N : PrefixSize) (L : Limits) :
    prefix_int.Integer.with_limits (nativePrefix N) (nativeValue L.maxValue)
      (nativeOctets L.maxOctets) = ok (readerStart N L) := Classical.choose_spec (start_total N L)

theorem readerStart_count (N : PrefixSize) (L : Limits) : (readerStart N L).octets.val = 0 := by
  obtain ⟨s, hs, hc⟩ := initial_count (nativePrefix N) (nativeValue L.maxValue)
    (nativeOctets L.maxOctets)
  have eq : readerStart N L = s := Result.ok_injective ((readerStart_eq N L).symm.trans hs)
  rw [eq, hc]
  rfl

theorem readerStart_inv (N : PrefixSize) (L : Limits) :
    Inv N (nativePrefix N) (nativeValue L.maxValue) (nativeOctets L.maxOctets) (readerStart N L) [] := by
  obtain ⟨s, hs, inv⟩ := with_limits_spec N (nativePrefix N) (nativePrefix_val N)
    (nativeValue L.maxValue) (nativeOctets L.maxOctets)
  have eq : readerStart N L = s := Result.ok_injective ((readerStart_eq N L).symm.trans hs)
  rw [eq]
  exact inv

/-- Convert the actual translated source output and the native count. -/
noncomputable def readerResult (s : prefix_int.Integer) : Outcome :=
  match (prefix_int.Integer.Insts.Fictionet_coreSourceResultFedU64Error.next s).match with
  | .ok (none, _) => .needMore
  | .ok (some (.Ok (.Last v)), _) | .ok (some (.Ok (.More v)), _) => .value v.val s.octets.val
  | _ => .decodingError

noncomputable def reader : Interface.Reader prefix_int.Integer where
  start := readerStart
  byte s b := byteF s (nativeByte b)
  full s := fullMeaning BI s
  result := readerResult

theorem full_native (s : prefix_int.Integer) : fullMeaning BI s = fullF s :=
  fullMeaning_of_eq BI s (fullF s) (full_eq s)

theorem reader_full (s : prefix_int.Integer) : reader.full s = fullF s := full_native s

theorem reader_byte (s : prefix_int.Integer) (b : UInt8) :
    reader.byte s b = byteF s (nativeByte b) := rfl

theorem reader_feed_meaning (s : prefix_int.Integer) (bs : List UInt8) :
    (Interface.Reader.feed reader s bs).1 = (feed fullF byteF s (bs.map nativeByte)).1 ∧
      (Interface.Reader.feed reader s bs).2 + (feed fullF byteF s (bs.map nativeByte)).2.length = bs.length := by
  induction bs generalizing s with
  | nil => simp [Interface.Reader.feed, feed]
  | cons b bs ih =>
    by_cases hf : fullF s = true
    · simp [Interface.Reader.feed, reader_full, feed, hf]
    · have notFull : fullF s = false := by simpa using hf
      have h := ih (byteF s (nativeByte b))
      simp only [Interface.Reader.feed, reader_full, reader_byte, notFull, Bool.false_eq_true,
        ↓reduceIte, List.map_cons, feed, List.length_cons] at h ⊢
      exact ⟨h.1, by omega⟩

theorem reader_feed_count (N : PrefixSize) (L : Limits) (s : prefix_int.Integer)
    (done bs : List UInt8)
    (inv : Inv N (nativePrefix N) (nativeValue L.maxValue) (nativeOctets L.maxOctets) s done)
    (count : s.octets.val = done.length) :
    (Interface.Reader.feed reader s bs).1.octets.val =
      done.length + (Interface.Reader.feed reader s bs).2 := by
  induction bs generalizing s done with
  | nil => simpa only [Interface.Reader.feed, Nat.add_zero] using count
  | cons b bs ih =>
    by_cases hf : fullF s = true
    · simpa only [Interface.Reader.feed, reader_full, hf, ↓reduceIte, Nat.add_zero] using count
    · have notFull : fullF s = false := by simpa using hf
      have step := byte_step N (nativePrefix N) (nativePrefix_val N) (nativeValue L.maxValue)
        (nativeOctets L.maxOctets) s done (nativeByte b) inv notFull
      rw [oct_nativeByte] at step
      have advanced := byte_count N (nativePrefix N) (nativeValue L.maxValue) (nativeOctets L.maxOctets)
        s done (nativeByte b) inv count notFull
      have hc : (byteF s (nativeByte b)).octets.val = (done ++ [b]).length := by
        simpa using advanced
      have h := ih (byteF s (nativeByte b)) (done ++ [b]) step hc
      simp only [Interface.Reader.feed, reader_full, reader_byte, notFull, Bool.false_eq_true, ↓reduceIte]
      simp only [List.length_append, List.length_singleton] at h
      omega

theorem reader_feed_inv (N : PrefixSize) (L : Limits) (bs : List UInt8) :
    ∃ done, Inv N (nativePrefix N) (nativeValue L.maxValue) (nativeOctets L.maxOctets)
      (Interface.Reader.feed reader (readerStart N L) bs).1 done := by
  obtain ⟨used, _, inv, _⟩ := feed_inv N (nativePrefix N) (nativePrefix_val N)
    (nativeValue L.maxValue) (nativeOctets L.maxOctets) (bs.map nativeByte)
    (readerStart N L) [] (readerStart_inv N L)
  refine ⟨used.map oct, ?_⟩
  rw [(reader_feed_meaning (readerStart N L) bs).1]
  simpa only [List.nil_append] using inv

theorem result_of_outcome (s : prefix_int.Integer) (out : Outcome)
    (h : outcome s.out s.octets.val = some out) : readerResult s = out := by
  cases ho : s.out with
  | none => simpa [readerResult, next_out, outcome, ho] using h
  | some value =>
    cases value with
    | Err e => cases e <;> simp_all [readerResult, next_out, outcome]
    | Ok f => cases f <;> simp_all [readerResult, next_out, outcome]

theorem result_value_used (s : prefix_int.Integer) (v n : Nat)
    (h : readerResult s = .value v n) : s.octets.val = n := by
  cases ho : s.out with
  | none => simp [readerResult, next_out, ho] at h
  | some value =>
    cases value with
    | Err e => simp [readerResult, next_out, ho] at h
    | Ok f => cases f <;> simp_all [readerResult, next_out]

theorem full_of_inv (N : PrefixSize) (p : U8) (mv : U64) (mo : Usize)
    (s : prefix_int.Integer) (done : List UInt8) (inv : Inv N p mv mo s done) :
    reader.full s = true ↔ readerResult s ≠ .needMore := by
  rw [reader_full]
  obtain ⟨_, _, _, phased⟩ := inv
  unfold Phased at phased
  cases phase : s.phase with
  | Prefix =>
    rw [phase] at phased
    obtain ⟨_, output, _⟩ := phased
    simp [fullF, phase, readerResult, next_out, output]
  | Rest =>
    rw [phase] at phased
    obtain ⟨output, _⟩ := phased
    simp [fullF, phase, readerResult, next_out, output]
  | Done =>
    rw [phase] at phased
    rcases phased with ⟨v, output, _, _⟩ | ⟨output, _⟩
    · simp [fullF, phase, readerResult, next_out, output]
    · simp [fullF, phase, readerResult, next_out, output]

theorem limits_roundtrip (L : Limits) (hv : L.maxValue ≤ 2 ^ 64 - 1)
    (ho : L.maxOctets ≤ Usize.max) : lim (nativeValue L.maxValue) (nativeOctets L.maxOctets) = L := by
  cases L with
  | mk maxValue maxOctets =>
    change Limits.mk (nativeValue maxValue).val (nativeOctets maxOctets).val = Limits.mk maxValue maxOctets
    rw [nativeValue_val maxValue hv, nativeOctets_val maxOctets ho]

/-- All reader fields use the translated reader state and actual byte count. -/
theorem reader_obligations : Interface.ReaderObligations reader (2 ^ 64 - 1) Usize.max where
  decode N L bs hv ho := by
    change DecoderMust N L bs (readerResult (Interface.Reader.feed reader (readerStart N L) bs).1)
    have start := readerStart_inv N L
    have meaning := reader_feed_meaning (readerStart N L) bs
    have counted := reader_feed_count N L (readerStart N L) [] bs start (readerStart_count N L)
    simp only [List.length_nil, Nat.zero_add] at counted
    obtain ⟨_, output, after, next, out, outcome, must⟩ := decode_from N (nativePrefix N)
      (nativePrefix_val N) (nativeValue L.maxValue) (nativeOctets L.maxOctets)
      (readerStart N L) start (bs.map nativeByte)
    have output_eq : (feed fullF byteF (readerStart N L) (bs.map nativeByte)).1.out = output :=
      congrArg Prod.fst (Result.ok_injective ((next_out _).symm.trans next))
    have count_eq : (feed fullF byteF (readerStart N L) (bs.map nativeByte)).1.octets.val =
        (bs.map nativeByte).length - (feed fullF byteF (readerStart N L) (bs.map nativeByte)).2.length := by
      rw [← meaning.1, counted]
      simp only [List.length_map]
      omega
    have observed : PrefixIntRefines.outcome
        (Interface.Reader.feed reader (readerStart N L) bs).1.out
        (Interface.Reader.feed reader (readerStart N L) bs).1.octets.val = some out := by
      rw [meaning.1, count_eq, output_eq]
      exact outcome
    rw [result_of_outcome _ out observed]
    rw [limits_roundtrip L hv ho] at must
    simpa only [List.map_map, Function.comp_def, oct_nativeByte, List.map_id'] using must
  used N L bs v n _ _ value := by
    change readerResult (Interface.Reader.feed reader (readerStart N L) bs).1 = .value v n at value
    have counted := reader_feed_count N L (readerStart N L) [] bs
      (readerStart_inv N L) (readerStart_count N L)
    simp only [List.length_nil, Nat.zero_add] at counted
    exact counted.symm.trans (result_value_used _ v n value)
  full N L bs _ _ := by
    obtain ⟨done, inv⟩ := reader_feed_inv N L bs
    exact full_of_inv N (nativePrefix N) (nativeValue L.maxValue) (nativeOctets L.maxOctets) _ done inv

theorem obligations : Interface.Obligations reader writer (2 ^ 64 - 1) Usize.max :=
  ⟨reader_obligations, writer_obligations⟩

#print axioms byte_count
#print axioms reader_feed_count
#print axioms reader_obligations
#print axioms obligations

end PrefixIntObligations
