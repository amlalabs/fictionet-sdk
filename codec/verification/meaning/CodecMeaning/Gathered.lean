module

public import CodecMeaning.Fixed

@[expose] public section

/-! # `Gathered`: the parser of every fixed-size struct

`Gathered<F, N>` gathers a struct's `N` octets. Each time it has more, it
reads the octets so far with the struct's `decode`, the ones still to come
as zero, and checks the struct's rules on the fields they cover. It is the
same code for every `layout_fixed!` struct, so its theorem is proved once,
here, from what a struct supplies (`FixedMeaning`): what its decode gives
(`dv`), and which rule its first `k` octets break, if any (`ck`). A struct's
own proof shows its decode and rule meet `FixedMeaning`.

`gathered_reads`: from its start, the parser reads `gatheredReads`. The
octets of the first broken rule are refused where its field ends; with all
`N` octets and no broken rule, they are the struct; with fewer, it wants
more, and ending then refuses unless no octet came. Taking a run of octets
at once (`run`) leaves the state taking them one at a time leaves, so the
verdict is the same however the input is cut. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

variable {F E : Type} (FI : fixed.Fixed F E) (N : Usize)

/-- The translated `Gathered<F, N>`. -/
def gatheredParser : Parser (fixed.Gathered F E N) F E where
  bytes := fixed.Gathered.Insts.Fictionet_codecParseBytewise N FI
  next := fixed.Gathered.Insts.Fictionet_coreSourceResultFedClause0_Error.next FI
  stop := fixed.Gathered.Insts.Fictionet_codecParseParse.end FI

/-- A rule's verdict as `Fixed::rule` returns it. -/
def ruleResult : Option (E × Usize) → core.result.Result Unit (E × Usize)
  | none => .Ok ()
  | some x => .Err x

/-- `n` zero octets. -/
def zeros (n : Nat) : Bytes := List.replicate n 0#u8

/-- What a fixed-size struct of `N` octets supplies: `dv` is what its decode
gives on `N` octets, and `ck q` the first rule, in field order, that the
first `q.length` octets `q` break, with the end of its field.

- `settle`: on the parser's octets, the first `k` read and the rest zero,
  decode gives a value; the rule at `k` is `ck` of the first `k`; with all
  `N`, the value is `dv` of them.
- `nil`, `first`, `closed`: no octet breaks no rule; a rule broken by `q`
  is broken by the octets up to its field's end and by none shorter; and
  octets that break no rule have no prefix that breaks one. These hold
  because a field's rules see only that field and the ones before it. -/
structure FixedMeaning (dv : Bytes → F) (ck : Bytes → Option (E × Usize)) (cut : E) : Prop where
  pos : 0 < N.val
  settle : ∀ (h : Slice U8) (k : Usize), h.val.length = N.val → k.val ≤ N.val →
    h.val.drop k.val = zeros (N.val - k.val) →
    ∃ v, FI.decode h = ok v ∧ FI.rule v k = ok (ruleResult (ck (h.val.take k.val))) ∧
      (k.val = N.val → v = dv h.val)
  nil : ck [] = none
  first : ∀ q e j, q.length ≤ N.val → ck q = some (e, j) →
    j.val ≤ q.length ∧ ck (q.take j.val) = some (e, j) ∧ ∀ i < j.val, ck (q.take i) = none
  closed : ∀ q, q.length ≤ N.val → ck q = none → ∀ i, ck (q.take i) = none
  cut : core.convert.IntoFrom.into FI.coreconvertFromSelf_ErrorFlawInst error.Flaw.Cut = ok cut

/-- What `Gathered<F, N>` reads. -/
def gatheredReads (dv : Bytes → F) (ck : Bytes → Option (E × Usize)) (cut : E) (l : Bytes) :
    Verdict F E :=
  match ck (l.take N.val) with
  | some (e, j) => .refuse e j.val
  | none =>
    if N.val ≤ l.length then .last (dv (l.take N.val)) N.val
    else .short (if l = [] then .nothing else .refuse cut)

section Laws

variable {FI N}
variable {dv : Bytes → F} {ck : Bytes → Option (E × Usize)} {cut : E}
variable (M : FixedMeaning FI N dv ck cut)
include M

/-- The first broken rule of `Q` ends after the octets `p`, which break none,
when `p` is a prefix of `Q`. -/
theorem first_after (Q p : Bytes) (e : E) (j : Usize) (hQ : Q.length ≤ N.val)
    (hp : Q.take p.length = p) (hpk : ck p = none) (h : ck Q = some (e, j)) :
    p.length < j.val ∧ j.val ≤ Q.length ∧ ck (Q.take j.val) = some (e, j) ∧
      ∀ i < j.val, ck (Q.take i) = none := by
  obtain ⟨hj, hjt, hlt⟩ := M.first Q e j hQ h
  refine ⟨?_, hj, hjt, hlt⟩
  by_contra hc
  have hpl : p.length ≤ N.val := by
    have := congrArg List.length hp
    simp at this
    omega
  have hn := M.closed p hpl hpk j.val
  have : Q.take j.val = p.take j.val := by
    rw [← hp, List.take_take, Nat.min_eq_left (by omega)]
  rw [this, hn] at hjt
  cases hjt

end Laws

/-! ## The translated transitions -/

theorem gathered_full_eq (s : fixed.Gathered F E N) :
    fixed.Gathered.Insts.Fictionet_codecParseBytewise.full FI s =
      ok (s.given || decide (N.val ≤ s.have.val)) := by
  simp only [fixed.Gathered.Insts.Fictionet_codecParseBytewise.full]
  cases s.given <;> simp

theorem gathered_full (s : fixed.Gathered F E N) :
    (gatheredParser FI N).full s = (s.given || decide (N.val ≤ s.have.val)) :=
  fullMeaning_of_eq _ _ _ (gathered_full_eq FI N s)

/-- The state the struct's rule leaves when the parser holds `h`, its first
`k` octets read. -/
def settled (dv : Bytes → F) (ck : Bytes → Option (E × Usize)) (h : Array U8 N) (k : Usize) :
    fixed.Gathered F E N :=
  match ck (h.val.take k.val) with
  | some (e, j) => ⟨Array.repeat N 0#u8, j, true, some (.Err e)⟩
  | none =>
    if N.val ≤ k.val then ⟨h, k, true, some (.Ok (.Last (dv h.val)))⟩
    else ⟨h, k, false, none⟩

/-- A parser that has read the octets `p`, which break no rule, and wants
more. -/
structure Filling (ck : Bytes → Option (E × Usize)) (s : fixed.Gathered F E N) (p : Bytes) :
    Prop where
  given : s.given = false
  out : s.out = none
  have_eq : s.have.val = p.length
  short : p.length < N.val
  held : s.held.val = p ++ zeros (N.val - p.length)
  none : ck p = none

section States

variable {FI N}
variable {ck : Bytes → Option (E × Usize)}

theorem filling_eq {s t : fixed.Gathered F E N} {p : Bytes}
    (hs : Filling N ck s p) (ht : Filling N ck t p) : s = t := by
  rcases s with ⟨h1, k1, g1, o1⟩
  rcases t with ⟨h2, k2, g2, o2⟩
  have a1 := hs.held
  have a2 := ht.held
  have b1 := hs.have_eq
  have b2 := ht.have_eq
  have c1 := hs.given
  have c2 := ht.given
  have d1 := hs.out
  have d2 := ht.out
  simp only at a1 a2 b1 b2 c1 c2 d1 d2
  have hh : h1 = h2 := Aeneas.Std.Array.ext h1 h2 (by rw [a1, a2])
  have hk : k1 = k2 := UScalar.eq_of_val_eq (by rw [b1, b2])
  rw [hh, hk, c1, c2, d1, d2]

theorem filling_full {s : fixed.Gathered F E N} {p : Bytes} (hs : Filling N ck s p) :
    (gatheredParser FI N).full s = false := by
  rw [gathered_full, hs.given, hs.have_eq]
  simp [hs.short]

theorem set_pad (p : Bytes) (b : U8) (k : Nat) :
    (p ++ zeros (k + 1)).set p.length b = (p ++ [b]) ++ zeros k := by
  induction p with
  | nil => simp [zeros, List.replicate_succ]
  | cons x p ih => simp [ih]

end States

section Steps

variable {FI N}
variable {dv : Bytes → F} {ck : Bytes → Option (E × Usize)} {cut : E}
variable (M : FixedMeaning FI N dv ck cut)
include M

/-- `settle` on octets `h`, the first `k` read and the rest zero. -/
theorem gathered_settle (s : fixed.Gathered F E N) (h : Array U8 N) (k before : Usize)
    (hk : k.val ≤ N.val) (hz : h.val.drop k.val = zeros (N.val - k.val))
    (hg : s.given = false) (ho : s.out = none) :
    ∃ i, fixed.Gathered.settle FI { s with held := h } k before = ok (i, settled N dv ck h k) ∧
      i.val = (settled N dv ck h k).have.val - before.val := by
  have hlen : h.val.length = N.val := h.property
  obtain ⟨v, hd, hr, hv⟩ := M.settle (Array.to_slice h) k (by simp [Array.val_to_slice, hlen]) hk
    (by simpa [Array.val_to_slice] using hz)
  simp only [Array.val_to_slice] at hr hv
  unfold fixed.Gathered.settle
  simp only [lift, bind_ok, hd, hr]
  unfold settled
  cases hc : ck (h.val.take k.val) with
  | some x =>
    obtain ⟨e, j⟩ := x
    refine ⟨_, ?_, usize_sat_sub_val _ _⟩
    simp [ruleResult]
  | none =>
    by_cases hN : N.val ≤ k.val
    · have hkN : k.val = N.val := by omega
      have hge : k ≥ N := by scalar_tac
      simp only [ruleResult, hN, ↓reduceIte, hv hkN, hge, bind_ok]
      refine ⟨_, ?_, usize_sat_sub_val _ _⟩
      simp
    · have hlt : ¬ k ≥ N := by scalar_tac
      simp only [ruleResult, hN, ↓reduceIte, hlt, bind_ok, hg, ho]
      refine ⟨_, ?_, usize_sat_sub_val _ _⟩
      simp

/-- One octet into a filling parser. -/
theorem gathered_byte (s : fixed.Gathered F E N) (p : Bytes) (b : U8) (hs : Filling N ck s p) :
    ∃ h : Array U8 N, ∃ k : Usize, h.val = (p ++ [b]) ++ zeros (N.val - (p.length + 1)) ∧
      k.val = p.length + 1 ∧
      fixed.Gathered.Insts.Fictionet_codecParseBytewise.byte FI s b = ok (settled N dv ck h k) ∧
      (gatheredParser FI N).byte s b = settled N dv ck h k := by
  have hshort := hs.short
  have hlt : s.have.val < N.val := by rw [hs.have_eq]; exact hshort
  obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec s.held s.have b (by simp; omega))
  obtain ⟨k, hk⟩ : ∃ k : Usize, s.have + 1#usize = ok k ∧ k.val = s.have.val + 1 := by
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (Usize.add_spec (x := s.have) (y := 1#usize) (by scalar_tac))
    exact ⟨z, hz, by rw [hzv]; simp⟩
  have hheld : a.val = (p ++ [b]) ++ zeros (N.val - (p.length + 1)) := by
    rw [hav, Array.set_val_eq, hs.held, hs.have_eq,
      show N.val - p.length = (N.val - (p.length + 1)) + 1 by omega, set_pad]
  have hkv : k.val = p.length + 1 := by rw [hk.2, hs.have_eq]
  have hkN : k.val ≤ N.val := by omega
  have hz : a.val.drop k.val = zeros (N.val - k.val) := by
    rw [hheld, hkv, List.drop_left' (by simp)]
  obtain ⟨i, hset, -⟩ := gathered_settle M s a k s.have hkN hz hs.given hs.out
  rw [hs.given] at hset
  have hnf : decide (N.val ≤ s.have.val) = false := by simp; omega
  have htr : fixed.Gathered.Insts.Fictionet_codecParseBytewise.byte FI s b =
      ok (settled N dv ck a k) := by
    simp only [fixed.Gathered.Insts.Fictionet_codecParseBytewise.byte, gathered_full_eq,
      hs.given, Bool.false_or, bind_ok, hnf, Bool.false_eq_true, ↓reduceIte, ha, hk.1, hset]
    rfl
  exact ⟨a, k, hheld, hkv, htr, byteMeaning_of_eq _ _ _ _ htr⟩

/-- The parser at its start has read nothing. -/
theorem gathered_start :
    Filling N ck (⟨Array.repeat N 0#u8, 0#usize, false, none⟩ : fixed.Gathered F E N) [] :=
  ⟨rfl, rfl, by simp, by simpa using M.pos, by simp [Array.repeat_val, zeros], M.nil⟩

/-- Octets one at a time into a filling parser that has read `p`: refused
at the end of the first broken rule's field, the struct once `N` are there,
or still filling. -/
theorem gathered_feed (l : Bytes) : ∀ (s : fixed.Gathered F E N) (p : Bytes),
    Filling N ck s p →
    (∀ e j, ck ((p ++ l).take N.val) = some (e, j) →
      (gatheredParser FI N).feed s l =
        (⟨Array.repeat N 0#u8, j, true, some (.Err e)⟩, (p ++ l).drop j.val)) ∧
    (ck ((p ++ l).take N.val) = none → N.val ≤ p.length + l.length →
      ∃ h : Array U8 N, h.val = (p ++ l).take N.val ∧
        (gatheredParser FI N).feed s l =
          (⟨h, N, true, some (.Ok (.Last (dv h.val)))⟩, l.drop (N.val - p.length))) ∧
    (ck ((p ++ l).take N.val) = none → p.length + l.length < N.val →
      ∃ t, (gatheredParser FI N).feed s l = (t, []) ∧ Filling N ck t (p ++ l)) := by
  induction l with
  | nil =>
    intro s p hs
    have hshort := hs.short
    have hp : (p ++ []).take N.val = p := by
      rw [List.append_nil]
      exact List.take_of_length_le (by omega)
    rw [hp, hs.none]
    refine ⟨fun e j h => absurd h (by simp), fun _ hle => absurd hshort (by simp at hle; omega),
      fun _ _ => ⟨s, (by simp [Parser.feed, feed]), (by simpa using hs)⟩⟩
  | cons b l ih =>
    intro s p hs
    have hshort := hs.short
    have hfull := filling_full (FI := FI) hs
    obtain ⟨h, k, hh, hk, -, hbyte⟩ := gathered_byte M s p b hs
    have hfeed : (gatheredParser FI N).feed s (b :: l) =
        (gatheredParser FI N).feed (settled N dv ck h k) l := by
      simp only [Parser.feed, feed, hfull, Bool.false_eq_true, ↓reduceIte]
      rw [hbyte]
    have hq : h.val.take k.val = p ++ [b] := by
      rw [hh, hk, List.take_left' (by simp)]
    have hqlen : (p ++ [b]).length ≤ N.val := by simp; omega
    have hsplit : p ++ b :: l = (p ++ [b]) ++ l := by simp
    set Q := (p ++ b :: l).take N.val with hQ
    have hQlen : Q.length ≤ N.val := by simp [hQ]
    have hQq : Q.take (p ++ [b]).length = p ++ [b] := by
      rw [hQ, List.take_take, Nat.min_eq_left hqlen, hsplit, List.take_left' rfl]
    have hQp : Q.take p.length = p := by
      rw [hQ, List.take_take, Nat.min_eq_left (by omega), List.take_left' rfl]
    unfold settled at hfeed
    rw [hq] at hfeed
    cases hc : ck (p ++ [b]) with
    | some x =>
      obtain ⟨e, j⟩ := x
      simp only [hc] at hfeed
      have hdone : (gatheredParser FI N).full
          (⟨Array.repeat N 0#u8, j, true, some (.Err e)⟩ : fixed.Gathered F E N) = true := by
        rw [gathered_full]; rfl
      rw [hfeed, Parser.feed, feed_full _ _ _ _ hdone]
      have hj := first_after M (p ++ [b]) p e j hqlen (List.take_left' rfl) hs.none hc
      have hjv : j.val = p.length + 1 := by
        have h1 := hj.1
        have h2 := hj.2.1
        simp at h2
        omega
      refine ⟨fun e' j' he' => ?_, fun he' => ?_, fun he' => ?_⟩
      · obtain ⟨hpj, -, hjt, hlt⟩ := first_after M Q p e' j' hQlen hQp hs.none he'
        have hj'v : j'.val = p.length + 1 := by
          by_contra hne
          have := hlt (p ++ [b]).length (by simp; omega)
          rw [hQq, hc] at this
          cases this
        have hQj : Q.take j'.val = p ++ [b] := by
          rw [hj'v]
          simpa using hQq
        rw [hQj, hc] at hjt
        simp only [Option.some.injEq, Prod.mk.injEq] at hjt
        obtain ⟨rfl, rfl⟩ := hjt
        rw [hjv, hsplit, List.drop_left' (by simp)]
      · have := M.closed Q hQlen he' (p ++ [b]).length
        rw [hQq, hc] at this
        cases this
      · have := M.closed Q hQlen he' (p ++ [b]).length
        rw [hQq, hc] at this
        cases this
    | none =>
      simp only [hc] at hfeed
      by_cases hN : N.val ≤ k.val
      · simp only [hN, ↓reduceIte] at hfeed
        have hpN : p.length + 1 = N.val := by omega
        have hkN : k = N := UScalar.eq_of_val_eq (by omega)
        have hdone : (gatheredParser FI N).full
            (⟨h, k, true, some (.Ok (.Last (dv h.val)))⟩ : fixed.Gathered F E N) = true := by
          rw [gathered_full]; rfl
        rw [hfeed, Parser.feed, feed_full _ _ _ _ hdone, hkN]
        have hQv : Q = p ++ [b] := by
          rw [hQ, hsplit, List.take_append_of_le_length (by simp; omega),
            List.take_of_length_le (by simp; omega)]
        have hhv : h.val = p ++ [b] := by
          rw [hh, show N.val - (p.length + 1) = 0 by omega]
          simp [zeros]
        refine ⟨fun e' j' he' => ?_, fun _ _ => ⟨h, by rw [hhv, hQv], ?_⟩, fun _ hlt => ?_⟩
        · rw [hQv, hc] at he'; cases he'
        · rw [show N.val - p.length = 1 by omega]
          simp
        · simp at hlt; omega
      · simp only [hN, ↓reduceIte] at hfeed
        have ht : Filling N ck (⟨h, k, false, none⟩ : fixed.Gathered F E N) (p ++ [b]) :=
          ⟨rfl, rfl, by simp [hk], by simp; omega, by simp only; rw [hh]; simp, hc⟩
        have hi := ih _ (p ++ [b]) ht
        rw [hfeed]
        rw [← hsplit] at hi
        simp only [List.length_append, List.length_singleton] at hi
        refine ⟨hi.1, fun he' hle => ?_, fun he' hlt => ?_⟩
        · obtain ⟨h2, hh2, hf2⟩ := hi.2.1 he' (by simp at hle; omega)
          refine ⟨h2, hh2, ?_⟩
          rw [hf2, show N.val - p.length = (N.val - (p.length + 1)) + 1 by omega,
            List.drop_succ_cons]
        · obtain ⟨t, ht1, ht2⟩ := hi.2.2 he' (by simp at hlt; omega)
          exact ⟨t, ht1, ht2⟩


omit M in
theorem setSlice_pad (p q : Bytes) (m : Nat) (h : q.length ≤ m) :
    (p ++ zeros m).setSlice! p.length q = p ++ q ++ zeros (m - q.length) := by
  have hmin : min q.length ((p ++ zeros m).length - p.length) = q.length := by
    simp [zeros]; omega
  simp only [List.setSlice!]
  rw [hmin, List.take_left' rfl, List.take_of_length_le (le_refl _), List.append_assoc,
    List.drop_append]
  simp [zeros, List.drop_replicate]

/-- `run` on a filling parser takes the octets that one at a time would
take, and leaves the state they leave. -/
theorem gathered_run (s : fixed.Gathered F E N) (p : Bytes) (hs : Filling N ck s p) (r : Slice U8) :
    ∃ n t, fixed.Gathered.Insts.Fictionet_codecParseBytewise.run FI s r = ok (n, t) ∧
      n.val ≤ r.val.length ∧ (gatheredParser FI N).feed s (r.val.take n.val) = (t, []) := by
  have hshort := hs.short
  have hhv := hs.have_eq
  have hnf : decide (N.val ≤ s.have.val) = false := by simp; omega
  obtain ⟨room, hroom, hroomv⟩ := ok_of_spec (UScalar.sub_spec (x := N) (y := s.have)
    (by scalar_tac))
  have hrv : room.val = N.val - p.length := by rw [hroomv.1, hhv]
  obtain ⟨tk, htk, htkv⟩ : ∃ tk : Usize,
      (if Slice.len r < room then ok (Slice.len r) else ok room) = (ok tk : Result Usize) ∧
        tk.val = min r.val.length (N.val - p.length) := by
    by_cases hlt : Slice.len r < room
    · refine ⟨Slice.len r, by simp [hlt], ?_⟩
      have : (Slice.len r).val < room.val := hlt
      simp at this ⊢
      omega
    · refine ⟨room, by simp [hlt], ?_⟩
      have : ¬ (Slice.len r).val < room.val := hlt
      simp at this ⊢
      omega
  unfold fixed.Gathered.Insts.Fictionet_codecParseBytewise.run
  simp only [gathered_full_eq, hs.given, Bool.false_or, hnf, Bool.false_eq_true, ↓reduceIte,
    bind_ok, hroom, htk]
  by_cases h0 : tk = 0#usize
  · have hr0 : r.val.length = 0 := by
      have : tk.val = 0 := by rw [h0]; rfl
      omega
    refine ⟨0#usize, s, by simp [h0], by simp, ?_⟩
    simp [Parser.feed, feed]
  · have htk0 : tk.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    simp only [h0, ↓reduceIte]
    obtain ⟨rc, hrc, hrcv⟩ := ok_of_spec (Usize.add_spec (x := s.have) (y := tk) (by scalar_tac))
    have hrcv' : rc.val = p.length + tk.val := by rw [hrcv, hhv]
    have hlen : s.held.val.length = N.val := s.held.property
    obtain ⟨⟨sl, back⟩, hidx, hslv, -, hback⟩ := ok_of_spec
      (Array.index_mut_SliceIndexRangeUsizeSlice.step s.held
        ({ start := s.have, «end» := rc } : core.ops.range.Range Usize)
        (by scalar_tac) (by scalar_tac))
    obtain ⟨src, hsrc, hsrcv⟩ := slice_prefix r tk (by omega)
    have hsl_len : sl.val.length = tk.val := by
      rw [hslv]
      simp [List.slice, hlen]
      omega
    have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 sl src = ok src := by
      obtain ⟨v, hv, hveq⟩ := ok_of_spec
        (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 sl src
          (by simp [Slice.length, hsl_len, hsrcv]; omega))
      rw [hv, hveq]
    have hqlen : (r.val.take tk.val).length = tk.val := by simp; omega
    have hav : (back src).val = p ++ r.val.take tk.val ++ zeros (N.val - (p.length + tk.val)) := by
      rw [hback, hsrcv, hs.held, hhv, setSlice_pad p _ _ (by rw [hqlen]; omega), hqlen]
      congr 2
      omega
    have hrcN : rc.val ≤ N.val := by omega
    have hz : (back src).val.drop rc.val = zeros (N.val - rc.val) := by
      rw [hav, hrcv', List.drop_left' (by simp; omega)]
    obtain ⟨i, hset, hiv⟩ := gathered_settle M s (back src) rc s.have hrcN hz hs.given hs.out
    refine ⟨i, settled N dv ck (back src) rc, ?_, ?_⟩
    · rw [hs.given] at hset
      simp [hrc, hidx, hsrc, hcopy, hset]
    · have htake : (back src).val.take rc.val = p ++ r.val.take tk.val := by
        rw [hav, hrcv', List.take_left' (by simp; omega)]
      unfold settled at hiv ⊢
      rw [htake] at hiv ⊢
      cases hc : ck (p ++ r.val.take tk.val) with
      | some x =>
        obtain ⟨e, j⟩ := x
        simp only [hc] at hiv ⊢
        obtain ⟨hpj, hjq, hjt, -⟩ := first_after M (p ++ r.val.take tk.val) p e j
          (by simp; omega) (List.take_left' rfl) hs.none hc
        simp only [List.length_append, hqlen] at hjq
        have hiv' : i.val = j.val - p.length := by rw [hiv, hhv]
        refine ⟨by omega, ?_⟩
        have hl : p ++ r.val.take i.val = (p ++ r.val.take tk.val).take j.val := by
          rw [List.take_append, List.take_of_length_le (by omega : p.length ≤ j.val),
            List.take_take, hiv', Nat.min_eq_left (by omega)]
        have hpl : (p ++ r.val.take i.val).length = j.val := by simp; omega
        have hf := (gathered_feed M (r.val.take i.val) s p hs).1 e j (by
          rw [List.take_of_length_le (by omega), hl, hjt])
        rw [hf, List.drop_eq_nil_of_le (by omega)]
      | none =>
        simp only [hc] at hiv ⊢
        have hpq : (p ++ r.val.take tk.val).take N.val = p ++ r.val.take tk.val :=
          List.take_of_length_le (by simp; omega)
        by_cases hN : N.val ≤ rc.val
        · simp only [hN, ↓reduceIte] at hiv ⊢
          have hi : i.val = tk.val := by rw [hiv, hrcv', hhv]; omega
          refine ⟨by omega, ?_⟩
          obtain ⟨h, hh, hf⟩ := (gathered_feed M (r.val.take tk.val) s p hs).2.1
            (by rw [hpq, hc]) (by simp; omega)
          have hha : h = back src := Aeneas.Std.Array.ext h (back src) (by
            rw [hh, hpq, hav, show N.val - (p.length + tk.val) = 0 by omega]
            simp [zeros])
          have hrN : rc = N := UScalar.eq_of_val_eq (by omega)
          rw [hi, hf, hha, hrN, List.drop_eq_nil_of_le (by rw [hqlen]; omega)]
        · simp only [hN, ↓reduceIte] at hiv ⊢
          have hi : i.val = tk.val := by rw [hiv, hrcv', hhv]; omega
          refine ⟨by omega, ?_⟩
          obtain ⟨t, hf, ht⟩ := (gathered_feed M (r.val.take tk.val) s p hs).2.2
            (by rw [hpq, hc]) (by simp; omega)
          have hst : Filling N ck (⟨back src, rc, false, none⟩ : fixed.Gathered F E N)
              (p ++ r.val.take tk.val) :=
            ⟨rfl, rfl, by simp [hrcv', hqlen], by simp; omega,
              by simp only []; rw [hav, List.length_append, hqlen], hc⟩
          rw [hi, hf, filling_eq ht hst]

/-- The states the parser reaches from its start: filling, or done with a
struct or a refusal (never a part with more to follow). -/
def Reached (ck : Bytes → Option (E × Usize)) (t : fixed.Gathered F E N) : Prop :=
  (∃ p, Filling N ck t p) ∨ (t.given = true ∧ ∀ v, t.out ≠ some (.Ok (.More v)))

omit M in
theorem settled_reached (h : Array U8 N) (k : Usize) (q : Bytes) (hq : h.val.take k.val = q)
    (hh : h.val = q ++ zeros (N.val - q.length)) (hk : k.val = q.length) :
    Reached ck (settled N dv ck h k) := by
  unfold settled
  rw [hq]
  cases hc : ck q with
  | some x =>
    obtain ⟨e, j⟩ := x
    exact Or.inr ⟨rfl, fun v hv => by cases hv⟩
  | none =>
    by_cases hN : N.val ≤ k.val
    · simp only [hN, ↓reduceIte]
      exact Or.inr ⟨rfl, fun v hv => by cases hv⟩
    · simp only [hN, ↓reduceIte]
      exact Or.inl ⟨q, rfl, rfl, hk, by omega, hh, hc⟩

omit M in
theorem gathered_byte_given (t : fixed.Gathered F E N) (hg : t.given = true) (b : U8) :
    fixed.Gathered.Insts.Fictionet_codecParseBytewise.byte FI t b = ok t := by
  simp [fixed.Gathered.Insts.Fictionet_codecParseBytewise.byte, gathered_full_eq, hg]

/-- `Gathered<F, N>`, from its start, reads `gatheredReads`: the first broken
rule refused where its field ends, else the struct once its `N` octets are
there, whatever runs the input comes in. -/
theorem gathered_reads (s : fixed.Gathered F E N) (hs : fixed.Gathered.new N FI = ok s) :
    (gatheredParser FI N).ReadsFrom s (gatheredReads N dv ck cut) := by
  simp only [fixed.Gathered.new, ok.injEq] at hs
  subst hs
  have hstart := gathered_start M
  refine ⟨(gatheredParser FI N).lawfulFrom_of_inv (Reached ck) (Or.inl ⟨[], hstart⟩)
    ?_ ?_ ?_ ?_ ?_, fun l => ?_⟩
  · intro t b ht
    rcases ht with ⟨p, hp⟩ | ⟨hg, hm⟩
    · obtain ⟨h, k, hh, hk, -, hb⟩ := gathered_byte M t p b hp
      rw [hb]
      exact settled_reached h k (p ++ [b]) (by rw [hh, hk, List.take_left' (by simp)])
        (by rw [hh]; simp) (by rw [hk]; simp)
    · have hgb : (gatheredParser FI N).byte t b = t :=
        byteMeaning_of_eq _ _ _ _ (gathered_byte_given t hg b)
      rw [hgb]
      exact Or.inr ⟨hg, hm⟩
  · intro t t' v ht hn
    rcases ht with ⟨p, hp⟩ | ⟨-, hm⟩
    · simp [gatheredParser, fixed.Gathered.Insts.Fictionet_coreSourceResultFedClause0_Error.next,
        hp.out] at hn
    · simp [gatheredParser, fixed.Gathered.Insts.Fictionet_coreSourceResultFedClause0_Error.next] at hn
      exact (hm v hn.1).elim
  · intro t _
    rw [gathered_full]
    exact gathered_full_eq FI N t
  · intro t ht b
    rcases ht with ⟨p, hp⟩ | ⟨hg, -⟩
    · obtain ⟨h, k, -, -, htr, hb⟩ := gathered_byte M t p b hp
      rw [hb]; exact htr
    · have hgb : (gatheredParser FI N).byte t b = t :=
        byteMeaning_of_eq _ _ _ _ (gathered_byte_given t hg b)
      rw [hgb]
      exact gathered_byte_given t hg b
  · intro t ht hf r
    rcases ht with ⟨p, hp⟩ | ⟨hg, -⟩
    · exact gathered_run M t p hp r
    · rw [gathered_full, hg] at hf
      cases hf
  · have hf := gathered_feed M l _ [] hstart
    simp only [List.nil_append, List.length_nil, Nat.zero_add, Nat.sub_zero] at hf
    unfold gatheredReads
    cases hc : ck (l.take N.val) with
    | some x =>
      obtain ⟨e, j⟩ := x
      have hj := (M.first (l.take N.val) e j (by simp) hc).1
      exact ⟨by simp at hj; omega, _, _, hf.1 e j hc, (by rw [gathered_full]; rfl), rfl⟩
    | none =>
      by_cases hN : N.val ≤ l.length
      · simp only [hN, ↓reduceIte]
        obtain ⟨h, hh, hfe⟩ := hf.2.1 hc hN
        rw [← hh]
        exact ⟨hN, _, _, hfe, (by rw [gathered_full]; rfl), rfl⟩
      · simp only [hN, ↓reduceIte]
        obtain ⟨t, hfe, ht⟩ := hf.2.2 hc (by omega)
        have hnext : (gatheredParser FI N).next t = ok (none, t) := by
          rcases t with ⟨th, tv, tg, tout⟩
          have := ht.out
          simp only at this
          subst this
          rfl
        refine ⟨t, hfe, filling_full ht, hnext, ?_⟩
        by_cases hl : l = []
        · subst hl
          have h0 : t.have = 0#usize := UScalar.eq_of_val_eq (by rw [ht.have_eq]; rfl)
          simp only [↓reduceIte, Parser.Ends, gatheredParser,
            fixed.Gathered.Insts.Fictionet_codecParseParse.end, ht.given, h0, Bool.false_eq_true]
          exact ⟨t, t, by simp, hnext⟩
        · have h0 : t.have ≠ 0#usize := by
            intro h
            apply hl
            have := ht.have_eq
            rw [h] at this
            exact List.eq_nil_of_length_eq_zero this.symm
          simp only [hl, ↓reduceIte, Parser.Ends, gatheredParser,
            fixed.Gathered.Insts.Fictionet_codecParseParse.end, ht.given, h0, Bool.false_eq_true,
            M.cut, bind_ok]
          exact ⟨t, by simp⟩

end Steps

#print axioms gathered_reads

end CodecMeaning
