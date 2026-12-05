import MptcpProofs.Lemmas.Dispatch

/-! # The MPTCP option parser fed one octet at a time

`MptcpOption::parser()` fed octets through `Bytewise::byte`, as `pull`
feeds it, keeps them in its buffer (`Pre`), refuses a Kind other than 30
and a Length outside 3 to 40 at once, and decodes the option when Length
octets are in. `run`: whatever octets it is fed, what it then holds is
what `MptcpSpec.decode` says of their prefixes (`Outcome`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp MptcpOptionBytes MptcpOptionDecode

namespace MptcpOptionRead

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- The parser's byte. -/
abbrev byte := mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte

/-! ## What the spec says of prefixes -/

/-- No prefix of `n` is an MPTCP option on any segment. -/
def NoPrefix (n : List U8) : Prop :=
  ∀ ctx k o, MptcpSpec.decode ctx (wire (n.take k)) ≠ .ok o

/-- The prefixes of `n` that are options: the first `n[1]` octets, which
decode to `abs` of `v` on the segments `Fits` names. -/
def LastRel (n : List U8) (v : mptcp.MptcpOption) : Prop :=
  ∀ ctx k o, k ≤ n.length →
    (MptcpSpec.decode ctx (wire (n.take k)) = .ok o ↔
      (k = (n[1]!).val ∧ Fits ctx v ∧ o = abs ctx (n.take k) v))

/-- A decoded option starts with Kind 30 and a Length that counts it, at
most forty. -/
theorem decode_frame {ctx : MptcpSpec.SegFlags} {opt : List U8} {o : MptcpSpec.MptcpOption}
    (h : MptcpSpec.decode ctx (wire opt) = .ok o) :
    ∃ k len b2 rest, opt = k :: len :: b2 :: rest ∧ k.val = 30 ∧ len.val = rest.length + 3 ∧
      rest.length + 3 ≤ 40 := by
  have h40 := MptcpSpec.decode_length h
  match opt, h, h40 with
  | k :: len :: b2 :: rest, h, h40 =>
    refine ⟨k, len, b2, rest, rfl, ?_, ?_, by simp at h40; omega⟩
    · by_contra hk
      simp [MptcpSpec.decode, MptcpSpec.mptcpKind, hk] at h
    · by_contra hl
      have hl' : ¬ (len.val = rest.length + 1 + 1 + 1) := by omega
      by_cases hk : k.val = 30
      · simp [MptcpSpec.decode, MptcpSpec.mptcpKind, hk, hl'] at h
      · simp [MptcpSpec.decode, MptcpSpec.mptcpKind, hk] at h
  | [], h, _ => simp [MptcpSpec.decode] at h
  | [_], h, _ => simp [MptcpSpec.decode] at h
  | [_, _], h, _ => simp [MptcpSpec.decode] at h

/-- A prefix of `n` that decodes is `n[1]` octets long, and starts with Kind
30. -/
theorem prefix_frame {ctx : MptcpSpec.SegFlags} {n : List U8} {k : Nat} {o : MptcpSpec.MptcpOption}
    (h : MptcpSpec.decode ctx (wire (n.take k)) = .ok o) :
    ∃ a b c rest, n.take k = a :: b :: c :: rest ∧ a.val = 30 ∧ b.val = rest.length + 3 ∧
      rest.length + 3 ≤ 40 ∧ n[0]! = a ∧ n[1]! = b ∧ k ≥ 3 := by
  obtain ⟨a, b, c, rest, he, ha, hb, h40⟩ := decode_frame h
  have hlen : (n.take k).length = rest.length + 3 := by rw [he]; simp
  have hk3 : 3 ≤ k := by
    have := List.length_take_le k n
    simp at hlen
    omega
  refine ⟨a, b, c, rest, he, ha, hb, h40, ?_, ?_, hk3⟩
  · have : (n.take k)[0]! = a := by rw [he]; rfl
    rw [← this]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, show 0 < k by omega]
  · have : (n.take k)[1]! = b := by rw [he]; rfl
    rw [← this]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, show 1 < k by omega]

/-! ## The parser part way through an option -/

/-- The parser has taken the octets `l` of an option it has not finished:
they are at the front of its buffer, Kind was 30, and Length, once read, is
3 to 40 and more than `l` has. -/
structure Pre (l : List U8) (s : mptcp.Parser) : Prop where
  at_eq : s.at.val = l.length
  done : s.done = false
  out : s.out = none
  bytes : s.bytes.val = l ++ List.replicate (40 - l.length) 0#u8
  short : l.length ≤ 1 → s.length.val = 0
  kind : ∀ x, l[0]? = some x → x.val = 30
  len : ∀ x, l[1]? = some x → s.length = x ∧ 3 ≤ x.val ∧ x.val ≤ 40 ∧ l.length < x.val

theorem pre_length {l : List U8} {s : mptcp.Parser} (hp : Pre l s) : l.length < 40 := by
  rcases Nat.lt_or_ge l.length 2 with h | h
  · omega
  · obtain ⟨-, -, h40, hlt⟩ := hp.len l[1] (List.getElem?_eq_getElem (by omega))
    omega

theorem pre_parser : ∃ s, mptcp.MptcpOption.parser = ok s ∧ Pre [] s := by
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, ?_, fun _ => rfl, by simp, by simp⟩⟩
  simp [Std.Array.repeat_val]

theorem full_pre {l : List U8} {s : mptcp.Parser} (hp : Pre l s) :
    mptcp.Parser.Insts.Fictionet_codecParseBytewise.full s = ok false := by
  unfold mptcp.Parser.Insts.Fictionet_codecParseBytewise.full
  simp [hp.done, hp.out, core.option.Option.is_some]

/-- A finished parser takes nothing more. -/
theorem fold_done (s : mptcp.Parser) (hs : s.done = true) (m : List U8) : m.foldlM byte s = ok s := by
  induction m with
  | nil => rfl
  | cons x m ih =>
    rw [List.foldlM_cons]
    have : byte s x = ok s := by
      unfold byte mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte
        mptcp.Parser.Insts.Fictionet_codecParseBytewise.full
      simp [hs]
    simp [this, ih]

theorem set_opt_some (l : List U8) (i : Nat) (x : U8) : l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp
  | cons hd tl ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.set_opt, ih]

/-- The buffer once `store` writes `b` at `at`. -/
def stored (s : mptcp.Parser) (b : U8) : Std.Array U8 40#usize :=
  Array.from_slice s.bytes ((Array.to_slice s.bytes).set_opt (core.convert.num.FromUsizeU8.from s.at) (some b))

theorem stored_val (s : mptcp.Parser) (b : U8) :
    (stored s b).val = s.bytes.val.set s.at.val b := by
  unfold stored
  rw [Array.from_slice_val]
  · simp [Slice.set_opt, Array.to_slice, set_opt_some, core.convert.num.FromUsizeU8.from_val_eq]
  · simp [Slice.set_opt, Array.to_slice]

theorem append_set {l : List U8} (b : U8) (h : l.length < 40) :
    (l ++ List.replicate (40 - l.length) 0#u8).set l.length b =
      (l ++ [b]) ++ List.replicate (40 - (l ++ [b]).length) 0#u8 := by
  rw [List.set_append_right _ _ (by omega), Nat.sub_self]
  obtain ⟨n, hn⟩ : ∃ n, 40 - l.length = n + 1 := ⟨39 - l.length, by omega⟩
  rw [hn, List.replicate_succ, List.set_cons_zero]
  simp
  omega

theorem u8_succ (x : U8) (h : x.val < 40) : ∃ y : U8, x + 1#u8 = ok y ∧ y.val = x.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := returns (U8.add_spec (x := x) (y := 1#u8) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- What the parser holds once it has decoded: the value as the last item,
or the error. -/
def conv : core.result.Result mptcp.MptcpOption mptcp.Error →
    core.result.Result (fictionet_codec.parse.Fed mptcp.MptcpOption) mptcp.Error
  | .Ok v => .Ok (.Last v)
  | .Err e => .Err e

/-- `store` before the last octet. -/
theorem store_more (s : mptcp.Parser) (b : U8) (h : s.at.val < 40) (hne : s.at.val + 1 ≠ s.length.val) :
    ∃ s1, mptcp.Parser.store s b = ok (.Ok (), s1) ∧ s1.at.val = s.at.val + 1 ∧
      s1.bytes.val = s.bytes.val.set s.at.val b ∧ s1.length = s.length ∧ s1.done = s.done ∧
      s1.out = s.out := by
  obtain ⟨y, hy, hyv⟩ := u8_succ s.at h
  have hi : (core.convert.num.FromUsizeU8.from s.at).val < (Array.to_slice s.bytes).length := by
    simp [core.convert.num.FromUsizeU8.from_val_eq, Array.to_slice]; omega
  have hne' : ¬ y = s.length := fun e => hne (by rw [← hyv, e])
  have hi2 : s.at.val < s.bytes.val.length := by simp; omega
  refine ⟨{ s with «at» := y, bytes := stored s b }, ?_, hyv, stored_val s b, rfl, rfl, rfl⟩
  unfold mptcp.Parser.store
  simp [lift, Array.to_slice_mut, core.slice.Slice.get_mut, hy, hne', Slice.getElem?_Usize_eq,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2]
  rfl

/-- `store` at the last octet: the parser decodes the buffer. -/
theorem store_last (s : mptcp.Parser) (b : U8) (h : s.at.val < 40) (heq : s.at.val + 1 = s.length.val)
    (r : core.result.Result mptcp.MptcpOption mptcp.Error) (hr : mptcp.decode (stored s b) s.length = ok r) :
    ∃ s1, mptcp.Parser.store s b = ok (.Ok (), s1) ∧ s1.done = true ∧ s1.out = some (conv r) := by
  obtain ⟨y, hy, hyv⟩ := u8_succ s.at h
  have hi : (core.convert.num.FromUsizeU8.from s.at).val < (Array.to_slice s.bytes).length := by
    simp [core.convert.num.FromUsizeU8.from_val_eq, Array.to_slice]; omega
  have heq' : y = s.length := UScalar.eq_of_val_eq (by rw [hyv, heq])
  have hi2 : s.at.val < s.bytes.val.length := by simp; omega
  unfold mptcp.Parser.store
  cases r with
  | Ok v =>
    refine ⟨{ s with «at» := s.length, bytes := stored s b, done := true, out := some (.Ok (.Last v)) },
      ?_, rfl, rfl⟩
    simp [lift, Array.to_slice_mut, core.slice.Slice.get_mut, hy, heq', Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2]
    rw [show (Array.from_slice s.bytes ((Array.to_slice s.bytes).set_opt
      (core.convert.num.FromUsizeU8.from s.at) (some b))) = stored s b from rfl, hr]
    simp
  | Err e =>
    refine ⟨{ s with «at» := s.length, bytes := stored s b, done := true, out := some (.Err e) },
      ?_, rfl, rfl⟩
    simp [lift, Array.to_slice_mut, core.slice.Slice.get_mut, hy, heq', Slice.getElem?_Usize_eq,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2]
    rw [show (Array.from_slice s.bytes ((Array.to_slice s.bytes).set_opt
      (core.convert.num.FromUsizeU8.from s.at) (some b))) = stored s b from rfl, hr]
    simp

/-! ## Which prefixes decode -/

theorem take_self_length (n : List U8) (k : Nat) : n.take k = n.take (n.take k).length := by
  rw [List.length_take]
  rcases Nat.le_total k n.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_of_length_le h, List.take_of_length_le (Nat.le_refl _)]

/-- An option's first octet is 30. -/
theorem noprefix_kind {b : U8} {rest : List U8} (hb : b.val ≠ 30) : NoPrefix (b :: rest) := by
  intro ctx k o h
  obtain ⟨a, _, _, _, _, ha, _, _, h0, _, _⟩ := prefix_frame h
  simp at h0
  rw [h0] at hb
  exact hb ha

/-- An option's second octet is its Length, 3 to 40. -/
theorem noprefix_len {x b : U8} {rest : List U8} (hb : ¬ (3 ≤ b.val ∧ b.val ≤ 40)) :
    NoPrefix (x :: b :: rest) := by
  intro ctx k o h
  obtain ⟨_, b', _, rest', _, _, hb', h40, _, h1, _⟩ := prefix_frame h
  simp at h1
  rw [h1] at hb
  omega

/-- The prefixes of `opt ++ more` that can decode are `opt`, when `opt`'s
Length counts it. -/
theorem prefix_is {opt more : List U8} {ctx : MptcpSpec.SegFlags} {k : Nat} {o : MptcpSpec.MptcpOption}
    (h1 : 2 ≤ opt.length) (hlen : (opt[1]!).val = opt.length)
    (h : MptcpSpec.decode ctx (wire ((opt ++ more).take k)) = .ok o) :
    (opt ++ more).take k = opt := by
  obtain ⟨a, b, c, rest, he, _, hb, _, _, hn1, _⟩ := prefix_frame h
  have e1 : (opt ++ more)[1]! = opt[1]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show 1 < opt.length by omega)]
  have hl : ((opt ++ more).take k).length = opt.length := by
    rw [he]; simp; rw [← hlen, ← e1, hn1, hb]
  rw [take_self_length, hl, List.take_left' rfl]

theorem pre_noprefix {l : List U8} {s : mptcp.Parser} (hp : Pre l s) : NoPrefix l := by
  intro ctx k o h
  obtain ⟨_, b, _, rest, he, _, hb, _, _, h1, hk3⟩ := prefix_frame h
  have hlen : (l.take k).length = rest.length + 3 := by rw [he]; simp
  have hl2 : 2 ≤ l.length := by have := List.length_take_le k l; simp at hlen; omega
  have hl1 : l[1]? = some l[1] := List.getElem?_eq_getElem (by omega)
  obtain ⟨-, -, -, hlt⟩ := hp.len l[1] hl1
  have : l[1]! = l[1] := by simp [List.getElem!_eq_getElem?_getD, hl1]
  rw [this] at h1
  have htl : (l.take k).length ≤ l.length := by simp
  rw [h1] at hlt
  omega

/-- The parser's view of an input once it stops: no prefix decodes (it
waits or refused), or the first `n[1]` octets decode to the value it holds. -/
def Outcome (n : List U8) (s : mptcp.Parser) : Prop :=
  match s.out with
  | none => NoPrefix n
  | some (.Err _) => NoPrefix n
  | some (.Ok (.Last v)) => LastRel n v
  | some (.Ok (.More _)) => False

/-- What the parser holds once Length octets are in, against the prefixes of
everything it was fed. -/
theorem outcome_last {opt more : List U8} (h1 : 2 ≤ opt.length) (hlen : (opt[1]!).val = opt.length)
    (r : core.result.Result mptcp.MptcpOption mptcp.Error) (hr : Rel opt r) (s : mptcp.Parser)
    (hs : s.out = some (conv r)) :
    Outcome (opt ++ more) s := by
  have e1 : (opt ++ more)[1]! = opt[1]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show 1 < opt.length by omega)]
  cases r with
  | Ok v =>
    simp only [Outcome, hs, conv]
    intro ctx k o hk
    constructor
    · intro h
      have ht := prefix_is h1 hlen h
      have hkl : k = opt.length := by
        have := congrArg List.length ht
        simp at this hk
        omega
      rw [ht] at h ⊢
      obtain ⟨hf, ho⟩ := (hr ctx o).mp h
      exact ⟨by rw [e1, hlen, hkl], hf, ho⟩
    · rintro ⟨hk1, hf, ho⟩
      have hkl : k = opt.length := by rw [hk1, e1, hlen]
      have ht : (opt ++ more).take k = opt := by rw [hkl, List.take_left' rfl]
      rw [ht] at ho ⊢
      exact (hr ctx o).mpr ⟨hf, ho⟩
  | Err e =>
    simp only [Outcome, hs, conv]
    intro ctx k o h
    have ht := prefix_is h1 hlen h
    rw [ht] at h
    exact hr ctx o h

theorem kind_bne (b : U8) : (b != mptcp.KIND) = !decide (b.val = 30) := by
  simp only [mptcp.KIND]
  exact u8_bne_lit b 30 (by decide)

/-- Whatever the parser is fed, from part way through an option. -/
theorem run (m : List U8) : ∀ (l : List U8) (s : mptcp.Parser), Pre l s →
    ∃ s', m.foldlM byte s = ok s' ∧ Outcome (l ++ m) s' := by
  induction m with
  | nil =>
    intro l s hp
    refine ⟨s, rfl, ?_⟩
    simp only [Outcome, hp.out, List.append_nil]
    exact pre_noprefix hp
  | cons b m ih =>
    intro l s hp
    rw [List.foldlM_cons]
    have hl40 := pre_length hp
    rcases (show l.length = 0 ∨ l.length = 1 ∨ 2 ≤ l.length by omega) with h0 | h1 | h2
    · -- Kind
      have hl : l = [] := List.eq_nil_of_length_eq_zero h0
      subst hl
      have hat : s.at = 0#u8 := UScalar.eq_of_val_eq (by rw [hp.at_eq]; rfl)
      by_cases hb : b.val = 30
      · obtain ⟨s1, hs1, h1at, h1b, h1len, h1d, h1o⟩ := store_more s b (by rw [hp.at_eq]; simp)
          (by rw [hp.at_eq, hp.short (by simp)]; simp)
        have hbyte : byte s b = ok s1 := by
          unfold byte mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte
          rw [full_pre hp]
          simp [mptcp.Parser.advance_byte, hat, kind_bne, hb, hs1]
        have hp1 : Pre [b] s1 := by
          refine ⟨by rw [h1at, hp.at_eq]; rfl, by rw [h1d, hp.done], by rw [h1o, hp.out], ?_,
            fun _ => by rw [h1len]; exact hp.short (by simp), ?_, by simp⟩
          · rw [h1b, hp.bytes, hp.at_eq]
            exact append_set b (by simp)
          · intro x hx
            simp at hx
            rw [← hx]
            exact hb
        obtain ⟨s', hf, ho⟩ := ih [b] s1 hp1
        exact ⟨s', by rw [hbyte]; simpa using hf, by simpa using ho⟩
      · have hbyte : byte s b = ok { s with done := true, out := some (.Err .Kind) } := by
          unfold byte mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte
          rw [full_pre hp]
          simp [mptcp.Parser.advance_byte, hat, kind_bne, hb]
        refine ⟨{ s with done := true, out := some (.Err .Kind) }, by simp [hbyte, fold_done], ?_⟩
        simp only [Outcome, List.nil_append]
        exact noprefix_kind hb
    · -- Length
      obtain ⟨x, rfl⟩ : ∃ x, l = [x] := by
        match l, h1 with
        | [x], _ => exact ⟨x, rfl⟩
      have hat : s.at = 1#u8 := UScalar.eq_of_val_eq (by rw [hp.at_eq]; rfl)
      have hat0 : ¬ s.at = 0#u8 := by rw [hat]; decide
      by_cases hb : 3 ≤ b.val ∧ b.val ≤ 40
      · obtain ⟨s1, hs1, h1at, h1b, h1len, h1d, h1o⟩ := store_more { s with length := b } b
          (by show s.at.val < 40; rw [hp.at_eq]; simp)
          (by show s.at.val + 1 ≠ b.val; rw [hp.at_eq]; simp; omega)
        have hbyte : byte s b = ok s1 := by
          unfold byte mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte
          rw [full_pre hp]
          rw [hat] at hs1
          simp [mptcp.Parser.advance_byte, hat, mptcp.MAX_LEN, UScalar.cast_val_eq, lift,
            show ¬ b.val < 3 by omega, show ¬ 40 < b.val by omega, hs1]
        have hp1 : Pre [x, b] s1 := by
          refine ⟨by rw [h1at]; show s.at.val + 1 = 2; rw [hp.at_eq]; rfl, by rw [h1d]; exact hp.done,
            by rw [h1o]; exact hp.out, ?_, by simp, ?_, ?_⟩
          · rw [h1b]
            show (s.bytes.val).set s.at.val b = _
            rw [hp.bytes, hp.at_eq]
            exact append_set (l := [x]) b (by simp)
          · intro y hy
            simp at hy
            rw [← hy]
            exact hp.kind x (by simp)
          · intro y hy
            simp at hy
            rw [← hy]
            exact ⟨h1len, hb.1, hb.2, by simp; omega⟩
        obtain ⟨s', hf, ho⟩ := ih [x, b] s1 hp1
        exact ⟨s', by rw [hbyte]; simpa using hf, by simpa using ho⟩
      · have hbyte : byte s b = ok { s with done := true, out := some (.Err .Length) } := by
          unfold byte mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte
          rw [full_pre hp]
          have hb' : b.val < 3 ∨ 40 < b.val := by omega
          simp [mptcp.Parser.advance_byte, hat, mptcp.MAX_LEN, UScalar.cast_val_eq, lift, hb']
        refine ⟨{ s with done := true, out := some (.Err .Length) },
          by simp [hbyte, fold_done], ?_⟩
        simp only [Outcome, List.cons_append, List.nil_append]
        exact noprefix_len hb
    · -- The body
      have hl1 : l[1]? = some l[1] := List.getElem?_eq_getElem (by omega)
      obtain ⟨hlen, hL3, hL40, hlt⟩ := hp.len l[1] hl1
      have hat0 : ¬ s.at = 0#u8 := fun e => by
        have := congrArg UScalar.val e
        rw [hp.at_eq, show (0#u8 : U8).val = 0 from rfl] at this
        omega
      have hat1 : ¬ s.at = 1#u8 := fun e => by
        have := congrArg UScalar.val e
        rw [hp.at_eq, show (1#u8 : U8).val = 1 from rfl] at this
        omega
      have hadv : ∀ r s1, mptcp.Parser.store s b = ok (r, s1) →
          mptcp.Parser.advance_byte s b = ok (r, s1) := by
        intro r s1 hs
        unfold mptcp.Parser.advance_byte
        simp [hat0, hat1, hs]
      by_cases hlast : l.length + 1 = s.length.val
      · -- the last octet: decode
        obtain ⟨k, len, b2, rest, hopt⟩ : ∃ k len b2 rest, l ++ [b] = k :: len :: b2 :: rest := by
          match l, h2 with
          | k :: len :: r0, _ =>
            cases hr : r0 ++ [b] with
            | nil => simp at hr
            | cons b2 rest => exact ⟨k, len, b2, rest, by simp [hr]⟩
        have hk : k.val = 30 := by
          apply hp.kind k
          match l, h2, hopt with
          | k' :: len' :: r0, _, hopt => simp at hopt; simp [hopt.1]
        have hlenk : len = l[1] := by
          match l, h2, hopt with
          | k' :: len' :: r0, _, hopt => simp at hopt; simp [hopt.2.1]
        have hrest : rest.length + 3 = l.length + 1 := by
          have := congrArg List.length hopt
          simp at this
          omega
        have hH : Holds (stored s b) (k :: len :: b2 :: rest) := by
          show (stored s b).val = _
          rw [stored_val, hp.bytes, hp.at_eq, append_set b hl40, hopt]
        obtain ⟨r, hr, hrel⟩ := decode_rel hH hk (L := s.length) (by rw [← hlast]; omega)
          (by rw [hlenk, ← hlen]; omega) (by omega)
        obtain ⟨s1, hs1, h1d, h1o⟩ := store_last s b (by rw [hp.at_eq]; omega)
          (by rw [hp.at_eq]; exact hlast) r hr
        have hbyte : byte s b = ok s1 := by
          unfold byte mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte
          rw [full_pre hp]
          simp [hadv _ _ hs1]
        refine ⟨s1, by simp [hbyte, fold_done, h1d], ?_⟩
        have e : l ++ b :: m = (k :: len :: b2 :: rest) ++ m := by
          rw [← hopt]; simp
        rw [e]
        refine outcome_last (by simp) ?_ r hrel s1 h1o
        show len.val = rest.length + 3
        rw [hlenk, ← hlen]
        omega
      · -- more to come
        obtain ⟨s1, hs1, h1at, h1b, h1len, h1d, h1o⟩ := store_more s b (by rw [hp.at_eq]; omega)
          (by rw [hp.at_eq]; exact hlast)
        have hbyte : byte s b = ok s1 := by
          unfold byte mptcp.Parser.Insts.Fictionet_codecParseBytewise.byte
          rw [full_pre hp]
          simp [hadv _ _ hs1]
        have hp1 : Pre (l ++ [b]) s1 := by
          refine ⟨by rw [h1at, hp.at_eq]; simp, by rw [h1d]; exact hp.done, by rw [h1o]; exact hp.out,
            ?_, fun h => absurd h (by simp only [List.length_append, List.length_singleton]; omega), ?_, ?_⟩
          · rw [h1b, hp.bytes, hp.at_eq]
            exact append_set b hl40
          · intro x hx
            rw [List.getElem?_append_left (by omega)] at hx
            exact hp.kind x hx
          · intro x hx
            rw [List.getElem?_append_left (by omega), hl1] at hx
            simp at hx
            subst hx
            refine ⟨by rw [h1len]; exact hlen, hL3, hL40, ?_⟩
            have : s.length.val = l[1].val := by rw [hlen]
            simp
            omega
        obtain ⟨s', hf, ho⟩ := ih (l ++ [b]) s1 hp1
        exact ⟨s', by rw [hbyte]; simpa using hf, by simpa using ho⟩

end MptcpOptionRead
