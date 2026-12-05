import MptcpProofs.Effect.Parser
import MptcpProofs.Lemmas.Dispatch

/-! # The MPTCP option parser fed one octet at a time

`MptcpOption::parser()` fed octets through `Bytewise::byte`, as `pull`
feeds it, keeps them in its buffer (`Pre`), refuses a Kind other than 30
and a Length outside 3 to 40 at once, and decodes the option when Length
octets are in. `run`: whatever octets it is fed, what it then holds is
what `MptcpSpec.decode` says of their prefixes (`Outcome`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp MptcpOptionBytes MptcpOptionDecode MptcpProofs.Effect

namespace MptcpOptionRead

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- The parser's byte. -/
abbrev byte := parserByte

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

/-- Unpacked header of a decoded option. -/
structure DecodeFrame (opt : List U8) where
  kind : U8
  len : U8
  b2 : U8
  rest : List U8
  eq : opt = kind :: len :: b2 :: rest
  kindEq : kind.val = 30
  lenEq : len.val = rest.length + 3
  lenLe : rest.length + 3 ≤ 40

/-- A decoded option starts with Kind 30 and a Length that counts it, at
most forty. -/
theorem decode_frame {ctx : MptcpSpec.SegFlags} {opt : List U8} {o : MptcpSpec.MptcpOption}
    (h : MptcpSpec.decode ctx (wire opt) = .ok o) :
    Nonempty (DecodeFrame opt) := by
  have h40 := MptcpSpec.decode_length h
  match opt, h, h40 with
  | k :: len :: b2 :: rest, h, h40 =>
    refine ⟨{
      kind := k
      len := len
      b2 := b2
      rest := rest
      eq := rfl
      kindEq := ?_
      lenEq := ?_
      lenLe := by simp at h40; omega
    }⟩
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

/-- Unpacked header of a decoded prefix `n.take k`. -/
structure PrefixFrame (n : List U8) (k : Nat) where
  kind : U8
  len : U8
  b2 : U8
  rest : List U8
  eq : n.take k = kind :: len :: b2 :: rest
  kindEq : kind.val = 30
  lenEq : len.val = rest.length + 3
  lenLe : rest.length + 3 ≤ 40
  at0 : n[0]! = kind
  at1 : n[1]! = len
  kGe3 : k ≥ 3

/-- A prefix of `n` that decodes is `n[1]` octets long, and starts with Kind
30. -/
theorem prefix_frame {ctx : MptcpSpec.SegFlags} {n : List U8} {k : Nat} {o : MptcpSpec.MptcpOption}
    (h : MptcpSpec.decode ctx (wire (n.take k)) = .ok o) :
    Nonempty (PrefixFrame n k) := by
  obtain ⟨df⟩ := decode_frame h
  have hlen : (n.take k).length = df.rest.length + 3 := by
    have := congrArg List.length df.eq
    simpa using this
  have hk3 : 3 ≤ k := by
    have := List.length_take_le k n
    simp at hlen
    omega
  refine ⟨{
    kind := df.kind
    len := df.len
    b2 := df.b2
    rest := df.rest
    eq := df.eq
    kindEq := df.kindEq
    lenEq := df.lenEq
    lenLe := df.lenLe
    at0 := ?_
    at1 := ?_
    kGe3 := hk3
  }⟩
  · have : (n.take k)[0]! = df.kind := by
      have := congrArg (fun l => l[0]!) df.eq
      simpa using this
    rw [← this]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, show 0 < k by omega]
  · have : (n.take k)[1]! = df.len := by
      have := congrArg (fun l => l[1]!) df.eq
      simpa using this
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
  obtain ⟨s, hcall, hinit⟩ := parser_init_effect
  refine ⟨s, hcall, {
    at_eq := hinit.atZero
    done := hinit.notDone
    out := hinit.outNone
    bytes := by simpa using hinit.bytesZero
    short := fun _ => hinit.lenZero
    kind := by simp
    len := by simp
  }⟩

/-- A finished parser takes nothing more. -/
theorem fold_done (s : mptcp.Parser) (hs : s.done = true) (m : List U8) : m.foldlM byte s = ok s := by
  induction m with
  | nil => rfl
  | cons x m ih =>
    rw [List.foldlM_cons, show byte s x = ok s from parser_byte_done_effect s hs x]
    simp [ih]

theorem append_set {l : List U8} (b : U8) (h : l.length < 40) :
    (l ++ List.replicate (40 - l.length) 0#u8).set l.length b =
      (l ++ [b]) ++ List.replicate (40 - (l ++ [b]).length) 0#u8 := by
  rw [List.set_append_right _ _ (by omega), Nat.sub_self]
  obtain ⟨n, hn⟩ : ∃ n, 40 - l.length = n + 1 := ⟨39 - l.length, by omega⟩
  rw [hn, List.replicate_succ, List.set_cons_zero]
  simp
  omega

/-! ## Which prefixes decode -/

theorem take_self_length (n : List U8) (k : Nat) : n.take k = n.take (n.take k).length := by
  rw [List.length_take]
  rcases Nat.le_total k n.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_of_length_le h, List.take_of_length_le (Nat.le_refl _)]

/-- An option's first octet is 30. -/
theorem noprefix_kind {b : U8} {rest : List U8} (hb : b.val ≠ 30) : NoPrefix (b :: rest) := by
  intro ctx k o h
  obtain ⟨pf⟩ := prefix_frame h
  have h0 := pf.at0
  simp at h0
  rw [h0] at hb
  exact hb pf.kindEq

/-- An option's second octet is its Length, 3 to 40. -/
theorem noprefix_len {x b : U8} {rest : List U8} (hb : ¬ (3 ≤ b.val ∧ b.val ≤ 40)) :
    NoPrefix (x :: b :: rest) := by
  intro ctx k o h
  obtain ⟨pf⟩ := prefix_frame h
  have h1 := pf.at1
  simp at h1
  rw [h1] at hb
  have := pf.lenEq
  have := pf.lenLe
  omega

/-- The prefixes of `opt ++ more` that can decode are `opt`, when `opt`'s
Length counts it. -/
theorem prefix_is {opt more : List U8} {ctx : MptcpSpec.SegFlags} {k : Nat} {o : MptcpSpec.MptcpOption}
    (h1 : 2 ≤ opt.length) (hlen : (opt[1]!).val = opt.length)
    (h : MptcpSpec.decode ctx (wire ((opt ++ more).take k)) = .ok o) :
    (opt ++ more).take k = opt := by
  obtain ⟨pf⟩ := prefix_frame h
  have e1 : (opt ++ more)[1]! = opt[1]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show 1 < opt.length by omega)]
  have hl : ((opt ++ more).take k).length = opt.length := by
    have := congrArg List.length pf.eq
    simp at this
    rw [List.length_take, List.length_append, this, ← hlen, ← e1, pf.at1, pf.lenEq]
  rw [take_self_length, hl, List.take_left' rfl]

theorem pre_noprefix {l : List U8} {s : mptcp.Parser} (hp : Pre l s) : NoPrefix l := by
  intro ctx k o h
  obtain ⟨pf⟩ := prefix_frame h
  have hlen : (l.take k).length = pf.rest.length + 3 := by
    have := congrArg List.length pf.eq
    simpa using this
  have hl2 : 2 ≤ l.length := by have := List.length_take_le k l; simp at hlen; omega
  have hl1 : l[1]? = some l[1] := List.getElem?_eq_getElem (by omega)
  obtain ⟨-, -, -, hlt⟩ := hp.len l[1] hl1
  have hget : l[1]! = l[1] := by simp [List.getElem!_eq_getElem?_getD, hl1]
  have h1 := pf.at1
  rw [hget] at h1
  have htl : (l.take k).length ≤ l.length := by simp
  rw [h1] at hlt
  have := pf.lenEq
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

/-- Decomposed option of at least three octets (`l ++ [b]`). -/
structure OptParts (l : List U8) (b : U8) where
  kind : U8
  len : U8
  b2 : U8
  rest : List U8
  eq : l ++ [b] = kind :: len :: b2 :: rest

theorem opt_parts {l : List U8} (h2 : 2 ≤ l.length) (b : U8) : Nonempty (OptParts l b) := by
  match l, h2 with
  | k :: len :: r0, _ =>
    cases hr : r0 ++ [b] with
    | nil => simp at hr
    | cons b2 rest => exact ⟨{ kind := k, len := len, b2 := b2, rest := rest, eq := by simp [hr] }⟩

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
      · obtain ⟨sm⟩ := parser_store_more_effect s b (by rw [hp.at_eq]; simp)
          (by rw [hp.at_eq, hp.short (by simp)]; simp)
        have hbyte : byte s b = ok sm.next :=
          parser_byte_kind_ok_effect s b hp.done hp.out hat hb sm.next sm.call
        have hp1 : Pre [b] sm.next := {
          at_eq := by rw [sm.atVal, hp.at_eq]; rfl
          done := by rw [sm.doneEq, hp.done]
          out := by rw [sm.outEq, hp.out]
          bytes := by rw [sm.bytesVal, hp.bytes, hp.at_eq]; exact append_set b (by simp)
          short := fun _ => by rw [sm.lengthEq]; exact hp.short (by simp)
          kind := by intro x hx; simp at hx; rw [← hx]; exact hb
          len := by simp
        }
        obtain ⟨s', hf, ho⟩ := ih [b] sm.next hp1
        exact ⟨s', by rw [hbyte]; simpa using hf, by simpa using ho⟩
      · have hbyte : byte s b = ok { s with done := true, out := some (.Err .Kind) } :=
          parser_byte_kind_err_effect s b hp.done hp.out hat hb
        refine ⟨{ s with done := true, out := some (.Err .Kind) }, by simp [hbyte, fold_done], ?_⟩
        simp only [Outcome, List.nil_append]
        exact noprefix_kind hb
    · -- Length
      obtain ⟨x, rfl⟩ : ∃ x, l = [x] := by
        match l, h1 with
        | [x], _ => exact ⟨x, rfl⟩
      have hat : s.at = 1#u8 := UScalar.eq_of_val_eq (by rw [hp.at_eq]; rfl)
      by_cases hb : 3 ≤ b.val ∧ b.val ≤ 40
      · obtain ⟨sm⟩ := parser_store_more_effect { s with length := b } b
          (by show s.at.val < 40; rw [hp.at_eq]; simp)
          (by show s.at.val + 1 ≠ b.val; rw [hp.at_eq]; simp; omega)
        have hbyte : byte s b = ok sm.next :=
          parser_byte_len_ok_effect s b hp.done hp.out hat hb sm.next sm.call
        have hp1 : Pre [x, b] sm.next := {
          at_eq := by rw [sm.atVal]; show s.at.val + 1 = 2; rw [hp.at_eq]; rfl
          done := by rw [sm.doneEq]; exact hp.done
          out := by rw [sm.outEq]; exact hp.out
          bytes := by
            rw [sm.bytesVal]
            show (s.bytes.val).set s.at.val b = _
            rw [hp.bytes, hp.at_eq]
            exact append_set (l := [x]) b (by simp)
          short := by simp
          kind := by intro y hy; simp at hy; rw [← hy]; exact hp.kind x (by simp)
          len := by intro y hy; simp at hy; rw [← hy]; exact ⟨sm.lengthEq, hb.1, hb.2, by simp; omega⟩
        }
        obtain ⟨s', hf, ho⟩ := ih [x, b] sm.next hp1
        exact ⟨s', by rw [hbyte]; simpa using hf, by simpa using ho⟩
      · have hbyte : byte s b = ok { s with done := true, out := some (.Err .Length) } :=
          parser_byte_len_err_effect s b hp.done hp.out hat hb
        refine ⟨{ s with done := true, out := some (.Err .Length) },
          by simp [hbyte, fold_done], ?_⟩
        simp only [Outcome, List.cons_append, List.nil_append]
        exact noprefix_len hb
    · -- The body
      have hl1 : l[1]? = some l[1] := List.getElem?_eq_getElem (by omega)
      obtain ⟨hlen, hL3, hL40, hlt⟩ := hp.len l[1] hl1
      have hat0 : s.at ≠ 0#u8 := fun e => by
        have := congrArg UScalar.val e
        rw [hp.at_eq, show (0#u8 : U8).val = 0 from rfl] at this
        omega
      have hat1 : s.at ≠ 1#u8 := fun e => by
        have := congrArg UScalar.val e
        rw [hp.at_eq, show (1#u8 : U8).val = 1 from rfl] at this
        omega
      by_cases hlast : l.length + 1 = s.length.val
      · obtain ⟨op⟩ := opt_parts h2 b
        have hopt := op.eq
        have hk : op.kind.val = 30 := by
          apply hp.kind op.kind
          have := congrArg (fun xs => xs[0]?) hopt
          rw [List.getElem?_append_left (by omega)] at this
          simpa using this
        have hlenk : op.len = l[1] := by
          have := congrArg (fun xs => xs[1]?) hopt
          rw [List.getElem?_append_left (by omega), hl1] at this
          simpa using this.symm
        have hrest : op.rest.length + 3 = l.length + 1 := by
          have := congrArg List.length hopt
          simp at this
          omega
        have hH : Holds (stored s b) (op.kind :: op.len :: op.b2 :: op.rest) := by
          show (stored s b).val = _
          rw [stored_val, hp.bytes, hp.at_eq, append_set b hl40, hopt]
        obtain ⟨r, hr, hrel⟩ := decode_rel hH hk (L := s.length) (by rw [← hlast]; omega)
          (by rw [hlenk, ← hlen]; omega) (by omega)
        obtain ⟨sl⟩ := parser_store_last_effect s b (by rw [hp.at_eq]; omega)
          (by rw [hp.at_eq]; exact hlast) r hr
        have hbyte : byte s b = ok sl.next :=
          parser_byte_body_effect s b hp.done hp.out hat0 hat1 sl.next sl.call
        refine ⟨sl.next, by simp [hbyte, fold_done, sl.doneTrue], ?_⟩
        have e : l ++ b :: m = (op.kind :: op.len :: op.b2 :: op.rest) ++ m := by
          rw [← hopt]; simp
        rw [e]
        refine outcome_last (by simp) ?_ r hrel sl.next sl.outEq
        show op.len.val = op.rest.length + 3
        rw [hlenk, ← hlen]
        omega
      · obtain ⟨sm⟩ := parser_store_more_effect s b (by rw [hp.at_eq]; omega)
          (by rw [hp.at_eq]; exact hlast)
        have hbyte : byte s b = ok sm.next :=
          parser_byte_body_effect s b hp.done hp.out hat0 hat1 sm.next sm.call
        have hp1 : Pre (l ++ [b]) sm.next := {
          at_eq := by rw [sm.atVal, hp.at_eq]; simp
          done := by rw [sm.doneEq]; exact hp.done
          out := by rw [sm.outEq]; exact hp.out
          bytes := by rw [sm.bytesVal, hp.bytes, hp.at_eq]; exact append_set b hl40
          short := fun h => absurd h (by simp only [List.length_append, List.length_singleton]; omega)
          kind := by
            intro x hx
            rw [List.getElem?_append_left (by omega)] at hx
            exact hp.kind x hx
          len := by
            intro x hx
            rw [List.getElem?_append_left (by omega), hl1] at hx
            simp at hx
            subst hx
            refine ⟨by rw [sm.lengthEq]; exact hlen, hL3, hL40, ?_⟩
            have : s.length.val = l[1].val := by rw [hlen]
            simp
            omega
        }
        obtain ⟨s', hf, ho⟩ := ih (l ++ [b]) sm.next hp1
        exact ⟨s', by rw [hbyte]; simpa using hf, by simpa using ho⟩

end MptcpOptionRead
