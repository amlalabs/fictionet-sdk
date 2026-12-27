module

public import DomainNamesProofs.Effect.Quad
import all FictionetProtoDomainNames.Groups.double_colon_loop_body
import all FictionetProtoDomainNames.Groups.group_pieces
import all FictionetProtoDomainNames.Groups.h16
import all FictionetProtoDomainNames.Groups.host_end
import all FictionetProtoDomainNames.Groups.http_host
import all FictionetProtoDomainNames.Groups.http_uri_host
import all FictionetProtoDomainNames.Groups.ip_literal
import all FictionetProtoDomainNames.Groups.ipv6
import all FictionetProtoDomainNames.Groups.ipv6_pieces_loop_body
import all FictionetProtoDomainNames.Groups.ipv_future
import all FictionetProtoDomainNames.Groups.uri_host

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNamesProofs.Effect

set_option backward.isDefEq.respectTransparency false

/-! ## Pure IPv6, IPvFuture, IP-literal, and HTTP/URI host evaluators -/

def isH16 (s : List U8) : Bool :=
  decide (1 ≤ s.length ∧ s.length ≤ 4) && s.all isHex

def groupPiecesEval (allow : Bool) (g : List U8) : Nat :=
  if isH16 g then 1
  else if allow && isDottedQuad .UriOctet g then 2
  else 0

theorem groupPiecesEval_le_length (allow : Bool) (g : List U8) :
    groupPiecesEval allow g ≤ g.length := by
  unfold groupPiecesEval
  split
  · rename_i h
    simp only [isH16, Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · split
    · rename_i h
      simp only [Bool.and_eq_true, isDottedQuad, beq_iff_eq, List.all_eq_true] at h
      have hlen := h.2.1
      cases g with
      | nil => simp [splitByte] at hlen
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [splitByte] at hlen
          split at hlen <;> simp at hlen
        | cons b rest' => simp
    · omega

def groupsPiecesEval (allow : Bool) : List (List U8) → Option Nat
  | [] => some 0
  | [g] =>
    let n := groupPiecesEval allow g
    if n = 0 then none else some n
  | g :: rest =>
    let n := groupPiecesEval false g
    if n = 0 then none else (groupsPiecesEval allow rest).map (· + 1)

def ipv6PiecesEval (s : List U8) (allow : Bool) : Option Nat :=
  if s.isEmpty then some 0 else groupsPiecesEval allow (splitByte 58#u8 s)

def findDoubleColon : List U8 → Option (List U8 × List U8)
  | [] => none
  | [_] => none
  | a :: b :: rest =>
    if a.val == 58 && b.val == 58 then some ([], rest)
    else (findDoubleColon (b :: rest)).map (fun lr => (a :: lr.1, lr.2))

theorem findDoubleColon_some (s l r : List U8) (h : findDoubleColon s = some (l, r)) :
    s = l ++ [58#u8, 58#u8] ++ r := by
  induction s generalizing l r with
  | nil => simp [findDoubleColon] at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [findDoubleColon] at h
    | cons b tail =>
      unfold findDoubleColon at h
      by_cases hab : (a.val == 58 && b.val == 58) = true
      · simp only [hab, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hab
        have ha : a = 58#u8 := UScalar.eq_of_val_eq hab.1
        have hb : b = 58#u8 := UScalar.eq_of_val_eq hab.2
        subst ha; subst hb; rfl
      · simp only [hab, Bool.false_eq_true, ↓reduceIte] at h
        cases hrec : findDoubleColon (b :: tail) with
        | none => simp [hrec] at h
        | some lr =>
          simp only [hrec, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ht := ih lr.1 lr.2 hrec
          simp only [List.cons_append]
          exact congrArg (a :: ·) ht

theorem findDoubleColon_short (s : List U8) (h : s.length < 2) : findDoubleColon s = none := by
  cases s with
  | nil => rfl
  | cons _ rest =>
    cases rest with
    | nil => rfl
    | cons _ _ => simp at h

def isIpv6 (s : List U8) : Bool :=
  match findDoubleColon s with
  | none => ipv6PiecesEval s true == some 8
  | some (left, right) =>
    match ipv6PiecesEval left false, ipv6PiecesEval right true with
    | some a, some b => decide (a + b ≤ 7)
    | _, _ => false

def isIpvFuture (s : List U8) : Bool :=
  match s with
  | [] => false
  | v :: rest =>
    (v.val == 86 || v.val == 118) &&
    let ver := rest.takeWhile (fun b => b.val != 46)
    let tail := rest.drop (ver.length + 1)
    !ver.isEmpty && ver.all isHex && !tail.isEmpty && tail.all isFutureChar

def isIpLiteral (s : List U8) : Bool :=
  (s.head? == some 91#u8) && (s.getLast? == some 93#u8) &&
    (let inner := s.tail.dropLast; isIpv6 inner || isIpvFuture inner)

def isUriHost (s : List U8) : Bool :=
  isRegName s || isIpLiteral s

def hostEndPos (s : List U8) : Option Nat :=
  if s.head? == some 91#u8 then
    let close := (s.takeWhile (fun b => b.val != 93)).length
    if close < s.length then some (close + 1) else none
  else
    some (s.takeWhile (fun b => b.val != 58)).length

def isHttpHost (s : List U8) : Bool :=
  match hostEndPos s with
  | none => false
  | some e =>
    isUriHost (s.take e) &&
      let rest := s.drop e
      rest.isEmpty || ((rest.head? == some 58#u8) && rest.tail.all isDigit)

def isHttpUriHost (s : List U8) : Bool :=
  !s.isEmpty && isUriHost s

/-! ## Effect lemmas -/

theorem h16_effect (s : Slice U8) :
    fictionet_proto_domain_names.h16 s = ok (isH16 s.val) := by
  unfold fictionet_proto_domain_names.h16 isH16
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h0 : s.val.length = 0
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have h1 : 1 ≤ s.val.length := by omega
    by_cases h4 : s.val.length ≤ 4
    · have hn : ¬ Slice.len s > 4#usize := by scalar_tac
      simp [hn, all_in_effect, classPred, h1, h4]
    · have hn : Slice.len s > 4#usize := by scalar_tac
      simp [hn, h4]

theorem group_pieces_effect (s : Slice U8) (a b : Usize) (allow : Bool)
    (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.val.length) :
    ∃ n, fictionet_proto_domain_names.group_pieces s a b allow = ok n ∧
      n.val = groupPiecesEval allow ((s.val.drop a.val).take (b.val - a.val)) := by
  obtain ⟨part, hp, hpv⟩ := range_index s a b h1 h2
  unfold fictionet_proto_domain_names.group_pieces
  simp only [Slice.index_SliceIndexRangeUsizeSliceInst, hp, bind_ok, h16_effect,
    dotted_quad_effect, hpv, groupPiecesEval]
  by_cases hh : isH16 ((s.val.drop a.val).take (b.val - a.val)) = true
  · exact ⟨1#usize, by simp only [hh, ↓reduceIte], by simp [hh]⟩
  · have hf := Bool.eq_false_iff.mpr hh
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    cases allow with
    | false => exact ⟨0#usize, rfl, by simp⟩
    | true =>
      by_cases hv : isDottedQuad .UriOctet ((s.val.drop a.val).take (b.val - a.val)) = true
      · exact ⟨2#usize, by simp only [hv, ↓reduceIte], by simp [hv]⟩
      · have hvf := Bool.eq_false_iff.mpr hv
        exact ⟨0#usize, by simp only [hvf, Bool.false_eq_true, ↓reduceIte], by simp [hvf]⟩

theorem ipv6_pieces_loop_body_effect (s : Slice U8) (allow : Bool)
    (start count last : Usize) (hstart : start.val ≤ last.val)
    (hlast : last.val ≤ s.val.length)
    (hboundary : fictionet_proto_domain_names.boundary s start 58#u8 = ok last) :
    ∃ n, n.val = groupPiecesEval (if last = Slice.len s then allow else false)
        ((s.val.drop start.val).take (last.val - start.val)) ∧
      fictionet_proto_domain_names.ipv6_pieces_loop.body s allow start count = (
        if last = Slice.len s then
          if n = 0#usize then ok (done none)
          else do let total ← count + n; ok (done (some total))
        else if n = 0#usize then ok (done none)
        else do
          let total ← count + 1#usize
          let next ← last + 1#usize
          ok (cont (next, total))) := by
  obtain ⟨n, hn, hnv⟩ := group_pieces_effect s start last
    (if last = Slice.len s then allow else false) hstart hlast
  refine ⟨n, hnv, ?_⟩
  unfold fictionet_proto_domain_names.ipv6_pieces_loop.body
  rw [hboundary, bind_ok]
  split <;> simp_all only [↓reduceIte, bind_ok]

theorem ipv6_pieces_loop_effect (s : Slice U8) (allow : Bool) (start count : Usize)
    (hstart : start.val ≤ s.val.length) (hcount : count.val ≤ start.val) :
    ∃ r, fictionet_proto_domain_names.ipv6_pieces_loop s allow start count = ok r ∧
      r.map (fun x : Usize => x.val) =
        (groupsPiecesEval allow (splitByte 58#u8 (s.val.drop start.val))).map (count.val + ·) := by
  generalize hk : s.val.length - start.val = k
  induction k using Nat.strong_induction_on generalizing start count with
  | _ k ih =>
    obtain ⟨b⟩ := boundary_effect s start 58#u8 hstart
    obtain ⟨n, hnv, hbody⟩ := ipv6_pieces_loop_body_effect s allow start count b.last b.geStart b.leLen b.call
    have hs := s.property
    rw [fictionet_proto_domain_names.ipv6_pieces_loop, loop]
    simp only []
    rw [hbody, splitByte_step]
    simp only [show (58#u8).val = 58 from rfl]
    by_cases he : b.last = Slice.len s
    · have heq : b.last.val = s.val.length := by scalar_tac
      have hp : (s.val.drop start.val).takeWhile (fun x => x.val != 58) = s.val.drop start.val := by
        apply (List.takeWhile_prefix _).eq_of_length
        simp only [List.length_drop]; have := b.lastVal; simp at this; omega
      have hn : ¬ ((s.val.drop start.val).takeWhile (fun x => x.val != 58)).length <
          (s.val.drop start.val).length := by rw [hp]; omega
      simp only [he, ↓reduceIte, hn]
      simp only [he, ↓reduceIte] at hnv
      have hview : (s.val.drop start.val).take ((Slice.len s).val - start.val) = s.val.drop start.val := by
        rw [show (Slice.len s).val = b.last.val by scalar_tac, b.sliceEq]
        simpa using hp
      rw [hview] at hnv
      have hle := groupPiecesEval_le_length allow (s.val.drop start.val)
      simp only [List.length_drop] at hle
      simp only [groupsPiecesEval]
      by_cases hz : n = 0#usize
      · have hz' : groupPiecesEval allow (s.val.drop start.val) = 0 := by rw [← hnv, hz]; rfl
        exact ⟨none, by simp only [hz, ↓reduceIte, bind_ok], by simp [hp, hz']⟩
      · have hz' : groupPiecesEval allow (s.val.drop start.val) ≠ 0 := by
          rw [← hnv]; intro hh; exact hz (UScalar.eq_of_val_eq (by simp [hh]))
        obtain ⟨c, hc, hcv⟩ := add_ok count n (by scalar_tac)
        exact ⟨some c, by simp only [hz, ↓reduceIte, hc, bind_ok], by simp [hp, hz', hcv, hnv]⟩
    · have hlast : b.last.val < s.val.length := by
        have hn : b.last.val ≠ s.val.length := fun heq => he (UScalar.eq_of_val_eq (by scalar_tac))
        have := b.leLen; omega
      have hn : ((s.val.drop start.val).takeWhile (fun x => x.val != 58)).length <
          (s.val.drop start.val).length := by
        simp only [List.length_drop]; have := b.lastVal; simp at this; omega
      simp only [he, ↓reduceIte, hn]
      simp only [he, ↓reduceIte] at hnv
      have hpart : (s.val.drop start.val).take (b.last.val - start.val) =
          (s.val.drop start.val).takeWhile (fun x => x.val != 58) := by
        simpa using b.sliceEq
      rw [hpart] at hnv
      obtain ⟨g2, rest, hsplit⟩ : ∃ g2 rest, splitByte 58#u8
          ((s.val.drop start.val).drop
            (((s.val.drop start.val).takeWhile (fun x => x.val != 58)).length + 1)) = g2 :: rest := by
        cases hx : splitByte 58#u8 ((s.val.drop start.val).drop
            (((s.val.drop start.val).takeWhile (fun x => x.val != 58)).length + 1)) with
        | nil => exact absurd hx (splitByte_nonempty _ _)
        | cons g2 rest => exact ⟨g2, rest, rfl⟩
      rw [hsplit]
      simp only [groupsPiecesEval]
      by_cases hz : n = 0#usize
      · have hz' : groupPiecesEval false ((s.val.drop start.val).takeWhile (fun x => x.val != 58)) = 0 := by
          rw [← hnv, hz]; rfl
        exact ⟨none, by simp only [hz, ↓reduceIte, bind_ok], by simp [hz']⟩
      · have hz' : groupPiecesEval false ((s.val.drop start.val).takeWhile (fun x => x.val != 58)) ≠ 0 := by
          rw [← hnv]; intro hh; exact hz (UScalar.eq_of_val_eq (by simp [hh]))
        obtain ⟨c, hc, hcv⟩ := add_one count (by scalar_tac)
        obtain ⟨j, hj, hjv⟩ := add_one b.last (by scalar_tac)
        simp only [hz, ↓reduceIte, hc, hj, bind_ok]
        have hbl := b.geStart
        obtain ⟨r, hr, hrv⟩ := ih (s.val.length - j.val) (by omega) j c (by omega) (by omega) rfl
        refine ⟨r, by rw [← fictionet_proto_domain_names.ipv6_pieces_loop, hr], ?_⟩
        have hd : (s.val.drop start.val).drop
            (((s.val.drop start.val).takeWhile (fun x => x.val != 58)).length + 1) =
              s.val.drop j.val := by
          rw [List.drop_drop]; congr 1; have := b.lastVal; simp at this; omega
        rw [hd] at hsplit
        rw [hrv, hsplit, ite_eq_right hz', Option.map_map]
        congr 1; funext x; simp only [Function.comp]; omega

theorem ipv6_pieces_effect (s : Slice U8) (allow : Bool) :
    ∃ r, fictionet_proto_domain_names.ipv6_pieces s allow = ok r ∧
      r.map (fun x : Usize => x.val) = ipv6PiecesEval s.val allow := by
  unfold fictionet_proto_domain_names.ipv6_pieces ipv6PiecesEval
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h0 : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp h0
    exact ⟨some 0#usize, by simp [h0], by simp [he]⟩
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, hr, hrv⟩ := ipv6_pieces_loop_effect s allow 0#usize 0#usize (by simp) (by simp)
    have hne : s.val.isEmpty = false := by
      apply Bool.eq_false_iff.mpr; simpa [List.isEmpty_iff_length_eq_zero] using h0
    refine ⟨r, hr, ?_⟩
    simpa [hne] using hrv

theorem double_colon_loop_body_effect (s : Slice U8) (p : Usize)
    (hp : p.val = 0 ∨ p.val < s.val.length) :
    ∃ i, i.val = p.val + 1 ∧
      fictionet_proto_domain_names.double_colon_loop.body s p =
        if h : p.val + 1 < s.val.length then
          if s.val[p.val]'(by omega) = 58#u8 ∧ s.val[p.val + 1] = 58#u8
          then ok (done p) else ok (cont i)
        else ok (done (Slice.len s)) := by
  have hs := s.property
  obtain ⟨i, hi, hiv⟩ := add_one p (by scalar_tac)
  refine ⟨i, hiv, ?_⟩
  unfold fictionet_proto_domain_names.double_colon_loop.body
  rw [hi, bind_ok]
  by_cases h : p.val + 1 < s.val.length
  · have hlt : i < Slice.len s := by scalar_tac
    have hx := index_at s p (by omega)
    have hy := index_at s i (by omega)
    have hpi : s.val[i.val] = s.val[p.val + 1] := by simp [hiv]
    simp only [h, ↓reduceDIte, hlt, ↓reduceIte, hx, bind_ok]
    by_cases ha : s.val[p.val] = 58#u8 <;>
      simp only [ha, ↓reduceIte, hy, bind_ok, hpi, true_and, false_and]
  · have hlt : ¬ i < Slice.len s := by scalar_tac
    simp only [h, ↓reduceDIte, hlt, ↓reduceIte]

theorem double_colon_loop_effect (s : Slice U8) (p : Usize)
    (hp : p.val = 0 ∨ p.val < s.val.length) :
    ∃ q, fictionet_proto_domain_names.double_colon_loop s p = ok q ∧
      match findDoubleColon (s.val.drop p.val) with
      | none => q.val = s.val.length
      | some lr => q.val = p.val + lr.1.length := by
  generalize hk : s.val.length - p.val = k
  induction k using Nat.strong_induction_on generalizing p with
  | _ k ih =>
    have hs := s.property
    obtain ⟨i, hiv, hbody⟩ := double_colon_loop_body_effect s p hp
    rw [fictionet_proto_domain_names.double_colon_loop, loop, hbody]
    by_cases hlt : i.val < s.val.length
    · have hpl : p.val < s.val.length := by omega
      have hd : s.val.drop p.val = s.val[p.val] :: s.val[p.val + 1] :: s.val.drop (p.val + 2) := by
        rw [List.drop_eq_getElem_cons hpl, List.drop_eq_getElem_cons (by omega)]
      have hd1 : s.val.drop i.val = s.val[p.val + 1] :: s.val.drop (p.val + 2) := by
        rw [hiv, List.drop_eq_getElem_cons (by omega)]
      simp only [show p.val + 1 < s.val.length by omega, ↓reduceDIte, hd, findDoubleColon]
      obtain ⟨q, hq, hqv⟩ := ih (s.val.length - i.val) (by omega) i (Or.inr hlt) rfl
      rw [hd1] at hqv
      have hcont : fictionet_proto_domain_names.double_colon_loop s i = ok q := hq
      by_cases ha : s.val[p.val] = 58#u8
      · have ha' : s.val[p.val].val = 58 := by rw [ha]; rfl
        by_cases hb : s.val[p.val + 1] = 58#u8
        · have hb' : s.val[p.val + 1].val = 58 := by rw [hb]; rfl
          exact ⟨p, by simp only [ha, hb, and_self, ↓reduceIte, bind_ok], by simp [ha', hb']⟩
        · have hb' : s.val[p.val + 1].val ≠ 58 := fun hh => hb (UScalar.eq_of_val_eq (by rw [hh]; rfl))
          refine ⟨q, by
            simp only [ha, hb, and_false, ↓reduceIte, bind_ok]
            rw [← fictionet_proto_domain_names.double_colon_loop, hcont], ?_⟩
          simp only [ha', beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne.mpr hb',
            Bool.false_eq_true, ↓reduceIte]
          cases hdc : findDoubleColon (s.val[p.val + 1] :: s.val.drop (p.val + 2)) with
          | none => simp only [hdc] at hqv; simpa using hqv
          | some lr => simp only [hdc] at hqv; simp only [Option.map_some, List.length_cons]; omega
      · have ha' : s.val[p.val].val ≠ 58 := fun hh => ha (UScalar.eq_of_val_eq (by rw [hh]; rfl))
        refine ⟨q, by
          simp only [ha, false_and, ↓reduceIte, bind_ok]
          rw [← fictionet_proto_domain_names.double_colon_loop, hcont], ?_⟩
        simp only [beq_eq_false_iff_ne.mpr ha', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        cases hdc : findDoubleColon (s.val[p.val + 1] :: s.val.drop (p.val + 2)) with
        | none => simp only [hdc] at hqv; simpa using hqv
        | some lr => simp only [hdc] at hqv; simp only [Option.map_some, List.length_cons]; omega
    · refine ⟨Slice.len s, by
        simp only [show ¬ p.val + 1 < s.val.length by omega, ↓reduceDIte, bind_ok], ?_⟩
      rw [findDoubleColon_short _ (by simp only [List.length_drop]; omega)]
      simp

theorem double_colon_effect (s : Slice U8) :
    ∃ q, fictionet_proto_domain_names.double_colon s = ok q ∧
      match findDoubleColon s.val with
      | none => q.val = s.val.length
      | some lr => q.val = lr.1.length := by
  obtain ⟨q, hq, hqv⟩ := double_colon_loop_effect s 0#usize (Or.inl rfl)
  exact ⟨q, by simpa only [fictionet_proto_domain_names.double_colon] using hq,
    by simpa only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add] using hqv⟩

theorem ipv6_effect (s : Slice U8) :
    fictionet_proto_domain_names.ipv6 s = ok (isIpv6 s.val) := by
  have hs := s.property
  obtain ⟨q, hq, hqv⟩ := double_colon_effect s
  unfold fictionet_proto_domain_names.ipv6 isIpv6
  simp only [hq, bind_ok]
  cases hd : findDoubleColon s.val with
  | none =>
    simp only [hd] at hqv
    have he : q = Slice.len s := UScalar.eq_of_val_eq (by simp [hqv])
    obtain ⟨r, hr, hrv⟩ := ipv6_pieces_effect s true
    simp only [he, ↓reduceIte, hr, bind_ok, ← hrv]
    cases r with
    | none => rfl
    | some x =>
      simp only [Option.map_some]
      apply congrArg ok
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, beq_iff_eq, Option.some.injEq]
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
  | some lr =>
    obtain ⟨l, r⟩ := lr
    simp only [hd] at hqv
    have hsplit := findDoubleColon_some s.val l r hd
    have hlen : s.val.length = l.length + 2 + r.length := by rw [hsplit]; simp; omega
    have htake : s.val.take l.length = l := by rw [hsplit, List.append_assoc, List.take_left' rfl]
    have hdrop : s.val.drop (l.length + 2) = r := by
      rw [hsplit, List.append_assoc, ← List.drop_drop, List.drop_left' rfl]; rfl
    clear hsplit hd
    have hne : q ≠ Slice.len s := by
      intro h; have := congrArg UScalar.val h; simp at this; omega
    obtain ⟨left, hl, hlv⟩ := to_index s q (by omega)
    have hleft : left.val = l := by rw [hlv, hqv, htake]
    obtain ⟨j, hj, hjv⟩ := add_ok q 2#usize (by scalar_tac)
    simp only [UScalar.ofNatCore_val_eq] at hjv
    obtain ⟨right, hr, hrv⟩ := from_index s j (by omega)
    have hright : right.val = r := by rw [hrv, hjv, hqv, hdrop]
    obtain ⟨a, ha, hav⟩ := ipv6_pieces_effect left false
    obtain ⟨b, hb, hbv⟩ := ipv6_pieces_effect right true
    rw [hleft] at hav; rw [hright] at hbv
    simp only [hne, ↓reduceIte, Slice.index_SliceIndexRangeToUsizeSliceInst, hl, bind_ok, ha, ← hav]
    cases a with
    | none => rfl
    | some x =>
      simp only [hj, Slice.index_SliceIndexRangeFromUsizeSliceInst, hr, bind_ok, hb, ← hbv,
        Option.map_some]
      cases b with
      | none => rfl
      | some y =>
        simp only [Option.map_some]
        by_cases hx : x.val ≤ 7
        · have hgt : ¬ x > 7#usize := by scalar_tac
          obtain ⟨d, hd7, hdv⟩ := sub_ok 7#usize x (by scalar_tac)
          simp only [hgt, ↓reduceIte, hd7, bind_ok]
          apply congrArg ok
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor <;> intro h <;> scalar_tac
        · have hgt : x > 7#usize := by scalar_tac
          simp only [hgt, ↓reduceIte]
          apply congrArg ok; symm; simp only [decide_eq_false_iff_not]; omega

theorem ipv_future_effect (s : Slice U8) :
    fictionet_proto_domain_names.ipv_future s = ok (isIpvFuture s.val) := by
  have hs := s.property
  unfold fictionet_proto_domain_names.ipv_future
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h0 : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp h0
    simp [he, isIpvFuture]
  · obtain ⟨v, rest, hv⟩ : ∃ v rest, s.val = v :: rest := by
      cases h : s.val with
      | nil => simp [h] at h0
      | cons v rest => exact ⟨v, rest, rfl⟩
    have hlen : s.val.length = rest.length + 1 := by simp [hv]
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hx : Slice.index_usize s 0#usize = ok v := by
      rw [index_at s 0#usize (by simp [hlen])]; simp [hv]
    simp only [hx, bind_ok]
    rw [hv]
    unfold isIpvFuture
    simp only []
    have hvv : (v.val == 86 || v.val == 118) = !((v != 118#u8) && (v != 86#u8)) := by
      by_cases h1 : v = 118#u8
      · subst h1; rfl
      · by_cases h2 : v = 86#u8
        · subst h2; rfl
        · have h1' : v.val ≠ 118 := fun hh => h1 (UScalar.eq_of_val_eq (by rw [hh]; rfl))
          have h2' : v.val ≠ 86 := fun hh => h2 (UScalar.eq_of_val_eq (by rw [hh]; rfl))
          rw [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h1',
            beq_eq_false_iff_ne.mpr h2']
          rfl
    by_cases hc : ((v != 118#u8) && (v != 86#u8)) = true
    · simp only [hc, ↓reduceIte]
      have hf : (v.val == 86 || v.val == 118) = false := by rw [hvv, hc]; rfl
      simp [hf]
    · have hc' := Bool.eq_false_iff.mpr hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      have ht : (v.val == 86 || v.val == 118) = true := by rw [hvv, hc']; rfl
      simp only [ht, Bool.true_and]
      obtain ⟨bd⟩ := boundary_effect s 1#usize 46#u8 (by simp [hlen])
      have hdrop1 : s.val.drop 1 = rest := by simp [hv]
      have hdv : bd.last.val = 1 + (rest.takeWhile (fun b => b.val != 46)).length := by
        simpa [hdrop1] using bd.lastVal
      have hvl := (List.takeWhile_prefix (fun b : U8 => b.val != 46) (l := rest)).length_le
      simp only [bd.call, bind_ok]
      by_cases h1 : bd.last = 1#usize
      · have hz : (rest.takeWhile (fun b => b.val != 46)).length = 0 := by
          have := congrArg UScalar.val h1; simp at this; omega
        have he : (rest.takeWhile (fun b => b.val != 46)).isEmpty = true :=
          List.isEmpty_iff_length_eq_zero.mpr hz
        simp [h1, he]
      · have hz : (rest.takeWhile (fun b => b.val != 46)).length ≠ 0 := by
          intro hh; exact h1 (UScalar.eq_of_val_eq (by simp; omega))
        have he : (rest.takeWhile (fun b => b.val != 46)).isEmpty = false := by
          cases hh : rest.takeWhile (fun b => b.val != 46) with
          | nil => simp [hh] at hz
          | cons _ _ => rfl
        simp only [h1, ↓reduceIte, he, Bool.not_false, Bool.true_and]
        obtain ⟨version, hver, hverv⟩ := range_index s 1#usize bd.last bd.geStart bd.leLen
        have hversion : version.val = rest.takeWhile (fun b => b.val != 46) := by
          rw [hverv]; simpa [hdrop1] using bd.sliceEq
        simp only [Slice.index_SliceIndexRangeUsizeSliceInst, hver, bind_ok, all_in_effect,
          hversion, classPred]
        by_cases hh : (rest.takeWhile (fun b => b.val != 46)).all isHex = true
        · simp only [hh, ↓reduceIte, Bool.true_and]
          obtain ⟨gap, hgap, hgapv0⟩ := sub_ok (Slice.len s) bd.last (by have := bd.leLen; scalar_tac)
          have hgapv : gap.val = s.val.length - bd.last.val := by simpa using hgapv0
          simp only [hgap, bind_ok]
          have htail : rest.drop ((rest.takeWhile (fun b => b.val != 46)).length + 1) =
              s.val.drop (bd.last.val + 1) := by
            rw [hv, hdv]; simp only [List.drop_succ_cons]; congr 1; omega
          rw [htail]
          by_cases hg : gap.val < 2
          · have hg' : gap < 2#usize := by scalar_tac
            have hemp : (s.val.drop (bd.last.val + 1)).isEmpty = true := by
              simp only [List.isEmpty_iff_length_eq_zero, List.length_drop]; omega
            simp [hg', hemp]
          · have hg' : ¬ gap < 2#usize := by scalar_tac
            have hemp : (s.val.drop (bd.last.val + 1)).isEmpty = false := by
              cases hd : s.val.drop (bd.last.val + 1) with
              | nil =>
                have hl := congrArg List.length hd
                simp only [List.length_drop, List.length_nil] at hl; omega
              | cons _ _ => rfl
            obtain ⟨k, hk, hkv⟩ := add_one bd.last (by have := bd.leLen; scalar_tac)
            obtain ⟨tail, htl, htlv⟩ := from_index s k (by omega)
            simp only [hg', ↓reduceIte, hk, bind_ok, Slice.index_SliceIndexRangeFromUsizeSliceInst,
              htl, htlv, hkv, hemp, Bool.not_false, Bool.true_and]
        · have hf := Bool.eq_false_iff.mpr hh
          simp [hf]

theorem ip_literal_effect (s : Slice U8) :
    fictionet_proto_domain_names.ip_literal s = ok (isIpLiteral s.val) := by
  have hs := s.property
  unfold fictionet_proto_domain_names.ip_literal isIpLiteral
  by_cases h2 : s.val.length < 2
  · have h2' : Slice.len s < 2#usize := by scalar_tac
    simp only [h2', ↓reduceIte]
    match hv : s.val, h2 with
    | [], _ => rfl
    | [b], _ =>
      simp only [List.head?_cons, List.getLast?_singleton]
      by_cases hb : b = 91#u8
      · subst hb; rfl
      · simp [hb]
  · have h2' : ¬ Slice.len s < 2#usize := by scalar_tac
    simp only [h2', ↓reduceIte]
    obtain ⟨last, hl, hlv0⟩ := sub_ok (Slice.len s) 1#usize (by scalar_tac)
    have hlv : last.val = s.val.length - 1 := by simpa [Slice.len_val] using hlv0
    have hx := index_at s 0#usize (by scalar_tac)
    have hy := index_at s last (by omega)
    have hhead : s.val.head? = some s.val[0] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    have hlast : s.val.getLast? = some s.val[last.val] := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; simp only [hlv]
    simp only [hl, bind_ok, hx, UScalar.ofNatCore_val_eq, hhead, hlast]
    by_cases ha : s.val[0] = 91#u8
    · have hb91 : (some s.val[0] == some 91#u8) = true := by rw [ha]; rfl
      simp only [ha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hy, bind_ok]
      simp only [← ha] at hb91 ⊢
      by_cases hc : s.val[last.val] = 93#u8
      · have hb93 : (some s.val[last.val] == some 93#u8) = true := by rw [hc]; rfl
        simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        simp only [← hc] at hb93 ⊢
        obtain ⟨inner, hi, hiv⟩ := range_index s 1#usize last (by scalar_tac) (by omega)
        have hinner : inner.val = (s.val.drop 1).dropLast := by
          rw [hiv, List.dropLast_eq_take]; simp only [UScalar.ofNatCore_val_eq, List.length_drop, hlv]
        simp only [Slice.index_SliceIndexRangeUsizeSliceInst, hi, bind_ok, ipv6_effect, hinner,
          ipv_future_effect, hb91, hb93, Bool.true_and]
        by_cases h6 : isIpv6 s.val.tail.dropLast = true
        · simp [h6]
        · simp [Bool.eq_false_iff.mpr h6]
      · have hb93 : (some s.val[last.val] == some 93#u8) = false := by simp [hc]
        have hne : (s.val[last.val] != 93#u8) = true := by simp [hc]
        simp only [hne, ↓reduceIte, hb93, Bool.and_false, Bool.false_and]
    · have hb91 : (some s.val[0] == some 91#u8) = false := by simp [ha]
      have hne : (s.val[0] != 91#u8) = true := by simp [ha]
      simp only [hne, ↓reduceIte, hb91, Bool.false_and]

theorem uri_host_effect (s : Slice U8) :
    fictionet_proto_domain_names.uri_host s = ok (isUriHost s.val) := by
  simp only [fictionet_proto_domain_names.uri_host, reg_name_effect, bind_ok, ip_literal_effect,
    isUriHost]
  by_cases h : isRegName s.val = true
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]

theorem host_end_effect (s : Slice U8) :
    ∃ r, fictionet_proto_domain_names.host_end s = ok r ∧
      r.map (fun x : Usize => x.val) = hostEndPos s.val := by
  have hs := s.property
  unfold fictionet_proto_domain_names.host_end hostEndPos
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h0 : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp h0
    exact ⟨some 0#usize, by simp [h0], by simp [he]⟩
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hx := index_at s 0#usize (by scalar_tac)
    have hhead : s.val.head? = some s.val[0] := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp only [hx, UScalar.ofNatCore_val_eq, bind_ok, hhead]
    by_cases ha : s.val[0] = 91#u8
    · have hb : (some s.val[0] == some 91#u8) = true := by rw [ha]; rfl
      simp only [ha, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      simp only [← ha] at hb ⊢
      simp only [hb, ↓reduceIte]
      obtain ⟨bc⟩ := boundary_effect s 0#usize 93#u8 (by simp)
      have hcv : bc.last.val = (s.val.takeWhile (fun b => b.val != 93)).length := by
        simpa using bc.lastVal
      simp only [bc.call, bind_ok]
      by_cases hk : bc.last = Slice.len s
      · have hk' : ¬ (s.val.takeWhile (fun b => b.val != 93)).length < s.val.length := by
          have := congrArg UScalar.val hk; simp at this; omega
        exact ⟨none, by simp only [hk, ↓reduceIte], by simp [hk']⟩
      · have hk' : (s.val.takeWhile (fun b => b.val != 93)).length < s.val.length := by
          have hn : bc.last.val ≠ s.val.length := fun hh => hk (UScalar.eq_of_val_eq (by simp [hh]))
          have := bc.leLen; omega
        obtain ⟨e, he, hev⟩ := add_one bc.last (by scalar_tac)
        exact ⟨some e, by simp only [hk, ↓reduceIte, he, bind_ok], by simp [hk', hev, hcv]⟩
    · have hb : (some s.val[0] == some 91#u8) = false := by simp [ha]
      have hne : (s.val[0] != 91#u8) = true := by simp [ha]
      obtain ⟨bc⟩ := boundary_effect s 0#usize 58#u8 (by simp)
      have hcv : bc.last.val = (s.val.takeWhile (fun b => b.val != 58)).length := by
        simpa using bc.lastVal
      exact ⟨some bc.last, by simp only [hne, ↓reduceIte, bc.call, bind_ok], by simp [hb, hcv]⟩

theorem http_host_effect (s : Slice U8) :
    fictionet_proto_domain_names.http_host s = ok (isHttpHost s.val) := by
  have hs := s.property
  obtain ⟨r, hr, hrv⟩ := host_end_effect s
  unfold fictionet_proto_domain_names.http_host isHttpHost
  rw [← hrv]
  simp only [hr, bind_ok]
  cases r with
  | none => rfl
  | some e =>
    simp only [Option.map_some]
    have hle : e.val ≤ s.val.length := by
      unfold hostEndPos at hrv
      by_cases h91 : (s.val.head? == some 91#u8) = true
      · simp only [h91, ↓reduceIte] at hrv
        by_cases hlt : (s.val.takeWhile (fun b => b.val != 93)).length < s.val.length
        · simp only [hlt, ↓reduceIte, Option.map_some, Option.some.injEq] at hrv; omega
        · simp only [hlt, ↓reduceIte] at hrv; cases hrv
      · simp only [h91, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hrv
        rw [hrv]; exact (List.takeWhile_prefix _).length_le
    obtain ⟨host, hh, hhv⟩ := to_index s e hle
    simp only [Slice.index_SliceIndexRangeToUsizeSliceInst, hh, bind_ok, uri_host_effect, hhv]
    by_cases hu : isUriHost (s.val.take e.val) = true
    · simp only [hu, ↓reduceIte, Bool.true_and]
      by_cases he : e = Slice.len s
      · simp [he]
      · have hlt : e.val < s.val.length := by
          have hn : e.val ≠ s.val.length := fun hh => he (UScalar.eq_of_val_eq (by simp [hh]))
          omega
        have hd : s.val.drop e.val = s.val[e.val] :: s.val.drop (e.val + 1) :=
          List.drop_eq_getElem_cons hlt
        simp only [he, ↓reduceIte, index_at s e hlt, bind_ok, hd, List.isEmpty_cons,
          Bool.false_or, List.head?_cons]
        by_cases hc : s.val[e.val] = 58#u8
        · have hb : (some s.val[e.val] == some 58#u8) = true := by rw [hc]; rfl
          obtain ⟨j, hj, hjv⟩ := add_one e (by scalar_tac)
          obtain ⟨tail, ht, htv⟩ := from_index s j (by omega)
          simp only [hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hj, bind_ok,
            Slice.index_SliceIndexRangeFromUsizeSliceInst, ht, all_in_effect, htv, hjv, classPred]
          simp only [← hc] at hb ⊢
          simp
        · have hb : (some s.val[e.val] == some 58#u8) = false := by simp [hc]
          have hne : (s.val[e.val] != 58#u8) = true := by simp [hc]
          simp only [hne, ↓reduceIte, hb, Bool.false_and]
    · have hf := Bool.eq_false_iff.mpr hu
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

theorem http_uri_host_effect (s : Slice U8) :
    fictionet_proto_domain_names.http_uri_host s = ok (isHttpUriHost s.val) := by
  unfold fictionet_proto_domain_names.http_uri_host isHttpUriHost
  simp only [core.slice.Slice.is_empty, bind_ok, Slice.length]
  by_cases h0 : s.val.length = 0
  · have he : s.val = [] := List.length_eq_zero_iff.mp h0
    simp [he]
  · have he : s.val.isEmpty = false := by
      apply Bool.eq_false_iff.mpr; simpa [List.isEmpty_iff_length_eq_zero] using h0
    simp [h0, he, uri_host_effect]

end DomainNamesProofs.Effect
