import SshProtoSpec
import SshProtoSpec.Tail6

/-! # The identification exchange: facts about the spec

Spec-only facts used by the proofs of `crates/protocols/ssh/src/ident.rs`
(`SshIdent.lean`). This file imports no translation.

The spec reads a line with `splitLine` and `splitOnByte`, which recurse
over the whole stream. The reader scans for a byte instead: these facts
restate `takeIdentLine` and `parseIdentBody` in terms of the length of the
run before a byte (`List.takeWhile`), looking at no more than the first 255
bytes (RFC 4253 section 4.2: "The maximum length of the string is 255
characters, including the Carriage Return and Line Feed"). -/

namespace SshIdentFacts

open Ssh

/-- The length of the run of `s` before the first `sep`. -/
def runBefore (sep : UInt8) (s : Bytes) : Nat := (s.takeWhile (fun b => b != sep)).length

theorem runBefore_le (sep : UInt8) (s : Bytes) : runBefore sep s ≤ s.length :=
  (List.takeWhile_sublist _).length_le

@[simp] theorem runBefore_nil (sep : UInt8) : runBefore sep [] = 0 := rfl

theorem runBefore_cons (sep b : UInt8) (r : Bytes) :
    runBefore sep (b :: r) = if b = sep then 0 else runBefore sep r + 1 := by
  by_cases h : b = sep <;> simp [runBefore, h]

/-- `splitLine` is the run before the first LF and the bytes after it. -/
theorem splitLine_eq (s : Bytes) :
    splitLine s = if runBefore 10 s < s.length then
      some (s.take (runBefore 10 s), s.drop (runBefore 10 s + 1)) else none := by
  induction s with
  | nil => simp [splitLine]
  | cons b r ih =>
    rw [runBefore_cons]
    by_cases hb : b = 10
    · simp [splitLine, hb]
    · simp only [splitLine, hb, ih]
      by_cases hl : runBefore 10 r < r.length
      · simp [hl]
      · simp [hl]

/-- `splitOnByte` gives the run before the first separator, then splits the
bytes after it; with no separator, the bytes are one piece. -/
theorem splitOnByte_eq (sep : UInt8) (r : Bytes) :
    splitOnByte sep r = if runBefore sep r < r.length then
      r.take (runBefore sep r) :: splitOnByte sep (r.drop (runBefore sep r + 1)) else [r] := by
  induction r with
  | nil => simp [splitOnByte]
  | cons b r ih =>
    rw [runBefore_cons]
    by_cases hb : b = sep
    · simp [splitOnByte, hb]
    · simp only [splitOnByte, hb, ih]
      by_cases hl : runBefore sep r < r.length
      · simp [hl]
      · simp [hl]

/-- A list holds `x` exactly when the run before `x` stops short of its end. -/
theorem contains_iff (x : UInt8) (s : Bytes) : s.contains x = true ↔ runBefore x s < s.length := by
  induction s with
  | nil => simp
  | cons b r ih =>
    rw [runBefore_cons]
    by_cases hb : b = x
    · simp [hb]
    · simp only [List.contains_cons, hb, ↓reduceIte, List.length_cons]
      have : (x == b) = false := by simp; exact fun h => hb h.symm
      rw [this, Bool.false_or, ih]
      omega

/-- All bytes pass a test exactly when the run that passes it is all of them. -/
theorem all_iff (p : UInt8 → Bool) (s : Bytes) :
    s.all p = true ↔ (s.takeWhile p).length = s.length := by
  induction s with
  | nil => simp
  | cons b r ih =>
    by_cases hb : p b = true
    · simp [hb, ih]
    · have hf : p b = false := by simpa using hb
      simp [hf]

/-- `takeIdentLine` looks at the first 255 bytes only: `k` is the run
before LF among them. With no LF there, the line is too long once 255
bytes are there and incomplete before. -/
theorem takeIdentLine_eq (mode : IdentMode) (s : Bytes) :
    takeIdentLine mode s =
      if runBefore 10 (s.take 255) = min s.length 255 then
        (if min s.length 255 = 255 then .error .tooLong else .error .incomplete)
      else match stripCR mode (s.take (runBefore 10 (s.take 255))) with
        | .ok body => .ok (body, s.drop (runBefore 10 (s.take 255) + 1))
        | .error e => .error e := by
  have hk : runBefore 10 (s.take 255) = min (runBefore 10 s) 255 := by
    simp only [runBefore, ← List.take_takeWhile, List.length_take]
    omega
  have hle := runBefore_le 10 s
  unfold takeIdentLine
  rw [splitLine_eq, hk]
  by_cases h1 : runBefore 10 s < s.length
  · simp only [h1, ↓reduceIte]
    by_cases h2 : runBefore 10 s < 255
    · have hmin : min (runBefore 10 s) 255 = runBefore 10 s := by omega
      have hne : ¬ runBefore 10 s = min s.length 255 := by omega
      have hshort : ¬ (s.take (runBefore 10 s)).length + 1 > 255 := by simp; omega
      simp only [hmin, hne, hshort, ↓reduceIte]
      cases stripCR mode (s.take (runBefore 10 s)) <;> rfl
    · have hmin : min (runBefore 10 s) 255 = 255 := by omega
      have hlong : (s.take (runBefore 10 s)).length + 1 > 255 := by simp; omega
      have hw : min s.length 255 = 255 := by omega
      simp only [hmin, hw, hlong, ↓reduceIte]
  · have heq : runBefore 10 s = s.length := by omega
    simp only [heq, Nat.lt_irrefl, ↓reduceIte]
    by_cases h3 : 255 ≤ s.length
    · have hw : min s.length 255 = 255 := by omega
      simp only [hw, h3, ↓reduceIte]
    · have hw : min s.length 255 = s.length := by omega
      have h4 : ¬ s.length = 255 := by omega
      simp only [hw, h3, h4, ↓reduceIte]

/-- `stripCR` on the first `k` bytes: the CR before the LF is the byte at
`k - 1`. -/
theorem stripCR_take (mode : IdentMode) (s : Bytes) (k : Nat) (hk : k ≤ s.length) :
    stripCR mode (s.take k) =
      if 0 < k ∧ s[k - 1]? = some 13 then .ok (s.take (k - 1))
      else if mode = .lenient then .ok (s.take k) else .error .missingCR := by
  unfold stripCR
  rw [List.getLast?_eq_getElem?, List.length_take]
  have hm : min k s.length = k := by omega
  rw [hm]
  by_cases h0 : k = 0
  · subst h0
    simp
  · have hg : (s.take k)[k - 1]? = s[k - 1]? := by
      rw [List.getElem?_take]; simp; omega
    rw [hg]
    have hpos : 0 < k := by omega
    cases hs : s[k - 1]? with
    | none => simp [hpos]
    | some b =>
      by_cases hb : b = 13
      · subst hb
        have hd : (s.take k).dropLast = s.take (k - 1) := by
          rw [List.dropLast_eq_take, List.length_take, List.take_take]
          congr 1
          omega
        simp [hpos, hd]
      · have : ∀ c : UInt8, c = b → ¬ c = 13 := fun c hc => hc ▸ hb
        cases mode <;> simp [hpos, hb]

/-- "SSH-" at the front of the first `e` bytes. -/
theorem startsWithSSH_take (s : Bytes) (e : Nat) :
    startsWithSSH (s.take e) = (decide (4 ≤ e) && (s.take 4 == nm "SSH-")) := by
  unfold startsWithSSH
  rw [List.take_take]
  by_cases h : 4 ≤ e
  · have : min 4 e = 4 := by omega
    simp [h]
  · have hlen : (s.take (min 4 e)).length < 4 := by simp; omega
    have hne : (s.take (min 4 e) == nm "SSH-") = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have := congrArg List.length heq
      simp [nm] at this
      omega
    simp [hne, h]

/-- The run that passes a test is a prefix of its length. -/
theorem takeWhile_eq_take (p : UInt8 → Bool) (s : Bytes) :
    s.takeWhile p = s.take (s.takeWhile p).length := by
  induction s with
  | nil => rfl
  | cons b r ih =>
    by_cases hb : p b = true
    · simp only [List.takeWhile_cons, hb, ↓reduceIte, List.length_cons, List.take_succ_cons]
      exact congrArg _ ih
    · have hf : p b = false := by simpa using hb
      simp [hf]

/-- What follows a run: nothing, or the byte that ended it and the rest. -/
theorem drop_tail (s : Bytes) (k : Nat) (hk : k ≤ s.length) :
    (match s.drop k with
     | [] => none
     | _ :: c => some c) = if k = s.length then none else some (s.drop (k + 1)) := by
  by_cases h : k = s.length
  · simp only [h, List.drop_length, ↓reduceIte]
  · have hlt : k < s.length := by omega
    have hd : s.drop k = s[k] :: s.drop (k + 1) := List.drop_eq_getElem_cons hlt
    rw [hd]; simp only [h, ↓reduceIte]

/-- `parseIdentBody` in runs: the null check, the run before the minus sign
(the protoversion), the run before the space after it (the
softwareversion), the comments after that space, then the character and
version checks. -/
theorem parseIdentBody_eq (accepted : List Bytes) (l : Bytes) :
    parseIdentBody accepted l =
      if runBefore 0 l < l.length then .error .nullChar
      else if runBefore 45 (l.drop 4) = (l.drop 4).length then .error .malformed
      else if !(((l.drop 4).take (runBefore 45 (l.drop 4))).all versionChar &&
          (((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)).take
            (runBefore 32 ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)))).all versionChar)
        then .error .badChar
      else if !(accepted.contains ((l.drop 4).take (runBefore 45 (l.drop 4)))) then
        .error (.versionNotSupported ((l.drop 4).take (runBefore 45 (l.drop 4))))
      else .ok ⟨(l.drop 4).take (runBefore 45 (l.drop 4)),
        ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)).take
          (runBefore 32 ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1))),
        if runBefore 32 ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)) =
            ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)).length then none
        else some (((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)).drop
          (runBefore 32 ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)) + 1))⟩ := by
  unfold parseIdentBody
  have hnull : l.contains 0 = decide (runBefore 0 l < l.length) := by
    rw [Bool.eq_iff_iff, contains_iff]; simp
  rw [hnull]
  by_cases h0 : runBefore 0 l < l.length
  · simp [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [splitOnByte_eq]
    have hle := runBefore_le 45 (l.drop 4)
    by_cases hm : runBefore 45 (l.drop 4) < (l.drop 4).length
    · have hne : ¬ runBefore 45 (l.drop 4) = (l.drop 4).length := by omega
      simp only [hm, hne, ↓reduceIte]
      obtain ⟨y, ys, hy⟩ : ∃ y ys, splitOnByte 45 ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)) =
          y :: ys := by
        rw [splitOnByte_eq]
        split
        · exact ⟨_, _, rfl⟩
        · exact ⟨_, _, rfl⟩
      rw [hy]
      simp only
      have hlen : ((l.drop 4).take (runBefore 45 (l.drop 4))).length =
          runBefore 45 (l.drop 4) := by simp only [List.length_take]; omega
      have hsw := takeWhile_eq_take (fun b => b != 32)
        ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1))
      have hsl : (((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)).takeWhile
          (fun b => b != 32)).length =
          runBefore 32 ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)) := rfl
      have hsw2 : ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)).takeWhile (fun b => b != 32) =
          ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)).take
            (runBefore 32 ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1))) := by
        rw [← hsl]; exact hsw
      have hswl : (((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)).take
          (runBefore 32 ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)))).length =
          runBefore 32 ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)) := by
        have := runBefore_le 32 ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1))
        simp only [List.length_take]; omega
      have htail := drop_tail ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1))
        (runBefore 32 ((l.drop 4).drop (runBefore 45 (l.drop 4) + 1)))
        (runBefore_le _ _)
      simp only [hlen, hsw2, hswl]
      rw [← htail]
      rfl
    · have heq : runBefore 45 (l.drop 4) = (l.drop 4).length := by omega
      simp [heq]

/-- A reader that has already looked at the first `f` bytes and found no
`sep` there continues the run from byte `f`. -/
theorem runBefore_split (sep : UInt8) (l : Bytes) (f : Nat) (hf : f ≤ l.length)
    (h : ∀ j, j < f → l[j]? ≠ some sep) :
    runBefore sep l = f + runBefore sep (l.drop f) := by
  induction f generalizing l with
  | zero => simp
  | succ f ih =>
    match l, hf with
    | b :: r, hf =>
      have hb : b ≠ sep := fun e => h 0 (by omega) (by simp [e])
      rw [runBefore_cons]
      simp only [hb, ↓reduceIte]
      rw [ih r (by simp at hf; omega) (fun j hj => by simpa using h (j + 1) (by omega))]
      simp only [List.drop_succ_cons]
      omega

/-! ## One line, for either side

A server reads the client's line with `recvClientIdent`; a client reads the
server's identification line, once it sees "SSH-", the same way but for the
protoversions it accepts. `readIdentLine` is that shared reading. -/

/-- An identification line from the front of the stream, read for the
protoversions `accepted`. -/
def readIdentLine (accepted : List Bytes) (mode : IdentMode) (s : Bytes) :
    Except IdentError (Ident × Bytes) :=
  match takeIdentLine mode s with
  | .error e => .error e
  | .ok (body, rest) =>
    if !startsWithSSH body then .error .notIdent
    else match parseIdentBody accepted body with
      | .ok i => .ok (i, rest)
      | .error e => .error e

theorem recvClientIdent_eq (mode : IdentMode) (s : Bytes) :
    recvClientIdent mode s = readIdentLine serverAccepts mode s := rfl

/-- The rest of `readIdentLine` once the line's LF is found: the line
before its LF, and the bytes after the LF. -/
def readBody (accepted : List Bytes) (mode : IdentMode) (line rest : Bytes) :
    Except IdentError (Ident × Bytes) :=
  match stripCR mode line with
  | .error e => .error e
  | .ok body =>
    if !startsWithSSH body then .error .notIdent
    else match parseIdentBody accepted body with
      | .ok i => .ok (i, rest)
      | .error e => .error e

/-- `readIdentLine` in runs: the run before LF among the first 255 bytes,
then the line before it. -/
theorem readIdentLine_eq (accepted : List Bytes) (mode : IdentMode) (s : Bytes) :
    readIdentLine accepted mode s =
      if runBefore 10 (s.take 255) = min s.length 255 then
        (if min s.length 255 = 255 then .error .tooLong else .error .incomplete)
      else readBody accepted mode (s.take (runBefore 10 (s.take 255)))
        (s.drop (runBefore 10 (s.take 255) + 1)) := by
  unfold readIdentLine
  rw [takeIdentLine_eq]
  by_cases h1 : runBefore 10 (s.take 255) = min s.length 255
  · by_cases h2 : min s.length 255 = 255 <;> simp [h1, h2]
  · simp only [h1, ↓reduceIte, readBody]
    cases stripCR mode (s.take (runBefore 10 (s.take 255))) <;> rfl

/-- The first four bytes of a stream that starts with "SSH-". -/
theorem ssh_bytes (s : Bytes) (h : startsWithSSH s = true) (j : Nat) (hj : j < 4) :
    ∃ b, s[j]? = some b ∧ b ≠ 10 ∧ b ≠ 13 := by
  unfold startsWithSSH at h
  have hn : nm "SSH-" = [83, 83, 72, 45] := by decide
  have h4 : s.take 4 = [83, 83, 72, 45] := by rw [← hn]; simpa using h
  match s, h4 with
  | a :: b :: c :: d :: r, h4 =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h4
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
    match j, hj with
    | 0, _ => exact ⟨83, rfl, by decide, by decide⟩
    | 1, _ => exact ⟨83, rfl, by decide, by decide⟩
    | 2, _ => exact ⟨72, rfl, by decide, by decide⟩
    | 3, _ => exact ⟨45, rfl, by decide, by decide⟩

theorem ssh_length (s : Bytes) (h : startsWithSSH s = true) : 4 ≤ s.length := by
  obtain ⟨b, hb, -⟩ := ssh_bytes s h 3 (by omega)
  have := (List.getElem?_eq_some_iff.mp hb).1
  omega

/-- When the stream starts with "SSH-", so does its line's body. -/
theorem takeIdentLine_ssh (mode : IdentMode) (s body rest : Bytes) (h : startsWithSSH s = true)
    (ht : takeIdentLine mode s = .ok (body, rest)) : startsWithSSH body = true := by
  have hl := ssh_length s h
  rw [takeIdentLine_eq] at ht
  have htl : ((s.take 255).length) = min s.length 255 := by
    simp only [List.length_take]; omega
  have hk : runBefore 10 (s.take 255) = 4 + runBefore 10 ((s.take 255).drop 4) := by
    apply runBefore_split
    · rw [htl]; omega
    · intro j hj hc
      obtain ⟨b, hb, h10, -⟩ := ssh_bytes s h j hj
      rw [List.getElem?_take] at hc
      simp only [show j < 255 by omega, ↓reduceIte, hb, Option.some.injEq] at hc
      exact h10 hc
  generalize hK : runBefore 10 (s.take 255) = k at ht hk
  have hkle : k ≤ min s.length 255 := by rw [← hK, ← htl]; exact runBefore_le _ _
  have hs4 : (s.take 4 == nm "SSH-") = true := h
  by_cases hw : k = min s.length 255
  · simp only [hw, ↓reduceIte] at ht
    split at ht <;> cases ht
  · simp only [hw, ↓reduceIte] at ht
    rw [stripCR_take mode s k (by omega)] at ht
    by_cases hcr : 0 < k ∧ s[k - 1]? = some 13
    · simp only [hcr, and_self, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, -⟩ := ht
      have h5 : 5 ≤ k := by
        by_contra hlt
        obtain ⟨b, hb, -, h13⟩ := ssh_bytes s h (k - 1) (by omega)
        rw [hcr.2] at hb
        cases hb
        exact h13 rfl
      rw [startsWithSSH_take]
      simp only [hs4, Bool.and_true, decide_eq_true_eq]
      omega
    · simp only [hcr, ↓reduceIte] at ht
      by_cases hm : mode = .lenient
      · simp only [hm, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at ht
        obtain ⟨rfl, -⟩ := ht
        rw [startsWithSSH_take]
        simp only [hs4, Bool.and_true, decide_eq_true_eq]
        omega
      · simp only [hm, ↓reduceIte] at ht
        cases ht

/-! ## The client reading the server's lines -/

/-- The other line a client keeps, without its CR before LF. -/
def dropCR (l : Bytes) : Bytes := if l.getLast? = some 13 then l.dropLast else l

/-- With enough fuel for every line, `recvServerIdentAux` is
`recvServerIdent`. -/
theorem recvServerIdentAux_fuel (mode : IdentMode) :
    ∀ (f g : Nat) (s : Bytes), s.length < f → s.length < g →
      recvServerIdentAux mode f s = recvServerIdentAux mode g s := by
  intro f
  induction f with
  | zero => intro g s h; omega
  | succ f ih =>
    intro g s hf hg
    match g, hg with
    | g + 1, hg =>
      simp only [recvServerIdentAux]
      split
      · rfl
      · split
        · rfl
        · rename_i l rest hs
          rw [splitLine_eq] at hs
          split at hs
          · rename_i hlt
            cases hs
            rw [ih g _ (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)]
          · cases hs


theorem recvServerIdent_ssh (mode : IdentMode) (s : Bytes) (h : startsWithSSH s = true) :
    recvServerIdent mode s = match readIdentLine clientAccepts mode s with
      | .ok (i, r) => .ok ([], i, r)
      | .error e => .error e := by
  have hl : recvServerIdent mode s = match takeIdentLine mode s with
      | .error e => .error e
      | .ok (body, rest') => match parseIdentBody clientAccepts body with
        | .ok i => .ok ([], i, rest')
        | .error e => .error e := by
    rw [recvServerIdent, recvServerIdentAux]
    simp only [h, ↓reduceIte]
    rfl
  rw [hl, readIdentLine]
  rcases ht : takeIdentLine mode s with e | ⟨body, rest⟩
  · rfl
  · have hb := takeIdentLine_ssh mode s body rest h ht
    simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases parseIdentBody clientAccepts body with e | i <;> rfl

theorem recvServerIdent_other (mode : IdentMode) (s : Bytes) (h : startsWithSSH s = false) :
    recvServerIdent mode s = match splitLine s with
      | none => .error .incomplete
      | some (l, rest) => match recvServerIdent mode rest with
        | .ok (ls, i, r) => .ok (dropCR l :: ls, i, r)
        | .error e => .error e := by
  have hl : recvServerIdent mode s = match splitLine s with
      | none => .error .incomplete
      | some (l, rest) => match recvServerIdentAux mode s.length rest with
        | .ok (ls, i, r) => .ok (dropCR l :: ls, i, r)
        | .error e => .error e := by
    rw [recvServerIdent, recvServerIdentAux]
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hl]
  rcases hs : splitLine s with _ | ⟨l, rest⟩
  · rfl
  · have hs' := hs
    rw [splitLine_eq] at hs'
    split at hs'
    · rename_i hlt
      cases hs'
      simp only
      rw [recvServerIdentAux_fuel mode s.length
        ((s.drop (runBefore 10 s + 1)).length + 1) _ (by simp only [List.length_drop]; omega)
        (by omega)]
      rfl
    · cases hs'

/-- The other lines a client has read, from bytes made of whole lines:
each without its LF and its CR before LF. -/
def preambleLines (s : Bytes) : List Bytes := ((splitOnByte 10 s).dropLast).map dropCR

theorem splitOnByte_ne_nil (sep : UInt8) (s : Bytes) : splitOnByte sep s ≠ [] := by
  cases s with
  | nil => simp [splitOnByte]
  | cons b r =>
    simp only [splitOnByte]
    split
    · simp
    · split <;> simp

theorem preambleLines_nil : preambleLines [] = [] := rfl

/-- A piece without the separator, the separator, then more. -/
theorem splitOnByte_sep (sep : UInt8) (l r : Bytes) (hl : runBefore sep l = l.length) :
    splitOnByte sep (l ++ sep :: r) = l :: splitOnByte sep r := by
  induction l with
  | nil => simp [splitOnByte]
  | cons b l ih =>
    rw [runBefore_cons] at hl
    by_cases hb : b = sep
    · simp [hb] at hl
    · simp only [hb, ↓reduceIte, List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.cons_append, splitOnByte, hb, ↓reduceIte, ih hl]

theorem preambleLines_line (l r : Bytes) (hl : runBefore 10 l = l.length) :
    preambleLines (l ++ 10 :: r) = dropCR l :: preambleLines r := by
  unfold preambleLines
  rw [splitOnByte_sep 10 l r hl]
  obtain ⟨x, xs, hx⟩ : ∃ x xs, splitOnByte 10 r = x :: xs := by
    cases h : splitOnByte 10 r with
    | nil => exact absurd h (splitOnByte_ne_nil 10 r)
    | cons x xs => exact ⟨x, xs, rfl⟩
  rw [hx]
  simp

/-! ## The quick reading of a well-formed line -/

/-- The bytes the comments add to a body: nothing, or a space and the
comments. -/
def tailBytes : Option Bytes → Bytes
  | none => []
  | some c => 32 :: c

/-- A version character is none of the bytes that end or split a line. -/
structure VersionCharNe (b : UInt8) : Prop where
  ne_nul : b ≠ 0
  ne_lf : b ≠ 10
  ne_cr : b ≠ 13
  ne_sp : b ≠ 32
  ne_dash : b ≠ 45

theorem versionChar_ne (b : UInt8) (h : versionChar b = true) : VersionCharNe b := by
  have h1 : b ≠ 0 ∧ b ≠ 10 ∧ b ≠ 13 := by revert b h; decide
  have h2 : b ≠ 32 ∧ b ≠ 45 := by revert b h; decide
  exact {
    ne_nul := h1.1
    ne_lf := h1.2.1
    ne_cr := h1.2.2
    ne_sp := h2.1
    ne_dash := h2.2
  }

theorem takeWhile_all (p : UInt8 → Bool) (l r : Bytes) (h : ∀ b ∈ l, p b = true) :
    (l ++ r).takeWhile p = l ++ r.takeWhile p := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb := h b (by simp)
    simp only [List.cons_append, List.takeWhile_cons, hb, ↓reduceIte]
    rw [ih (fun x hx => h x (by simp [hx]))]

/-- A body "SSH-2.0-" then a softwareversion of version characters, then
nothing or a space and comments without a null character, reads as that
identification for any side that accepts "2.0". -/
theorem parseIdentBody_quick (accepted : List Bytes) (h2 : accepted.contains (nm "2.0") = true)
    (sw : Bytes) (tail : Option Bytes) (hsw : sw.all versionChar = true)
    (hc : ∀ c, tail = some c → c.contains 0 = false) :
    parseIdentBody accepted (nm "SSH-2.0-" ++ sw ++ tailBytes tail) = .ok ⟨nm "2.0", sw, tail⟩ := by
  have hv : ∀ b ∈ sw, versionChar b = true := by simpa [List.all_eq_true] using hsw
  have hsw0 : sw.contains 0 = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨b, hb, he⟩ := List.contains_iff_exists_mem_beq.mp h
    have hb0 : b = 0 := (beq_iff_eq.mp he).symm
    exact (versionChar_ne b (hv b hb)).ne_nul hb0
  have htl : (tailBytes tail).contains 0 = false := by
    cases tail with
    | none => rfl
    | some c =>
      simp only [tailBytes, List.contains_cons, hc c rfl, Bool.or_false]
      decide
  have hnul : (nm "SSH-2.0-" ++ sw ++ tailBytes tail).contains 0 = false := by
    simp only [List.contains_append, hsw0, htl, Bool.or_false]
    decide
  have hd : (nm "SSH-2.0-" ++ sw ++ tailBytes tail).drop 4 =
      [50, 46, 48] ++ 45 :: (sw ++ tailBytes tail) := by
    have hn : nm "SSH-2.0-" = [83, 83, 72, 45, 50, 46, 48, 45] := by decide
    rw [hn]
    rfl
  unfold parseIdentBody
  rw [hnul, hd]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [splitOnByte_sep 45 [50, 46, 48] _ (by decide)]
  obtain ⟨y, ys, hy⟩ : ∃ y ys, splitOnByte 45 (sw ++ tailBytes tail) = y :: ys := by
    cases h : splitOnByte 45 (sw ++ tailBytes tail) with
    | nil => exact absurd h (splitOnByte_ne_nil _ _)
    | cons y ys => exact ⟨y, ys, rfl⟩
  rw [hy]
  have hdrop : ([50, 46, 48] ++ 45 :: (sw ++ tailBytes tail)).drop ([50, 46, 48].length + 1) =
      sw ++ tailBytes tail := by simp
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero]
  have htw : (sw ++ tailBytes tail).takeWhile (· != 32) = sw := by
    rw [takeWhile_all _ sw _ (fun b hb => by simpa using (versionChar_ne b (hv b hb)).ne_sp)]
    cases tail <;> simp [tailBytes]
  rw [htw]
  have hrest : (sw ++ tailBytes tail).drop sw.length = tailBytes tail := by simp
  rw [hrest]
  have hproto : ([50, 46, 48] : Bytes).all versionChar = true := by decide
  have h20 : nm "2.0" = [50, 46, 48] := by decide
  have hacc : accepted.contains [50, 46, 48] = true := by rw [← h20]; exact h2
  simp only [hproto, hsw, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hacc, h20]
  cases tail <;> rfl

theorem serverAccepts_two : serverAccepts.contains (nm "2.0") = true := by decide

theorem clientAccepts_two : clientAccepts.contains (nm "2.0") = true := by decide

/-! ## Writing a line -/

/-- The line of an identification with protoversion "2.0". -/
theorem identLine_two (sw : Bytes) (c : Option Bytes) :
    identLine ⟨nm "2.0", sw, c⟩ = nm "SSH-2.0-" ++ sw ++
      (match c with | none => [] | some t => 32 :: t) ++ [13, 10] := by
  unfold identLine identBody
  cases c <;> simp [nm]

theorem identLine_length (i : Ident) :
    (identLine i).length = 7 + i.proto.length + i.software.length +
      (match i.comments with | none => 0 | some t => t.length + 1) := by
  unfold identLine identBody
  cases i.comments <;> simp [nm] <;> omega

/-- A run reaches the end exactly when every element passes. -/
theorem takeWhile_length_iff {α : Type} (p : α → Bool) (l : List α) :
    (l.takeWhile p).length = l.length ↔ l.all p = true := by
  induction l with
  | nil => simp
  | cons b r ih =>
    by_cases hb : p b = true
    · simp [hb, ih]
    · have hf : p b = false := by simpa using hb
      simp [hf]

/-- Writing one element right after a written prefix extends the prefix. -/
theorem set_after {α : Type} (p l : List α) (x : α) (h : p.length < l.length) :
    (p ++ l.drop p.length).set p.length x = (p ++ [x]) ++ l.drop (p ++ [x]).length := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self,
    List.drop_eq_getElem_cons h, List.set_cons_zero]
  simp

/-- Writing a block right after a written prefix extends the prefix. -/
theorem setSlice_after {α : Type} (p s l : List α) (h : p.length + s.length ≤ l.length) :
    (p ++ l.drop p.length).setSlice! p.length s = (p ++ s) ++ l.drop (p ++ s).length := by
  have hm : min s.length ((p ++ l.drop p.length).length - p.length) = s.length := by
    simp only [List.length_append, List.length_drop]; omega
  unfold List.setSlice!
  simp only [hm]
  rw [List.take_left' rfl, List.take_length, List.drop_append, List.drop_drop, List.length_append]
  rw [List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

/-! ## Runs and lines -/

theorem runBefore_take_self (sep : UInt8) (s : Bytes) :
    runBefore sep (s.take (runBefore sep s)) = runBefore sep s := by
  induction s with
  | nil => rfl
  | cons b r ih =>
    rw [runBefore_cons]
    by_cases hb : b = sep
    · simp [hb]
    · simp only [hb, ↓reduceIte, List.take_succ_cons, runBefore_cons, ih]

/-- Bytes with `sep` in them: the run before it, `sep`, and the rest. -/
theorem runBefore_cut (sep : UInt8) (s : Bytes) (h : runBefore sep s < s.length) :
    s = s.take (runBefore sep s) ++ sep :: s.drop (runBefore sep s + 1) := by
  induction s with
  | nil => simp at h
  | cons b r ih =>
    rw [runBefore_cons] at h ⊢
    by_cases hb : b = sep
    · simp [hb]
    · simp only [hb, ↓reduceIte, List.length_cons, Nat.add_lt_add_iff_right] at h ⊢
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg _ (ih h)

/-- Nothing is read from no bytes. -/
theorem recvServerIdent_nil (mode : IdentMode) : recvServerIdent mode [] = .error .incomplete := by
  rw [recvServerIdent_other mode [] (by decide)]
  rfl

end SshIdentFacts

