import SshProtoSpec

/-! # The identification exchange: facts about the spec

Spec-only facts used by the proofs of `protocols/ssh/src/ident.rs`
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

end SshIdentFacts

