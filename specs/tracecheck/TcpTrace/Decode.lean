import TcpProtoSpec

namespace TcpTrace
open TcpProtoSpec

/-- The protocol's option parser with the option-area length as fuel.
Structural recursion lets the kernel reduce closed capture verdicts. -/
def parseOptionsFuel : Nat → Bytes → Except DecodeError (List TcpOption)
  | _, [] => .ok []
  | 0, k :: _ => .error (.illegalOptionLength k)
  | _ + 1, [k] =>
    if k = kindEol then .ok []
    else if k = kindNop then .ok []
    else .error (.illegalOptionLength k)
  | n + 1, k :: l :: body =>
    if k = kindEol then
      if (l :: body).all (· == 0) then .ok [] else .error .nonZeroPadding
    else if k = kindNop then parseOptionsFuel n (l :: body)
    else
      let len := l.toNat
      if len < 2 ∨ body.length < len - 2 then .error (.illegalOptionLength k)
      else if wrongLength k len then .error (.illegalOptionLength k)
      else
        match parseOptionsFuel n (body.drop (len - 2)) with
        | .ok os => .ok (decodeOption k (body.take (len - 2)) :: os)
        | .error e => .error e

theorem parseOptionsFuel_eq (fuel : Nat) (bs : Bytes) (enough : bs.length ≤ fuel) :
    parseOptionsFuel fuel bs = parseOptions bs := by
  induction fuel generalizing bs with
  | zero =>
    cases bs with
    | nil => simp [parseOptionsFuel, parseOptions]
    | cons k rest => simp at enough
  | succ n ih =>
    cases bs with
    | nil => simp [parseOptionsFuel, parseOptions]
    | cons k rest =>
      cases rest with
      | nil => simp [parseOptionsFuel, parseOptions]
      | cons l body =>
        have tailLength : (l :: body).length ≤ n := by simpa using enough
        have dropLength : (body.drop (l.toNat - 2)).length ≤ n := by
          simp only [List.length_cons, List.length_drop] at tailLength ⊢
          omega
        rw [parseOptionsFuel, parseOptions]
        dsimp only
        rw [ih _ tailLength, ih _ dropLength]
        generalize parseOptions (body.drop (l.toNat - 2)) = result
        cases result <;> rfl

def decodeFinite (net : Network) (bs : Bytes) : Except DecodeError Segment :=
  if bs.length < fixedHeaderLen then .error .tooShort
  else if maxSegmentLen net < bs.length then .error .tooLong
  else
    let h := parseHeader bs
    if h.dataOffset < 5 then .error .dataOffsetTooSmall
    else if bs.length < 4 * h.dataOffset then .error .dataOffsetBeyondSegment
    else if !checksumOk net bs then .error .badChecksum
    else
      let options := optionArea bs
      match parseOptionsFuel options.length options with
      | .error e => .error e
      | .ok os => .ok { header := h, options := os, data := payload bs }

theorem decodeFinite_eq (net : Network) (bs : Bytes) :
    decodeFinite net bs = decode net bs := by
  unfold decodeFinite decode
  dsimp only
  rw [parseOptionsFuel_eq _ _ (Nat.le_refl (optionArea bs).length)]
  generalize parseOptions (optionArea bs) = result
  cases result <;> rfl

end TcpTrace
