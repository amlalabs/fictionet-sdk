import TcpProtoSpec

/-!
# Work of TCP option parsing (spec done check 5)

RFC 9293 section 3.1 frames options as kind, length and data in the option
area after the fixed header; the Data Offset field limits that area to 40
octets (`optionArea_length_le`). `parseOptionsW` is the strict
option decoder `parseOptions` with its work: one unit per option framed, the
length of the remaining area read at each framed option and at an end of
list, and the octets taken, dropped and decoded for the option data
(`decodeOption` reads its data once; `sackBlocks` visits eight octets per
block). `parseOptionsW_result` proves it computes exactly `parseOptions`,
errors included.

`parseOptionsW_work` bounds the work by `4 * (n + 1) * (n + 1)` for an area
of `n` octets, whatever the octets are: no option sequence (NOP runs,
maximal lengths, illegal lengths, SACK lists) costs more.
`decode_options_work` applies it to the decoder's own option area: one
segment's option parsing costs at most `4 * 41 * 41` units, whatever the
segment and the peer.
-/

namespace TcpProtoSpec.OptionWork

set_option autoImplicit false

/-- RFC 9293 section 3.1: the Data Offset field is four bits, so the header
    is at most 60 octets and the option area at most 40. -/
theorem optionArea_length_le (bs : Bytes) : (optionArea bs).length ≤ 40 := by
  unfold optionArea headerLen fixedHeaderLen byteAt
  rw [List.length_take]
  have : (bs.getD 12 0).toNat < 256 := UInt8.toNat_lt _
  omega

/-- `parseOptions` with its work. -/
def parseOptionsW : Bytes → Except DecodeError (List TcpOption) × Nat
  | [] => (.ok [], 1)
  | [k] =>
    (if k = kindEol then .ok [] else if k = kindNop then .ok []
      else .error (.illegalOptionLength k), 1)
  | k :: l :: body =>
    if k = kindEol then
      (if (l :: body).all (· == 0) then .ok [] else .error .nonZeroPadding, body.length + 2)
    else if k = kindNop then
      let r := parseOptionsW (l :: body)
      (r.1, r.2 + 1)
    else
      let len := l.toNat
      if len < 2 ∨ body.length < len - 2 then (.error (.illegalOptionLength k), body.length + 2)
      else if wrongLength k len then (.error (.illegalOptionLength k), body.length + 2)
      else
        let r := parseOptionsW (body.drop (len - 2))
        (match r.1 with
          | .ok os => .ok (decodeOption k (body.take (len - 2)) :: os)
          | .error e => .error e,
         r.2 + body.length + 3 * (len - 2) + 2)
termination_by bs => bs.length
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem parseOptionsW_result : ∀ (bs : Bytes), (parseOptionsW bs).1 = parseOptions bs
  | [] => by
    rw [parseOptionsW, parseOptions]
  | [k] => by
    rw [parseOptionsW, parseOptions]
  | k :: l :: body => by
    rw [parseOptionsW, parseOptions]
    split
    · rfl
    · split
      · exact parseOptionsW_result (l :: body)
      · dsimp only
        split
        · rfl
        · split
          · rfl
          · rw [parseOptionsW_result (body.drop (l.toNat - 2))]
            rfl
termination_by bs => bs.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Parsing an option area of `n` octets costs at most `4 * (n + 1) * (n + 1)`. -/
theorem parseOptionsW_work : ∀ (bs : Bytes),
    (parseOptionsW bs).2 ≤ 4 * (bs.length + 1) * (bs.length + 1)
  | [] => by
    rw [parseOptionsW]
    simp
  | [k] => by
    rw [parseOptionsW]
    simp
  | k :: l :: body => by
    rw [parseOptionsW]
    simp only [List.length_cons]
    split
    · try dsimp only
      nlinarith
    · split
      · have tail := parseOptionsW_work (l :: body)
        simp only [List.length_cons] at tail
        try dsimp only
        nlinarith [tail]
      · split
        · try dsimp only
          nlinarith
        · split
          · try dsimp only
            nlinarith
          · try dsimp only
            have tail := parseOptionsW_work (body.drop (l.toNat - 2))
            rw [List.length_drop] at tail
            have fits : l.toNat - 2 ≤ body.length := by omega
            have rest : body.length - (l.toNat - 2) ≤ body.length := Nat.sub_le _ _
            generalize (parseOptionsW (body.drop (l.toNat - 2))).2 = w at tail ⊢
            generalize body.length - (l.toNat - 2) = m at tail rest
            generalize l.toNat - 2 = a at fits ⊢
            generalize body.length = n at fits rest ⊢
            nlinarith [Nat.mul_le_mul rest rest]
termination_by bs => bs.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- One segment's option parsing, inside the decoder's option area of at
    most 40 octets, costs at most `4 * 41 * 41` units. -/
theorem decode_options_work (bs : Bytes) :
    (parseOptionsW (optionArea bs)).2 ≤ 4 * 41 * 41 := by
  have area := optionArea_length_le bs
  have work := parseOptionsW_work (optionArea bs)
  have bound : 4 * ((optionArea bs).length + 1) * ((optionArea bs).length + 1) ≤ 4 * 41 * 41 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  omega

#print axioms parseOptionsW_result
#print axioms parseOptionsW_work
#print axioms decode_options_work

end TcpProtoSpec.OptionWork
