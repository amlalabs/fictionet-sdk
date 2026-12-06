import FictionetLayerTcp
import ReceiveBufferProofs

/-! # `Conn::arrive_text`, the one place proofs read it

`arrive_text` runs the seventh and eighth checks of RFC 9293 §3.10.7.4 on an
acceptable segment. A row takes text only in ESTABLISHED, FIN-WAIT-1 and
FIN-WAIT-2 (`takesText`). The segment's text starts at its sequence number
lifted to 64 bits, one past it for a SYN. In order:

1. URG (`ArriveTextUrgent`): a row that takes text and has no FIN yet notes
   the urgent pointer (`note_urgent`).
2. The text (`ArriveTextText`): text in an open window is taken
   (`take_text`, which answers whether all of it was); with no text, the
   segment is whole when it sits at RCV.NXT, and a FIN beyond RCV.NXT owes
   an ACK.
3. The FIN (`ArriveTextFin`): after whole text, `arrive_fin` when RCV.NXT is
   below the edge or the FIN is already taken, else an ACK is owed; after
   text not taken whole, the FIN is held at its place (`hold_fin`).
4. The limit (`ArriveTextLimit`): a row whose RCV.NXT reached `seq.LIMIT` is
   reset (`reset`).

`arrive_text_effect` states a run as `ArriveTextRun`. It is the only proof
that unfolds `arrive.Conn.arrive_text`. A proof that has a run reads it with
`cases (arrive_text_effect …).mp run`; a proof that needs one builds it with
`(arrive_text_effect …).mpr (.run …)`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether a row in `state` takes text: ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2. -/
def takesText : conn.State → Bool
  | .Established | .FinWait1 | .FinWait2 => true
  | _ => false

/-- The URG step: a row that takes text and has no FIN yet notes the urgent
pointer of a segment with URG, from RCV.NXT; any other row is kept. -/
inductive ArriveTextUrgent (row : conn.Conn B E) (seg : arrive.Seg) : conn.Conn B E → Prop
  /-- URG on a row that takes text and has no FIN: `note_urgent`. -/
  | noted {row1 : conn.Conn B E}
      (readUrg : arrive.has seg.flags arrive.URG = ok true)
      (takes : takesText row.incarnation.state = true)
      (noFin : row.incarnation.recv.fin = false)
      (note : arrive.Conn.note_urgent iR iM eR eM row seg row.incarnation.recv.next = ok row1) :
      ArriveTextUrgent row seg row1
  /-- No URG, a row that takes no text, or a FIN already taken: kept. -/
  | kept {urg : Bool}
      (readUrg : arrive.has seg.flags arrive.URG = ok urg)
      (skip : urg = false ∨ takesText row.incarnation.state = false ∨ row.incarnation.recv.fin = true) :
      ArriveTextUrgent row seg row

/-- The text step on the row `row1` for a segment whose text starts at
`textPos`, on a row that takes text when `takes`: the row after it and
whether the segment was taken whole. -/
inductive ArriveTextText (row1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (textPos : U64) (takes : Bool) : conn.Conn B E → Bool → Prop
  /-- Text in an open window: `take_text`. -/
  | taken {window : U64} {whole : Bool} {row2 : conn.Conn B E}
      (takes_ : takes = true) (text : 0#usize < seg.text)
      (readWindow : conn.Conn.receive_window iR iM eR eM row1 = ok window)
      (open_ : 0#u64 < window)
      (take : arrive.Conn.take_text iR iM eR eM row1 seg bytes textPos = ok (whole, row2)) :
      ArriveTextText row1 seg bytes textPos takes row2 whole
  /-- Text in a shut window: nothing taken, not whole. -/
  | shut {window : U64}
      (takes_ : takes = true) (text : 0#usize < seg.text)
      (readWindow : conn.Conn.receive_window iR iM eR eM row1 = ok window)
      (shut : window = 0#u64) :
      ArriveTextText row1 seg bytes textPos takes row1 false
  /-- No text, at RCV.NXT: whole. -/
  | atNext (takes_ : takes = true) (empty : seg.text = 0#usize)
      (atNext : textPos = row1.incarnation.recv.next) :
      ArriveTextText row1 seg bytes textPos takes row1 true
  /-- No text, away from RCV.NXT: not whole; a FIN beyond RCV.NXT owes an ACK. -/
  | away {fin : Bool} (takes_ : takes = true) (empty : seg.text = 0#usize)
      (away : textPos ≠ row1.incarnation.recv.next)
      (readFin : arrive.has seg.flags arrive.FIN = ok fin) :
      ArriveTextText row1 seg bytes textPos takes
        { row1 with incarnation := { row1.incarnation with
            ack_owed := if fin && decide (textPos > row1.incarnation.recv.next) then true
              else row1.incarnation.ack_owed } }
        false
  /-- A row that takes no text: kept, and the segment counts as whole. -/
  | ignored (takes_ : takes = false) : ArriveTextText row1 seg bytes textPos takes row1 true

/-- The FIN step on the row `row2`, after text that was taken whole when
`whole`. -/
inductive ArriveTextFin (row2 : conn.Conn B E) (seg : arrive.Seg) (textPos : U64)
    (takes whole : Bool) : conn.Conn B E → Prop
  /-- A FIN after whole text, with RCV.NXT below the edge or the FIN taken: `arrive_fin`. -/
  | arrived {row3 : conn.Conn B E}
      (readFin : arrive.has seg.flags arrive.FIN = ok true) (whole_ : whole = true)
      (pending : row2.incarnation.recv.fin = true ∨
        row2.incarnation.recv.next < row2.incarnation.recv.edge)
      (arrive : arrive.Conn.arrive_fin iR iM eR eM row2 = ok row3) :
      ArriveTextFin row2 seg textPos takes whole row3
  /-- A FIN after whole text, at the edge with no FIN taken: an ACK is owed. -/
  | acked
      (readFin : arrive.has seg.flags arrive.FIN = ok true) (whole_ : whole = true)
      (noFin : row2.incarnation.recv.fin = false)
      (atEdge : row2.incarnation.recv.edge ≤ row2.incarnation.recv.next) :
      ArriveTextFin row2 seg textPos takes whole
        { row2 with incarnation := { row2.incarnation with ack_owed := true } }
  /-- A FIN after text not taken whole, on a row that takes text: held at its place. -/
  | held {finAt : U64} {row3 : conn.Conn B E}
      (readFin : arrive.has seg.flags arrive.FIN = ok true) (part : whole = false)
      (takes_ : takes = true)
      (finAt_ : textPos + UScalar.cast .U64 seg.text = ok finAt)
      (hold : arrive.Conn.hold_fin iR iM eR eM row2 finAt = ok row3) :
      ArriveTextFin row2 seg textPos takes whole row3
  /-- No FIN, or a FIN on a row that takes no text after text not taken whole: kept. -/
  | kept {fin : Bool}
      (readFin : arrive.has seg.flags arrive.FIN = ok fin)
      (skip : fin = false ∨ (whole = false ∧ takes = false)) :
      ArriveTextFin row2 seg textPos takes whole row2

/-- The limit check on the row `row3`: reset when RCV.NXT reached `seq.LIMIT`. -/
inductive ArriveTextLimit (row3 : conn.Conn B E) : conn.Conn B E → Prop
  /-- RCV.NXT at or past the limit: `reset`. -/
  | reset {row4 : conn.Conn B E} (past : seq.LIMIT ≤ row3.incarnation.recv.next)
      (reset : arrive.Conn.reset iR iM eR eM row3 = ok row4) :
      ArriveTextLimit row3 row4
  /-- RCV.NXT below the limit: kept. -/
  | below (below : row3.incarnation.recv.next < seq.LIMIT) : ArriveTextLimit row3 row3

/-- A run of `arrive_text` on `row`: the text's place (`liftSeq`, one past
for a SYN), then the URG, text, FIN and limit steps. -/
inductive ArriveTextRun (row : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) :
    conn.Conn B E → Prop
  | run {position textPos : U64} {syn whole : Bool} {row1 row2 row3 row' : conn.Conn B E}
      (liftSeq : seq.lift_seq row.incarnation.recv.next seg.seq = ok position)
      (readSyn : arrive.has seg.flags arrive.SYN = ok syn)
      (textAt : position + core.convert.num.FromU64Bool.from syn = ok textPos)
      (urgent : ArriveTextUrgent iR iM eR eM row seg row1)
      (text : ArriveTextText iR iM eR eM row1 seg bytes textPos (takesText row.incarnation.state)
        row2 whole)
      (fin : ArriveTextFin iR iM eR eM row2 seg textPos (takesText row.incarnation.state) whole row3)
      (limit : ArriveTextLimit iR iM eR eM row3 row') :
      ArriveTextRun row seg bytes row'

private theorem state_eta (row : conn.Conn B E) :
    ({ row with incarnation := { row.incarnation with state := row.incarnation.state } } :
      conn.Conn B E) = row := rfl

private theorem ack_owed_eta (row : conn.Conn B E) :
    ({ row with incarnation := { row.incarnation with ack_owed := row.incarnation.ack_owed } } :
      conn.Conn B E) = row := rfl

/-- Up to its limit check, `arrive_text` is its first steps: with the steps
before it reaching `row3`, it answers as the check on `row3` does. This is an
equation over the whole `Result`, so a failing `reset` is in it too. -/
theorem arrive_text_limit_eq {row row2 row3 row1 : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {position textPos : U64} {syn whole : Bool}
    (liftSeq : seq.lift_seq row.incarnation.recv.next seg.seq = ok position)
    (readSyn : arrive.has seg.flags arrive.SYN = ok syn)
    (textAt : position + core.convert.num.FromU64Bool.from syn = ok textPos)
    (urgent : ArriveTextUrgent iR iM eR eM row seg row1)
    (text : ArriveTextText iR iM eR eM row1 seg bytes textPos (takesText row.incarnation.state)
      row2 whole)
    (finStep : ArriveTextFin iR iM eR eM row2 seg textPos (takesText row.incarnation.state) whole
      row3) :
    arrive.Conn.arrive_text iR iM eR eM row seg bytes =
      if row3.incarnation.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM row3
      else ok row3 := by
  unfold arrive.Conn.arrive_text
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (row.incarnation.state, takesText row.incarnation.state))).trans ?_
  · cases row.incarnation.state <;> rfl
  rw [bind_ok]
  simp only [uncurry_apply_pair, state_eta]
  rw [liftSeq, bind_ok, readSyn, bind_ok]
  simp only [lift, bind_ok]
  rw [textAt, bind_ok]
  -- The URG step.
  obtain ⟨urg, readUrg⟩ : ∃ urg, arrive.has seg.flags arrive.URG = ok urg := by
    cases urgent with
    | noted readUrg => exact ⟨_, readUrg⟩
    | kept readUrg => exact ⟨_, readUrg⟩
  rw [readUrg, bind_ok]
  refine (congrArg (fun result => Std.bind result _) (?_ : _ = ok row1)).trans ?_
  · cases urgent with
    | noted readUrg' takes noFin note =>
      obtain rfl := Result.ok_injective (readUrg.symm.trans readUrg')
      split
      · exact note
      · rename_i off
        exfalso
        simp [takes, noFin] at off
    | kept readUrg' skip =>
      obtain rfl := Result.ok_injective (readUrg.symm.trans readUrg')
      split
      · rename_i on
        exfalso
        rcases skip with e | e | e <;> simp [e] at on
      · rfl
  rw [bind_ok]
  -- The text step.
  refine (congrArg (fun result => Std.bind result _) (?_ : _ = ok (row2, whole))).trans ?_
  · cases text with
    | taken takes text readWindow open_ take =>
      split
      · rw [readWindow, bind_ok]
        split
        · rw [take, bind_ok]
          rfl
        · rename_i shut
          exact absurd open_ shut
      · rename_i off
        exfalso
        simp [takes, text] at off
    | shut takes text readWindow shut =>
      split
      · rw [readWindow, bind_ok]
        split
        · rename_i open_
          rw [shut] at open_
          exact absurd open_ (by decide)
        · rfl
      · rename_i off
        exfalso
        simp [takes, text] at off
    | atNext takes empty atNext =>
      have noText : ¬ (seg.text > 0#usize) := by rw [empty]; exact Nat.lt_irrefl _
      split
      · rename_i on
        exfalso
        simp [noText] at on
      · rw [bind_ok]
        rfl
    | @away fin takes empty away readFin =>
      have noText : ¬ (seg.text > 0#usize) := by rw [empty]; exact Nat.lt_irrefl _
      split
      · rename_i on
        exfalso
        simp [noText] at on
      · rw [readFin, bind_ok]
        by_cases ahead : (fin && decide (textPos > row1.incarnation.recv.next)) = true
        · simp only [ahead, ↓reduceIte, bind_ok, uncurry_apply_pair]
        · simp only [ahead, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
    | ignored notTakes =>
      simp only [notTakes, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok]
  simp only [uncurry_apply_pair]
  -- The FIN step.
  obtain ⟨fin, readFin⟩ : ∃ fin, arrive.has seg.flags arrive.FIN = ok fin := by
    cases finStep with
    | arrived readFin => exact ⟨_, readFin⟩
    | acked readFin => exact ⟨_, readFin⟩
    | held readFin => exact ⟨_, readFin⟩
    | kept readFin => exact ⟨_, readFin⟩
  rw [readFin, bind_ok]
  refine (congrArg (fun result => Std.bind result _) (?_ : _ = ok row3)).trans ?_
  · cases finStep with
    | arrived readFin' whole_ pending arrive =>
      obtain rfl := Result.ok_injective (readFin.symm.trans readFin')
      split
      · split
        · exact arrive
        · rename_i stay
          exfalso
          rcases pending with p | p <;> simp [p] at stay
      · rename_i off
        exfalso
        simp [whole_] at off
    | acked readFin' whole_ noFin atEdge =>
      obtain rfl := Result.ok_injective (readFin.symm.trans readFin')
      split
      · split
        · rename_i go
          exfalso
          simp only [noFin, Bool.false_or, decide_eq_true_eq] at go
          exact absurd atEdge (Nat.not_le_of_gt go)
        · rfl
      · rename_i off
        exfalso
        simp [whole_] at off
    | held readFin' part takes finAt hold =>
      obtain rfl := Result.ok_injective (readFin.symm.trans readFin')
      split
      · rename_i on
        exfalso
        simp [part] at on
      · split
        · rw [finAt, bind_ok]
          exact hold
        · rename_i off
          exfalso
          simp [takes] at off
    | kept readFin' skip =>
      obtain rfl := Result.ok_injective (readFin.symm.trans readFin')
      split
      · rename_i on
        exfalso
        rcases skip with e | ⟨e, _⟩ <;> simp [e] at on
      · split
        · rename_i on
          exfalso
          rcases skip with e | ⟨_, e⟩ <;> simp [e] at on
        · rfl
  rw [bind_ok]

/-- A `Run` is a run of `arrive_text`. -/
theorem arrive_text_of_run {row row' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (run : ArriveTextRun iR iM eR eM row seg bytes row') :
    arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok row' := by
  cases run with
  | @run _ _ _ _ _ _ row3 _ liftSeq readSyn textAt urgent text finStep limit =>
  rw [arrive_text_limit_eq iR iM eR eM liftSeq readSyn textAt urgent text finStep]
  cases limit with
  | reset past reset =>
    have reached : row3.incarnation.recv.next >= seq.LIMIT := past
    simp only [reached, ↓reduceIte]
    exact reset
  | below below =>
    have stay : ¬ (row'.incarnation.recv.next >= seq.LIMIT) := fun past =>
      absurd past (Nat.not_le_of_gt below)
    simp only [stay, ↓reduceIte]

/-- A run of `arrive_text` is a `Run`. -/
theorem arrive_text_to_run {row row' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok row') :
    ArriveTextRun iR iM eR eM row seg bytes row' := by
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨state, takes⟩, readState, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  have stateTakes : (state, takes) = (row.incarnation.state, takesText row.incarnation.state) := by
    cases hx : row.incarnation.state <;> simp only [hx] at readState ⊢ <;>
      exact (Result.ok_injective readState).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj stateTakes
  simp only [uncurry_apply_pair, state_eta] at h
  obtain ⟨position, liftSeq, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨syn, readSyn, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨textPos, textAt, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨urg, readUrg, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨row1, step1, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  have urgent : ArriveTextUrgent iR iM eR eM row seg row1 := by
    split at step1
    · rename_i go
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true] at go
      obtain ⟨⟨u, t⟩, f⟩ := go
      subst u
      exact .noted readUrg t f step1
    · rename_i stay
      rw [← Result.ok_injective step1]
      refine .kept readUrg ?_
      cases urg with
      | false => exact Or.inl rfl
      | true =>
        cases takes : takesText row.incarnation.state with
        | false => exact Or.inr (Or.inl rfl)
        | true =>
          right; right
          simpa [takes] using stay
  obtain ⟨⟨row2, whole⟩, step2, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have text : ArriveTextText iR iM eR eM row1 seg bytes textPos (takesText row.incarnation.state)
      row2 whole := by
    split at step2
    · rename_i go
      simp only [Bool.and_eq_true, decide_eq_true_eq] at go
      obtain ⟨takes_, text⟩ := go
      obtain ⟨window, readWindow, step2⟩ := ReceiveBufferProofs.bind_ok_inv step2
      split at step2
      · rename_i open_
        obtain ⟨⟨whole', row2'⟩, take, step2⟩ := ReceiveBufferProofs.bind_ok_inv step2
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at step2
        obtain ⟨rfl, rfl⟩ := step2
        exact .taken takes_ text readWindow open_ take
      · rename_i shut
        simp only [Result.ok.injEq, Prod.mk.injEq] at step2
        obtain ⟨rfl, rfl⟩ := step2
        exact .shut takes_ text readWindow (by scalar_tac)
    · rename_i notText
      split at step2
      · rename_i takes_
        have empty : seg.text = 0#usize := by
          simp only [takes_, Bool.true_and, decide_eq_true_eq] at notText
          scalar_tac
        obtain ⟨⟨b2, b3⟩, inner, step2⟩ := ReceiveBufferProofs.bind_ok_inv step2
        simp only [uncurry_apply_pair, Result.ok.injEq, Prod.mk.injEq] at step2
        obtain ⟨rfl, rfl⟩ := step2
        split at inner
        · rename_i atNext
          simp only [Result.ok.injEq, Prod.mk.injEq] at inner
          obtain ⟨rfl, rfl⟩ := inner
          rw [ack_owed_eta]
          exact .atNext takes_ empty atNext
        · rename_i away
          obtain ⟨fin, readFin, inner⟩ := ReceiveBufferProofs.bind_ok_inv inner
          obtain ⟨b5, owed, inner⟩ := ReceiveBufferProofs.bind_ok_inv inner
          simp only [Result.ok.injEq, Prod.mk.injEq] at inner
          obtain ⟨rfl, rfl⟩ := inner
          have value : b5 = if fin && decide (textPos > row1.incarnation.recv.next) then true
              else row1.incarnation.ack_owed := by
            split at owed <;> simp_all
          subst value
          exact .away takes_ empty away readFin
      · rename_i takes_
        simp only [Result.ok.injEq, Prod.mk.injEq] at step2
        obtain ⟨rfl, rfl⟩ := step2
        exact .ignored (by simpa using takes_)
  obtain ⟨fin, readFin, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨row3, step3, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  have finStep : ArriveTextFin iR iM eR eM row2 seg textPos (takesText row.incarnation.state)
      whole row3 := by
    split at step3
    · rename_i go
      simp only [Bool.and_eq_true] at go
      obtain ⟨rfl, whole_⟩ := go
      split at step3
      · rename_i pending
        simp only [Bool.or_eq_true, decide_eq_true_eq] at pending
        exact .arrived readFin whole_ pending step3
      · rename_i stay
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at stay
        rw [← Result.ok_injective step3]
        exact .acked readFin whole_ stay.1 (Nat.le_of_not_lt stay.2)
    · rename_i notWhole
      split at step3
      · rename_i go
        simp only [Bool.and_eq_true] at go
        obtain ⟨rfl, takes_⟩ := go
        obtain ⟨finAt, finAt_, hold⟩ := ReceiveBufferProofs.bind_ok_inv step3
        exact .held readFin (by simpa using notWhole) takes_ finAt_ hold
      · rename_i notTakes
        rw [← Result.ok_injective step3]
        refine .kept readFin ?_
        cases fin with
        | false => exact Or.inl rfl
        | true =>
          right
          simp only [Bool.true_and] at notWhole notTakes
          exact ⟨by simpa using notWhole, by simpa using notTakes⟩
  have limit : ArriveTextLimit iR iM eR eM row3 row' := by
    split at h
    · rename_i past
      exact .reset past h
    · rename_i below
      rw [← Result.ok_injective h]
      exact .below (Nat.lt_of_not_le below)
  exact .run liftSeq readSyn textAt urgent text finStep limit

/-- The effect lemma of `Conn::arrive_text`. -/
theorem arrive_text_effect (row : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (row' : conn.Conn B E) :
    arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok row' ↔
      ArriveTextRun iR iM eR eM row seg bytes row' :=
  ⟨arrive_text_to_run iR iM eR eM, arrive_text_of_run iR iM eR eM⟩

end TcpEffect
