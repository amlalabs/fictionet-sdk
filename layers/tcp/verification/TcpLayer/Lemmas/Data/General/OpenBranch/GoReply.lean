import TcpLayer.Effect.Arrive.NoteUrgent
import TcpLayer.Lemmas.Close.Arrive.PeerFin.GoRow.Walk
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Rx.Bridge

/-! # The reply to a processed segment, read against the log's decision

An arrival processed on an open row is answered after its text. `go_reply`
states, from the row `c` the segment arrived on, the two facts the log reads:
the time of the last paced reply afterwards (`goReplyStamp`), and the ACK owed
for a segment outside the window unless the pacing withheld it
(`goReplyPaced`, which is `openRx`'s `throttled`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge

set_option autoImplicit false

namespace TcpLayerGoReply

variable {B E : Type}

/-- The segment lies outside the window and carries neither text nor FIN. -/
def emptyOutside (c : conn.Conn B E) (s : Segment) : Bool :=
  !rxInWin c s && (s.data.isEmpty && !s.header.flags.fin)

/-- The pacing withholds the reply to `s`, processed on `c`. -/
def goReplyPaced (c : conn.Conn B E) (s : Segment) : Bool :=
  emptyOutside c s && TcpEffect.invalidAckWithinPace c

/-- The time of the last paced reply once `s` was processed on `c`. -/
def goReplyStamp (c : conn.Conn B E) (s : Segment) : U64 :=
  if emptyOutside c s && !TcpEffect.invalidAckWithinPace c then c.now
  else c.incarnation.recv_cold.invalid_ack_at

/-- A segment in the window is not paced. -/
theorem goReplyPaced_inside {c : conn.Conn B E} {s : Segment} (inside : rxInWin c s = true) :
    goReplyPaced c s = false := by
  simp [goReplyPaced, emptyOutside, inside]

/-- A segment in the window keeps the time of the last paced reply. -/
theorem goReplyStamp_inside {c : conn.Conn B E} {s : Segment} (inside : rxInWin c s = true) :
    goReplyStamp c s = c.incarnation.recv_cold.invalid_ack_at := by
  simp [goReplyStamp, emptyOutside, inside]

/-- The verdict of a segment PAWS keeps is the window test. -/
theorem rxVerd_outside {c : conn.Conn B E} {s : Segment} (paws : rxPawsRej c s = false) :
    (rxVerd c s == .outsideWindow) = !rxInWin c s := by
  unfold rxVerd
  rw [paws]
  cases rxInWin c s <;> rfl

/-- The decision `openRx` logs for a processed segment is `goReplyPaced`. -/
theorem rxReplyPaced_process {c : conn.Conn B E} {s : Segment} (paws : rxPawsRej c s = false) :
    rxReplyPaced c s .process = goReplyPaced c s := by
  unfold rxReplyPaced goReplyPaced emptyOutside
  rw [rxVerd_outside paws]
  simp [Bool.and_assoc]

theorem zeroWindowEmptyAck_openRx {c : conn.Conn B E} {t : Nat} {bts : Bytes} {arv : Arrival}
    {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    (paws : rxPawsRej c arv.segment = false) :
    zeroWindowEmptyAck (openRx c t bts arv .process ceHon q samp) = emptyOutside c arv.segment := by
  unfold zeroWindowEmptyAck emptyOutside
  show ((true && (rxVerd c arv.segment == .outsideWindow)) && arv.segment.data.isEmpty &&
    !arv.segment.header.flags.fin) = _
  rw [rxVerd_outside paws]
  simp [Bool.and_assoc]

theorem replyWithheld_openRx {c : conn.Conn B E} {t : Nat} {bts : Bytes} {arv : Arrival}
    {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    (paws : rxPawsRej c arv.segment = false) :
    (openRx c t bts arv .process ceHon q samp).replyWithheld = goReplyPaced c arv.segment := by
  unfold Rx.replyWithheld
  rw [zeroWindowEmptyAck_openRx paws]
  show (_ && rxReplyPaced c arv.segment .process) = _
  rw [rxReplyPaced_process paws]
  unfold goReplyPaced
  cases emptyOutside c arv.segment <;> rfl

/-- The length of a segment without SYN is zero exactly without text and FIN. -/
theorem segment_length_zero {sg : arrive.Seg} {s : Segment} {L : U64} (seg : SegRel sg s)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false) (length : arrive.segment_length sg = ok L) :
    decide (L.val = 0) = (s.data.isEmpty && !s.header.flags.fin) := by
  obtain ⟨L', length', value⟩ := Library.ok_of_spec
    (TcpLayerArrive.segment_length_spec sg (by have := seg.text_le; omega))
  obtain rfl := Library.ok_inj (length.symm.trans length')
  rw [noSyn, seg.text] at value
  rw [seg.flags, value]
  cases s.data <;> cases (Flags.ofNat sg.flags.val).fin <;> simp

variable (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A withheld reply leaves the row as the text left it. -/
theorem answer_withheld {acc : Bool} {length : U64} {row : conn.Conn B E}
    (paced : TcpLayerReplyPaced.replyPaced acc length row = true) :
    TcpEffect.answerOutside acc length row = row := by
  rw [TcpLayerReplyPaced.replyPaced_eq] at paced
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at paced
  obtain ⟨⟨rfl, zero⟩, within⟩ := paced
  obtain rfl : length = 0#u64 := UScalar.eq_of_val_eq zero
  unfold TcpEffect.answerOutside TcpEffect.pacedAnswer
  rw [TcpEffect.invalidAckPacedRow_zero_paced row within]
  cases row.incarnation.state <;> rfl

/-- What a withheld reply leaves of the receive side: the window, the count of
segments not acknowledged, the octets held and the agreement; only the urgent
pointer may move. -/
structure BareKept (row row' : conn.Conn B E) : Prop where
  ack_owed : row'.incarnation.ack_owed = row.incarnation.ack_owed
  recv : row'.incarnation.recv =
    { row.incarnation.recv with urgent := row'.incarnation.recv.urgent }
  ring : row'.recv_buffer = row.recv_buffer
  agreed : row'.incarnation.agreed = row.incarnation.agreed

theorem BareKept.trans {row1 row2 row3 : conn.Conn B E} (first : BareKept row1 row2)
    (second : BareKept row2 row3) : BareKept row1 row3 :=
  ⟨second.ack_owed.trans first.ack_owed, by
    have h := second.recv
    rw [first.recv] at h
    exact h,
    second.ring.trans first.ring, second.agreed.trans first.agreed⟩

private theorem note_urgent_ack_owed {row row' : conn.Conn B E} {seg : arrive.Seg} {base : U64}
    (h : arrive.Conn.note_urgent iR iM eR eM row seg base = ok row') :
    BareKept row row' ∧ row'.incarnation.state = row.incarnation.state := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := TcpEffect.note_urgent_writes _ _ _ _ h
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩

/-- A text stage that leaves the row neither CLOSED nor in LISTEN left RCV.NXT
below the limit: past it the stage ends in `reset`. -/
theorem text_below_limit {row row' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM row sg bytes = ok row')
    (live : row'.state ≠ .Closed) (notListen : row'.state ≠ .Listen) :
    row'.recv.next.val < seq.LIMIT.val := by
  cases (TcpEffect.arrive_text_effect iR iM eR eM row sg bytes row').mp h with
  | run _ _ _ _ _ _ limit =>
    cases limit with
    | reset _ reset =>
      have state := TcpLayerArrive.reset_state iR iM eR eM _ _ reset
      have ends (b : Bool) : (if b then conn.State.Listen else conn.State.Closed) = .Listen ∨
          (if b then conn.State.Listen else conn.State.Closed) = .Closed := by
        cases b
        · exact Or.inr rfl
        · exact Or.inl rfl
      rcases ends _ with closed | closed
      · exact absurd (state.trans closed) notListen
      · exact absurd (state.trans closed) live
    | below below => exact below

/-- The text stage of a segment without text and FIN owes no ACK of its own, and
takes nothing. -/
theorem bare_text_ack_owed {row row' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM row sg bytes = ok row')
    (empty : sg.text.val = 0) (noFin : (Flags.ofNat sg.flags.val).fin = false)
    (live : row'.incarnation.state ≠ .Closed)
    (notSynRcvd : row.incarnation.state ≠ .SynReceived) :
    BareKept row row' := by
  have finRead {fin : Bool} (read : arrive.has sg.flags arrive.FIN = ok fin) : fin = false :=
    (Library.ok_inj (read.symm.trans (TcpLayerArrive.has_fin sg.flags))).trans noFin
  cases (TcpEffect.arrive_text_effect iR iM eR eM row sg bytes row').mp h with
  | @run _ _ _ _ row1 row2 row3 _ _ _ _ urgent text finStep limit =>
    have first : BareKept row row1 ∧
        row1.incarnation.state ≠ .SynReceived := by
      cases urgent with
      | noted _ _ _ note =>
        refine ⟨(note_urgent_ack_owed iR iM eR eM note).1, ?_⟩
        rw [(note_urgent_ack_owed iR iM eR eM note).2]
        exact notSynRcvd
      | kept _ _ => exact ⟨⟨rfl, rfl, rfl, rfl⟩, notSynRcvd⟩
    have second : BareKept row1 row2 ∧
        row2.incarnation.state ≠ .SynReceived := by
      cases text with
      | taken _ some_ _ _ _ =>
        have : (0#usize).val < sg.text.val := some_
        exact absurd empty (Nat.ne_of_gt this)
      | shut _ _ _ _ => exact ⟨⟨rfl, rfl, rfl, rfl⟩, first.2⟩
      | atNext _ _ _ => exact ⟨⟨rfl, rfl, rfl, rfl⟩, first.2⟩
      | away _ _ _ readFin =>
        refine ⟨⟨?_, rfl, rfl, rfl⟩, first.2⟩
        rw [finRead readFin]
        rfl
      | ignored _ => exact ⟨⟨rfl, rfl, rfl, rfl⟩, first.2⟩
    have third : row3 = row2 := by
      cases finStep with
      | arrived readFin _ _ _ => cases finRead readFin
      | acked readFin _ _ _ => cases finRead readFin
      | held readFin _ _ _ _ => cases finRead readFin
      | kept _ _ => rfl
    subst third
    cases limit with
    | reset _ reset =>
      obtain ⟨_, _, _, _, _, closeRow, -, -, -, refresh, rfl⟩ :=
        TcpLayerReset.reset_closes iR iM eR eM
          ((TcpLayerReset.reset_effect iR iM eR eM _ _).mp reset) second.2
      obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
      exact absurd (TcpLayerTier1.close_row_fields iR iM eR eM _ _ closeRow).1 live
    | below _ => exact first.1.trans second.1

private theorem go_entered_kept {row1 row2 row3 row4 : conn.Conn B E} {sg : arrive.Seg}
    {ce acc cwr : Bool} (heard : alive.Conn.heard iR iM eR eM row1 row1.now = ok row2)
    (stamp : TcpEffect.GoStamp iR iM eR eM row2 sg acc row3)
    (mark : TcpEffect.GoMark iR iM eR eM row3 ce acc cwr row4) : BareKept row1 row4 := by
  have first : BareKept row1 row2 := by
    cases (TcpLayerHeard.heard_effect iR iM eR eM row1 row1.now row2).mp heard with
    | on _ arm =>
      rw [TcpEffect.arm_idle_eq] at arm
      obtain rfl := Library.ok_inj arm
      exact ⟨rfl, rfl, rfl, rfl⟩
    | off => exact ⟨rfl, rfl, rfl, rfl⟩
  have second : BareKept row2 row3 := by
    match stamp with
    | .noted (note := note) .. =>
      cases (TcpEffect.note_timestamp_effect iR iM eR eM row2 sg row3).mp note <;>
        exact ⟨rfl, rfl, rfl, rfl⟩
    | .kept .. => exact ⟨rfl, rfl, rfl, rfl⟩
  have third : BareKept row3 row4 := by
    match mark with
    | .marked (refresh := refresh) .. =>
      obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
      exact ⟨rfl, rfl, rfl, rfl⟩
    | .unmarked .. => exact ⟨rfl, rfl, rfl, rfl⟩
  exact first.trans (second.trans third)

/-- The end of a run whose ACK check answered `Go` from `c2`, on a row the text
did not close: the time of the last paced reply, the ACK owed outside the window
unless it is paced, and, when it is, the ACK owed as the ACK check left it. A SYN that goes past
the checks is in the window. -/
theorem go_reply {c c2 c' : conn.Conn B E} {sg : arrive.Seg} {s : Segment} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (passed : ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r →
      r.rejected c.incarnation.recv.next = false ∧ r.synEnds c = false)
    (noSyn : rxInWin c s = false → (Flags.ofNat sg.flags.val).syn = false)
    (ack : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (seg : SegRel sg s)
    (accepts : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = rxInWin c s)
    (stampKept : c2.incarnation.recv_cold.invalid_ack_at = c.incarnation.recv_cold.invalid_ack_at)
    (clockKept : c2.now = c.now) (bounded : c2.recv.next.val < seq.LIMIT.val)
    (synced : TcpLayerTopCloseArrivePeerFinGoRow.Synced c2.state = true)
    (live : c'.state ≠ .Closed) (notListen : c'.state ≠ .Listen) :
    c'.incarnation.recv_cold.invalid_ack_at = goReplyStamp c s ∧
      (rxInWin c s = false → goReplyPaced c s = false →
        c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
      (goReplyPaced c s = true → BareKept c2 c') := by
  obtain ⟨-, r, checks, tail⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_go_run_passed iR iM eR eM c
    sg bytes sack sack_len ce reply c' c2 run noRst passed ack go
  have inside := accepts r.length r.window r.acceptable checks.segmentLength checks.receiveWindow
    checks.acceptable
  have empty : (!r.acceptable && decide (r.length.val = 0)) = emptyOutside c s := by
    rw [inside]
    unfold emptyOutside
    cases inWindow : rxInWin c s
    · rw [segment_length_zero seg (noSyn inWindow) checks.segmentLength]
    · rfl
  match tail with
  | .run (row2 := row2) (row3 := row3) (row4 := row4) (entered := entered) (row5 := row5) (heard := heard)
      (stamp := stamp) (mark := mark) (syn := syn) (readSyn := readSyn) (synAck := synAck)
      (text := text) (owes := owes) .. =>
  obtain ⟨-, now4, -, -, state4, -⟩ :=
    TcpLayerTopDataGeneralOpenBranch.go_entered iR iM eR eM heard stamp mark synAck bounded
  have stamp4 : entered.incarnation.recv_cold.invalid_ack_at =
      c2.incarnation.recv_cold.invalid_ack_at := by
    have kept2 := (TcpEffect.heard_invalid_ack_at iR iM eR eM heard).1
    have kept3 : row3.incarnation.recv_cold.invalid_ack_at =
        row2.incarnation.recv_cold.invalid_ack_at := by
      match stamp with
      | .noted (note := note) .. =>
        exact (TcpEffect.note_timestamp_invalid_ack_at iR iM eR eM note).1
      | .kept .. => rfl
    have kept4 : row4.incarnation.recv_cold.invalid_ack_at =
        row3.incarnation.recv_cold.invalid_ack_at := by
      match mark with
      | .marked (refresh := refresh) .. =>
        obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
        rfl
      | .unmarked .. => rfl
    have kept5 : entered.incarnation.recv_cold.invalid_ack_at =
        row4.incarnation.recv_cold.invalid_ack_at := by
      match syn, synAck with
      | true, ⟨_, settle, refresh⟩ =>
        obtain ⟨_, _, -, -, rfl⟩ := (TcpEffect.syn_ack_ecn_effect iR iM eR eM _ _ _).mp settle
        obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refresh
        rfl
      | false, same =>
        obtain rfl : entered = row4 := same
        rfl
    exact kept5.trans (kept4.trans (kept3.trans kept2))
  have synced4 : TcpLayerTopCloseArrivePeerFinGoRow.Synced entered.state = true :=
    (congrArg _ state4).trans synced
  have stamp5 : row5.incarnation.recv_cold.invalid_ack_at =
      c.incarnation.recv_cold.invalid_ack_at :=
    (TcpEffect.arrive_text_invalid_ack_at iR iM eR eM (fun h => by
      rw [show entered.state = .SynReceived from h] at synced4; cases synced4) text).trans
      (stamp4.trans stampKept)
  obtain ⟨owed, at_, answered, -, stamped, raised, closedKept⟩ :=
    TcpLayerReplyPaced.answer_outside_shape r.acceptable r.length row5
  rw [answered] at owes
  rcases TcpLayerTopDataGeneralOpenBranch.go_owes_shape iR iM eR eM owes with
    ⟨closed, rfl⟩ | ⟨live5, u, -, rfl⟩
  · exact absurd closed live
  have live5 : row5.incarnation.state ≠ .Closed := live5
  have now5 : row5.now = c.now :=
    ((TcpLayerTopCloseArrivePeerFinGoRow.arrive_text_host iR iM eR eM text synced4
      (text_below_limit iR iM eR eM text live5 notListen)).1.clock.trans now4).trans clockKept
  have within : TcpEffect.invalidAckWithinPace row5 = TcpEffect.invalidAckWithinPace c := by
    unfold TcpEffect.invalidAckWithinPace
    rw [stamp5, show row5.now = c.now from now5]
  refine ⟨?_, fun outside unpaced => ?_, fun paced => ?_⟩
  · show at_ = _
    rw [stamped live5, TcpLayerReplyPaced.replyStamp_eq, empty, within, now5, stamp5]
    rfl
  · have owedNow : owed = true := raised (inside.trans outside) (by
      rw [TcpLayerReplyPaced.replyPaced_eq, empty, within]
      exact unpaced) live5
    subst owedNow
    refine ⟨rfl, ?_⟩
    show (_ || TcpEffect.moreOwed _ u) = true
    simp only [TcpEffect.moreOwed, Bool.true_or, Bool.or_true]
  · have outside : rxInWin c s = false := by
      cases inWindow : rxInWin c s
      · rfl
      · rw [goReplyPaced_inside inWindow] at paced; cases paced
    obtain rfl := TcpLayerTopDataGeneralOpenBranch.go_syn_ack_kept iR iM eR eM
      (readSyn.symm.trans (TcpLayerArrive.has_syn sg.flags)) (noSyn outside) synAck
    have withheld : TcpLayerReplyPaced.replyPaced r.acceptable r.length row5 = true := by
      rw [TcpLayerReplyPaced.replyPaced_eq, empty, within]
      exact paced
    rw [answer_withheld withheld] at answered
    have bare : (s.data.isEmpty && !s.header.flags.fin) = true := by
      simp only [goReplyPaced, emptyOutside, Bool.and_eq_true] at paced
      simpa using paced.1.2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at bare
    have textKept : BareKept _ row5 :=
      bare_text_ack_owed iR iM eR eM text (by rw [seg.text, bare.1]; rfl)
        (by rw [← seg.flags]; exact bare.2) live5 (fun h => by
          have closed := (congrArg TcpLayerTopCloseArrivePeerFinGoRow.Synced h).symm.trans synced4
          cases closed)
    have same : row5.incarnation.ack_owed = owed :=
      congrArg (fun x : conn.Conn B E => x.incarnation.ack_owed) answered
    exact (go_entered_kept iR iM eR eM heard stamp mark).trans
      (textKept.trans ⟨same.symm, rfl, rfl, rfl⟩)

/-- How a processed arrival outside the window leaves the row `c'`, from the text
stage's row `c6`: only the ACK owed, the time of the last paced reply and `owes`
differ. An unpaced reply owes an ACK; a paced one leaves the ACK owed and the
receive side as they were on `c`; `owes` is raised by an ACK owed, a FIN queued or sent, and unsent
octets. -/
structure AnsweredOutside (c : conn.Conn B E) (s : Segment) (c6 c' : conn.Conn B E) : Prop where
  row : c' = { c6 with
    incarnation.ack_owed := c'.incarnation.ack_owed
    incarnation.recv_cold.invalid_ack_at := goReplyStamp c s
    owes := c'.owes }
  kept : c6.incarnation.ack_owed = true → c'.incarnation.ack_owed = true
  raised : goReplyPaced c s = false → c'.incarnation.ack_owed = true
  withheld : goReplyPaced c s = true → BareKept c c'
  owes : c'.incarnation.ack_owed = true → c'.owes = true
  owes_kept : c6.owes = true → c'.owes = true
  fin_owes : c6.send.fin ≠ .None → c'.owes = true
  unsent_owes : c6.send.next.val - c6.send.una.val < c6.send_buffer.len.val → c'.owes = true

end TcpLayerGoReply
