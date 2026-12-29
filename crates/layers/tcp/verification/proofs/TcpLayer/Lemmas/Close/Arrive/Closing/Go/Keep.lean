import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Action
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Lemmas.Arrive.Text.NoText

/-! # Phase 3 (close): the processed row of a CLOSING or LAST-ACK arrival past the ACK check

RFC 9293 §3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment." LAST-ACK STATE:
"The only thing that can arrive in this state is an acknowledgment of our
FIN." Seventh check (segment text), CLOSE-WAIT, CLOSING, LAST-ACK and
TIME-WAIT STATES: "This should not occur since a FIN has been received from
the remote side. Ignore the segment text." Eighth check (FIN), CLOSING and
LAST-ACK STATES: "Remain in the ... state."

The Rust runs the ESTABLISHED processing of the ACK (`arrive_ack_with`:
SND.UNA advance, window update, congestion and loss steps) on these rows; a
CLOSING row whose FIN the ACK covers enters TIME-WAIT there. The rest of the
`Go` tail (`heard`, `note_timestamp`, the ECN steps) runs as on ESTABLISHED,
and `arrive_text` takes no text: a FIN only owes an ACK (CLOSING, LAST-ACK)
or re-enters TIME-WAIT at the row's clock.

* `GoKeep`: what the `Go` tail keeps of the row: the state, the clock, the
  receiving side, the generation, the ends, the reports, the deferred bit and
  the negative advice owed. `heard_keep`, `note_timestamp_keep`,
  `arrive_text_fin_keep` (the text stage after the peer's FIN).
* `close_go_row`: on a CLOSE-WAIT, CLOSING or LAST-ACK row past the ACK check with an
  acceptable segment or one with the zero-window allowance, the row
  `arrive_open_general_with` leaves is CLOSE-WAIT, CLOSING, LAST-ACK or TIME-WAIT and
  keeps the clauses `ProcOut` reads of it.
* `aogw_go_tail_keep`: the `Go` tail of `arrive_open_general_with` for an
  acceptable segment or one with the zero-window allowance, the final row
  keeping what `GoKeep` lists (`TcpLayerTopDataGeneralGo.aogw_go_tail` gives
  the final row for an acceptable segment only).
* `zeroWindow_of_actionOk`: a segment outside the window that is processed
  has the zero-window allowance.
* `close_go_procOut`: the processed decision, with no out-of-order positions
  queued, meets `RecvOk` (`TcpLayerTopDataGeneralGoTextRecv.recvOk_go`), and
  `ProcOut` of the processed row holds given its `ProcRowOk`, through the reads of the receive and its reactions
  (`TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open`) and the host-step
  clauses (`TcpLayerTopDataGeneralGoAdvReact.procOut_of_adv`), the ESTABLISHED
  machinery stated for any open row.
* `closeGoStep_of_inputs`: `TcpLayerTopCloseArriveClosingGo.CloseGoStep` from
  `CloseGoInputs`, the items the Go machinery leaves named on ESTABLISHED too.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralOpenBranch

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoStep

open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

/-! ## What the `Go` tail keeps -/

section Keep

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The clauses of the row the `Go` tail keeps (the retransmission timer up to
re-entering TIME-WAIT). -/
structure GoKeep (x d : conn.Conn B E) : Prop where
  state : d.state = x.state
  now : d.now = x.now
  recv : d.recv = x.recv
  gen : d.generation = x.generation
  ends : d.ends = x.ends
  reports : d.reports = x.reports
  deferred : (d.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (x.cold_mask.val &&& conn.COLD_DEFERRED.val)
  advice : d.retrans.negative_advice_owed = x.retrans.negative_advice_owed
  /-- What the recovery record reads (`RowRecovery.of_tail`). -/
  keep : TcpLayerTopRowRecovery.TailKeep x d
  /-- The retransmission timer is kept, or the row is in TIME-WAIT with it off. -/
  timer : d.timers.retransmit = x.timers.retransmit ∨
    (d.state = .TimeWait ∧ d.timers.retransmit = seq.FAR)

theorem GoKeep.refl (x : conn.Conn B E) : GoKeep x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩

theorem GoKeep.trans {x y z : conn.Conn B E} (h1 : GoKeep x y) (h2 : GoKeep y z) : GoKeep x z :=
  ⟨h2.state.trans h1.state, h2.now.trans h1.now, h2.recv.trans h1.recv, h2.gen.trans h1.gen,
    h2.ends.trans h1.ends, h2.reports.trans h1.reports, h2.deferred.trans h1.deferred,
    h2.advice.trans h1.advice, h1.keep.trans h2.keep, by
      rcases h2.timer with e2 | ⟨t2, f2⟩
      · rcases h1.timer with e1 | ⟨t1, f1⟩
        · exact Or.inl (e2.trans e1)
        · exact Or.inr ⟨h2.state.trans t1, e2.trans f1⟩
      · exact Or.inr ⟨t2, f2⟩⟩

/-- The ECN echo step keeps the ECN timer hold. -/
theorem tailEcn_hold (c : conn.Conn B E) (sg : arrive.Seg) :
    (TcpLayerTopDataGeneralGo.tailEcn c sg).timer_hold = c.ecn.timer_hold ∧
      (TcpLayerTopDataGeneralGo.tailEcn c sg).hold_end = c.ecn.hold_end := by
  unfold TcpLayerTopDataGeneralGo.tailEcn
  split <;> exact ⟨rfl, rfl⟩

theorem heard_keep (x d : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM x now = ok d) : GoKeep x d := by
  obtain ⟨d', h', hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec iR iM eR eM x now
  rw [h] at h'
  obtain rfl := ok_inj h'
  cases hid : x.idle with
  | Off => rw [hoff hid]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩
  | On =>
    obtain ⟨tm, heq, hret, -⟩ := hon hid
    rw [heq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      Or.inl hret⟩

theorem note_timestamp_keep (x d : conn.Conn B E) (sg : arrive.Seg)
    (hlim : x.recv.next.val < seq.LIMIT.val)
    (h : arrive.Conn.note_timestamp iR iM eR eM x sg = ok d) : GoKeep x d := by
  obtain ⟨d', h', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec iR iM eR eM x sg hlim
  rw [h] at h'
  obtain rfl := ok_inj h'
  revert hform
  cases sg.stamps with
  | none => intro hform; rw [hform]; exact GoKeep.refl _
  | some q =>
    rcases q with ⟨v, e⟩
    rintro ⟨pos, -, hform⟩
    rw [hform]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩
    · exact GoKeep.refl _

/-- `arrive_text` on a CLOSE-WAIT, CLOSING, LAST-ACK or TIME-WAIT row after the
peer's FIN (RFC 9293 §3.10.7.4, seventh check: "Ignore the segment text"): no
text is taken, a FIN owes an ACK (and in TIME-WAIT re-enters it at the row's
clock), and the row keeps what `GoKeep` lists. -/
theorem arrive_text_fin_keep (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨
      c.state = .TimeWait)
    (hfin : c.recv.fin = true)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧ GoKeep c final := by
  have takes : TcpEffect.takesText c.incarnation.state = false := by
    rcases hst with same | same | same | same <;>
      (change c.incarnation.state = _ at same; rw [same]; rfl)
  have pending : ∃ next : conn.Conn B E,
      (∀ textPos : U64, TcpEffect.ArriveTextFin iR iM eR eM c seg textPos
        (TcpEffect.takesText c.incarnation.state) true next) ∧ GoKeep c next := by
    obtain ⟨c', hrun, hdup, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c bounded
    have hkeep : GoKeep c c' := by
      by_cases htw : c.incarnation.state = .TimeWait
      · obtain ⟨tm, hc', hret, -⟩ := (hdup hfin).1 htw
        rw [hc']
        exact ⟨htw.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          Or.inr ⟨rfl, hret⟩⟩
      · rw [(hdup hfin).2 htw]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl⟩
    by_cases fin : (seg.flags &&& arrive.FIN) != 0#u8
    · exact ⟨c', fun _ => .arrived (by rw [TcpLayerHas.has_eq, fin]) rfl (Or.inl hfin) hrun, hkeep⟩
    · exact ⟨c, fun _ => .kept (TcpLayerHas.has_eq _ _) (Or.inl (Bool.eq_false_iff.mpr fin)), GoKeep.refl _⟩
  obtain ⟨next, pendingRun, hkn⟩ := pending
  have hnr : ¬ (next.recv.next >= seq.LIMIT) := by
    rw [hkn.recv]; intro h
    have : seq.LIMIT.val ≤ c.recv.next.val := h
    omega
  exact ⟨next, TcpLayerArriveNoText.arrive_text_no_text iR iM eR eM c seg bytes takes bounded pendingRun
    (.below (Nat.lt_of_not_le hnr)), hkn⟩


/-- **`heard`, the Timestamps step and the ECN echo keep what `GoKeep` lists**
(the pre-text steps of the `Go` tail, as `aogw_go_tail_keep` and
`open_tail_frame` give them). -/
theorem pre_text_keep {c2 c3 c4 c5 : conn.Conn B E} {sg : arrive.Seg} {isAcc ce : Bool}
    (hlim : c2.recv.next.val < seq.LIMIT.val)
    (hc3 : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4a : isAcc = true → c3.agreed.stamps = .On →
      arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4)
    (hc4b : (isAcc = true → c3.agreed.stamps = .Off) → c4 = c3)
    (hc5a : isAcc = true → ce = true → c4.agreed.ecn = .On →
      conn.Conn.refresh_cold_mask iR iM eR eM
        { c4 with incarnation.ecn :=
          { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } = ok c5)
    (hc5b : (isAcc = true → ce = true → c4.agreed.ecn = .Off) →
      c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) :
    GoKeep c2 c5 := by
  have k3 : GoKeep c2 c3 := heard_keep iR iM eR eM c2 c3 c2.now hc3
  have k4 : GoKeep c3 c4 := by
    by_cases hs : isAcc = true ∧ c3.agreed.stamps = .On
    · exact note_timestamp_keep iR iM eR eM c3 c4 sg
        (by rw [k3.recv]; exact hlim) (hc4a hs.1 hs.2)
    · have hoff : isAcc = true → c3.agreed.stamps = .Off := fun hA => by
        cases he : c3.agreed.stamps with
        | Off => rfl
        | On => exact absurd ⟨hA, he⟩ hs
      rw [hc4b hoff]; exact GoKeep.refl _
  have k5 : GoKeep c4 c5 := by
    by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm, hmask, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm
      obtain rfl := ok_inj hm
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hmask, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        (tailEcn_hold c4 sg).1, (tailEcn_hold c4 sg).2, rfl⟩, Or.inl rfl⟩
    · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := fun hA hc => by
        cases he : c4.agreed.ecn with
        | Off => rfl
        | On => exact absurd ⟨hA, hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        (tailEcn_hold c4 sg).1, (tailEcn_hold c4 sg).2, rfl⟩, Or.inl rfl⟩
  exact (k3.trans k4).trans k5

end Keep

#print axioms heard_keep
#print axioms note_timestamp_keep
#print axioms arrive_text_fin_keep
#print axioms pre_text_keep

/-! ## The `Go` tail on any segment past the first checks -/

section Tail

open TcpLayerTopDataGeneralGo (tailEcn)

/-- `TcpLayerTopDataGeneralGo.aogw_go_tail` for an acceptable segment or one
with the zero-window allowance (RFC 9293 §3.10.7.4, first check: "special
allowance should be made to accept valid ACKs"): the run's steps up to the
text stage, and, unless the text closed the row, no reply and a final row
that keeps what `GoKeep` lists of the text stage's row (an unacceptable
segment owes an ACK, `arrive.rs`: "if !is_acc ... ack_owed = true"; the end
raises `owes`). -/
theorem aogw_go_tail_keep {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c2 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ∃ L W isAcc c3 c4 c5 c6,
      arrive.segment_length sg = ok L ∧
      conn.Conn.receive_window iR iM eR eM c = ok W ∧
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc ∧
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (isAcc = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((isAcc = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (isAcc = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5) ∧
      ((isAcc = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := tailEcn c4 sg }) ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      (c6.state = .Closed → c'.state = .Closed) ∧
      (c6.state ≠ .Closed → reply = .None ∧ GoKeep c6 c') := by
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, live, closed⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail_shape_full iR iM eR eM c sg bytes sack sack_len ce reply
      c' c2 h hr hpass hsyn hya hgo
  refine ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6,
    fun hcl => ?_, fun hncl => ?_⟩
  · rw [(closed hcl).2]
    exact hcl
  · obtain ⟨hreply, shape, -⟩ := live hncl
    refine ⟨hreply, ?_⟩
    rw [shape]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      Or.inl rfl⟩

end Tail

#print axioms aogw_go_tail_keep

/-! ## The native run on a CLOSING or LAST-ACK row past the ACK check -/

section Row

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem bool_cases {b : Bool} {P : Prop} (h0 : b = false → P) (h1 : b = true → P) : P := by
  cases b
  · exact h0 rfl
  · exact h1 rfl

/-- On an open or SYN-RECEIVED row (its log in the synchronized or the
SYN-RECEIVED phase, not in TIME-WAIT), a segment outside the receive window
whose processing is right (`ActionOk` for `.process`) has the zero-window
allowance (RFC 9293 §3.10.7.4, first check: "If the RCV.WND is zero, no
segments will be acceptable, but special allowance should be made to accept
valid ACKs, URGs, and RSTs"). -/
theorem zeroWindow_of_actionOk {net : TcpProtoSpec.Network} (rb : Usize) (key : Std.Array U8 32#usize)
    {c : conn.Conn B E} {a : Agreed} {p : List Event}
    (hph : phase a p = .synchronized ∨ phase a p = .synReceived) (htw : timeWait a p = false)
    (t : Nat) (bts : Bytes) (arv : Arrival)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hact : ActionOk net (tcpLocalConfigOf rb deviceMtu key) a p (openRx c t bts arv .process ceHon q samp))
    (hv : rxVerd c arv.segment = .outsideWindow)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) :
    rxRcvWnd c = 0 ∧
      ((arv.segment.header.seq = rxRcvNxt c ∧
          (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
       (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)) := by
  have hin : rxInWin c arv.segment = false := by
    cases h0 : rxInWin c arv.segment
    · rfl
    · exfalso
      unfold rxVerd at hv
      simp only [h0, ↓reduceIte] at hv
      split at hv <;> cases hv
  rw [TcpLayerTopDataGeneralRxAction.actionOk_sync_iff rb key a p _ hph htw] at hact
  dsimp only [openRx, Rx.seg] at hact
  simp only [hv, hin] at hact
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by rw [hrst]; simp),
    ite_eq_right (by simp)] at hact
  split at hact
  · rename_i hP
    obtain ⟨hw, -, hseq, hru⟩ := hP
    refine ⟨hw, Or.inl ⟨hseq, Or.inr ?_⟩⟩
    rcases hru with h0 | h0
    · rw [hrst] at h0; cases h0
    · exact h0
  · rcases hact with h0 | h0 | ⟨hw, -, hseq, -⟩
    · unfold TcpLayerTopDataGeneralRxAction.oowReplyActionOf at h0; dsimp only at h0; split_ifs at h0
    · rw [hsyn] at h0; cases h0.1
    · refine ⟨hw, ?_⟩
      rcases hseq with h1 | ⟨-, h1⟩
      · exact Or.inl ⟨h1, Or.inl hack⟩
      · exact Or.inr ⟨h1, hack⟩

#print axioms zeroWindow_of_actionOk

end Row

end TcpLayerTopCloseArriveClosingGoStep
