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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.Proc.Text.ArriveTextNofinOpenBytesSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveFinTake

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)
open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (ok_of_spec)
/-! # Phase 3 (close): the take path of a FIN segment to `arrive_fin`

How a segment with <FIN> that `find_for` sends to an ESTABLISHED, FIN-WAIT-1
or FIN-WAIT-2 row reaches `Conn::arrive_fin`, read from the translated code:

* `take_general_established_spec`, `take_general_finWait1_spec`,
  `take_general_finWait2_spec`: `Tcp.take_general` past the decode
  (`segment.decode_received`), `seg_of`, `find_for` and the row's quiet tick
  writes back the row `arrive_row_with` leaves (`TakeOut`, as for the
  LAST-ACK row in `TcpLayerTopHandshakeTakeRow`).
* `arrive_row_with_fin_spec`: `arrive_row_with` on such a row runs
  `arrive_open_with` (`TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec`).
* `fin_not_predicted`, `arrive_open_fin`: a segment with <FIN> is never
  header-predicted, so `arrive_open` is `arrive_open_general_with` with no
  SACK blocks and no CE mark; `arrive_open_with` runs `arrive_open_general_with`
  either way (`arrive_open_with_fin`).
* `TcpLayerTopDataGeneralGo.aogw_go_tail` (existing) reads
  `arrive_open_general_with` after the ACK check answered `Go` down to
  `arrive_text`.
* `arrive_text_stages`: `arrive_text` on such a row, for a segment without
  SYN, is the URG step (`urgStep`), the text step (`textStage`), the FIN step
  (`finStep`) and the RCV.NXT limit check (`limitStep`).
* `arrive_text_bare_fin`: `arrive_text` on a FIN with no text and no SYN at
  RCV.NXT (any URG) runs `arrive_fin` on the row the URG step leaves when
  RCV.NXT is below the window's edge (else it only owes the ACK), then the
  RCV.NXT limit check.
* `arrive_text_fin_after_text`: with text, once `take_text` reports all of
  it taken (`whole`), `arrive_text` runs `arrive_fin` on the row `take_text`
  left, under the same room test.
* `finTail_fin`: with room and RCV.NXT plus one below the limit, that FIN
  tail is exactly `arrive_fin`'s row, which `TcpLayerTopCloseArriveFinStep`
  reads per state.
* `arrive_text_fin_board` (N1): for a FIN segment (any URG, no SYN) on a row
  that has not taken the peer's FIN and keeps none, what `arrive_text` leaves
  against the row the same segment without its FIN (`finFree`) leaves: the
  FIN taken in order (held runs cleared), whole at the receive edge (an ACK
  owed), or not in order (`fin_tail_cases`, `FinHeldBoard`: the FIN-free row;
  the FIN kept with the first held run reaching it cut at it and the later
  runs dropped; or, when that run starts at or past the FIN, it and the
  later runs dropped and no FIN kept, `TcpLayerTier1.hold_fin_exact`). The text
  step reads the FIN only for `fin_here`
  (`TcpLayerTopCloseArriveTextSpec.take_text_fin_split`).
-/

export TcpLayerTopCloseArriveTextSpec (TailFrame tailFrame_refl tailFrame_trans
  arrive_fin_tailFrame OpenTailState arrive_fin_open_state openTailState_of_same)

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem textFrame_tail {c x : conn.Conn B E} (h : TextFrame c x) : TailFrame c x := by
  have hf : x.recv.fin = c.recv.fin := by rw [h]
  have hs : x.state = c.state := by rw [h]
  have hk : x.keep_alive_at = c.keep_alive_at := by rw [h]
  have hu : x.user_timeout_at = c.user_timeout_at := by rw [h]
  have ht : x.tw_at_far = c.tw_at_far := by rw [h]
  unfold TcpLayerTopCloseArriveTextSpec.TailFrame
  rw [hf, hs, hk, hu, ht]
  exact h

/-- A row that is `c0` up to its ACK bit keeps `c0`'s `TailFrame`. -/
theorem tailFrame_ack {c c0 : conn.Conn B E} (h : TailFrame c c0) (a : Bool) :
    TailFrame c { c0 with incarnation.ack_owed := a } :=
  tailFrame_trans h rfl

/-- **An open row's text stage leaves a synchronized state**: from
ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2, `OpenTailState` never reaches SYN-SENT,
SYN-RECEIVED, LISTEN or CLOSED. -/
theorem openTailState_live {a b : conn.Conn B E} (h : OpenTailState a b)
    (ha : a.state = .Established ∨ a.state = .FinWait1 ∨ a.state = .FinWait2) :
    b.state ≠ .SynSent ∧ b.state ≠ .SynReceived ∧ b.state ≠ .Listen ∧ b.state ≠ .Closed := by
  have hb : b.state = .Established ∨ b.state = .FinWait1 ∨ b.state = .FinWait2 ∨
      b.state = .CloseWait ∨ b.state = .Closing ∨ b.state = .TimeWait := by
    rcases h with e | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e, -⟩ | ⟨-, e⟩
    · rw [e]
      rcases ha with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))
  rcases hb with e | e | e | e | e | e <;> rw [e] <;>
    exact ⟨conn.State.noConfusion, conn.State.noConfusion, conn.State.noConfusion,
      conn.State.noConfusion⟩

/-- **`arrive_fin` from ESTABLISHED, or FIN-WAIT-1 with our FIN not sent**
(RFC 9293 section 3.10.7.4, eighth check: CLOSE-WAIT or CLOSING; native
`arrive_fin`, arrive.rs, then `arm_idle` on an idle row): the
retransmission, delayed-ACK, TIME-WAIT and persist timers, the reports and the
idle setting stay; with idle off the timers and the keep-alive and
user-timeout deadlines stay; with idle on the deadlines are re-armed for the
new state (`keepAliveVal`, `userTimeoutVal`), the idle timer is their minimum
and the wake is settled. -/
theorem arrive_fin_open_keep {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨
      (x.state = .FinWait1 ∧ (x.send.fin = .None ∨ x.send.fin = .Queued)))
    (hfresh : x.recv.fin = false) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) :
    c6.timers.retransmit = x.timers.retransmit ∧ c6.timers.ack = x.timers.ack ∧
    c6.timers.time_wait = x.timers.time_wait ∧ c6.timers.persist = x.timers.persist ∧
    c6.reports = x.reports ∧ c6.idle = x.idle ∧ c6.tw_at_far = x.tw_at_far ∧
    ((x.idle = .Off ∧ c6.timers = x.timers ∧ c6.keep_alive_at = x.keep_alive_at ∧
        c6.user_timeout_at = x.user_timeout_at) ∨
      (x.idle = .On ∧
        c6.keep_alive_at = TcpLayerTopCloseArriveSpec.keepAliveVal c6 ∧
        c6.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal c6 ∧
        c6.timers.idle.val = min c6.keep_alive_at.val c6.user_timeout_at.val ∧
        c6.timers.wake.val = min c6.timers.retransmit.val
          (min c6.timers.ack.val (min c6.timers.time_wait.val
            (min c6.timers.persist.val c6.timers.idle.val))))) := by
  obtain ⟨c', run', -, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := ok_inj run'
  obtain ⟨_, _, _, _, _, est, wait1, -, -⟩ := first hfresh
  rcases hst with hE | ⟨hW, hunsent⟩
  · obtain ⟨off, on⟩ := est hE
    rcases idle_cases x.idle with idle | idle
    · rw [off idle]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨idle, rfl, rfl, rfl⟩⟩
    · obtain ⟨idl, w, e, hidl, hw⟩ := on idle
      rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨idle, rfl, rfl, hidl, hw⟩⟩
  · obtain ⟨off, on⟩ := (wait1 hW).1 hunsent
    rcases idle_cases x.idle with idle | idle
    · rw [off idle]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨idle, rfl, rfl, rfl⟩⟩
    · obtain ⟨idl, w, e, hidl, hw⟩ := on idle
      rw [e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨idle, rfl, rfl, hidl, hw⟩⟩

/-- `FinHeldBoard` changes neither the timers, the reports, the keep-alive and
user-timeout deadlines, the state, the idle setting nor the peer's FIN taken:
only the ACK bit, the held runs, the kept FIN and the cold mask. -/
theorem finHeldBoard_frame (lwE : PoolProofs.Lawful eR eM) {c0 c' : conn.Conn B E} {at_ edge : Nat}
    (h : FinHeldBoard iR iM eR eM lwE c0 c' at_ edge) :
    c'.timers = c0.timers ∧ c'.reports = c0.reports ∧ c'.keep_alive_at = c0.keep_alive_at ∧
      c'.user_timeout_at = c0.user_timeout_at ∧ c'.state = c0.state ∧ c'.idle = c0.idle ∧
      c'.recv.fin = c0.recv.fin ∧ c'.tw_at_far = c0.tw_at_far ∧ TailFrame c0 c' := by
  obtain ⟨ao, -, ⟨rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩⟩ := h <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The FIN tail, by case.** The FIN step on a row `Y` that is `c0` (the
row the same segment without FIN leaves, `hwT`/`hwF` saying where its text
ended) with any ACK bit, after text taken `whole` or not: (A) the FIN is in
order below the edge and taken by `arrive_fin` (held runs cleared); (B) it is
in order at the edge, so only an ACK is owed; (C) it is not in order and
offered to `hold_fin`: the row stays the FIN-free one, or keeps the FIN with
its run table cut after the run ending at it. -/
theorem fin_tail_cases (lwE : PoolProofs.Lawful eR eM) (c c0 Y : conn.Conn B E)
    (sg : arrive.Seg) (pos : U64) (whole : Bool)
    (hY : Y = { c0 with incarnation.ack_owed := Y.ack_owed })
    (hao : c0.ack_owed = true → Y.ack_owed = true)
    (hstate0 : c0.state = .Established ∨ c0.state = .FinWait1 ∨ c0.state = .FinWait2)
    (hfresh0 : c0.recv.fin = false) (hedge0 : c0.recv.edge = c.recv.edge)
    (hst0 : c0.state = c.state) (hle0 : c0.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val) (hnk0 : ¬ TcpLayerArrive.KeptFin c0)
    (hlen0 : c0.early.len.val ≤ (lwE.view c0.early.rows).length)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hfit : pos.val + sg.text.val < 2 ^ 64)
    (hwT : whole = true → c0.recv.next.val = pos.val + sg.text.val)
    (hwF : whole = false → pos.val + sg.text.val ≠ c0.recv.next.val ∨
      c0.recv.next.val = c.recv.edge.val) :
    ∃ c', (do
      let c3 ← finStep iR iM eR eM Y whole sg pos
      limitStep iR iM eR eM c3) = ok c' ∧
    ((∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c' ∧
        x.recv.next.val = pos.val + sg.text.val ∧ x.recv.next.val < c.recv.edge.val ∧
        x.recv.edge = c.recv.edge ∧ x.recv.fin = false ∧ x.state = c.state ∧
        c'.recv.fin = true ∧ c'.early.len = 0#usize ∧
        x = { c0 with incarnation.ack_owed := x.ack_owed }) ∨
      (c0.recv.next.val = pos.val + sg.text.val ∧ c0.recv.next.val = c.recv.edge.val ∧
        c' = { c0 with incarnation.ack_owed := true }) ∨
      ((pos.val + sg.text.val ≠ c0.recv.next.val ∨ c0.recv.next.val = c.recv.edge.val) ∧
        FinHeldBoard iR iM eR eM lwE c0 c' (pos.val + sg.text.val) c.recv.edge.val)) := by
  obtain ⟨ao, rfl⟩ : ∃ ao : Bool, Y = { c0 with incarnation.ack_owed := ao } := ⟨_, hY⟩
  have hlim0 : c0.recv.next.val < seq.LIMIT.val := by omega
  have he : c0.recv.edge.val = c.recv.edge.val := by rw [hedge0]
  cases whole with
  | true =>
    have hnextT := hwT rfl
    by_cases hroom : c0.recv.next.val < c.recv.edge.val
    · obtain ⟨c'', hfr, htl⟩ := finTail_fin iR iM eR eM
        { c0 with incarnation.ack_owed := ao }
        (by show c0.recv.next.val < c0.recv.edge.val; omega)
        hfresh0 (by show c0.recv.next.val + 1 < seq.LIMIT.val; omega)
      refine ⟨c'', (finStep_whole iR iM eR eM { c0 with incarnation.ack_owed := ao } sg pos hfin).trans htl,
        Or.inl ?_⟩
      exact ⟨_, hfr, hnextT, hroom, hedge0, hfresh0, hst0,
        (TcpLayerArrive.arrive_fin_fin_edge iR iM eR eM _ _ hfr).1,
        (TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_frame
          (c := { c0 with incarnation.ack_owed := ao }) hstate0 hfresh0 hlim0 hfr).2.1, rfl⟩
    · have hshut : ¬ ({ c0 with incarnation.ack_owed := ao } : conn.Conn B E).recv.next.val <
          ({ c0 with incarnation.ack_owed := ao } : conn.Conn B E).recv.edge.val := by
        show ¬ c0.recv.next.val < c0.recv.edge.val; omega
      refine ⟨{ c0 with incarnation.ack_owed := true }, ?_, Or.inr (Or.inl ⟨hnextT, by omega, rfl⟩)⟩
      rw [finStep_edge iR iM eR eM { c0 with incarnation.ack_owed := ao } sg pos hfin hfresh0 hshut,
        bind_ok]
      exact limitStep_ok iR iM eR eM { c0 with incarnation.ack_owed := true } hlim0
  | false =>
    obtain ⟨fin, hfinv, hstep⟩ := finStep_held iR iM eR eM
      { c0 with incarnation.ack_owed := ao } sg pos hfin hfit
    obtain ⟨final, hhold, hcases⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE
      { c0 with incarnation.ack_owed := ao } fin hlen0
    obtain ⟨_, _, _, _, hframe⟩ := TcpLayerTier1.hold_fin_frame iR iM eR eM
      { c0 with incarnation.ack_owed := ao } final fin hhold
    have hlimF : final.recv.next.val < seq.LIMIT.val := by rw [hframe]; exact hlim0
    refine ⟨final, ?_, Or.inr (Or.inr ⟨hwF rfl, ao, hao, ?_⟩)⟩
    · rw [hstep, hhold, bind_ok]
      exact limitStep_ok iR iM eR eM final hlimF
    rcases hcases with ⟨rfl, reason⟩ |
      ⟨hlo, hhi, -, index, run, hidx, hget, hend, hbefore, ⟨hstart, tbl, n, hn, hview, rfl⟩ |
        ⟨hstart, mask, hrefresh, rfl⟩⟩
    · refine Or.inl ⟨rfl, ?_⟩
      rcases reason with low | high | ⟨kept1, kept2⟩ | absent
      · left
        have low' : fin.val ≤ c0.recv.next.val := low
        omega
      · right; left
        have high' : c0.recv.edge.val ≤ fin.val := high
        omega
      · right; left
        have k1 : c0.recv.next.val ≤ c0.recv_cold.early_fin.val := kept1
        have k2 : c0.recv_cold.early_fin.val ≤ fin.val := kept2
        have nk : ¬ (c0.recv.next.val ≤ c0.recv_cold.early_fin.val ∧
            c0.recv_cold.early_fin.val < c0.recv.edge.val) := hnk0
        omega
      · right; right
        intro k h hk
        rw [← hfinv]
        exact absent k h hk
    · have hlo' : c0.recv.next.val < fin.val := hlo
      have hhi' : fin.val < c0.recv.edge.val := hhi
      refine Or.inr ⟨by omega, by omega, index, run, hidx, hget, by omega,
        fun k h hk => by rw [← hfinv]; exact hbefore k h hk,
        Or.inl ⟨by omega, fin, tbl, n, hfinv, hn, hview, rfl⟩⟩
    · have hlo' : c0.recv.next.val < fin.val := hlo
      have hhi' : fin.val < c0.recv.edge.val := hhi
      refine Or.inr ⟨by omega, by omega, index, run, hidx, hget, by omega,
        fun k h hk => by rw [← hfinv]; exact hbefore k h hk,
        Or.inr ⟨by omega, mask, hrefresh, rfl⟩⟩

/-- **N1: what `arrive_text` leaves on the board for a FIN segment** (URG
allowed, no SYN) on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row that has
not taken the peer's FIN and keeps none: against `c0`, the row the same
segment without its FIN leaves (`TcpLayerTopDataProcText`'s
`ArriveTextOpenPost`), with the FIN's place `at` the end of the text:

* (A) the FIN taken in order below the window's edge: `arrive_fin` on a row
  with RCV.NXT at `at`; the peer's FIN taken, the held runs cleared; that row
  keeps the input's timers but the delayed-ACK one, and its close report
  (`FinTakeKeep`);
* (B) whole at the receive edge: the FIN-free row, an ACK owed;
* (C) not in order (`at` is not RCV.NXT of `c0`, or RCV.NXT is at the edge):
  `FinHeldBoard`; an `at` from the old RCV.NXT below the edge is then past
  RCV.NXT of `c0` (the text was held). -/
theorem arrive_text_fin_board (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hcms : ColdMaskSound c) (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hnot_at_next : ¬ TcpLayerTopDataRunsMem.inBoard
      (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (hseg : sg.at.val + sg.text.val ≤ bytes.length) (htext_lt : sg.text.val < 2 ^ 62)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    ∃ c0 c' : conn.Conn B E,
      arrive.Conn.arrive_text iR iM eR eM c (finFree sg) bytes = ok c0 ∧
      TcpLayerTopDataProcText.ArriveTextOpenPost lwB lwE c c0 (finFree sg) bytes ∧
      (¬ TcpLayerArrive.KeptFin c0 ∧ TcpLayerTopDataProcText.MarkerKept c c0) ∧
      arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c' ∧
      ((∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c' ∧
          x.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          x.recv.next.val < c.recv.edge.val ∧
          x.recv.edge = c.recv.edge ∧ x.recv.fin = false ∧ x.state = c.state ∧
          c'.recv.fin = true ∧ c'.early.len = 0#usize ∧ TextFrame c x ∧
          TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) x.recv.next.val x.recv_buffer ∧
          FinTakeKeep c x ∧
          ((x.recv = c0.recv ∧ x.timers = c0.timers) ∨
            (0 < x.recv.unacknowledged.val ∧
              x.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1))) ∨
        (c0.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          c0.recv.next.val = c.recv.edge.val ∧ c' = { c0 with incarnation.ack_owed := true }) ∨
        ((TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≠ c0.recv.next.val ∨
            c0.recv.next.val = c.recv.edge.val) ∧
          (c.recv.next.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val →
            TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val →
            c0.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) ∧
          FinHeldBoard iR iM eR eM lwE c0 c'
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val)) := by
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos, hpos, hposv⟩ := ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hnext_lt)
  have hpos_near : pos.val ≤ c.recv.next.val + 2147483648 ∧
      c.recv.next.val ≤ pos.val + 2147483648 := by
    rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
  have h32 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
    apply Nat.pow_le_pow_right (by decide)
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  have hskip : c.recv.next.val - pos.val < 2 ^ UScalarTy.Usize.numBits := by omega
  have hfit : pos.val + sg.text.val < 2 ^ 64 := by omega
  rw [← hposv]
  -- The run of the same segment without its FIN.
  have hsyn0 : ((finFree sg).flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn _)
      (by rw [finFree_syn]; exact hsyn)
  have hfin0 : ((finFree sg).flags &&& arrive.FIN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin _) (finFree_fin sg)
  obtain ⟨c0, hrun0, hpost0, hnk0, mark0⟩ :=
    TcpLayerTopDataProcText.arrive_text_nofin_open_bytes_with_fin_frame lwB lwE c (finFree sg) bytes
      hstate hfresh hsyn0 hfin0 hwf_rx hinv_early hwin_le_rm hnext_le_edge hedge_lt hnot_at_next
      hseg hnk
  have hrun0c := hrun0
  have keep0 : FinTakeKeep c c0 := finTakeKeep_of_post iR iM eR eM lwB lwE hpost0
  have hpost := hpost0
  dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at hpost
  obtain ⟨heq0, -, -, -, -, -, -, htake0⟩ := hpost
  dsimp only [finFree] at htake0
  rw [← hposv] at htake0
  have ring0 := htake0.ring
  have cap0 := htake0.storage
  have start0 := htake0.start
  have hn_ge0 := htake0.next_lower
  have hn_le0 := htake0.next_upper
  have len0 := htake0.length
  have hruns0 := htake0.runs
  have coverage0 := htake0.covered
  have oldBytes0 := htake0.old_bytes
  have newBytes0 := htake0.new_bytes
  dsimp only at ring0 cap0 start0 hn_ge0 hn_le0 len0 hruns0 coverage0 oldBytes0 newBytes0
  have bytes0 : TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE
      c sg bytes pos.val c0.recv.next.val c0.recv_buffer :=
    ⟨hn_ge0, coverage0, ring0, cap0, start0, len0, oldBytes0, newBytes0⟩
  have hedge0 : c0.recv.edge = c.recv.edge := by rw [heq0]
  have hfresh0 : c0.recv.fin = false := by rw [← hfresh, heq0]
  have hst0 : c0.state = c.state := by rw [heq0]
  have hle0 : c0.recv.next.val ≤ c.recv.edge.val := hn_le0
  have hlen0 : c0.early.len.val ≤ (lwE.view c0.early.rows).length := hruns0.len_le
  have hstate0 : c0.state = .Established ∨ c0.state = .FinWait1 ∨ c0.state = .FinWait2 := by
    rw [hst0]; exact hstate
  -- Both runs in stages, after the same URG step.
  have hstages := arrive_text_stages iR iM eR eM c sg bytes pos hstate hsyn hpos
  have hstages0 := arrive_text_stages iR iM eR eM c (finFree sg) bytes pos hstate
    (by rw [finFree_syn]; exact hsyn) hpos
  have hbuf : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have h1 := hwf_rx.1
    have h2 := hwf_rx.2.1
    have h3 := TcpLayerTopDataRing.usize_max_le_u64_max
    simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h3
    omega
  obtain ⟨c1, hc1, hn1, he1, hb1, hearly1, hf1, hs1, hk1, hcms1, cm1, up1, reps1, rcold1, hc1e,
      hreps1⟩ :=
    urgStep_frame iR iM eR eM c sg hcms (by omega) hbuf
  have hc1' : urgStep iR iM eR eM c (finFree sg) = ok c1 := by rw [urgStep_finFree]; exact hc1
  rw [hc1, bind_ok] at hstages
  rw [hc1', bind_ok] at hstages0
  rw [hstages0] at hrun0
  have hnk1 : ¬ TcpLayerArrive.KeptFin c1 := by
    have hn1' : c1.incarnation.recv.next = c.incarnation.recv.next := hn1
    have he1' : c1.incarnation.recv.edge = c.incarnation.recv.edge := he1
    have hk1' : c1.incarnation.recv_cold.early_fin = c.incarnation.recv_cold.early_fin := hk1
    unfold TcpLayerArrive.KeptFin
    rw [hn1', he1', hk1']
    exact hnk
  have hle1 : c1.recv.next.val ≤ c.recv.edge.val := by rw [hn1]; exact hnext_le_edge
  have hn1v : c1.recv.next.val = c.recv.next.val := by rw [hn1]
  -- The FIN-free run's row after its text step is `c0`.
  have hzero : ∀ (x : conn.Conn B E) (whole : Bool),
      textStage iR iM eR eM c1 (finFree sg) bytes pos = ok (x, whole) →
      x.recv.next.val ≤ c.recv.edge.val → c0 = x := by
    intro x whole hts hx
    rw [hts, bind_ok] at hrun0
    change (do let c3 ← finStep iR iM eR eM x whole (finFree sg) pos; limitStep iR iM eR eM c3) =
      ok c0 at hrun0
    rw [finStep_nofin iR iM eR eM x whole (finFree sg) pos (finFree_fin sg), bind_ok,
      limitStep_ok iR iM eR eM x (by omega)] at hrun0
    exact (ok_inj hrun0).symm
  -- The FIN segment's run is its FIN step on the row its text step leaves.
  have hlast : ∀ (Y : conn.Conn B E) (whole : Bool) (c' : conn.Conn B E),
      textStage iR iM eR eM c1 sg bytes pos = ok (Y, whole) →
      (do let c3 ← finStep iR iM eR eM Y whole sg pos; limitStep iR iM eR eM c3) = ok c' →
      arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c' := by
    intro Y whole c' hts hrun
    rw [hstages, hts, bind_ok]
    exact hrun
  -- The text step of the FIN segment: on a row that is `c0` up to its ACK
  -- bit, or (`fin_here`) the whole text taken in order below the edge.
  have hstage : (∃ (Y : conn.Conn B E) (whole : Bool),
        textStage iR iM eR eM c1 sg bytes pos = ok (Y, whole) ∧
        Y = { c0 with incarnation.ack_owed := Y.ack_owed } ∧
        (c0.ack_owed = true → Y.ack_owed = true) ∧
        (whole = true → c0.recv.next.val = pos.val + sg.text.val) ∧
        (whole = false → pos.val + sg.text.val ≠ c0.recv.next.val ∨
          c0.recv.next.val = c.recv.edge.val) ∧
        (whole = false → c.recv.next.val ≤ pos.val + sg.text.val →
          pos.val + sg.text.val < c.recv.edge.val → c0.recv.next.val < pos.val + sg.text.val)) ∨
      (∃ X : conn.Conn B E, textStage iR iM eR eM c1 sg bytes pos = ok (X, true) ∧
        X.recv.next.val = pos.val + sg.text.val ∧ X.recv.next.val < c.recv.edge.val ∧
        X.recv.edge = c.recv.edge ∧ X.recv.fin = false ∧ X.state = c.state ∧ TextFrame c X ∧
        TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
          pos.val X.recv.next.val X.recv_buffer ∧ FinTakeKeep c X ∧
        0 < X.recv.unacknowledged.val ∧
        X.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1) := by
    by_cases htx : sg.text > 0#usize
    · by_cases hopen : c1.recv.next.val < c1.recv.edge.val
      · have hts := textStage_open iR iM eR eM c1 sg bytes pos htx hopen
        have hts0 := textStage_open iR iM eR eM c1 (finFree sg) bytes pos htx hopen
        have hb : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
          have h := (TcpLayerHas.has_eq sg.flags arrive.FIN).symm.trans
            (TcpLayerArrive.has_fin sg.flags)
          rw [ok_inj h]; exact hfin
        rcases TcpLayerTopCloseArriveTextSpec.take_text_fin_split iR iM eR eM lwB lwE c1 sg
            (finFree sg) bytes pos rfl rfl hfin0 hb hcms1 (by rw [hb1]; exact hwf_rx)
            (by rw [hearly1, hn1, he1]; exact hinv_early) (by rw [hb1, hn1, he1]; exact hwin_le_rm)
            (by rw [hn1, he1]; exact hnext_le_edge) (by rw [he1]; omega) hseg
            (by rw [hn1]; exact hskip) hnk1 with
          ⟨hsame, hwhole⟩ | ⟨ao, tm, nxt', buf', htake, -, hnxtv, hnxt_lt, hRing, htm⟩
        · -- The FIN segment takes the text as the FIN-free one does.
          rw [hts0] at hrun0
          obtain ⟨⟨x, whole⟩, hswap, -⟩ := TcpLayerArrive.bind_ok_inv hrun0
          obtain ⟨⟨whole', x'⟩, htk0, hsw⟩ := TcpLayerArrive.bind_ok_inv hswap
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hsw).symm
          have htk : arrive.Conn.take_text iR iM eR eM c1 sg bytes pos = ok (whole, x) :=
            hsame.trans htk0
          obtain ⟨hwT, hwF, hwN, hxle⟩ := hwhole whole x htk
          have hxle' : x.recv.next.val ≤ c.recv.edge.val := by rw [← he1]; exact hxle
          obtain rfl := hzero x whole (by simp only [hts0, htk0, bind_ok, uncurry_apply_pair]) hxle'
          exact Or.inl ⟨c0, whole, by simp only [hts, htk, bind_ok, uncurry_apply_pair], rfl, id, hwT,
            fun h => by rw [← he1]; exact hwF h,
            fun h h1 h2 => hwN h (by rw [hn1v]; exact h1) (by rw [he1]; exact h2)⟩
        · -- `fin_here`: the FIN is in order right after the text.
          obtain ⟨X, hX⟩ : ∃ X : conn.Conn B E, X = { c1 with incarnation.ack_owed := ao, changed := true, incarnation.cold_mask := c1.cold_mask, incarnation.timers := tm, incarnation.recv := { c1.recv with next := nxt', unacknowledged := core.num.U8.saturating_add c1.recv.unacknowledged 1#u8 }, recv_buffer := buf', early := c1.early, incarnation.recv_cold := c1.recv_cold } :=
            ⟨_, rfl⟩
          rw [← hX] at htake
          have hXn : X.recv.next = nxt' := by rw [hX]
          have hXe : X.recv.edge = c1.recv.edge := by rw [hX]
          have hXf : X.recv.fin = c1.recv.fin := by rw [hX]
          have hXs : X.state = c1.state := by rw [hX]
          have hXb : X.recv_buffer = buf' := by rw [hX]
          have hBytes : TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg
              bytes pos.val X.recv.next.val X.recv_buffer := by
            unfold TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes at hRing ⊢
            rwa [hb1, hearly1, hn1, he1, ← hXn, ← hXb] at hRing
          have hc1t : c1.timers = c.timers := by rw [hc1e]
          have hc1r : c1.reports.close = c.reports.close := by rw [hc1e]; exact hreps1
          have hKeep : FinTakeKeep c X := by
            obtain ⟨tm1, tm2, tm3, tm4, tm5⟩ := htm
            rw [hX]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · show tm.retransmit = c.timers.retransmit
              rw [tm1, hc1t]
            · show tm.time_wait = c.timers.time_wait
              rw [tm2, hc1t]
            · show tm.persist = c.timers.persist
              rw [tm3, hc1t]
            · show tm.idle = c.timers.idle
              rw [tm4, hc1t]
            · show (tm.wake.val = min tm.retransmit.val
                (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val)))) ∨
                tm = c.timers
              rcases tm5 with h | h
              · exact Or.inl h
              · exact Or.inr (h.trans hc1t)
            · show c1.reports.close = c.reports.close
              exact hc1r
          have hXu : X.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8 := by
            rw [hX]
            change core.num.U8.saturating_add c1.recv.unacknowledged 1#u8 = _
            rw [hc1e]
          have hsat := sat_add_one_bounds c.recv.unacknowledged
          exact Or.inr ⟨X, by simp only [hts, htake, bind_ok, uncurry_apply_pair], by rw [hXn, hnxtv],
            by rw [hXn, ← he1]; exact hnxt_lt, by rw [hXe, he1], by rw [hXf, hf1]; exact hfresh,
            by rw [hXs, hs1], by unfold TextFrame; rw [hX, hc1e], hBytes, hKeep,
            by rw [hXu]; exact hsat.1, by rw [hXu]; exact hsat.2⟩
      · -- A closed window: nothing taken.
        have hshut : c1.recv.edge.val ≤ c1.recv.next.val := by omega
        have hts := textStage_shut iR iM eR eM c1 sg bytes pos htx hshut
        have hts0 := textStage_shut iR iM eR eM c1 (finFree sg) bytes pos htx hshut
        have he1v := congrArg UScalar.val he1
        obtain rfl := hzero c1 false hts0 hle1
        exact Or.inl ⟨c0, false, hts, rfl, id, (fun h => by cases h), fun _ => Or.inr (by omega),
          fun _ _ _ => by omega⟩
    · -- No text: the FIN at the segment's place.
      have htext0 : sg.text = 0#usize := by
        apply UScalar.eq_of_val_eq
        have : ¬ (0 < sg.text.val) := fun h => htx h
        have z : (0#usize : Usize).val = 0 := rfl
        omega
      have htv : sg.text.val = 0 := by rw [htext0]; rfl
      have hts := textStage_bare iR iM eR eM c1 sg bytes pos htext0
      have hts0 := textStage_bare iR iM eR eM c1 (finFree sg) bytes pos htext0
      by_cases hp : pos = c1.incarnation.recv.next
      · rw [ite_eq_left hp] at hts hts0
        have hpv : pos.val = c1.recv.next.val := congrArg UScalar.val hp
        obtain rfl := hzero _ true hts0 (by show c1.recv.next.val ≤ c.recv.edge.val; exact hle1)
        exact Or.inl ⟨_, true, hts, rfl, id,
          fun _ => by show c1.recv.next.val = pos.val + sg.text.val; omega, (fun h => by cases h),
          fun h => by cases h⟩
      · rw [ite_eq_right hp] at hts hts0
        have hpv : pos.val ≠ c1.recv.next.val := fun h => hp (UScalar.eq_of_val_eq h)
        obtain rfl := hzero _ false hts0 (by show c1.recv.next.val ≤ c.recv.edge.val; exact hle1)
        refine Or.inl ⟨_, false, hts, rfl, fun h => ?_, (fun h => by cases h),
          fun _ => Or.inl (by show pos.val + sg.text.val ≠ c1.recv.next.val; omega),
          fun _ h1 _ => by show c1.recv.next.val < pos.val + sg.text.val; omega⟩
        -- The FIN segment's bare step owes an ACK whenever the FIN-free one does.
        have h1 : c1.incarnation.ack_owed = true := by
          simpa only [conn.Conn.ack_owed, finFree_fin, Bool.false_and, Bool.false_or] using h
        simp only [conn.Conn.ack_owed, h1, Bool.or_true]
  rcases hstage with ⟨Y, whole, hts, hY, hao, hwT, hwF, hwN⟩ |
    ⟨X, hts, hXn, hXlt, hXe, hXf, hXs, hXT, hBytes, hXK, hXu0, hXu1⟩
  · obtain ⟨c', hc', hcases⟩ := fin_tail_cases iR iM eR eM lwE c c0 Y sg pos whole hY hao hstate0
      hfresh0 hedge0 hst0 hle0 hedge_lt hnk0 hlen0 hfin hfit hwT hwF
    refine ⟨c0, c', hrun0c, hpost0, ⟨hnk0, mark0⟩, hlast Y whole c' hts hc', ?_⟩
    rcases hcases with ⟨x, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | hB | ⟨hne, hheld⟩
    · exact Or.inl ⟨x, a1, a2, a3, a4, a5, a6, a7, a8, textFrame_ack heq0 a9,
        by rw [a9]; exact bytes0, finTakeKeep_ack keep0 a9, Or.inl ⟨by rw [a9], by rw [a9]⟩⟩
    · exact Or.inr (Or.inl hB)
    · refine Or.inr (Or.inr ⟨hne, fun h1 h2 => ?_, hheld⟩)
      cases whole with
      | true =>
        have e := hwT rfl
        omega
      | false => exact hwN rfl h1 h2
  · obtain ⟨c', hfr, htl⟩ := finTail_fin iR iM eR eM X
      (by show X.recv.next.val < X.recv.edge.val; rw [hXe]; exact hXlt)
      hXf (by omega)
    have hstateX : X.state = .Established ∨ X.state = .FinWait1 ∨ X.state = .FinWait2 := by
      rw [hXs]; exact hstate
    refine ⟨c0, c', hrun0c, hpost0, ⟨hnk0, mark0⟩,
      hlast X true c' hts ((finStep_whole iR iM eR eM X sg pos hfin).trans htl), Or.inl ?_⟩
    exact ⟨X, hfr, hXn, hXlt, hXe, hXf, hXs,
      (TcpLayerArrive.arrive_fin_fin_edge iR iM eR eM _ _ hfr).1,
      (TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_frame (c := X) hstateX hXf
        (by omega) hfr).2.1, hXT, hBytes, hXK, Or.inr ⟨hXu0, hXu1⟩⟩

/-- What the text stage of a FIN segment keeps of the row it starts from
(`fin_tail_keep`): the retransmission, TIME-WAIT and persist timers, the close
report and the idle setting, and only `TailFrame`'s fields change; and the
idle timer, the keep-alive and
user-timeout deadlines and a settled wake (or the timers unchanged), or, on
an idle row whose FIN was taken, the deadlines re-armed for the new state. -/
structure FinTailKeep (c d : conn.Conn B E) : Prop where
  frame : TailFrame c d
  retransmit : d.timers.retransmit = c.timers.retransmit
  time_wait : d.timers.time_wait = c.timers.time_wait
  persist : d.timers.persist = c.timers.persist
  close : d.reports.close = c.reports.close
  idle : d.idle = c.idle
  tw_at_far : d.tw_at_far = c.tw_at_far
  deadlines : ((d.state = c.state ∨ c.idle = .Off) ∧
      d.timers.idle = c.timers.idle ∧ d.keep_alive_at = c.keep_alive_at ∧
      d.user_timeout_at = c.user_timeout_at ∧
      ((d.timers.wake.val = min d.timers.retransmit.val
        (min d.timers.ack.val (min d.timers.time_wait.val
          (min d.timers.persist.val d.timers.idle.val)))) ∨ d.timers = c.timers)) ∨
    (c.idle = .On ∧
      d.keep_alive_at = TcpLayerTopCloseArriveSpec.keepAliveVal d ∧
      d.user_timeout_at = TcpLayerTopCloseArriveSpec.userTimeoutVal d ∧
      d.timers.idle.val = min d.keep_alive_at.val d.user_timeout_at.val ∧
      d.timers.wake.val = min d.timers.retransmit.val
        (min d.timers.ack.val (min d.timers.time_wait.val
          (min d.timers.persist.val d.timers.idle.val))))

/-- **The FIN tail keeps `FinTailKeep`** over the three arms of
`arrive_text_fin_board`, from ESTABLISHED or FIN-WAIT-1 with our FIN not sent:
(A) `FinTakeKeep` of the text stage then `arrive_fin_open_keep`; (B) the
FIN-free row with an ACK owed (`finTakeKeep_of_post`); (C) `FinHeldBoard` on
the FIN-free row (`finHeldBoard_frame`). -/
theorem fin_tail_keep (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c0 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (hstate : c.state = .Established ∨
      (c.state = .FinWait1 ∧ (c.send.fin = .None ∨ c.send.fin = .Queued)))
    (hpost0 : TcpLayerTopDataProcText.ArriveTextOpenPost lwB lwE c c0 (finFree sg) bytes)
    (hcase : (∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c' ∧
          x.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          x.recv.next.val < c.recv.edge.val ∧
          x.recv.edge = c.recv.edge ∧ x.recv.fin = false ∧ x.state = c.state ∧
          c'.recv.fin = true ∧ c'.early.len = 0#usize ∧ TextFrame c x ∧
          TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) x.recv.next.val x.recv_buffer ∧
          FinTakeKeep c x ∧
          ((x.recv = c0.recv ∧ x.timers = c0.timers) ∨
            (0 < x.recv.unacknowledged.val ∧
              x.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1))) ∨
        (c0.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
          c0.recv.next.val = c.recv.edge.val ∧ c' = { c0 with incarnation.ack_owed := true }) ∨
        ((TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≠ c0.recv.next.val ∨
            c0.recv.next.val = c.recv.edge.val) ∧
          (c.recv.next.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val →
            TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv.edge.val →
            c0.recv.next.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) ∧
          FinHeldBoard iR iM eR eM lwE c0 c'
            (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val))
    (hedge : c.recv.edge.val < seq.LIMIT.val) :
    FinTailKeep c c' := by
  have k0 := finTakeKeep_of_post iR iM eR eM lwB lwE hpost0
  have hp := hpost0
  dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at hp
  have heq0 := hp.1
  have k0ka : c0.keep_alive_at = c.keep_alive_at := by rw [heq0]
  have k0ut : c0.user_timeout_at = c.user_timeout_at := by rw [heq0]
  have k0id : c0.idle = c.idle := by rw [heq0]
  have k0tw : c0.tw_at_far = c.tw_at_far := by rw [heq0]
  have k0st : c0.state = c.state := by rw [heq0]
  rcases hcase with ⟨x, hx, -, hxlt, -, hfresh, hxs, -, -, hxT, -, k1, -⟩ | ⟨-, -, rfl⟩ | ⟨-, -, held⟩
  · have hxsend : x.send = c.send := (textFrame_state hxT).2
    have hxka : x.keep_alive_at = c.keep_alive_at := by rw [hxT]
    have hxut : x.user_timeout_at = c.user_timeout_at := by rw [hxT]
    have hxid : x.idle = c.idle := by rw [hxT]
    have hxtw : x.tw_at_far = c.tw_at_far := by rw [hxT]
    have hxst : x.state = .Established ∨
        (x.state = .FinWait1 ∧ (x.send.fin = .None ∨ x.send.fin = .Queued)) := by
      rw [hxs, hxsend]; exact hstate
    obtain ⟨r1, -, r3, r4, r5, r6, rtw, r7⟩ :=
      arrive_fin_open_keep iR iM eR eM hxst hfresh (by omega) hx
    have hxst3 : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2 := by
      rcases hxst with h | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    refine ⟨tailFrame_trans (textFrame_tail hxT)
        (arrive_fin_tailFrame iR iM eR eM hxst3 (by omega) hx), r1.trans k1.retransmit, r3.trans k1.time_wait, r4.trans k1.persist,
      by rw [r5]; exact k1.close, r6.trans hxid, rtw.trans hxtw, ?_⟩
    rcases r7 with ⟨hoff, ht, hka, hut⟩ | ⟨hon, hka, hut, hidl, hw⟩
    · refine Or.inl ⟨Or.inr (hxid.symm.trans hoff), by rw [ht]; exact k1.idle, hka.trans hxka,
        hut.trans hxut, ?_⟩
      rw [ht]
      exact k1.wake
    · exact Or.inr ⟨hxid.symm.trans hon, hka, hut, hidl, hw⟩
  · exact ⟨tailFrame_ack (textFrame_tail heq0) true, k0.retransmit, k0.time_wait, k0.persist,
      k0.close, k0id, k0tw, Or.inl ⟨Or.inl k0st, k0.idle, k0ka, k0ut, k0.wake⟩⟩
  · obtain ⟨ht, hr, hka, hut, hst, hid, -, htw, hfr⟩ := finHeldBoard_frame iR iM eR eM lwE held
    refine ⟨tailFrame_trans (textFrame_tail heq0) hfr, by rw [ht]; exact k0.retransmit, by rw [ht]; exact k0.time_wait,
      by rw [ht]; exact k0.persist, by rw [hr]; exact k0.close, hid.trans k0id, htw.trans k0tw,
      Or.inl ⟨Or.inl (hst.trans k0st), by rw [ht]; exact k0.idle, hka.trans k0ka, hut.trans k0ut, ?_⟩⟩
    rw [ht]
    exact k0.wake

end conn

end TcpLayerTopCloseArriveFinTake

#print axioms TcpLayerTopCloseArriveFinTake.fin_tail_cases
#print axioms TcpLayerTopCloseArriveFinTake.arrive_text_fin_board
#print axioms TcpLayerTopCloseArriveFinTake.arrive_fin_open_keep
#print axioms TcpLayerTopCloseArriveFinTake.finHeldBoard_frame
#print axioms TcpLayerTopCloseArriveFinTake.fin_tail_keep
