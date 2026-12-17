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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.KeptFinSplit
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveHoldEarlyBytesSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinWait1FinUnackedOfGo
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Data.General.Go.Reply

/-! # A FIN taken in order on a row that may keep one (`TcpLayerTopCloseArriveFinTakeKept`)

RFC 9293 section 3.10.7.4, seventh and eighth checks. A row keeping the peer's FIN `kf`
beyond RCV.NXT (`KeptFin`, held text present) takes a segment's FIN directly when the segment
reaches RCV.NXT in order and its FIN, at `fp` = SEG.SEQ + SEG.LEN - 1 (the end of its text), is
at or before `kf`: the text fits below the kept FIN, so `fin_room` does not cut it, the text is
taken whole with nothing joined (`fin_here`, arrive.rs `take_text`), and `arrive_fin` takes the
FIN at `fp`. A bare FIN at RCV.NXT and old text ending at RCV.NXT are taken the same way.

* `KeptDirect c sg`: the row keeps no FIN, or the segment's FIN is at or before the kept one.
* `arrive_text_fin_taken_kept`: on a row keeping a FIN, a FIN at or before it that the run
  takes is taken in order at the end of the text (case (A) of
  `TcpLayerTopCloseArriveFinTake.arrive_text_fin_board`).
* `open_tail_shape_fin_taken`: `TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_fin`'s case
  (A) for both rows, the FIN-free run read only on a row keeping none.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGo (tailOwes)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataProcText (ArriveTextOpenPost)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopCloseArriveFinTake (finFree TextFrame FinTakeKeep finStep limitStep textStage urgStep)
open TcpLayerTopHandshakeSynRecvGoTail (GoVerdict)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveFinTakeKept

/-- The row keeps no peer FIN beyond RCV.NXT, or the segment's FIN (at the end of its text) is
at or before the one it keeps. -/
def KeptDirect {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) : Prop :=
  ¬ TcpLayerArrive.KeptFin c ∨
    (TcpLayerArrive.KeptFin c ∧
      TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤
        c.recv_cold.early_fin.val)

section Kept

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The FIN step of a FIN segment not taken whole, and the limit check, keep whether the row
has taken the peer's FIN (`hold_fin` moves only the kept FIN and the held runs). -/
theorem held_tail_fin (lwE : PoolProofs.Lawful eR eM) (Y c' : conn.Conn B E) (sg : arrive.Seg)
    (pos : U64)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hfit : pos.val + sg.text.val < 2 ^ 64)
    (hlen : Y.early.len.val ≤ (lwE.view Y.early.rows).length)
    (hlim : Y.recv.next.val < seq.LIMIT.val)
    (hrun : (do
      let c3 ← finStep iR iM eR eM Y false sg pos
      limitStep iR iM eR eM c3) = ok c') :
    c'.recv.fin = Y.recv.fin := by
  obtain ⟨fin, -, hst⟩ := TcpLayerTopCloseArriveFinTake.finStep_held iR iM eR eM Y sg pos hfin hfit
  rw [hst] at hrun
  obtain ⟨final, hhold, hcases⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE Y fin hlen
  rw [hhold, bind_ok] at hrun
  have hfx : final.recv.fin = Y.recv.fin ∧ final.recv.next = Y.recv.next := by
    rcases hcases with ⟨rfl, -⟩ | ⟨-, -, -, index, run, -, -, -, -,
        ⟨-, tbl, n, -, -, rfl⟩ | ⟨-, mask, -, rfl⟩⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  rw [TcpLayerTopCloseArriveFinTake.limitStep_ok iR iM eR eM final
    (by rw [hfx.2]; exact hlim)] at hrun
  obtain rfl := TcpLayerArrive.ok_inj hrun
  exact hfx.1

/-- `arrive_fin` on an open row before the peer's FIN keeps the run table (it empties it by
its length, `early.len := 0`). -/
theorem arrive_fin_rows {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hf : x.recv.fin = false) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) : c6.early.rows = x.early.rows := by
  obtain ⟨c', run', -, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := TcpLayerArrive.ok_inj run'
  obtain ⟨_, _, _, _, _, est, wait1, wait2, -⟩ := first hf
  rcases hst with hE | hW | h2
  · obtain ⟨off, on⟩ := est hE
    cases idle : x.idle
    · rw [off idle]
    · obtain ⟨_, _, e, -⟩ := on idle
      rw [e]
  · obtain ⟨unsent, sent⟩ := wait1 hW
    cases hxf : x.send.fin with
    | Sent at' =>
      obtain ⟨acked, pending⟩ := sent at' hxf
      by_cases done : x.send.una.val > at'.val
      · obtain ⟨_, e, -⟩ := acked done
        rw [e]
      · obtain ⟨off, on⟩ := pending done
        cases idle : x.idle
        · rw [off idle]
        · obtain ⟨_, _, e, -⟩ := on idle
          rw [e]
    | None =>
      obtain ⟨off, on⟩ := unsent (Or.inl hxf)
      cases idle : x.idle
      · rw [off idle]
      · obtain ⟨_, _, e, -⟩ := on idle
        rw [e]
    | Queued =>
      obtain ⟨off, on⟩ := unsent (Or.inr hxf)
      cases idle : x.idle
      · rw [off idle]
      · obtain ⟨_, _, e, -⟩ := on idle
        rw [e]
  · obtain ⟨_, e, -⟩ := wait2 h2
    rw [e]

/-- **A FIN at or before a kept one, taken** (RFC 9293 section 3.10.7.4): on an ESTABLISHED,
FIN-WAIT-1 or FIN-WAIT-2 row that has not taken the peer's FIN and keeps one at `kf` beyond
RCV.NXT, with held text, a FIN segment (no SYN, any URG) whose FIN is at or before `kf` and that
the run takes is taken in order at the end of its text: `arrive_fin` on the row `x` the text
stage leaves, RCV.NXT at the FIN below the edge, nothing joined (`fin_here`), the held runs
kept until `arrive_fin` clears them; `x` keeps the input's timers but the delayed-ACK one and
its close report (`FinTakeKeep`), and either keeps its count and timers (a bare FIN or old text
ending at RCV.NXT) or counts the text taken. -/
theorem arrive_text_fin_taken_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8) {c' : conn.Conn B E}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hcms : ColdMaskSound c) (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hseg : sg.at.val + sg.text.val ≤ bytes.length) (htext_lt : sg.text.val < 2 ^ 62)
    (hkept : TcpLayerArrive.KeptFin c) (hne0 : ¬ c.early.len = 0#usize)
    (hwithin : TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤
      c.recv_cold.early_fin.val)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c')
    (htaken : c'.recv.fin = true) :
    ∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c' ∧
      x.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
      x.recv.next.val < c.recv.edge.val ∧
      x.recv.edge = c.recv.edge ∧ x.recv.fin = false ∧ x.state = c.state ∧
      c'.recv.fin = true ∧ c'.early.len = 0#usize ∧ TextFrame c x ∧
      TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
        (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) x.recv.next.val x.recv_buffer ∧
      FinTakeKeep c x ∧
      ((x.recv.unacknowledged = c.recv.unacknowledged ∧ x.timers = c.timers) ∨
        (0 < x.recv.unacknowledged.val ∧
          x.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)) ∧
      x.early = c.early := by
  have hkf1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1
  have hkf2 : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos, hpos, hposv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hnext_lt)
  have hpos_near : pos.val ≤ c.recv.next.val + 2147483648 ∧
      c.recv.next.val ≤ pos.val + 2147483648 := by
    rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
  have hfit : pos.val + sg.text.val < 2 ^ 64 := by omega
  rw [← hposv] at hwithin ⊢
  have hstages := TcpLayerTopCloseArriveFinTake.arrive_text_stages iR iM eR eM c sg bytes pos
    hstate hsyn hpos
  have hbuf : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have h1 := hwf_rx.1
    have h2 := hwf_rx.2.1
    have h3 := TcpLayerTopDataRing.usize_max_le_u64_max
    simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h3
    omega
  obtain ⟨c1, hc1, hn1, he1, hb1, hearly1, hf1, hs1, hk1, hcms1, cm1, up1, reps1, rcold1, hc1e,
      hreps1⟩ :=
    TcpLayerTopCloseArriveFinTake.urgStep_frame iR iM eR eM c sg hcms (by omega) hbuf
  rw [hc1, bind_ok] at hstages
  rw [hstages] at hrun
  obtain ⟨⟨Y, whole⟩, hts, htail⟩ := TcpLayerArrive.bind_ok_inv hrun
  change (do
      let c3 ← finStep iR iM eR eM Y whole sg pos
      limitStep iR iM eR eM c3) = ok c' at htail
  have hn1v : c1.recv.next.val = c.recv.next.val := by rw [hn1]
  have he1v : c1.recv.edge.val = c.recv.edge.val := by rw [he1]
  have hst1 : c1.state = .Established ∨ c1.state = .FinWait1 ∨ c1.state = .FinWait2 := by
    rw [hs1]; exact hstate
  have hc1t : c1.timers = c.timers := by rw [hc1e]
  have hc1u : c1.recv.unacknowledged = c.recv.unacknowledged := by rw [hc1e]
  have hc1r : c1.reports.close = c.reports.close := by rw [hc1e]; exact hreps1
  -- Not taken whole: the FIN stays untaken.
  have viaHeld : ∀ Z : conn.Conn B E, Y = Z → whole = false → Z.recv.fin = false →
      Z.early.len.val ≤ (lwE.view Z.early.rows).length → Z.recv.next.val < seq.LIMIT.val →
      False := by
    intro Z hY hw hZf hZl hZn
    subst hY hw
    have := held_tail_fin iR iM eR eM lwE Y c' sg pos hfin hfit hZl hZn htail
    rw [htaken, hZf] at this
    cases this
  -- Taken whole at RCV.NXT `≤ kf` below the edge: `arrive_fin` on `Y`.
  have viaWhole : whole = true → Y.recv.fin = false → Y.recv.next.val < c.recv.edge.val →
      Y.recv.edge = c.recv.edge → Y.state = c.state →
      arrive.Conn.arrive_fin iR iM eR eM Y = ok c' ∧ c'.early.len = 0#usize := by
    intro hw hYf hYn hYe hYs
    subst hw
    rw [TcpLayerTopCloseArriveFinTake.finStep_whole iR iM eR eM Y sg pos hfin] at htail
    obtain ⟨c'', hfr, htl⟩ := TcpLayerTopCloseArriveFinTake.finTail_fin iR iM eR eM Y
      (by show Y.recv.next.val < Y.recv.edge.val; rw [hYe]; exact hYn) hYf
      (by rw [hYe] at *; omega)
    rw [htl] at htail
    obtain rfl := TcpLayerArrive.ok_inj htail
    exact ⟨hfr, (TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_frame (c := Y)
      (by rw [hYs]; exact hstate) hYf (by omega) hfr).2.1⟩
  -- The row the URG step leaves, up to its ACK bit, taken whole at RCV.NXT.
  have viaSame : ∀ a : Bool, Y = { c1 with incarnation.ack_owed := a } → whole = true →
      pos.val + sg.text.val = c.recv.next.val →
      ∃ x, arrive.Conn.arrive_fin iR iM eR eM x = ok c' ∧
        x.recv.next.val = pos.val + sg.text.val ∧
        x.recv.next.val < c.recv.edge.val ∧
        x.recv.edge = c.recv.edge ∧ x.recv.fin = false ∧ x.state = c.state ∧
        c'.recv.fin = true ∧ c'.early.len = 0#usize ∧ TextFrame c x ∧
        TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c sg bytes
          pos.val x.recv.next.val x.recv_buffer ∧
        FinTakeKeep c x ∧
        ((x.recv.unacknowledged = c.recv.unacknowledged ∧ x.timers = c.timers) ∨
          (0 < x.recv.unacknowledged.val ∧
            x.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)) ∧
        x.early = c.early := by
    intro a hY hw hend
    have hYn : Y.recv.next = c.recv.next := by rw [hY]; exact hn1
    have hYf : Y.recv.fin = false := by rw [hY]; change c1.recv.fin = false; rw [hf1, hfresh]
    have hYe : Y.recv.edge = c.recv.edge := by rw [hY]; exact he1
    obtain ⟨hfr, hlen0⟩ := viaWhole hw hYf (by rw [hYn]; omega) hYe (by rw [hY]; exact hs1)
    refine ⟨Y, hfr, by rw [hYn]; omega, by rw [hYn]; omega, hYe, hYf,
      by rw [hY]; exact hs1, htaken, hlen0, ?_, ?_, ?_, Or.inl ⟨?_, ?_⟩, ?_⟩
    · unfold TextFrame; rw [hY, hc1e]
    · rw [hYn]
      refine ⟨Nat.le_refl _, fun q h1 h2 => by omega, ?_, ?_, ?_, ?_, fun k _ => ?_,
        fun k hk => by omega⟩
      · rw [hY]; change RingWf lwB c1.recv_buffer; rw [hb1]; exact hwf_rx
      · rw [hY]; change (lwB.view c1.recv_buffer.storage).length = _; rw [hb1]
      · rw [hY]; change c1.recv_buffer.start = _; rw [hb1]
      · rw [hY]; change c1.recv_buffer.len.val = _; rw [hb1]; omega
      · rw [hY]; change ringByteAt lwB c1.recv_buffer k = _; rw [hb1]
    · have hk1 : FinTakeKeep c c1 :=
        ⟨by rw [hc1t], by rw [hc1t], by rw [hc1t], by rw [hc1t], Or.inr hc1t, hc1r⟩
      exact TcpLayerTopCloseArriveFinTake.finTakeKeep_ack hk1 (by rw [hY])
    · rw [hY]; exact hc1u
    · rw [hY]; exact hc1t
    · rw [hY]; exact hearly1
  by_cases htx : sg.text > 0#usize
  · have hopen : c1.recv.next.val < c1.recv.edge.val := by omega
    rw [TcpLayerTopCloseArriveFinTake.textStage_open iR iM eR eM c1 sg bytes pos htx hopen] at hts
    obtain ⟨⟨whole1, Z⟩, htake, hpair⟩ := TcpLayerArrive.bind_ok_inv hts
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hpair).symm
    by_cases hgt : pos > c1.recv.next
    · -- Ahead of RCV.NXT: held, the FIN untaken.
      exfalso
      have hgtv : c.recv.next.val < pos.val := by rw [← hn1v]; exact hgt
      have hedge_u64 : c1.recv.edge.val ≤ U64.max := by
        have := c1.recv.edge.hBounds
        rw [U64.max_def]; simp only [U64.numBits, UScalarTy.numBits] at *; omega
      obtain ⟨c2, hc2, hc2eq, -, -, -, -, -, -, -, hinv2, -, -, -⟩ :=
        TcpLayerTopDataRunsMem.arrive_hold_early_bytes_spec lwB lwE c1 sg.at sg.text bytes pos
          c1.recv.next.val c1.recv.edge.val (by rw [hb1]; exact hwf_rx)
          (by rw [hearly1, hn1, he1]; exact hinv_early) (by omega) (Nat.le_refl _) (by omega)
          hseg (by rw [hb1, hn1, he1]; exact hwin_le_rm) rfl hedge_u64
      have htk : arrive.Conn.take_text iR iM eR eM c1 sg bytes pos = ok (false, c2) := by
        unfold arrive.Conn.take_text
        simp only [hgt, ↓reduceIte, hc2, bind_ok]
      rw [htk] at htake
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake)
      exact viaHeld _ rfl rfl (by rw [hc2eq, hf1, hfresh]) hinv2.len_le
        (by rw [hc2eq, hn1]; omega)
    · have hle_pos : pos.val ≤ c.recv.next.val := by
        have : ¬ c1.recv.next.val < pos.val := hgt
        omega
      obtain ⟨diff, hdiff, hdiffv, -⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.sub_spec (x := c1.recv.next) (y := pos) (by rw [hn1v]; exact hle_pos))
      set skip := UScalar.cast .Usize diff with hskip
      have hskipv : skip.val = c.recv.next.val - pos.val := by
        rw [hskip, TcpLayerTopDataArriveText.cast_u64_usize diff (by
          rw [hdiffv, hn1v, Usize.max_def]
          rcases System.Platform.numBits_eq with h | h <;>
            simp only [Usize.numBits, UScalarTy.Usize_numBits_eq, h] <;> omega),
          hdiffv, hn1v]
      by_cases hsk : skip >= sg.text
      · -- Old text only: an ACK; the FIN taken when the text ends at RCV.NXT.
        have hskv : sg.text.val ≤ skip.val := hsk
        have htk : arrive.Conn.take_text iR iM eR eM c1 sg bytes pos =
            ok (decide (skip = sg.text), { c1 with incarnation.ack_owed := true }) := by
          unfold arrive.Conn.take_text
          simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
          change (if skip >= sg.text then _ else _) = _
          simp only [hsk, ↓reduceIte]
          try rfl
        rw [htk] at htake
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake).symm
        by_cases hse : skip = sg.text
        · have hsev : skip.val = sg.text.val := congrArg UScalar.val hse
          exact viaSame true rfl (decide_eq_true hse) (by omega)
        · exfalso
          exact viaHeld _ rfl (decide_eq_false hse)
            (by change c1.recv.fin = false; rw [hf1, hfresh])
            (by change c1.early.len.val ≤ (lwE.view c1.early.rows).length
                rw [hearly1]; exact hinv_early.len_le)
            (by change c1.recv.next.val < _; omega)
      · -- New text in order, ending at or before the kept FIN: `fin_here`.
        have hnew : c.recv.next.val < pos.val + sg.text.val := by
          have : ¬ sg.text.val ≤ skip.val := hsk
          omega
        have hfin0f : ((finFree sg).flags &&& arrive.FIN) = 0#u8 :=
          TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin _)
            (TcpLayerTopCloseArriveFinTake.finFree_fin sg)
        have hbF : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
          have h := (TcpLayerHas.has_eq sg.flags arrive.FIN).symm.trans
            (TcpLayerArrive.has_fin sg.flags)
          rw [TcpLayerArrive.ok_inj h]; exact hfin
        have hkept1 : TcpLayerArrive.KeptFin c1 := by
          unfold TcpLayerArrive.KeptFin
          rw [hn1, he1, hk1]
          exact hkept
        have hne1 : ¬ c1.early.len = 0#usize := by rw [hearly1]; exact hne0
        have hsplit := TcpLayerTopCloseArriveTextSpec.take_text_kept_fin_split iR iM eR eM lwB lwE
          c1 sg (finFree sg) bytes pos rfl rfl hfin0f hbF
          (by rw [hb1]; exact hwf_rx) (by rw [hearly1, hn1, he1]; exact hinv_early)
          (by rw [hb1, hn1, he1]; exact hwin_le_rm) (by omega) (by omega) hseg hkept1 hne1
          (by omega) (by omega)
        obtain ⟨X, hX, hXn, hXe, hXf, hXs, ⟨ao, tm, hXeq, htm⟩, hRing⟩ :=
          hsplit.1 (by rw [hk1]; exact hwithin)
        rw [hX] at htake
        obtain ⟨hw1, hZX⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake).symm
        subst hw1
        subst Y
        have hXf' : X.recv.fin = false := by rw [hXf, hf1, hfresh]
        have hXe' : X.recv.edge = c.recv.edge := by rw [hXe, he1]
        obtain ⟨hfr, hlen0⟩ := viaWhole rfl hXf' (by rw [hXn]; omega) hXe' (by rw [hXs, hs1])
        have hKeep : FinTakeKeep c X := by
          obtain ⟨tm1, tm2, tm3, tm4, tm5⟩ := htm
          rw [hXeq]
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
        have hXu : X.recv.unacknowledged =
            core.num.U8.saturating_add c.recv.unacknowledged 1#u8 := by
          rw [hXeq]
          change core.num.U8.saturating_add c1.recv.unacknowledged 1#u8 = _
          rw [hc1u]
        have hsat := TcpLayerTopCloseArriveFinTake.sat_add_one_bounds c.recv.unacknowledged
        refine ⟨X, hfr, hXn, by rw [hXn]; omega, hXe', hXf', by rw [hXs, hs1], htaken, hlen0,
          ?_, ?_, hKeep, Or.inr ⟨by rw [hXu]; exact hsat.1, by rw [hXu]; exact hsat.2⟩, ?_⟩
        · unfold TextFrame; rw [hXeq, hc1e]
        · unfold TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes at hRing ⊢
          rwa [hb1, hearly1, hn1, he1] at hRing
        · rw [hXeq]; exact hearly1
  · -- No text: the FIN at the segment's place.
    have htext0 : sg.text = 0#usize := by
      apply UScalar.eq_of_val_eq
      have : ¬ (0 < sg.text.val) := fun h => htx h
      have z : (0#usize : Usize).val = 0 := rfl
      omega
    have htv : sg.text.val = 0 := by rw [htext0]; rfl
    rw [TcpLayerTopCloseArriveFinTake.textStage_bare iR iM eR eM c1 sg bytes pos htext0] at hts
    by_cases hp : pos = c1.incarnation.recv.next
    · rw [ite_eq_left hp] at hts
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hts).symm
      have hpv : pos.val = c.recv.next.val := by
        rw [← hn1v]; exact congrArg UScalar.val hp
      exact viaSame c1.ack_owed rfl rfl (by omega)
    · rw [ite_eq_right hp] at hts
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hts).symm
      exfalso
      exact viaHeld _ rfl rfl (by change c1.recv.fin = false; rw [hf1, hfresh])
        (by change c1.early.len.val ≤ (lwE.view c1.early.rows).length
            rw [hearly1]; exact hinv_early.len_le)
        (by change c1.recv.next.val < _; omega)


/-- **A FIN taken on a row keeping one reaches RCV.NXT** (RFC 9293 section 3.10.7.4): on an
ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row that has not taken the peer's FIN and keeps one beyond
RCV.NXT, a FIN segment whose run leaves a row that has taken a FIN starts at or before RCV.NXT
and ends at or after it: text ahead of RCV.NXT is held, and a FIN after text not taken whole
(text ahead, old text ending below RCV.NXT, a bare FIN off RCV.NXT) goes to `hold_fin`, which
takes no FIN. -/
theorem kept_taken_reaches_next (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8) {c' : conn.Conn B E}
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hcms : ColdMaskSound c) (hwf_rx : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le_edge : c.recv.next.val ≤ c.recv.edge.val)
    (hedge_lt : c.recv.edge.val < seq.LIMIT.val)
    (hseg : sg.at.val + sg.text.val ≤ bytes.length) (htext_lt : sg.text.val < 2 ^ 62)
    (hkept : TcpLayerArrive.KeptFin c)
    (hrun : arrive.Conn.arrive_text iR iM eR eM c sg bytes = ok c')
    (htaken : c'.recv.fin = true) :
    TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ≤ c.recv.next.val ∧
      c.recv.next.val ≤ TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val := by
  have hkf1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1
  have hkf2 : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hnext_lt : c.recv.next.val < 2 ^ 62 := by omega
  obtain ⟨pos, hpos, hposv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hnext_lt)
  have hpos_near : pos.val ≤ c.recv.next.val + 2147483648 ∧
      c.recv.next.val ≤ pos.val + 2147483648 := by
    rw [hposv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist; split <;> omega
  have hfit : pos.val + sg.text.val < 2 ^ 64 := by omega
  rw [← hposv]
  have hstages := TcpLayerTopCloseArriveFinTake.arrive_text_stages iR iM eR eM c sg bytes pos
    hstate hsyn hpos
  have hbuf : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have h1 := hwf_rx.1
    have h2 := hwf_rx.2.1
    have h3 := TcpLayerTopDataRing.usize_max_le_u64_max
    simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h3
    omega
  obtain ⟨c1, hc1, hn1, he1, hb1, hearly1, hf1, hs1, hk1, hcms1, -⟩ :=
    TcpLayerTopCloseArriveFinTake.urgStep_frame iR iM eR eM c sg hcms (by omega) hbuf
  rw [hc1, bind_ok] at hstages
  rw [hstages] at hrun
  obtain ⟨⟨Y, whole⟩, hts, htail⟩ := TcpLayerArrive.bind_ok_inv hrun
  change (do
      let c3 ← finStep iR iM eR eM Y whole sg pos
      limitStep iR iM eR eM c3) = ok c' at htail
  have hn1v : c1.recv.next.val = c.recv.next.val := by rw [hn1]
  have he1v : c1.recv.edge.val = c.recv.edge.val := by rw [he1]
  have viaHeld : ∀ Z : conn.Conn B E, Y = Z → whole = false → Z.recv.fin = false →
      Z.early.len.val ≤ (lwE.view Z.early.rows).length → Z.recv.next.val < seq.LIMIT.val →
      False := by
    intro Z hY hw hZf hZl hZn
    subst hY hw
    have := held_tail_fin iR iM eR eM lwE Y c' sg pos hfin hfit hZl hZn htail
    rw [htaken, hZf] at this
    cases this
  have hc1fin : c1.recv.fin = false := by rw [hf1, hfresh]
  have hc1len : c1.early.len.val ≤ (lwE.view c1.early.rows).length := by
    rw [hearly1]; exact hinv_early.len_le
  by_cases htx : sg.text > 0#usize
  · have hopen : c1.recv.next.val < c1.recv.edge.val := by omega
    rw [TcpLayerTopCloseArriveFinTake.textStage_open iR iM eR eM c1 sg bytes pos htx hopen] at hts
    obtain ⟨⟨whole1, Z⟩, htake, hpair⟩ := TcpLayerArrive.bind_ok_inv hts
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hpair).symm
    by_cases hgt : pos > c1.recv.next
    · exfalso
      have hgtv : c.recv.next.val < pos.val := by rw [← hn1v]; exact hgt
      have hedge_u64 : c1.recv.edge.val ≤ U64.max := by
        have := c1.recv.edge.hBounds
        rw [U64.max_def]; simp only [U64.numBits, UScalarTy.numBits] at *; omega
      obtain ⟨c2, hc2, hc2eq, -, -, -, -, -, -, -, hinv2, -, -, -⟩ :=
        TcpLayerTopDataRunsMem.arrive_hold_early_bytes_spec lwB lwE c1 sg.at sg.text bytes pos
          c1.recv.next.val c1.recv.edge.val (by rw [hb1]; exact hwf_rx)
          (by rw [hearly1, hn1, he1]; exact hinv_early) (by omega) (Nat.le_refl _) (by omega)
          hseg (by rw [hb1, hn1, he1]; exact hwin_le_rm) rfl hedge_u64
      have htk : arrive.Conn.take_text iR iM eR eM c1 sg bytes pos = ok (false, c2) := by
        unfold arrive.Conn.take_text
        simp only [hgt, ↓reduceIte, hc2, bind_ok]
      rw [htk] at htake
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake)
      exact viaHeld _ rfl rfl (by rw [hc2eq, hf1, hfresh]) hinv2.len_le
        (by rw [hc2eq, hn1]; omega)
    · have hle_pos : pos.val ≤ c.recv.next.val := by
        have : ¬ c1.recv.next.val < pos.val := hgt
        omega
      refine ⟨hle_pos, ?_⟩
      obtain ⟨diff, hdiff, hdiffv, -⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.sub_spec (x := c1.recv.next) (y := pos) (by rw [hn1v]; exact hle_pos))
      set skip := UScalar.cast .Usize diff with hskip
      have hskipv : skip.val = c.recv.next.val - pos.val := by
        rw [hskip, TcpLayerTopDataArriveText.cast_u64_usize diff (by
          rw [hdiffv, hn1v, Usize.max_def]
          rcases System.Platform.numBits_eq with h | h <;>
            simp only [Usize.numBits, UScalarTy.Usize_numBits_eq, h] <;> omega),
          hdiffv, hn1v]
      by_cases hsk : skip >= sg.text
      · have hskv : sg.text.val ≤ skip.val := hsk
        have htk : arrive.Conn.take_text iR iM eR eM c1 sg bytes pos =
            ok (decide (skip = sg.text), { c1 with incarnation.ack_owed := true }) := by
          unfold arrive.Conn.take_text
          simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
          change (if skip >= sg.text then _ else _) = _
          simp only [hsk, ↓reduceIte]
          try rfl
        rw [htk] at htake
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj htake).symm
        by_cases hse : skip = sg.text
        · have hsev : skip.val = sg.text.val := congrArg UScalar.val hse
          omega
        · exfalso
          exact viaHeld _ rfl (decide_eq_false hse) hc1fin hc1len
            (by change c1.recv.next.val < _; omega)
      · have : ¬ sg.text.val ≤ skip.val := hsk
        omega
  · have htext0 : sg.text = 0#usize := by
      apply UScalar.eq_of_val_eq
      have : ¬ (0 < sg.text.val) := fun h => htx h
      have z : (0#usize : Usize).val = 0 := rfl
      omega
    have htv : sg.text.val = 0 := by rw [htext0]; rfl
    rw [TcpLayerTopCloseArriveFinTake.textStage_bare iR iM eR eM c1 sg bytes pos htext0] at hts
    by_cases hp : pos = c1.incarnation.recv.next
    · have hpv : pos.val = c.recv.next.val := by
        rw [← hn1v]; exact congrArg UScalar.val hp
      omega
    · rw [ite_eq_right hp] at hts
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hts).symm
      exfalso
      exact viaHeld _ rfl rfl hc1fin hc1len (by change c1.recv.next.val < _; omega)

end Kept

section Shape

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The receive tail of a FIN the run takes, on a row keeping no FIN or one at or after it**
(`KeptDirect`): `TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_fin`'s case (A), the text
taken in order to `x` and `arrive_fin` from `x`, for both rows (a row keeping a FIN:
`arrive_text_fin_taken_kept`). The FIN-free run `c0` is read on a row keeping no FIN; on one
keeping a FIN, `x` keeps the held runs, and keeps the count and timers of `c5` or counts the
text taken. -/
theorem open_tail_shape_fin_taken (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E}
    (hlo : 4294967296 ≤ c.recv.next.val) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hfin : s.header.flags.fin = true)
    (hverd : GoVerdict c s)
    (hrfin : c.recv.fin = false) (hdirect : KeptDirect c sg)
    (hne0 : TcpLayerArrive.KeptFin c → ¬ c.early.len = 0#usize)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (h2recv : c2.recv = c.recv) (hcms2 : ColdMaskSound c2)
    (htaken : c'.recv.fin = true) (ackKept : TcpLayerGoReplyOpen.AckKept c c2) :
    reply = .None ∧
    ∃ (c3 c4 c5 c0 c6 x : conn.Conn B E),
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (rxInWin c s = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((rxInWin c s = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (rxInWin c s = true → ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5) ∧
      ((rxInWin c s = true → ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧
      ColdMaskSound c5 ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      (¬ TcpLayerArrive.KeptFin c →
        arrive.Conn.arrive_text iR iM eR eM c5 (finFree sg) bytes = ok c0) ∧
      (¬ TcpLayerArrive.KeptFin c → ArriveTextOpenPost lwB lwE c5 c0 (finFree sg) bytes) ∧
      arrive.Conn.arrive_fin iR iM eR eM x = ok c6 ∧
      x.recv.next.val = TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ∧
      x.recv.next.val < c5.recv.edge.val ∧
      x.recv.edge = c5.recv.edge ∧ x.recv.fin = false ∧ x.state = c5.state ∧
      c6.recv.fin = true ∧ c6.early.len = 0#usize ∧ TextFrame c5 x ∧
      TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes iR iM eR eM lwB lwE c5 sg bytes
        (TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val) x.recv.next.val x.recv_buffer ∧
      FinTakeKeep c5 x ∧
      ((¬ TcpLayerArrive.KeptFin c ∧ x.recv = c0.recv ∧ x.timers = c0.timers) ∨
        (x.recv.unacknowledged = c5.recv.unacknowledged ∧ x.timers = c5.timers) ∨
        (0 < x.recv.unacknowledged.val ∧
          x.recv.unacknowledged.val ≤ c5.recv.unacknowledged.val + 1)) ∧
      (TcpLayerArrive.KeptFin c → c6.early.rows = c5.early.rows) ∧
      ((rxInWin c s = true ∧ ∃ u : U64, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u }) ∨
       (rxInWin c s = false ∧ TcpLayerGoReply.AnsweredOutside c s c6 c')) := by
  by_cases hk : TcpLayerArrive.KeptFin c
  · -- A kept FIN at or after the segment's: `arrive_text_fin_taken_kept`.
    have hwithin : TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ≤
        c.recv_cold.early_fin.val := by
      rcases hdirect with h | ⟨-, h⟩
      · exact absurd hk h
      · exact h
    obtain ⟨hreply, c3, c4, c5, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, -, a13⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_any lwB lwE hlo hlim hwnd hwf hruns hroom
        hle hedge hnot hseg hrst hsyn hack hverd hrfin hbytes hgo hrun h2st h2recv (fun _ => hcms2)
        ackKept
    obtain ⟨-, -, -, -, -, -, -, -, h5sound, -⟩ :=
      pre_text_shape_any (iR := iR) (iM := iM) (eR := eR) (eM := eM) (c2 := c2)
        (isAcc := rxInWin c s) (by rw [h2recv]; exact hlim) a1 a2 a3 a4 a5
    have hcms5 : ColdMaskSound c5 := h5sound hcms2
    have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
    have hmin : min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
        c.recv.edge.val := by omega
    rw [hmin] at hruns
    have h6fin : c6.recv.fin = true := by
      rcases a13 with ⟨-, u, -, h⟩ | ⟨-, left⟩
      · rw [h] at htaken; exact htaken
      · rw [left.row] at htaken; exact htaken
    have hk5 : TcpLayerArrive.KeptFin c5 := by
      change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
        c5.recv_cold.early_fin.val < c5.recv.edge.val
      rw [a7, a10]; exact hk
    obtain ⟨x, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12, hx13⟩ :=
      arrive_text_fin_taken_kept iR iM eR eM lwB lwE c5 sg bytes
        (by rw [a6]; exact h2st) (by rw [a7]; exact hrfin) (by rw [← hfl]; exact hfin)
        (by rw [← hfl]; exact hsyn) hcms5 (by rw [a8]; exact hwf) (by rw [a9, a7]; exact hruns)
        (by rw [a7, a8]; exact hroom) (by rw [a7]; exact hle) (by rw [a7]; exact hedge) hbytes
        (by have := hseg.text_le; omega) hk5 (by rw [a9]; exact hne0 hk)
        (by rw [a7, a10]; exact hwithin) a11 h6fin
    exact ⟨hreply, c3, c4, c5, c5, c6, x, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hcms5, a11,
      fun h => absurd hk h, fun h => absurd hk h, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9,
      hx10, hx11, hx12.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)),
      fun _ => (arrive_fin_rows (iR := iR) (iM := iM) (eR := eR) (eM := eM)
        (by rw [hx6, a6]; exact h2st) hx5
        (by rw [a7] at hx3; have := hx3; omega) hx1).trans (by rw [hx13]), a13⟩
  · -- No kept FIN: `open_tail_shape_fin`, case (A); (B) and (C) leave the FIN untaken.
    obtain ⟨hreply, c3, c4, c5, c0, c6, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hcms5, a11, h0run,
        hpost0, -, hcase, a13⟩ :=
      TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_fin lwB lwE hlo hlim hwnd hwf hruns hroom
        hle hedge hnot hseg hrst hsyn hack hfin hverd hrfin hk hbytes hgo hrun h2st h2recv hcms2
        ackKept
    have h6fin : c6.recv.fin = true := by
      rcases a13 with ⟨-, u, -, h⟩ | ⟨-, left⟩
      · rw [h] at htaken; exact htaken
      · rw [left.row] at htaken; exact htaken
    have hf0 : c0.recv.fin = false := by
      have hp := hpost0
      dsimp only [ArriveTextOpenPost] at hp
      obtain ⟨heq0, -⟩ := hp
      rw [heq0, a7]; exact hrfin
    rcases hcase with ⟨x, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11, hx12⟩ |
        ⟨-, -, rfl⟩ | ⟨-, -, held⟩
    swap
    · simp only at h6fin; rw [hf0] at h6fin; cases h6fin
    swap
    · obtain ⟨-, -, -, -, -, -, hf, -, -⟩ :=
        TcpLayerTopCloseArriveFinTake.finHeldBoard_frame _ _ _ _ lwE held
      rw [hf, hf0] at h6fin; cases h6fin
    exact ⟨hreply, c3, c4, c5, c0, c6, x, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hcms5, a11,
      fun _ => h0run, fun _ => hpost0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, hx10, hx11,
      hx12.elim (fun h => Or.inl ⟨hk, h⟩) (fun h => Or.inr (Or.inr h)), fun h => absurd h hk, a13⟩

end Shape

end TcpLayerTopCloseArriveFinTakeKept

#print axioms TcpLayerTopCloseArriveFinTakeKept.arrive_text_fin_taken_kept
#print axioms TcpLayerTopCloseArriveFinTakeKept.open_tail_shape_fin_taken
#print axioms TcpLayerTopCloseArriveFinTakeKept.kept_taken_reaches_next
