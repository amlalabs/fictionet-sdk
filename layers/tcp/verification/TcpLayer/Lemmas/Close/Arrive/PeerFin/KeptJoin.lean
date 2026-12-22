import TcpLayer.Effect.Arrive.NoteUrgent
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
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveFinOpenUnack
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Arrive
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.KeptFinSplit
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

/-! # A peer FIN past the kept one, on text that joins the held runs

Case (4)(iii) of the peer-`<FIN>` receive: the row keeps the peer's FIN at `kf` beyond RCV.NXT
(`KeptFin`, held at the end of a run), and a segment with FIN brings text from at or before
RCV.NXT past `kf`. `take_text` cuts the text at `kf` (`fin_room`, arrive.rs), so the segment is
never `fin_here`; the held runs join and `join_early_held` takes the kept FIN. The text is then
not taken whole, and `hold_fin` at the segment's FIN, past the FIN just taken, holds nothing. So
`arrive_text` runs as it would on the same segment without its FIN (`finFree`): the FIN past the
kept one is ignored (RFC 9293 section 3.10.7.4: the earliest FIN ends the stream).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopDataRunsMem
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinKeptJoin

section Native

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- **`arrive_text` reads a FIN past the kept one as no FIN.** On an ESTABLISHED, FIN-WAIT-1
or FIN-WAIT-2 row keeping the peer's FIN at `kf` (`KeptFin`, at the end of a held run), a
segment without SYN, with FIN, whose text starts at or before RCV.NXT and ends past `kf`
runs `arrive_text` exactly as the same segment without its FIN (`finFree`). -/
theorem arrive_text_fin_past_kept (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok pos)
    (hcms : ColdMaskSound c) (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hfresh : c.recv.fin = false) (hkept : TcpLayerArrive.KeptFin c)
    (hbacked : ∃ r ∈ boardOf (lwE.view c.early.rows) c.early.len,
      r.2 = c.recv_cold.early_fin.val)
    (hin : pos.val ≤ c.recv.next.val)
    (hpast : c.recv_cold.early_fin.val < pos.val + sg.text.val)
    (htext : sg.text.val < 2 ^ 62) :
    arrive.Conn.arrive_text iR iM eR eM c sg bytes =
      arrive.Conn.arrive_text iR iM eR eM c (TcpLayerTopCloseArriveFinTake.finFree sg) bytes := by
  have hkf1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1
  have hkf2 : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2
  have hsynF : (TcpProtoSpec.Flags.ofNat (TcpLayerTopCloseArriveFinTake.finFree sg).flags.val).syn =
      false := by rw [TcpLayerTopCloseArriveFinTake.finFree_syn]; exact hsyn
  rw [TcpLayerTopCloseArriveFinTake.arrive_text_stages iR iM eR eM c sg bytes pos hstate hsyn hpos,
    TcpLayerTopCloseArriveFinTake.arrive_text_stages iR iM eR eM c
      (TcpLayerTopCloseArriveFinTake.finFree sg) bytes pos hstate hsynF hpos,
    TcpLayerTopCloseArriveFinTake.urgStep_finFree]
  have hbuf : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
    have h1 := hwf.1
    have h2 := hwf.2.1
    have h3 := TcpLayerTopDataRing.usize_max_le_u64_max
    simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h3
    omega
  obtain ⟨c1, hc1, hn1, he1, hb1, hearly1, hf1, hs1, hk1, hcms1, -⟩ :=
    TcpLayerTopCloseArriveFinTake.urgStep_frame iR iM eR eM c sg hcms (by omega) hbuf
  rw [hc1, bind_ok, bind_ok]
  have hn1v : c1.recv.next.val = c.recv.next.val := by rw [hn1]
  have he1v : c1.recv.edge.val = c.recv.edge.val := by rw [he1]
  have hk1v : c1.recv_cold.early_fin.val = c.recv_cold.early_fin.val := by rw [hk1]
  have htx : sg.text > 0#usize := by
    change 0 < sg.text.val
    omega
  have hopen : c1.recv.next.val < c1.recv.edge.val := by omega
  rw [TcpLayerTopCloseArriveFinTake.textStage_open iR iM eR eM c1 sg bytes pos htx hopen,
    TcpLayerTopCloseArriveFinTake.textStage_open iR iM eR eM c1
      (TcpLayerTopCloseArriveFinTake.finFree sg) bytes pos htx hopen]
  have hfin0f : ((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.FIN) = 0#u8 :=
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
  obtain ⟨rk, hrk, hrk2⟩ := hbacked
  have hne0 : ¬ c1.early.len = 0#usize := by
    intro h0
    rw [hearly1] at h0
    have : boardOf (lwE.view c.early.rows) c.early.len = [] := by rw [h0]; exact boardOf_zero
    rw [this] at hrk
    cases hrk
  have hsplit := TcpLayerTopCloseArriveTextSpec.take_text_kept_fin_split iR iM eR eM lwB lwE c1 sg
    (TcpLayerTopCloseArriveFinTake.finFree sg) bytes pos rfl rfl hfin0f hbF
    (by rw [hb1]; exact hwf) (by rw [hearly1, hn1, he1]; exact hruns)
    (by rw [hb1, hn1, he1]; exact hroom) (by omega) (by omega) hbytes hkept1 hne0
    (by omega) (by omega)
  obtain ⟨heq, hwhole⟩ := hsplit.2 (by omega)
  rw [heq]
  have hroomE : min c1.recv.edge.val (c1.recv.next.val +
      ((lwB.view c1.recv_buffer.storage).length - c1.recv_buffer.len.val)) =
      c1.recv.edge.val := by rw [hb1, hn1, he1]; omega
  have hrk' : rk ∈ boardOf (lwE.view c1.early.rows) c1.early.len := by
    rw [hearly1]; exact hrk
  have hrk2' : rk.2 = c1.recv_cold.early_fin.val := by rw [hk1]; exact hrk2
  have hrkw := hruns.within rk hrk
  have hrk1 := TcpLayerTopDataRunsMem.apart_mem_lt hruns.apart hrk
  obtain ⟨wh, beforeFin, afterFin, final, took, finish, atFin, bstate, -, -, ffin, fnext, -,
      -, fearly, bfin, -⟩ :=
    TcpLayerTopCloseArriveTextSpec.take_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE c1
      (TcpLayerTopCloseArriveFinTake.finFree sg) bytes pos c1.recv.next.val
      (by rw [hb1]; exact hwf) (by rw [hroomE, hearly1, hn1, he1]; exact hruns) hkept1
      (by omega) (by rw [hf1]; exact hfresh) (by omega) (by change _ < sg.text.val; omega)
      hfin0f hbytes ⟨rk, hrk', hrk2', by
        rw [hk1, hn1, hb1]
        have hft : (TcpLayerTopCloseArriveFinTake.finFree sg).text.val = sg.text.val := rfl
        rw [hft, he1v]
        have hm : c.recv_cold.early_fin.val - c.recv.next.val ≤
            min (min (min (sg.text.val - (c.recv.next.val - pos.val))
              (c.recv.edge.val - c.recv.next.val))
              ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
              (c.recv_cold.early_fin.val - c.recv.next.val) := by
          refine Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨Nat.le_min.mpr ⟨by omega, by omega⟩, by omega⟩,
            Nat.le_refl _⟩
        omega⟩
  have hw : wh = false := hwhole wh final took
  rw [took, hw]
  simp only [bind_ok, uncurry_apply_pair]
  have hbst : beforeFin.state = .Established ∨ beforeFin.state = .FinWait1 ∨
      beforeFin.state = .FinWait2 := by rw [bstate, hs1]; exact hstate
  have hafter := (TcpLayerTopCloseArriveTextSpec.arrive_fin_open_receive_storage hbst bfin
    (by rw [atFin, hk1]; omega) finish).2
  have hXe : final.early.len = 0#usize := by rw [fearly]; exact hafter
  rw [TcpLayerTopCloseArriveFinTake.finStep_nofin iR iM eR eM final false
    (TcpLayerTopCloseArriveFinTake.finFree sg) pos (TcpLayerTopCloseArriveFinTake.finFree_fin sg)]
  have hfit : pos.val + sg.text.val < 2 ^ 64 := by
    have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
    omega
  obtain ⟨fin, -, hst⟩ := TcpLayerTopCloseArriveFinTake.finStep_held iR iM eR eM final sg pos hfin hfit
  rw [hst]
  have hlen0 : final.early.len.val ≤ (lwE.view final.early.rows).length := by
    rw [hXe]; exact Nat.zero_le _
  obtain ⟨X, hhold, hcases⟩ := TcpLayerTier1.hold_fin_exact iR iM lwE final fin hlen0
  rw [hhold]
  rcases hcases with ⟨rfl, -⟩ | ⟨-, -, -, index, run, hidx, -⟩
  · rfl
  · exfalso
    have h0 : final.early.len.val = 0 := by rw [hXe]; rfl
    omega

#print axioms arrive_text_fin_past_kept

theorem finFree_and_urg (sg : arrive.Seg) :
    ((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.URG) = (sg.flags &&& arrive.URG) := by
  apply UScalar.eq_of_val_eq
  show ((sg.flags &&& 254#u8) &&& arrive.URG).val = _
  rw [UScalar.val_and, UScalar.val_and, UScalar.val_and, Nat.and_assoc]
  congr 1
  rewrite [arrive.URG_eq]
  decide

theorem finFree_and_syn (sg : arrive.Seg) :
    ((TcpLayerTopCloseArriveFinTake.finFree sg).flags &&& arrive.SYN) = (sg.flags &&& arrive.SYN) := by
  apply UScalar.eq_of_val_eq
  show ((sg.flags &&& 254#u8) &&& arrive.SYN).val = _
  rw [UScalar.val_and, UScalar.val_and, UScalar.val_and, Nat.and_assoc]
  congr 1
  rewrite [arrive.SYN_eq]
  decide

/-- The FIN of a segment past the FIN the row keeps (`KeptFin`), with no SYN, the window's room
at least the window (the row's own bound): the case `arrive_text_reaches_backed_fin_past` adds to
`arrive_text_reaches_backed_fin_with_bytes`. -/
def FinPastKept (lwB : PoolProofs.Lawful iR iM) (c : conn.Conn B E) (seg : arrive.Seg)
    (textPos : U64) : Prop :=
  (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true ∧
    (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false ∧
    c.recv_cold.early_fin.val < textPos.val + seg.text.val ∧
    c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val ∧
    seg.text.val < 2 ^ 62

/-- **`arrive_text_reaches_backed_fin_with_bytes` for a segment without FIN or with a FIN past
the kept one** (`FinPastKept`): the run is the FIN-free one (`arrive_text_fin_past_kept`). -/
theorem arrive_text_reaches_backed_fin_past (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position textPos : U64)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (mask : ColdMaskSound c) (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (positionRun : seq.lift_seq c.recv.next seg.seq = ok position)
    (textPosRun : position + core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8) = ok textPos)
    (inOrder : textPos.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPos.val < seg.text.val)
    (finOk : (seg.flags &&& arrive.FIN) = 0#u8 ∨ FinPastKept iR iM lwB c seg textPos)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (backed : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧
      run.1 ≤ c.recv.next.val + min
        (min (min (seg.text.val - (c.recv.next.val - textPos.val)) (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ (beforeFin afterFin final : conn.Conn B E),
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧
      TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin seg bytes textPos ∧
      final.recv_buffer = beforeFin.recv_buffer ∧ final.early.len = 0#usize ∧
      final.recv.edge = c.recv.edge ∧ final.recv.irs = c.recv.irs ∧
      (c.state = .Established → final.state = .CloseWait ∧ final.ack_owed = true ∧
        final.send = c.send ∧ final.congestion = c.congestion) ∧
      (∃ u : conn.Conn B E,
        (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
          arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok u ∧
        u = { c with
          incarnation.cold_mask := u.cold_mask,
          incarnation.recv := { c.recv with urgent := u.recv.urgent },
          reports := u.reports, incarnation.recv_cold := u.recv_cold } ∧
        ((seg.flags &&& arrive.URG) = 0#u8 → u = c) ∧
        beforeFin = { u with
          incarnation.ack_owed := true
          incarnation.cold_mask := beforeFin.cold_mask
          incarnation.recv := { u.recv with next := beforeFin.recv.next },
          recv_buffer := beforeFin.recv_buffer, early := beforeFin.early } ∧
        (lwE.view beforeFin.early.rows).length = (lwE.view c.early.rows).length) ∧
      ∃ (ao : Bool) (tm : conn.Timers),
        final = { afterFin with
          changed := true, incarnation.ack_owed := ao, incarnation.timers := tm,
          incarnation.recv := { afterFin.recv with
            unacknowledged := core.num.U8.saturating_add afterFin.recv.unacknowledged 1#u8 } } ∧
        tm.retransmit = afterFin.timers.retransmit ∧ tm.time_wait = afterFin.timers.time_wait ∧
        tm.persist = afterFin.timers.persist ∧ tm.idle = afterFin.timers.idle ∧
        (tm.wake.val = min tm.retransmit.val
          (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
         tm = afterFin.timers) := by
  rcases finOk with noNewFin | ⟨hfin, hsyn, hpast, hroom, htext⟩
  · exact TcpLayerTopCloseArriveTextSpec.arrive_text_reaches_backed_fin_with_bytes iR iM eR eM
      lwB lwE c seg bytes position textPos c.recv.next.val state mask ringWf runs kept edge fresh
      positionRun textPosRun inOrder newText noNewFin fit backed
  have hsyn0 : (seg.flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn seg.flags) hsyn
  have hpos : textPos = position := by
    rw [hsyn0] at textPosRun
    have h0 : (core.convert.num.FromU64Bool.from ((0#u8 : U8) != 0#u8)).val = 0 := rfl
    have hpb : position.val + (core.convert.num.FromU64Bool.from ((0#u8 : U8) != 0#u8)).val ≤
        UScalar.max UScalarTy.U64 := by rw [h0]; have := position.hBounds; scalar_tac
    obtain ⟨tp, htp, htpv⟩ := TcpLayerAcceptable.ok_of_spec (UScalar.add_spec hpb)
    rw [htp] at textPosRun
    obtain rfl := TcpLayerArrive.ok_inj textPosRun
    exact UScalar.eq_of_val_eq (by rw [htpv, h0]; rfl)
  subst hpos
  have hroomE : min c.recv.edge.val (c.recv.next.val +
      ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) = c.recv.edge.val := by
    have := kept.1; have := kept.2; omega
  have hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val c.recv.edge.val := by
    rw [← hroomE]; exact runs
  obtain ⟨rk, hrk, hrk2, -⟩ := id backed
  have heq := arrive_text_fin_past_kept iR iM eR eM lwB lwE c seg bytes textPos state hsyn hfin
    positionRun mask ringWf hruns hroom (kept.1.trans kept.2.le) edge fit fresh
    kept ⟨rk, hrk, hrk2⟩ inOrder hpast htext
  have hfin0f : ((TcpLayerTopCloseArriveFinTake.finFree seg).flags &&& arrive.FIN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin _)
      (TcpLayerTopCloseArriveFinTake.finFree_fin seg)
  obtain ⟨beforeFin, afterFin, final, hrun, hfinish, hat, hst, hsend, hnow, hffin, hfnext, hbytes,
      hring, hempty, hedge', hirs, hest, ⟨u, hu, hushape, hu0, hbf, hlen⟩, rest⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_reaches_backed_fin_with_bytes iR iM eR eM
      lwB lwE c (TcpLayerTopCloseArriveFinTake.finFree seg) bytes textPos textPos c.recv.next.val
      state mask ringWf runs kept edge fresh positionRun
      (by rw [finFree_and_syn]; exact textPosRun) inOrder newText hfin0f fit backed
  refine ⟨beforeFin, afterFin, final, heq.trans hrun, hfinish, hat, hst, hsend, hnow, hffin,
    hfnext, hbytes, hring, hempty, hedge', hirs, hest, ⟨u, ?_, hushape, ?_, hbf, hlen⟩, rest⟩
  · rw [finFree_and_urg] at hu
    unfold TcpLayerTopCloseArriveFinTake.finFree at hu
    rw [TcpEffect.note_urgent_flags] at hu
    exact hu
  · intro h0
    exact hu0 (by rw [finFree_and_urg]; exact h0)

#print axioms arrive_text_reaches_backed_fin_past

/-- The text position of a segment without SYN is SEG.SEQ lifted to RCV.NXT. -/
theorem textPosition_val_of_lift {c : conn.Conn B E} {sg : arrive.Seg} {position textPosition : U64}
    (hB2 : c.recv.next.val < 2 ^ 62)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (noSynBit : (sg.flags &&& arrive.SYN) = 0#u8) :
    textPosition.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val := by
  obtain ⟨p0, run0, value0⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hB2)
  rw [lifted] at run0
  rw [← TcpLayerArrive.ok_inj run0] at value0
  rw [noSynBit] at textLifted
  change position + 0#u64 = ok textPosition at textLifted
  obtain ⟨sum, run, value⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.add_spec (x := position) (y := 0#u64) (by
      have zero : (0#u64).val = 0 := rfl
      rw [zero, Nat.add_zero]
      scalar_tac))
  rw [textLifted] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  have zero : (0#u64).val = 0 := rfl
  rw [value, zero, Nat.add_zero]
  exact value0

/-- A FIN that is absent or past the kept one, read for the text stage: no FIN, or `FinPastKept`. -/
theorem KeptFinOk.native (lwB : PoolProofs.Lawful iR iM) {c : conn.Conn B E} {sg : arrive.Seg}
    {fin : Bool} {textPosition : U64}
    (h : fin = false ∨ (fin = true ∧ c.recv_cold.early_fin.val <
      TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val))
    (hfl : fin = (TcpProtoSpec.Flags.ofNat sg.flags.val).fin)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hpos : textPosition.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (htext : sg.text.val < 2 ^ 62) :
    (sg.flags &&& arrive.FIN) = 0#u8 ∨ FinPastKept iR iM lwB c sg textPosition := by
  rcases h with h0 | ⟨h1, hp⟩
  · exact Or.inl (TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
      (by rw [← hfl]; exact h0))
  · exact Or.inr ⟨by rw [← hfl]; exact h1, hsyn, by rw [hpos]; exact hp, hroom, htext⟩

#print axioms KeptFinOk.native

/-- `KeptFinOk` read for the text stage on the kept-join receive geometry (text from at or before
RCV.NXT past it): no FIN, or a FIN past the kept one (`FinPastKept`). -/
theorem KeptFinOk.native_seg (lwB : PoolProofs.Lawful iR iM) {c c' : conn.Conn B E}
    {sg : arrive.Seg} {s : TcpProtoSpec.Segment} {position textPosition : U64}
    (h : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg s)
    (kept : TcpLayerArrive.KeptFin c)
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg s)
    (hsyn : s.header.flags.syn = false)
    (hlim : c.recv.next.val < seq.LIMIT.val)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (htext : sg.text.val < 2 ^ 62) :
    (sg.flags &&& arrive.FIN) = 0#u8 ∨ FinPastKept iR iM lwB c sg textPosition := by
  have hfl : s.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hseg.flags
  have hsyn' : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at hlim
    exact hlim
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  exact KeptFinOk.native iR iM lwB
    (h.cases_join kept hseg hB2 hsyn0 lifted textLifted inOrder newText)
    (congrArg TcpProtoSpec.Flags.fin hfl) hsyn'
    (textPosition_val_of_lift hB2 lifted textLifted hsyn0) hroom htext

end Native

/-- `KeptFinOk` read for the receive log on the kept-join receive geometry: no FIN, or a FIN past
the kept one after text from at or before RCV.NXT. -/
theorem KeptFinOk.spec {B E : Type} {c c' : conn.Conn B E} {sg : arrive.Seg}
    {s : TcpProtoSpec.Segment} {position textPosition : U64}
    (h : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg s) (kept : TcpLayerArrive.KeptFin c)
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel sg s)
    (hB2 : c.recv.next.val < 2 ^ 62) (hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8)
    (hl : seq.lift_seq c.recv.next sg.seq = ok position)
    (ht : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (h1 : textPosition.val ≤ c.recv.next.val) (h2 : c.recv.next.val - textPosition.val < sg.text.val) :
    s.header.flags.fin = false ∨ (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val ≤ c.recv.next.val ∧
      c.recv_cold.early_fin.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val) := by
  have hpos := textPosition_val_of_lift hB2 hl ht hsyn0
  exact (h.cases_join kept hseg hB2 hsyn0 hl ht h1 h2).imp id
    (fun ⟨_, hp⟩ => ⟨by rw [← hpos]; exact h1, hp⟩)

end TcpLayerTopCloseArrivePeerFinKeptJoin
