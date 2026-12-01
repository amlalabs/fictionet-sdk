import TcpLayerTopCloseArrivePeerFinInputs
import TcpLayerTopCloseArrivePeerFinQueue
import TcpLayerTopHandshakeSynRecvGoTail

/-! # A peer FIN taken in order, with or without text (`TcpLayerTopCloseArrivePeerFinInOrder`)

RFC 9293 section 3.10.7.4. On an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row that
has not taken the peer's FIN and keeps none, an acceptable segment with FIN
whose text reaches RCV.NXT and fits below the window's edge is taken whole
(seventh check), then its FIN at the new RCV.NXT (eighth check). This is case
(A) of `TcpLayerTopCloseArriveFinTake.arrive_text_fin_board`; the processed
row has taken the peer's FIN (`c'.recv.fin = true`), which selects it: in (B)
and (C) the row is the FIN-free one, which has not.

`peerFin_in_order_step` is the native step of every such arrival, the shared
stage of the four state moves (ESTABLISHED -> CLOSE-WAIT, FIN-WAIT-1 ->
CLOSING or TIME-WAIT, FIN-WAIT-2 -> TIME-WAIT). The bare FIN at RCV.NXT is its
case without text.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopCloseArriveFinTake (finFree TextFrame FinTakeKeep)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep)
open TcpLayerTopCloseArriveFinStep (FinTaken)
open TcpLayerTopDataProcText (ArriveTextOpenPost)

set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinInOrder

/-- **The native step of a peer FIN taken in order** (case (A) of
`arrive_text_fin_board`; see the module comment), past the ACK check: the
steps before the text stage (`open_tail_shape_fin`), the text taken whole to
`y` (RCV.NXT at the FIN, `TextFrame`, `FinTakeKeep`, the octets written),
`arrive_fin` from `y`, and the processed row: `c6` up to `owes`, with the
send side, congestion and timers state of the ACK check (`FinTailKeep c2 c'`),
RCV.NXT past the text and the FIN, the FIN taken, no run held, an ACK owed,
its close report kept (any URG) and the ring `y` wrote. -/
theorem peerFin_in_order_step {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htaken : c'.recv.fin = true) :
    ∃ c3 c4 c5 c0 y c6 : conn.Conn Bf Rn,
      -- the steps before the text stage
      alive.Conn.heard mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c2 c2.now = ok c3 ∧
      (c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c3 sg = ok c4) ∧
      (c3.agreed.stamps = .Off → c4 = c3) ∧
      (ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5) ∧
      ((ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧ ColdMaskSound c5 ∧
      c5.send = c2.send ∧ c5.now = c.now ∧ c5.reports = c.reports ∧ FinTailKeep c2 c5 ∧
      -- the text stage: the FIN-free run `c0`, the text taken whole to `y`
      arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 (finFree sg) bytes = ok c0 ∧
      ArriveTextOpenPost (bufLaw laws) (runsLaw laws) c5 c0 (finFree sg) bytes ∧
      y.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
      y.recv.next.val < c.recv.edge.val ∧ y.recv.edge = c.recv.edge ∧ y.recv.fin = false ∧
      y.state = c2.state ∧ TextFrame c5 y ∧ FinTakeKeep c5 y ∧
      TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) (runsLaw laws) c5 sg bytes
        (TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val) y.recv.next.val y.recv_buffer ∧
      ((y.recv = c0.recv ∧ y.timers = c0.timers) ∨
        (0 < y.recv.unacknowledged.val ∧
          y.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1)) ∧
      -- the FIN step
      arrive.Conn.arrive_fin mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst y = ok c6 ∧
      FinTaken y c6 ∧ FinTailKeep y c6 ∧ c6.early.len = 0#usize ∧ c6.reports = y.reports ∧
      c6.recv_buffer = y.recv_buffer ∧
      -- the processed row
      c' = { c6 with owes := c'.owes } ∧ FinTailKeep c2 c' ∧
      c'.state = c6.state ∧ c'.ack_owed = true ∧ c'.owes = true ∧
      c'.recv.next.val = TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val + 1 ∧
      c'.recv.edge = c.recv.edge ∧ c'.early.len = 0#usize ∧ c'.reports.close = c.reports.close ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      c'.recv_buffer = y.recv_buffer := by
  have hopen : IsOpenDataState c.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hopen
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hle, -, -, hedge, -, -, -, -, -, -,
    -, -, -, -, -, hroom, -⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hnot := TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hmatch0.early_above_next hft)
  obtain ⟨ack, hlift, hlo, hhi⟩ :=
    TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨_, hst2, hrecv2, _, _, _, _, hnow2, hrep2⟩ :=
    TcpLayerTopCloseArrivePeerFin.open_data_ack_go_fields hopen
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot)
      (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
  obtain ⟨hcms2, h2recv, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) env hgo
  have h2st' : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
    · rw [e]; exact hst
    · exact Or.inr (Or.inr e)
    · rcases hst with e' | e' | e' <;> rw [e'] at e <;> cases e
  have hverdG : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c arv.segment := Or.inl hverd
  obtain ⟨-, c3, c4, c5, c0, c6, a1, a2, a3, a4, a5, h5st, h5recv, h5buf, h5early, h5fin, hcms5,
    hrun6, hrun0, hpost0, -, hcase, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape_fin (bufLaw laws) (runsLaw laws)
      env.next_lo env.next_lim env.wnd_le hwf.1 hwf.2.2.2.2.2.2.2.1 hroom hle hedge' hnot hseg
      hrst hsyn hack hfin hverdG hfresh hnoKept hbytes hgo hrun h2st' h2recv hcms2
  have hin : rxInWin c arv.segment = true := rxInWin_of_accept hverd
  obtain ⟨u, -, hc'eq⟩ : ∃ u : U64, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c6 = ok u ∧
      c' = { c6 with owes := c6.owes || TcpLayerTopDataGeneralGo.tailOwes c6 u } := by
    rcases hfinal with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [hin] at h; cases h
  have hc'shape : c' = { c6 with owes := c'.owes } := by rw [hc'eq]
  have h6fin : c6.recv.fin = true := by rw [hc'eq] at htaken; exact htaken
  -- (B) and (C) leave the FIN-free row's receive side, which has not taken the FIN.
  have hf0 : c0.recv.fin = false := by
    have hp := hpost0
    dsimp only [ArriveTextOpenPost] at hp
    obtain ⟨heq0, -⟩ := hp
    rw [heq0, h5recv]; exact hfresh
  obtain ⟨y, hyfin, hynext, hylt, hyedge, hyfresh, hyst, -, -, hyT, hyB, hyK, hyU⟩ :
      ∃ y, arrive.Conn.arrive_fin mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst y = ok c6 ∧
      y.recv.next.val = TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val + sg.text.val ∧
      y.recv.next.val < c5.recv.edge.val ∧
      y.recv.edge = c5.recv.edge ∧ y.recv.fin = false ∧ y.state = c5.state ∧
      c6.recv.fin = true ∧ c6.early.len = 0#usize ∧ TextFrame c5 y ∧
      TcpLayerTopCloseArriveTextSpec.FinTextReceiveBytes mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) (runsLaw laws) c5 sg bytes
        (TcpLayerAcceptable.lifted c5.recv.next.val sg.seq.val) y.recv.next.val y.recv_buffer ∧
      FinTakeKeep c5 y ∧
      ((y.recv = c0.recv ∧ y.timers = c0.timers) ∨
        (0 < y.recv.unacknowledged.val ∧
          y.recv.unacknowledged.val ≤ c5.recv.unacknowledged.val + 1)) := by
    rcases hcase with hA | ⟨-, -, rfl⟩ | ⟨-, -, held⟩
    · exact hA
    · simp only at h6fin; rw [hf0] at h6fin; cases h6fin
    · obtain ⟨-, -, -, -, -, -, hf, -, -⟩ :=
        TcpLayerTopCloseArriveFinTake.finHeldBoard_frame _ _ _ _ (runsLaw laws) held
      rw [hf, hf0] at h6fin; cases h6fin
  rw [h5recv] at hynext hylt hyedge hyB hyU
  obtain ⟨hc5shape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [h2recv]; exact env.next_lim) a1 a2 a3 a4 a5
  have hsend5 : c5.send = c2.send := by rw [hc5shape]
  have hnow5 : c5.now = c.now := by rw [hc5shape]; exact hnow2
  have hrep5 : c5.reports = c.reports := by rw [hc5shape]; exact hrep2
  have hkeep25 : FinTailKeep c2 c5 := by
    rw [hc5shape]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hkeep5y : FinTailKeep c5 y := by
    rw [hyT]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hyst2 : y.state = c2.state := hyst.trans h5st
  have hyopen : y.state = .Established ∨ y.state = .FinWait1 ∨ y.state = .FinWait2 := by
    rw [hyst2]; exact h2st'
  have hylim : y.recv.next.val < seq.LIMIT.val := by omega
  obtain ⟨c6'', hrun'', -, hfreshSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    y hylim
  rw [hyfin] at hrun''
  obtain rfl := TcpLayerArrive.ok_inj hrun''
  obtain ⟨next1, hnv, _, -, -, hestF, hfw1F, hfw2F, -⟩ := hfreshSpec hyfresh
  have h6info : FinTaken y c6 ∧ FinTailKeep y c6 ∧ c6.state ≠ .Closed ∧
      c6.early.len = 0#usize ∧ c6.reports = y.reports ∧ c6.recv_buffer = y.recv_buffer ∧
      c6.recv.edge = y.recv.edge := by
    rcases hyopen with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      cases hid : y.idle with
      | Off =>
        have e := hoff hid
        exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
          by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
      | On =>
        obtain ⟨_, _, e, -⟩ := hon hid
        exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
          by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hf : y.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hf)
        cases hid : y.idle with
        | Off =>
          have e := hoff hid
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
        | On =>
          obtain ⟨_, _, e, -⟩ := hon hid
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hf)
        cases hid : y.idle with
        | Off =>
          have e := hoff hid
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
        | On =>
          obtain ⟨_, _, e, -⟩ := hon hid
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
      | Sent at0 =>
        obtain ⟨hacked, hpend⟩ := hsent at0 hf
        by_cases hgt : y.send.una.val > at0.val
        · obtain ⟨_, e, -⟩ := hacked hgt
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
        · obtain ⟨hoff, hon⟩ := hpend hgt
          cases hid : y.idle with
          | Off =>
            have e := hoff hid
            exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
              by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
              (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
          | On =>
            obtain ⟨_, _, e, -⟩ := hon hid
            exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
              by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
              (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
    · obtain ⟨_, e, -⟩ := hfw2F h5
      exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
        by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e]), (by rw [e])⟩
  obtain ⟨htk, hkeep6, hncl6, hearly6, hrep6, hbuf6, hedge6⟩ := h6info
  have hkeep2' : FinTailKeep c2 c' := by
    have k := hkeep25
    have k2 := hkeep5y
    rw [hc'eq]
    exact ⟨hkeep6.send.trans (k2.send.trans k.send),
      hkeep6.congestion.trans (k2.congestion.trans k.congestion),
      hkeep6.send_cold.trans (k2.send_cold.trans k.send_cold),
      hkeep6.agreed.trans (k2.agreed.trans k.agreed),
      hkeep6.ends.trans (k2.ends.trans k.ends),
      hkeep6.has_rx_ack_window.trans (k2.has_rx_ack_window.trans k.has_rx_ack_window),
      hkeep6.last_rx_ack_window.trans (k2.last_rx_ack_window.trans k.last_rx_ack_window),
      hkeep6.rtt.trans (k2.rtt.trans k.rtt), hkeep6.rtt_config.trans (k2.rtt_config.trans k.rtt_config),
      hkeep6.cc.trans (k2.cc.trans k.cc), hkeep6.retrans.trans (k2.retrans.trans k.retrans),
      hkeep6.karn.trans (k2.karn.trans k.karn), hkeep6.reset.trans (k2.reset.trans k.reset),
      hkeep6.settings.trans (k2.settings.trans k.settings),
      hkeep6.sacked.trans (k2.sacked.trans k.sacked),
      hkeep6.send_buffer.trans (k2.send_buffer.trans k.send_buffer),
      hkeep6.reopen.trans (k2.reopen.trans k.reopen),
      hkeep6.isn.trans (k2.isn.trans k.isn)⟩
  have hnext' : c'.recv.next.val =
      TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val + 1 := by
    rw [hc'eq]; change c6.recv.next.val = _; rw [htk.next, hynext]
  have hlim' : c'.recv.next.val < seq.LIMIT.val := by rw [hnext']; omega
  have hack_owed' : c'.ack_owed = true := by rw [hc'eq]; exact htk.ack_owed
  have howes' : c'.owes = true := by
    rw [hc'eq]
    simp [TcpLayerTopDataGeneralGo.tailOwes, htk.ack_owed]
  -- The reports: kept on URG clear, `UrgentSet` on an urgent report (`peerFin_go_host`); the
  -- close report is kept either way.
  have hrep' : c'.reports.close = c.reports.close := by
    have hcap : c.recv_buffer.len.val ≤ Usize.max / 2 := by
      have hrw := hwf.1
      have := hrw.1
      have := hrw.2.1
      omega
    obtain ⟨-, -, -, hreports⟩ := TcpLayerTopCloseArrivePeerFinGoRow.peerFin_go_host
      (bufLaw laws) (runsLaw laws) env hopen hr' hm hpass hsyn' hack' hgo hrun hlim'
    obtain ⟨hnone, hsome, -⟩ := hreports hcap hfresh hst
    cases hu : TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg with
    | none => rw [hnone hu]
    | some n => exact (hsome n hu).2.1
  obtain ⟨hgen, hends, hncl', hnl', hnow', hdef', hadv'⟩ :=
    TcpLayerTopCloseArrivePeerFinGoRow.peerFin_go_row_fields (bufLaw laws) (runsLaw laws) env
      hopen hr' hm hpass hsyn' hack' hgo hrun hlim'
  refine ⟨c3, c4, c5, c0, y, c6, a1, fun h => a2 hin h, fun h => a3 (fun _ => h),
    fun h1 h2 => a4 hin h1 h2, fun h => a5 (fun _ => h), h5st, h5recv, h5buf, h5early, h5fin,
    hcms5, hsend5, hnow5, hrep5, hkeep25, hrun0, hpost0, hynext, hylt, hyedge, hyfresh, hyst2,
    hyT, hyK, hyB, hyU, hyfin, htk, hkeep6, hearly6, hrep6, hbuf6, hc'shape, hkeep2', ?_,
    hack_owed', howes', hnext', ?_, ?_, hrep', hgen, hends, hncl', hnl', hnow', hdef', hadv', ?_⟩
  · rw [hc'eq]
  · rw [hc'eq]; exact hedge6.trans hyedge
  · rw [hc'eq]; exact hearly6
  · rw [hc'eq]; exact hbuf6

/-- **The urgent report of a peer FIN taken in order** (any URG; RFC 9293 section 3.10.7.4: the
sixth check, the URG bit, runs before the seventh and eighth take the text and the FIN): the run's
report `urgentReport c c' sg` is the one the log owes (`go_urgent_report_log`; the log after the
receive is synchronized), and the row's reports follow it (`peerFin_go_host`): `none` keeps them,
`some n` sets the urgent report (`UrgentSet`). -/
theorem peerFin_in_order_urgent {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (htaken : c'.recv.fin = true)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) :
    let x := openRx c c.now.val bts arv .process ceHon q samp
    let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c c' sg
    (∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length) ∧
    (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) ∧
    (optUrg = none → c'.reports.pending = c.reports.pending ∧
      rowPendingReports c' = rowPendingReports c) ∧
    (∀ n, optUrg = some n → TcpLayerTopDataGeneralGo.UrgentSet c c' n) := by
  intro x optUrg
  have hopen : IsOpenDataState c.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hopen
  have hnss : c.state ≠ .SynSent := (TcpLayerTopCloseArrivePeerFin.open_data_state_ne hopen).2.2.2.2
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hwf := hRows.slot_wf at_ c hslot
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hedge, -⟩ :=
    hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨_, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hynext, hylt, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -,
    hnext', -⟩ :=
    peerFin_in_order_step hRows hslot hmatch0 env hst hfresh hnoKept hseg hrst hsyn hack hfin
      hverd hbytes hm hpass hgo hrun htaken
  have hbound : c'.recv.next.val < seq.LIMIT.val := by
    rw [hnext']; omega
  have hcap : c.recv_buffer.len.val ≤ Usize.max / 2 := by
    have hrw := hwf.1
    have := hrw.1
    have := hrw.2.1
    omega
  obtain ⟨-, -, -, hreports⟩ := TcpLayerTopCloseArrivePeerFinGoRow.peerFin_go_host
    (bufLaw laws) (runsLaw laws) env hopen hr' hm hpass hsyn' hack' hgo hrun hbound
  obtain ⟨hnone, hsome, hrem⟩ := hreports hcap hfresh hst
  have hsync0 : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]
    rcases hst with e | e | e <;> simp [rowPhase, e]
  have hph : phase inc.agreed inc.proto ≠ .synSent := by
    rw [hsync0]; intro h0; cases h0
  have hsyncA : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized :=
    TcpLayerTopCloseArriveClosingGoMatch.phase_snoc_synchronized _ _ x hsyn hsync0
  have hurgL := TcpLayerTopDataGeneralGo.go_urgent_report_log (bufLaw laws) (runsLaw laws)
    (c6 := c') (x := x) hmatch0 hft hnss hph hfresh hseg hsyncA rfl hrem
  exact ⟨hurgL.1, hurgL.2,
    fun h0 => ⟨congrArg conn.Reports.pending (hnone h0), by unfold rowPendingReports; rw [hnone h0]⟩,
    hsome⟩

#print axioms peerFin_in_order_urgent

end TcpLayerTopCloseArrivePeerFinInOrder
