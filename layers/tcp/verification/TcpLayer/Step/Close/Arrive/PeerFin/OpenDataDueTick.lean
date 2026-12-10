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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import (TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep cookieKey)
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock DecodedArrival sackUsed step_now)
open TcpLayerTopCloseArriveClosingGo
  (below_of_dgArrival takeSeg_facts crossingSynAck_false_of_no_syn runSack runSackLen CloseRun)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)
open TcpLayerTickRowForTake TcpLayerTopTimersTickRelOut

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArrivePeerFin

variable {cookieKey : Option TcpCookieKey}

/-- The selected Go path sees the decoder's SACK prefix and the original CE mark whenever ECN is active. -/
theorem peer_fin_selected_wire_controls {B E : Type} (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ce : Bool)
    (options : List TcpOption) (rep : TcpSegmentRfc.Rep decoded.options options) :
    let selectedCe := if sackUsed row decoded sg ce then ce else false
    let selectedSack := runSack row decoded sg ce
    let selectedLen := runSackLen row decoded sg ce
    (selectedCe && TcpLayerTopDataGeneralGoTextRecv.ecnOn row) =
      (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn row) ∧
    selectedLen.val ≤ 4 ∧
    (selectedSack.val.take selectedLen.val).map TcpSegmentRfc.blk =
      if sackUsed row decoded sg ce then (options.filterMap TcpSegmentRfc.sackOf).flatten else [] := by
  dsimp only [runSack, runSackLen]
  by_cases used : sackUsed row decoded sg ce = true
  · simp only [used, ↓reduceIte]
    exact ⟨True.intro, rep.len, rep.sack⟩
  · have inactive : sackUsed row decoded sg ce = false := Bool.eq_false_iff.mpr used
    have ecn : (ce && TcpLayerTopDataGeneralGoTextRecv.ecnOn row) = false :=
      (Bool.or_eq_false_iff.mp inactive).2
    simp only [inactive, Bool.false_eq_true, ↓reduceIte, ecn, Bool.false_and]
    exact ⟨True.intro, by decide, rfl⟩

#print axioms peer_fin_selected_wire_controls

/-! ## Section 5: Due-timer tick & top-level `peerFin` producer -/

variable {M Bf Rn Rw Ow : Type}

/-- **The due tick of an open data row** (`Established`, `FinWait1`, `FinWait2`,
`CloseWait`), mirroring `TcpLayerTopCloseArriveClosingDue.close_due_tick`. On a
host `s1` at the arrival clock `now1`, when `row.timers.wake` is due,
`Tcp.tick_row_for_take` runs `TickRun`, preserves `TcpTopRel` via Phase 4's
`TickRowOut`, sets `row1.now = now1`, and leaves `row1` in `row.state` or `Closed`. -/
theorem open_data_due_tick
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s1 : Tcp M Bf Rn Rw Ow} {L : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key cookieKey s1 L h)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s1 i row)
    (openRow : IsOpenDataState row.state)
    (now1 : U64) (hclk : s1.clock = now1)
    (due : row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val)
    (tickRel : ∀ closed s', Tcp.tick_row_for_take mem s1 i now1 = ok (closed, s') →
      TickRowOut mem laws config key cookieKey s1 L h i row now1 closed s')
    [noCookie : NoCookieKey cookieKey] :
    ∃ (closed : Bool) (s2 : Tcp M Bf Rn Rw Ow) (row1 : conn.Conn Bf Rn) (es : List (CallsEv Msg))
      (back : Option (conn.Conn Bf Rn) → Rw),
      Tcp.tick_row_for_take mem s1 i now1 = ok (closed, s2) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows i = ok (some row, back) ∧
      TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row now1 row1 ∧
      s2 = raiseFlags row1 { s1 with rows := back (some row1) } ∧
      row1.now = now1 ∧
      TcpTopRel mem laws config key cookieKey s2 (L ++ es) h ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At now1.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
      TickFrame mem s1 s2 i ∧
      SlotSome mem s2 i row1 ∧
      (closed = true ↔ row1.state = .Closed) ∧
      (row1.state = row.state ∨ row1.state = .Closed) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨o, back, hrd, hmut⟩ := laws.rows.1 s1.rows i
  have hmut' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows i =
      ok (some row, back) := by
    obtain ⟨_, _, _, hr⟩ := hslot
    rw [hrd] at hr
    rw [hmut, TcpLayerArrive.ok_inj hr]
  have hle : row.now.val ≤ now1.val := by
    rw [← hclk]; exact rel.clock_inv.row_now_le i row hslot
  let row0 : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
  have hrow0 : row0.now = now1 := step_now hle
  obtain ⟨cs, -, hRows, -, -⟩ := rel.witness
  have hwf := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot
  have h4t : HasFourTuple row.state := open_data_has_four_tuple openRow
  have hfr := (hwf.connected h4t)
  have a17 := hfr.config_valid
  have a18 := hfr.estimate_bounded
  have a26 := hfr.congestion_wf
  have hns : row0.incarnation.state ≠ .SynReceived := (open_data_state_ne openRow).2.2.2.1
  obtain ⟨row1, htick, -, -, -, -, -, -, -, -, -, -, hnow1, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws) row0 now1 hns
      hwf.send_ring hwf.recv_ring a26.1 a17 a18
  have hrow1 : row1.now = now1 := by
    apply UScalar.eq_of_val_eq
    rw [hnow1, hrow0]; exact Nat.max_self _
  have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 row1 := by
    unfold TickRun
    simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl due, ↓reduceIte]
    exact htick
  have htk := tick_row_for_take_spec mem s1 i now1 row row1 back hmut' hrun
  obtain ⟨es, relT, atT, ownT, frame, -, row', hslot', hclosed, hstate'⟩ := tickRel _ _ htk
  have hrow' : row' = row1 := by
    obtain ⟨ecount, eread⟩ := laws.rows.2.1 s1.rows i row back hmut' row1
    obtain ⟨_, _, _, hr⟩ := hslot'
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) i = _ at hr
    rw [eread] at hr
    simp only [↓reduceIte] at hr
    exact (Option.some.inj (TcpLayerArrive.ok_inj hr)).symm
  subst hrow'
  have hst : row'.state = row.state ∨ row'.state = .Closed := by
    rcases hstate' with h0 | h0 | ⟨h0, _⟩
    · exact Or.inl h0
    · exact Or.inr h0
    · exact absurd h0 (open_data_state_ne openRow).2.2.2.1
  exact ⟨_, _, row', es, back, htk, hmut', hrun, rfl, hrow1, relT, atT, ownT, frame, hslot',
    hclosed, hst⟩

#print axioms open_data_due_tick

end TcpLayerTopCloseArrivePeerFin
