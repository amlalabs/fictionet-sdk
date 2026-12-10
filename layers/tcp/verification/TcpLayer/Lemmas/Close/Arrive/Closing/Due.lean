import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 3 (close): the due tick of a CLOSING or LAST-ACK row

An arrival on a CLOSING or LAST-ACK row whose wake is reached at the arrival
clock first runs the row's timers (`Tcp.tick_row_for_take`, RFC 9293
§3.8.3, §3.10.8). `close_due_tick` reads that tick off the native code:
the row after the clock step and the tick (`TickRun`), the host the take
goes on with (`raiseFlags` of the written-back row), and the ticked row's
clock, which is the arrival clock (`TcpLayerTopDataTick.output_tick_spec`).
The relation after the tick's own events is the Phase 4 conclusion
`TickRowOut`, taken as the input `tickRel`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTickRowForTake TcpLayerTopTimersTickRelOut

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingDue

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- **The due tick of a CLOSING or LAST-ACK row.** On a host `s1` at the
arrival clock `now1`, a CLOSING or LAST-ACK row whose wake is reached is
ticked by `Tcp.tick_row_for_take`: the native tick `row1` of the row
stepped to `now1` (`TickRun`), its clock `now1`, written back with the
host's report and advice flags raised (`raiseFlags`). With the Phase 4
conclusion `tickRel` for that tick, the host after it keeps `TcpTopRel`
with the tick's own events `es` at `now1`, slot `i` holds `row1`, and
`row1` is in the row's state or CLOSED. -/
theorem close_due_tick
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s1 : Tcp M Bf Rn Rw Ow} {L : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key cookieKey s1 L h)
    {i : Usize} {row : conn.Conn Bf Rn} (hslot : SlotSome mem s1 i row)
    (state : row.state = .Closing ∨ row.state = .LastAck)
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
  -- the slot
  obtain ⟨o, back, hrd, hmut⟩ := laws.rows.1 s1.rows i
  have hmut' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s1.rows i =
      ok (some row, back) := by
    obtain ⟨_, _, _, hr⟩ := hslot
    rw [hrd] at hr
    rw [hmut, TcpLayerArrive.ok_inj hr]
  -- the native tick of the row stepped to the arrival clock
  have hle : row.now.val ≤ now1.val := by
    rw [← hclk]; exact rel.clock_inv.row_now_le i row hslot
  let row0 : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
  have hrow0 : row0.now = now1 := by
    show (if now1 > row.now then now1 else row.now) = now1
    by_cases hgt : now1 > row.now
    · simp only [hgt, ↓reduceIte]
    · have : ¬ (row.now.val < now1.val) := hgt
      simp only [hgt, ↓reduceIte]
      exact UScalar.eq_of_val_eq (by omega)
  obtain ⟨cs, -, hRows, -, -⟩ := rel.witness
  have hwf := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot
  have h4t : HasFourTuple row.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
  have hfr := hwf.connected h4t
  have hns : row0.incarnation.state ≠ .SynReceived := by
    show row.state ≠ _; rcases state with h0 | h0 <;> rw [h0] <;> intro hh <;> cases hh
  obtain ⟨row1, htick, -, -, -, -, -, -, -, -, -, -, hnow1, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws) row0 now1 hns
      hwf.send_ring hwf.recv_ring hfr.congestion_wf.1 hfr.config_valid hfr.estimate_bounded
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
  -- the take's tick
  have htk := tick_row_for_take_spec mem s1 i now1 row row1 back hmut' hrun
  obtain ⟨es, relT, atT, ownT, frame, -, row', hslot', hclosed, hstate'⟩ := tickRel _ _ htk
  -- the row the slot holds after the tick is the ticked row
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
    · exfalso; rcases state with h1 | h1 <;> rw [h1] at h0 <;> cases h0
  exact ⟨_, _, row', es, back, htk, hmut', hrun, rfl, hrow1, relT, atT, ownT, frame, hslot',
    hclosed, hst⟩

#print axioms close_due_tick

end TcpLayerTopCloseArriveClosingDue
