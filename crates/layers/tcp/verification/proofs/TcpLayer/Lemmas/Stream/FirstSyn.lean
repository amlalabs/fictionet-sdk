import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Cookie.Tag

/-! # `EmitStreamOblResidual.first_syn_isn` at the row emit

The first SYN of a fresh connection (RFC 9293 section 3.4.1) carries the ISS the planner
selected from the host key at the recorded selection clock. The host invariant
`ClockInv.row_fresh_isn` keeps that selection for every seated row whose first SYN has yet
to go; the prepared row sends its SYN only after `plan_row` seated it
(`PreparedRowReady.syn_seated`), and a SYN on the wire with SND.MAX = ISS is in SYN-SENT or
SYN-RECEIVED (`PlanFlagFacts.syn_only_at_unacked`, `RowsInv.syn_una_iss_sync`, a FIN-WAIT-1 or
CLOSING row at SND.UNA = ISS has sent its FIN past ISS). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRowEmit (rowNet emitIsnChosenAt)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopStreamFirstSyn

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- A SYN planned at SND.MAX = ISS goes from SYN-SENT or SYN-RECEIVED. -/
theorem first_syn_pending {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn B E} {inc : Inc Msg} {l : List (CallsEv Msg)} {nm : Nat}
    {pl : output.Plan}
    (hff : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row pl)
    (hft : HasFourTuple row.state)
    (hsync : row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨
        row.state = .Closing)
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (huna_nxt : row.send.una.val ≤ row.send.next.val)
    (hrm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hfin : TcpLayerTopRowReads.FinPastIss row)
    (hsyn : pl.flags.val.testBit 1 = true)
    (hmax : row.send.max = row.send.iss) :
    FirstSynPending row := by
  refine ⟨?_, hmax⟩
  rcases hff.syn_only_at_unacked hsyn with st | nxt
  · exact Or.inl st
  · have una : row.send.una = row.send.iss := by
      apply UScalar.eq_of_val_eq
      have := congrArg UScalar.val nxt
      change row.send.next.val = row.send.iss.val at this
      omega
    rcases hsync una with st | st | st | st
    · exact Or.inl st
    · exact Or.inr st
    all_goals
      have closingFin : row.send.fin ≠ conn.Fin.None :=
        hrm.fin_in_closing (by first | exact Or.inl st | exact Or.inr (Or.inr (Or.inl st)))
      have notQueued : row.send.fin ≠ conn.Fin.Queued :=
        hrm.syn_unacked_fin_sent hft una (by first | exact Or.inl st | exact Or.inr st)
      cases hf : row.send.fin with
      | None => exact absurd hf closingFin
      | Queued => exact absurd hf notQueued
      | Sent at' =>
        have past := hfin hft at' hf
        have := congrArg UScalar.val hmax
        change row.send.max.val = row.send.iss.val at this
        omega

variable {M Bf Rn Rw Ow : Type}

/-- **`EmitStreamOblResidual.first_syn_isn`**: the first SYN of a fresh connection
carries the ISS selected from the host key at a microsecond between the entry that created
the connection and the emit (RFC 9293 section 3.4.1). -/
theorem emit_first_syn_isn {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {pl : output.Plan} {seg : Segment} (tx : Tx)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hclk : ClockInv mem laws config key cookieKey deviceMtu s' l)
    (hslot : SlotSome mem s' at_ row)
    (hft : HasFourTuple row.state)
    (hseated : TcpLayerTopTimersBurstHost.SynSeated row)
    (hff : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row pl)
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hreads : TcpLayerTopRowReads.RowReads deviceMtu row inc)
    (hsrc : seg.header.srcPort = UInt16.ofNat row.ends.local_port.val)
    (hdst : seg.header.dstPort = UInt16.ofNat row.ends.remote_port.val)
    (hseq : seg.header.seq = UInt32.ofNat pl.seq.val)
    (hsyn : seg.header.flags.syn = pl.flags.val.testBit 1)
    (htx_seg : tx.seg = seg) (htx_t : tx.t = s'.clock.val) :
    inc.start.isReopened = false →
    hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc = false →
    IsnShown (rowNet row.ends.network) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key)
      inc.agreed (entries inc.log) tx := by
  intro _fresh notHandedOff
  have hwf := (hRows.slot_wf at_ row hslot).connected
  obtain ⟨_, issUna, unaNxt, nxtMax, _⟩ := hwf hft
  apply TcpLayerTopTimersRowEmitInputs.emit_isn_of_selected_row (config.receive_bytes (slotRecordId at_ row)) key row
    inc.agreed (entries inc.log) tx (by omega) (fun lt => (hrm.snd_sync hft lt).1)
    ⟨by rw [htx_seg]; exact hsrc, by rw [htx_seg]; exact hdst⟩
    (fun syn => by
      rw [htx_seg] at syn ⊢
      rw [hseq, (hff.syn_at_iss (hsyn ▸ syn)).1])
  intro syn hmax
  rw [htx_seg] at syn
  have plSyn : pl.flags.val.testBit 1 = true := hsyn ▸ syn
  have pending : FirstSynPending row :=
    first_syn_pending hff hft (hRows.syn_una_iss_sync at_ row hslot hft).2 issUna unaNxt hrm
      hreads.fin_past_iss plSyn hmax
  have seatedIsn : row.incarnation.isn = .Seated := by
    cases h : row.incarnation.isn with
    | Due => exact absurd ⟨h, pending.1, hmax⟩ hseated
    | Seated => rfl
  have fromTw : row.reopen.from_tw = false := by
    cases h : row.reopen.from_tw with
    | false => rfl
    | true =>
      have live : row.state ≠ .Closed := fun closed => by rw [closed] at hft; exact hft
      have last : (cs (slotRecordId at_ row)).getLast? = some inc := by rw [hcs]; simp
      have recipient := hRows.handoff_recipient at_ row inc ⟨hslot, live, last, hrm⟩ h
      rw [notHandedOff] at recipient
      cases recipient
  obtain ⟨e, there, creates, _, since⟩ := hreads.isn_chosen pending.1 hmax fromTw
  exact ⟨(hclk.row_fresh_isn at_ row hslot fromTw seatedIsn pending).1, htx_t ▸ hclk.row_now_le at_ row hslot,
    e, there, creates, since seatedIsn⟩

end TcpLayerTopStreamFirstSyn

#print axioms TcpLayerTopStreamFirstSyn.emit_first_syn_isn
