import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Effect.Arrive.SynAckEcn
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.Frames
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.AckBeforeSynAck
import TcpLayer.Effect.Conn.InvalidAckPaced

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveSyncSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveWalk

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Completion of the receive walk from total native branch calls. The
SYN check returns its selected row directly. The text continuation receives the actual ACK row and the cold mask fact carried through the tail. -/
theorem arrive_open_general_with_total_of_branches (c : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce : Bool)
    (lower : 4294967296 ≤ c.incarnation.recv.next.val) (bounded : c.incarnation.recv.next.val < seq.LIMIT.val)
    (windowBound : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824) (text : seg.text.val ≤ 65535)
    (sendIssBound : c.incarnation.send.iss.val < seq.LIMIT.val)
    (reset : ∃ row, arrive.Conn.arrive_reset iR iM eR eM c seg.seq = ok row)
    (syn : ∃ row, arrive.Conn.arrive_open_syn iR iM eR eM c seg = ok row)
    (ack : ∃ step ackRow, arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sackLen =
      ok (step, ackRow) ∧ (step = .Go →
        ackRow.incarnation.recv.next.val < seq.LIMIT.val ∧ ColdMaskSound ackRow ∧
        ∀ row, row.incarnation.state = ackRow.incarnation.state → row.incarnation.recv = ackRow.incarnation.recv →
          row.recv_buffer = ackRow.recv_buffer → row.early = ackRow.early →
          row.incarnation.recv_cold.early_fin = ackRow.incarnation.recv_cold.early_fin →
          ColdMaskSound row →
          ∃ final, arrive.Conn.arrive_text iR iM eR eM row seg bytes = ok final)) :
    ∃ reply row, arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack sackLen ce =
      ok (reply, row) := by
  suffices ∃ reply row,
      TcpEffect.ArriveOpenGeneralWithRun iR iM eR eM c seg bytes sack sackLen ce reply row by
    obtain ⟨reply, row, run⟩ := this
    exact ⟨reply, row,
      (TcpEffect.arrive_open_general_with_effect iR iM eR eM c seg bytes sack sackLen ce reply row).mpr
        run⟩
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  by_cases rst : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · obtain ⟨row, run⟩ := reset
    exact ⟨_, _, .reset (by rw [TcpLayerHas.has_eq, rst]) run⟩
  have readRst : arrive.has seg.flags arrive.RST = ok false := by
    rw [TcpLayerHas.has_eq, Bool.eq_false_iff.mpr rst]
  obtain ⟨unsent, unsentRun⟩ : ∃ u, user.Conn.syn_ack_unsent iR iM eR eM c = ok u :=
    ⟨_, TcpLayerArrive.syn_ack_unsent_spec iR iM eR eM c⟩
  obtain ⟨len, lenRun, lenVal⟩ := segment_length_spec_sync seg text
  have lenBound : len.val ≤ 65537 := by
    rw [lenVal]
    split <;> split <;> omega
  obtain ⟨wnd, wndRun, wndVal⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
  obtain ⟨acc, accRun, _⟩ := ok_of_spec
    (TcpLayerAcceptable.acceptable_spec c.incarnation.recv.next wnd seg.seq len lower
      (by rwa [← limit]) (by rw [wndVal]; omega) (by omega))
  obtain ⟨pos, posRun, _⟩ := ok_of_spec
    (lift_seq_spec c.incarnation.recv.next seg.seq (by rwa [← limit]))
  obtain ⟨r, checks⟩ : ∃ r, TcpEffect.OpenChecks iR iM eR eM c seg r :=
    ⟨⟨unsent, len, _, wnd, acc, pos, _, _, _⟩, readRst, unsentRun, lenRun,
      paws_rejects_spec iR iM eR eM c seg, wndRun, accRun, posRun, TcpLayerHas.has_eq _ _,
      TcpLayerHas.has_eq _ _, TcpLayerHas.has_eq _ _⟩
  obtain ⟨handled, retried, retry⟩ :=
    TcpEffect.retry_passive_syn_total iR iM eR eM c seg r.lifted r.pawsHit r.unsent
  cases handled
  swap
  · exact ⟨_, _, .passiveRetry checks retry⟩
  have unchanged := TcpEffect.retry_passive_syn_declined iR iM eR eM retry
  subst retried
  by_cases rejected : r.rejected c.incarnation.recv.next = true
  · let pl := r.pacedLength c.incarnation.state
    have pacing := TcpEffect.invalid_ack_paced_eq iR iM eR eM c pl
    let row1 := TcpEffect.oowAckRow c pl
    have hrow1_frame := TcpEffect.oowAckRow_frame c pl
    have hrow1_iss : row1.incarnation.send.iss = c.incarnation.send.iss := by dsimp only [row1]; rw [hrow1_frame]
    have hrow1_recv : row1.incarnation.recv = c.incarnation.recv := by dsimp only [row1]; rw [hrow1_frame]
    cases hit : r.pawsHit
    · by_cases synAck : (TcpEffect.invalidAckPacedRow c pl).1 = false ∧
          seg.flags &&& (arrive.SYN ||| arrive.ACK) = arrive.SYN ||| arrive.ACK
      · obtain ⟨crossed, crossRun, guard⟩ :=
          TcpLayerArrive.crossing_arrived_run iR iM eR eM row1 seg
            (by rw [hrow1_iss]; rwa [← limit])
        have recv : crossed.incarnation.recv = c.incarnation.recv := by
          rcases guard with same | ⟨_, _, _, _, _, _, _, update⟩
          · rw [same]; exact hrow1_recv
          · rw [update]; exact hrow1_recv
        obtain ⟨row, run, _⟩ := time_wait_again_spec iR iM eR eM crossed
          seg.flags seg.seq seg.text (by rw [recv]; exact bounded) text
        exact ⟨_, _, .unacceptable checks rejected retry pacing rfl (.crossing hit synAck crossRun run)⟩
      · obtain ⟨row, run, _⟩ := time_wait_again_spec iR iM eR eM row1
          seg.flags seg.seq seg.text (by rw [hrow1_recv]; exact bounded) text
        exact ⟨_, _, .unacceptable checks rejected retry pacing rfl (.outside hit synAck run)⟩
    · exact ⟨_, _, .unacceptable checks rejected retry pacing rfl (.paws hit)⟩
  have accepted : r.rejected c.incarnation.recv.next = false := Bool.eq_false_iff.mpr rejected
  cases goesOn : r.synEnds c
  swap
  · obtain ⟨row, run⟩ := syn
    exact ⟨_, _, .syn checks accepted goesOn retry run⟩
  cases hack : r.ack
  · exact ⟨_, _, .noAck checks accepted goesOn retry hack⟩
  cases hunsent : r.unsent
  swap
  · by_cases hz : seg.ack = 0#u32
    · exact ⟨_, _, .beforeSynAck checks accepted goesOn hack hunsent
        (TcpEffect.ack_before_syn_ack_zero_eq iR iM eR eM c hz)⟩
    · exact ⟨_, _, .beforeSynAck checks accepted goesOn hack hunsent
        (TcpEffect.ack_before_syn_ack_nonzero_eq iR iM eR eM c hz)⟩
  obtain ⟨step, ackRow, run, onGo⟩ := ack
  cases step with
  | Drop => exact ⟨_, _, .stopped checks accepted goesOn hack hunsent run (fun go => by cases go)⟩
  | Reset _ => exact ⟨_, _, .stopped checks accepted goesOn hack hunsent run (fun go => by cases go)⟩
  | Go =>
    obtain ⟨rxBound, initialSound, textTotal⟩ := onGo rfl
    obtain ⟨heard, heardRun, off, on⟩ := heard_spec iR iM eR eM ackRow ackRow.now
    have heardFrame : heard.incarnation.state = ackRow.incarnation.state ∧
        heard.incarnation.recv = ackRow.incarnation.recv ∧
        heard.recv_buffer = ackRow.recv_buffer ∧ heard.early = ackRow.early ∧
        heard.incarnation.recv_cold.early_fin = ackRow.incarnation.recv_cold.early_fin ∧
        ColdMaskSound heard := by
      cases idle : ackRow.idle
      · rw [off idle]
        exact ⟨rfl, rfl, rfl, rfl, rfl, initialSound⟩
      · obtain ⟨_, eq, _⟩ := on idle
        rw [eq]
        exact ⟨rfl, rfl, rfl, rfl, rfl, initialSound⟩
    -- The TSopt step.
    obtain ⟨stamped, stamp, stampState, stampRecv, stampBuffer, stampEarly, stampFin, stampSound⟩ :
        ∃ row3, TcpEffect.GoStamp iR iM eR eM heard seg r.acceptable row3 ∧
          row3.incarnation.state = ackRow.incarnation.state ∧
          row3.incarnation.recv = ackRow.incarnation.recv ∧
          row3.recv_buffer = ackRow.recv_buffer ∧ row3.early = ackRow.early ∧
          row3.incarnation.recv_cold.early_fin = ackRow.incarnation.recv_cold.early_fin ∧
          ColdMaskSound row3 := by
      cases accepts : r.acceptable
      · exact ⟨heard, .kept (Or.inl rfl), heardFrame⟩
      cases tag : heard.incarnation.agreed.stamps
      · exact ⟨heard, .kept (Or.inr tag), heardFrame⟩
      · obtain ⟨stamped, ran, stampShape⟩ := note_timestamp_spec iR iM eR eM heard seg
          (by rw [heardFrame.2.1]; exact rxBound)
        refine ⟨stamped, .noted rfl tag ran, ?_⟩
        cases stamps : seg.stamps with
        | none => rw [stamps] at stampShape; rw [stampShape]; exact heardFrame
        | some pair =>
          obtain ⟨value, echo⟩ := pair
          rw [stamps] at stampShape
          obtain ⟨_, _, shape⟩ := stampShape
          rw [shape]
          split <;> exact heardFrame
    -- The ECN step.
    obtain ⟨cwr, readCwr⟩ : ∃ cwr, arrive.has seg.flags arrive.CWR = ok cwr :=
      ⟨_, TcpLayerHas.has_eq _ _⟩
    obtain ⟨edit, mark, editState, editRecv, editBuffer, editEarly, editFin, editSound⟩ :
        ∃ row4, TcpEffect.GoMark iR iM eR eM stamped ce r.acceptable cwr row4 ∧
          row4.incarnation.state = ackRow.incarnation.state ∧
          row4.incarnation.recv = ackRow.incarnation.recv ∧
          row4.recv_buffer = ackRow.recv_buffer ∧ row4.early = ackRow.early ∧
          row4.incarnation.recv_cold.early_fin = ackRow.incarnation.recv_cold.early_fin ∧
          ColdMaskSound row4 := by
      by_cases marks : ce = true ∧ r.acceptable = true ∧ stamped.incarnation.agreed.ecn = .On
      · obtain ⟨cm, result, _, sound⟩ := refresh_cold_mask_spec iR iM eR eM
          { stamped with incarnation.ecn := { stamped.incarnation.ecn with ece_owed := true } }
        obtain ⟨ce_, accepts, on⟩ := marks
        exact ⟨_, .marked ce_ accepts on result, stampState, stampRecv, stampBuffer,
          stampEarly, stampFin, sound⟩
      · refine ⟨_, .unmarked ?_, stampState, stampRecv, stampBuffer, stampEarly, stampFin, ?_⟩
        · cases ce
          · exact Or.inl rfl
          cases hacc : r.acceptable
          · exact Or.inr (Or.inl rfl)
          right; right
          cases tag : stamped.incarnation.agreed.ecn
          · rfl
          · exact absurd ⟨rfl, hacc, tag⟩ marks
        · unfold TcpEffect.ecnCleared
          split
          · split
            · exact cold_mask_clear_ece stampSound
            · exact stampSound
          · exact stampSound
    -- The ECN setting of an old SYN,ACK.
    obtain ⟨syn, readSyn⟩ : ∃ syn, arrive.has seg.flags arrive.SYN = ok syn :=
      ⟨_, TcpLayerHas.has_eq _ _⟩
    obtain ⟨entered, synAck, enterState, enterRecv, enterBuffer, enterEarly, enterFin,
        enterSound⟩ :
        ∃ entered, TcpEffect.GoSynAckEcn iR iM eR eM edit seg syn entered ∧
          entered.incarnation.state = ackRow.incarnation.state ∧
          entered.incarnation.recv = ackRow.incarnation.recv ∧
          entered.recv_buffer = ackRow.recv_buffer ∧ entered.early = ackRow.early ∧
          entered.incarnation.recv_cold.early_fin = ackRow.incarnation.recv_cold.early_fin ∧
          ColdMaskSound entered := by
      cases syn
      · exact ⟨edit, rfl, editState, editRecv, editBuffer, editEarly, editFin, editSound⟩
      · have settle := (TcpEffect.syn_ack_ecn_effect iR iM eR eM edit seg _).mpr
          ⟨_, _, TcpLayerHas.has_eq _ _, TcpLayerHas.has_eq _ _, rfl⟩
        obtain ⟨_, refresh, _, sound⟩ := refresh_cold_mask_spec iR iM eR eM _
        exact ⟨_, ⟨_, settle, refresh⟩, editState, editRecv, editBuffer, editEarly, editFin,
          sound⟩
    obtain ⟨final, textRun⟩ :=
      textTotal entered enterState enterRecv enterBuffer enterEarly enterFin enterSound
    -- What the row owes.
    obtain ⟨row', owes⟩ : ∃ row',
        TcpEffect.GoOwes iR iM eR eM (TcpEffect.answerOutside r.acceptable r.length final) row' := by
      by_cases closed : (TcpEffect.answerOutside r.acceptable r.length final).incarnation.state = .Closed
      · exact ⟨_, .closed closed⟩
      · obtain ⟨u, unpaid, _⟩ := conn_unsent_spec iR iM eR eM
          (TcpEffect.answerOutside r.acceptable r.length final)
        exact ⟨_, .live closed unpaid⟩
    exact ⟨_, _, .go checks accepted goesOn hack hunsent run
      (.run heardRun stamp readCwr mark readSyn synAck textRun owes)⟩

#print axioms arrive_open_general_with_total_of_branches

end TcpLayerTopCloseArriveWalk
