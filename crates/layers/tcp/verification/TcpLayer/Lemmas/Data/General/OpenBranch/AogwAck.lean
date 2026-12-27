import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerTopDataGeneralOpenBranch

open TcpLayerTopCloseArriveTextSpec (TextHostFrame)

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg paws_rejects_eq)

theorem aogw_ack {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c1 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hunsent : user.Conn.syn_ack_unsent iR iM eR eM c = ok false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hpost : PostSyn iR iM eR eM c sg c1)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true) :
    ∃ step c2,
      arrive.Conn.arrive_ack_with iR iM eR eM c1 sg sack sack_len = ok (step, c2) ∧
      (step ≠ .Go → reply = stepReply step ∧ c' = { c2 with owes := c2.ack_owed || c2.owes }) ∧
      (step = .Go → reply = .None ∧
        (c'.state ≠ .Closed → c'.send.fin = .Queued → c'.owes = true)) := by
  obtain ⟨step, row, run, stopped, continued⟩ :=
    aogw_ack_with_text iR iM eR eM c sg bytes sack sack_len ce reply c' c1
      h hr hunsent hpass hpost hya
  exact ⟨step, row, run, stopped, fun go => ⟨(continued go).1, (continued go).2.1⟩⟩

#print axioms aogw_ack

end TcpLayerTopDataGeneralOpenBranch

namespace TcpLayerTopDataGeneralGo

section GoTail

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass zeroWindowAllow)
open TcpLayerReplyPaced (replyPaced replyStamp)

/-- `aogw_go_tail_shape_full` without its CLOSED clause. -/
theorem aogw_go_tail_shape {B E : Type}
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
      (c6.state ≠ .Closed → reply = .None ∧
        c' = { c6 with
          incarnation.ack_owed := c'.incarnation.ack_owed
          incarnation.recv_cold.invalid_ack_at := replyStamp isAcc L c6
          owes := c'.owes } ∧
        (c6.incarnation.ack_owed = true →
          c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        (c6.send.fin ≠ .None → c'.owes = true) ∧
        (isAcc = false → replyPaced isAcc L c6 = false →
          c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        ((c6.owes = true ∨
            c6.send.next.val - c6.send.una.val < c6.send_buffer.len.val) → c'.owes = true)) := by
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail, -⟩ :=
    aogw_go_tail_shape_full iR iM eR eM c sg bytes sack sack_len ce reply c' c2 h hr hpass hsyn hya hgo
  exact ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩

#print axioms aogw_go_tail_shape

/-- A row left open with an ACK owed has `owes` raised. -/
theorem go_owes_owed {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row6 row' : conn.Conn B E} (owes : TcpEffect.GoOwes iR iM eR eM row6 row')
    (live : row'.incarnation.state ≠ .Closed) (owed : row'.incarnation.ack_owed = true) :
    row'.owes = true := by
  rcases TcpLayerTopDataGeneralOpenBranch.go_owes_shape iR iM eR eM owes with
    ⟨closed, rfl⟩ | ⟨-, u, -, rfl⟩
  · exact absurd closed live
  · have raised : row6.incarnation.ack_owed = true := owed
    show (row6.owes || TcpEffect.moreOwed row6 u) = true
    simp only [TcpEffect.moreOwed, raised, Bool.true_or, Bool.or_true]

/-- `aogw_go_tail` for any verdict of the receive test (`aogw_go_tail_shape`'s stages, guarded
by `isAcc`): an acceptable segment ends as `aogw_go_tail` reads it; one the zero-window allowance
let through ends, unless the text closed the row, with no reply in the text stage's row with the
time of the last paced reply set (`replyStamp`), and with an ACK owed and `owes` raised unless
the reply is paced (`replyPaced`). -/
theorem aogw_go_tail_any {B E : Type}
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
      (isAcc = true → reply = .None ∧
        (c6.state = .Closed → c' = c6) ∧
        (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u })) ∧
      (isAcc = false → reply = .None ∧
        (c6.state ≠ .Closed →
          c' = { c6 with
            incarnation.ack_owed := c'.incarnation.ack_owed
            incarnation.recv_cold.invalid_ack_at := replyStamp false L c6
            owes := c'.owes } ∧
          (c6.incarnation.ack_owed = true → c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
          (replyPaced false L c6 = false → c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
          (c'.incarnation.ack_owed = true → c'.owes = true)) ∧
        (c6.state = .Closed → c' = c6)) := by
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail,
    hclosed⟩ :=
    aogw_go_tail_shape_full iR iM eR eM c sg bytes sack sack_len ce reply c' c2 h hr hpass hsyn hya hgo
  refine ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, ?_, ?_⟩
  · intro hA
    obtain ⟨L', W', isAcc', c3', c4', c5', c6', hL', hW', hacc', hc3', hc4a', hc4b', hc5a', hc5b',
      hc6', htail'⟩ := aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 h hr hpass
        hsyn hya hgo
    rw [hL] at hL'; obtain rfl := ok_inj hL'
    rw [hW] at hW'; obtain rfl := ok_inj hW'
    rw [hacc] at hacc'; obtain rfl := ok_inj hacc'
    rw [hc3] at hc3'; obtain rfl := ok_inj hc3'
    have e4 : c4' = c4 := by
      cases hs : c3.agreed.stamps
      · rw [hc4b' (fun _ => hs), hc4b (fun _ => hs)]
      · have a := hc4a' hA hs
        rw [hc4a hA hs] at a
        exact (ok_inj a).symm
    subst e4
    have e5 : c5' = c5 := by
      by_cases hce : ce = true ∧ c4'.agreed.ecn = .On
      · have a := hc5a' hA hce.1 hce.2
        rw [hc5a hA hce.1 hce.2] at a
        exact (ok_inj a).symm
      · have hoff : ce = true → c4'.agreed.ecn = .Off := by
          intro hc
          cases he : c4'.agreed.ecn
          · rfl
          · exact absurd ⟨hc, he⟩ hce
        rw [hc5b' hoff, hc5b (fun _ => hoff)]
    subst e5
    rw [hc6] at hc6'; obtain rfl := ok_inj hc6'
    exact htail' hA
  · intro hA
    by_cases hcl : c6.state = .Closed
    · exact ⟨(hclosed hcl).1, fun h => absurd hcl h, fun _ => (hclosed hcl).2⟩
    obtain ⟨hrep, hc'eq, hkept, -, hacked, -⟩ := htail hcl
    subst hA
    refine ⟨hrep, fun _ => ⟨hc'eq, hkept, hacked rfl, fun owed => ?_⟩, fun h => absurd h hcl⟩
    obtain ⟨-, _, _, tail⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_go_run iR iM eR eM c sg bytes sack
      sack_len ce reply c' c2 h hr hpass hsyn hya hgo
    have live : c'.incarnation.state ≠ .Closed := by rw [hc'eq]; exact hcl
    match tail with
    | .run (owes := owes) .. => exact go_owes_owed owes live owed

#print axioms aogw_go_tail_any

/-- The row `aogw_go_tail_any` leaves on a row the text did not close: the text
stage's row but for the ACK owed, the time of the last paced reply and `owes`. -/
theorem go_tail_any_row {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {isAcc : Bool} {L : U64} {reply : arrive.Reply} {c6 c' : conn.Conn B E}
    (inside : isAcc = true → reply = .None ∧ (c6.state = .Closed → c' = c6) ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }))
    (outside : isAcc = false → reply = .None ∧
      (c6.state ≠ .Closed →
        c' = { c6 with
          incarnation.ack_owed := c'.incarnation.ack_owed
          incarnation.recv_cold.invalid_ack_at := replyStamp false L c6
          owes := c'.owes } ∧
        (c6.incarnation.ack_owed = true → c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        (replyPaced false L c6 = false → c'.incarnation.ack_owed = true ∧ c'.owes = true) ∧
        (c'.incarnation.ack_owed = true → c'.owes = true)) ∧
      (c6.state = .Closed → c' = c6))
    (live : c6.state ≠ .Closed) :
    ∃ owed at_ ow, c' = { c6 with
      incarnation.ack_owed := owed
      incarnation.recv_cold.invalid_ack_at := at_
      owes := ow } := by
  cases accepted : isAcc
  · exact ⟨_, _, _, ((outside accepted).2.1 live).1⟩
  · obtain ⟨u, -, row⟩ := (inside accepted).2.2 live
    exact ⟨_, _, _, row⟩

end GoTail
end TcpLayerTopDataGeneralGo
