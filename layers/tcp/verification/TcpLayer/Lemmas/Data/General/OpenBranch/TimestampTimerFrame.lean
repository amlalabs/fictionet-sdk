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
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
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

/-- The zero-window allowance of RFC 9293 section 3.10.7.4 as the Rust tests
it, from `receive_window` `W` and the lifted sequence number `ls`. -/
def zeroWindowAllow {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) (W ls : U64) : Bool :=
  let f := TcpProtoSpec.Flags.ofNat sg.flags.val
  (decide (W = 0#u64) && !f.syn) &&
    ((decide (ls = c.recv.next) && (f.ack || f.urg)) ||
     (decide (ls = core.num.U64.saturating_add c.recv.next 1#u64) && f.ack))

/-- What a `Step` other than `Go` answers. -/
def stepReply : arrive.Step → arrive.Reply
  | .Reset r => r
  | _ => .None

/-- `arrive_ack_with`'s answer read back from the `b6` match. -/
theorem owes_of_ack_owed (c2 : Bool) (o : Bool) (b7 : Bool)
    (h : (if c2 = true then (ok true : Result Bool) else ok o) = ok b7) : b7 = (c2 || o) := by
  cases c2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> rw [← ok_inj h] <;> simp

/-- The state the SYN check hands to the ACK stage: the row itself when the
segment has no SYN, or what `arrive_open_syn` left when it did not handle it. -/
def PostSyn {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (c1 : conn.Conn B E) : Prop :=
  (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false ∧ c1 = c

set_option hygiene false in
local macro "aogw_prefix" : tactic => `(tactic| (
  unfold arrive.Conn.arrive_open_general_with at h
  rw [has_rst, bind_ok, ite_f hr, hunsent] at h
  simp only [bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true] at h
  obtain ⟨⟨s_st, b_st⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := stamps_match_eq c s_st b_st hsb
  simp only [uncurry_apply_pair, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true] at h
  rw [ite_f (show ((match c.agreed.stamps with | .On => true | .Off => false) &&
      core.option.Option.is_none sg.stamps) = false from hm)] at h
  obtain ⟨L, hL, h⟩ := bind_ok_inv h
  obtain ⟨P, hP, h⟩ := bind_ok_inv h
  have hPv : P = pawsRejects c sg := by
    rw [paws_rejects_eq] at hP; exact (ok_inj hP).symm
  obtain ⟨W, hW, h⟩ := bind_ok_inv h
  obtain ⟨isAcc, hacc, h⟩ := bind_ok_inv h
  obtain ⟨ls, hls, h⟩ := bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
  obtain ⟨b5, hb5, h⟩ := bind_ok_inv h
  obtain ⟨sat, hsat, h⟩ := bind_ok_inv h
  rw [has_syn] at hb3
  rw [has_ack] at hb4
  rw [has_urg] at hb5
  obtain rfl := ok_inj hb3
  obtain rfl := ok_inj hb4
  obtain rfl := ok_inj hb5
  have hsat' : sat = core.num.U64.saturating_add c.recv.next 1#u64 := by
    simp only [lift] at hsat; exact (ok_inj hsat).symm
  subst hsat' hPv
  have hW' : conn.Conn.receive_window iR iM eR eM c = ok W := hW))

set_option hygiene false in
local macro "aogw_to_ack" : tactic => `(tactic| (
  aogw_prefix
  have hcond := cond_false_of _ _ _ _ _ _ _ _ hpass.1 (hpass.2 L W isAcc ls hL hW' hacc hls)
  obtain ⟨hsyn, rfl⟩ := hpost
  rw [ite_f hcond, ite_f hsyn] at h))

/-- The retained finish and urgent bookkeeping used by the text stage. -/
def recvColdText (cold : conn.RecvCold) : U64 × Bool × U64 :=
  (cold.early_fin, cold.urgent_signaled, cold.consumed)

/-- The queued reports and receive bookkeeping preserved around text handling. -/
def recvTextFields {B E : Type} (row : conn.Conn B E) : (U64 × Bool × U64) × conn.Reports :=
  (recvColdText row.recv_cold, row.reports)

theorem heard_timer_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c final : conn.Conn B E) (run : alive.Conn.heard iR iM eR eM c c.now = ok final) :
    final.recv = c.recv ∧ final.timers.retransmit = c.timers.retransmit ∧
      final.now = c.now ∧ final.rtt = c.rtt ∧ final.state = c.state ∧ final.recv_buffer = c.recv_buffer ∧
        final.early = c.early ∧ recvTextFields final = recvTextFields c ∧
      TextHostFrame c final ∧
      (TcpLayerTopInv.ColdMaskSound c → TcpLayerTopInv.ColdMaskSound final) ∧
      final.ecn.timer_hold = c.ecn.timer_hold ∧ final.reopen.from_tw = c.reopen.from_tw := by
  obtain ⟨actual, eq, off, on⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec iR iM eR eM c c.now
  rw [run] at eq
  obtain rfl := ok_inj eq
  cases idle : c.idle with
  | Off => rw [off idle]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, rfl, rfl⟩
  | On =>
    obtain ⟨tm, same, timer, _⟩ := on idle
    rw [same]; exact ⟨rfl, timer, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, rfl, rfl⟩

theorem timestamp_timer_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c final : conn.Conn B E) (sg : arrive.Seg) (bounded : c.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.note_timestamp iR iM eR eM c sg = ok final) :
    final.timers.retransmit = c.timers.retransmit ∧ final.now = c.now ∧ final.rtt = c.rtt ∧
      final.recv = c.recv ∧ final.state = c.state ∧ final.recv_buffer = c.recv_buffer ∧
        final.early = c.early ∧ recvTextFields final = recvTextFields c ∧
      TextHostFrame c final ∧
      (TcpLayerTopInv.ColdMaskSound c → TcpLayerTopInv.ColdMaskSound final) ∧
      final.ecn.timer_hold = c.ecn.timer_hold ∧ final.reopen.from_tw = c.reopen.from_tw := by
  obtain ⟨actual, eq, shape⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec
    iR iM eR eM c sg bounded
  rw [run] at eq
  obtain rfl := ok_inj eq
  cases stamps : sg.stamps with
  | none =>
    simp only [stamps] at shape
    rw [shape]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, rfl, rfl⟩
  | some pair =>
    rcases pair with ⟨value, echo⟩
    simp only [stamps] at shape
    obtain ⟨pos, _, shape⟩ := shape
    rw [shape]
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, id, rfl, rfl⟩

end TcpLayerTopDataGeneralOpenBranch

namespace TcpLayerTopDataGeneralGo

section GoTail

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (zeroWindowAllow)

/-- ECN is on (`agreed.ecn`). -/
def ecnB (e : conn.Ecn) : Bool := match e with | .On => true | .Off => false

/-- The ECN state the `Go` tail leaves on row `c` before the text: `<CWR>`
clears `ece_owed` when ECN is on. -/
def tailEcn {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) : conn.EcnState :=
  if ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr then { c.ecn with ece_owed := false }
  else c.ecn

/-- The run of a segment the receive test does not accept ignores the CE mark: native
`arrive_open_general_with` honors CE only under `ce & is_acc` (RFC 3168 section 6.1.5: "the TCP
data receiver SHOULD ignore the CE codepoint on out-of-window packets"), so the run with `ce`
is the run with `false`. -/
theorem aogw_ce_untaken {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    {L W : U64}
    (hL : arrive.segment_length sg = ok L)
    (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
    (hacc : arrive.acceptable c.recv.next W sg.seq L = ok false) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len false := by
  -- `receive_window` reads RCV.NXT and the window edge, not the Timestamps setting.
  have hWs : ∀ st, conn.Conn.receive_window iR iM eR eM
      { c with incarnation := { c.incarnation with
        agreed := { c.incarnation.agreed with stamps := st } } } = ok W := by
    intro st
    obtain ⟨W1, h1, h1v⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM
      { c with incarnation := { c.incarnation with
        agreed := { c.incarnation.agreed with stamps := st } } }
    obtain ⟨W0, h0, h0v⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at h0
    obtain rfl := ok_inj h0
    rw [h1]
    congr 1
    exact UScalar.eq_of_val_eq (by rw [h1v, h0v])
  unfold arrive.Conn.arrive_open_general_with
  cases hs : c.incarnation.agreed.stamps <;>
    simp only [hs, hL, hWs, hacc, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_and]

#print axioms aogw_ce_untaken

end GoTail
end TcpLayerTopDataGeneralGo
