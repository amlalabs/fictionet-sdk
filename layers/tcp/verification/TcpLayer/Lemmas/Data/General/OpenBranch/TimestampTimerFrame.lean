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
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith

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

export TcpEffect (stepReply)

/-- `arrive_ack_with`'s answer read back from the `b6` match. -/
theorem owes_of_ack_owed (c2 : Bool) (o : Bool) (b7 : Bool)
    (h : (if c2 = true then (ok true : Result Bool) else ok o) = ok b7) : b7 = (c2 || o) := by
  cases c2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> rw [← ok_inj h] <;> simp

/-- The segment goes past the fourth check to the ACK stage, which gets the row as it came:
`retry_passive_syn` declines it and `arrive_open_syn` does not get it (`synEnds`). It is a segment
without SYN, or an old SYN on a SYN-RECEIVED row that would go back to LISTEN. -/
def PostSyn {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (c1 : conn.Conn B E) : Prop :=
  (∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r → r.synEnds c = false ∧
    arrive.Conn.retry_passive_syn iR iM eR eM c sg r.lifted r.pawsHit r.unsent = ok (none, c)) ∧
    c1 = c

/-- A segment without SYN goes past the fourth check. -/
theorem post_syn_of_no_syn {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg)
    (noSyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false) : PostSyn iR iM eR eM c sg c := by
  have readSyn : arrive.has sg.flags arrive.SYN = ok false := by
    rw [TcpLayerArrive.has_syn, noSyn]
  exact ⟨fun r checks => ⟨TcpEffect.OpenReads.synEnds_of_no_syn c
    (TcpLayerArrive.ok_inj (checks.readSyn.symm.trans readSyn)),
    TcpEffect.retry_passive_syn_of_no_syn iR iM eR eM c sg _ _ _ readSyn⟩, rfl⟩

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


end GoTail
end TcpLayerTopDataGeneralGo
