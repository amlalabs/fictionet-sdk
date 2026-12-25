import TcpLayer.Lemmas.Row.Edge.Ack
import TcpLayer.Lemmas.Row.Edge.Taken
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Frame.ButKarn

/-! # `edge_sync` of a row after a processed ACK

`edge_sync_ack` reads the window fields the ACK check leaves (`Took`, `Left`, `Same`) against the
log with the arrival and its reaction appended. It serves the ACK of our SYN, a newer segment and
an older one. -/

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckObs
open TcpLayerAcceptable (lifted)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerEdge

/-- A lowered congestion window offers no edge. -/
theorem maxOfferedEdge_cwnd (a : Agreed) (p ws : List Event) (lowers : CwndOnly ws) :
    maxOfferedEdge a (p ++ ws) = maxOfferedEdge a p := by
  induction ws using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton w e ih =>
    obtain ⟨t, rfl⟩ := lowers e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, maxOfferedEdge_not_received (fun r same => by cases same),
      ih fun e' member => lowers e' (List.mem_append_left _ member)]

variable {B E : Type}
  {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

theorem edge_sync_ack {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {aw offered : Nat} {ack pos : U64}
    (hm : RowMatchesIncButKarn deviceMtu lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (notWait : c.state ≠ .TimeWait) (reaction : ∀ e ∈ es, ReactEntry e)
    (synSent : c.send.iss.val < c.send.max.val) (peer : (peerSyn inc.proto).isSome = true)
    (order : c.send.iss.val ≤ c.send.una.val) (cycle : 4294967296 ≤ c.send.una.val)
    (ahead : c.send.una.val ≤ c.send.max.val) (limit : c.send.max.val ≤ 2 ^ 62)
    (flight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (most : c.send.max_window.val ≤ 1073725440)
    (processed : x.d.action = .process) (ackFlag : x.seg.header.flags.ack = true)
    (wire : x.seg.header.ack = UInt32.ofNat aw) (wireBound : aw < 4294967296)
    (value : ack.val = lifted c.send.una.val aw)
    (low : c.send.una.val - c.send.max_window.val ≤ ack.val) (high : ack.val ≤ c.send.max.val)
    (width : peerWindow x.seg (sndShiftNow inc.agreed inc.proto) = offered)
    (small : offered ≤ 1073725440) (place : UInt32.ofNat pos.val = x.seg.header.seq)
    (iss : c'.send.iss = c.send.iss)
    (una : c'.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val)
    (above : c.send.una.val ≤ ack.val →
      ((c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
          (lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
            (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
              le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
        c'.send.window.val = offered ∧ c'.send.wl1 = pos ∧ c'.send.wl2 = ack ∧
          Took c.send c'.send ack offered) ∧
      (¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) →
          (lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
            (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
              le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
        c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
          else c.send.window.val - (ack.val - c.send.una.val)) ∧
          c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧ Left c.send c'.send ack offered))
    (below : ack.val < c.send.una.val →
      c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2 ∧
        Same c.send c'.send) :
    Fld.edge_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (.received x m :: es)) := by
  intro _ _
  have lowers := cwndOnly_proj reaction
  rw [proto_procInc, maxOfferedEdge_cwnd _ _ _ lowers, sndState_cwnd _ _ _ lowers, iss]
  obtain ⟨issLog, unaLog, nxtLog, synLog, -, last, unset⟩ := hm .snd_sync (by simp) four synSent
  have old := hm .edge_sync (by simp) four notWait
  have ackWire : UInt32.ofNat ack.val = x.seg.header.ack := by
    rw [wire, value]
    exact (TcpLayerTopDataGeneralGoAckSeq.lifted_ack_cmp c.send.una.val c.send.max.val
      c.send.max_window.val aw cycle ahead (by omega) most wireBound (value ▸ low) (value ▸ high)).1
  have test : (lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
        (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
          le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) =
      (lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
        (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
          le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack)) := by
    rw [place, ackWire]
    rfl
  refine old.ack issLog unaLog nxtLog synLog
    (fun s k w h => ⟨(last notWait s k w h).1, (last notWait s k w h).2.1⟩) (unset notWait) peer order
    cycle ahead flight most processed ackFlag wire wireBound value low high width small una
    (fun up => ?_) (fun down => ?_)
  · obtain ⟨took, left⟩ := above up
    have fits {after : conn.Sending} (raised : Raised c.send after ack offered) :
        after.edge.val = max c.send.edge.val (ack.val + offered) := by
      have : (2 : Nat) ^ 62 = 4611686018427387904 := by decide
      rw [raised, Nat.min_eq_right (by have := U64.max_eq; omega)]
    rw [test] at took left
    refine ⟨?_, fun h => ?_, fun quiet older => ?_⟩
    · by_cases h : (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) ∨
          (lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
            (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
              le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack)) = true
      · exact fits (took h).2.2.2.2
      · exact fits (left (fun syn => h (.inl syn)) (Bool.eq_false_iff.mpr fun t => h (.inr t))).2.2.2.2
    · obtain ⟨w, -, wl2, t⟩ := took h
      exact ⟨⟨wl2, w⟩, t.1⟩
    · obtain ⟨w, -, wl2, t⟩ := left quiet older
      refine ⟨⟨wl2, w.trans (ite_eq_right ?_)⟩, t.1⟩
      -- a segment that is the last update again passes the test
      rintro ⟨samePos, sameAck⟩
      rw [samePos, place, sameAck, ackWire] at older
      simp [le32] at older
  · obtain ⟨w, -, wl2, t⟩ := below down
    exact ⟨⟨wl2, w⟩, t⟩

end TcpLayerEdge
