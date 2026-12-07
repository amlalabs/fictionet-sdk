import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Conn.UpdateStep
import TcpLayer.Effect.Conn.WindowOffered

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs Inc.appendOwn appendOwn_entries appendOwn_proto NonOpenOf
  hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep)
open TcpLayerTopFrameHostRows (ChangedRows)
open TcpLayerTopRowsInvPlus (ReopenKept RecordsInv recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitInputs

section SendLocalAndWire

/-- `output.Conn.outgoing` preserves the row's local and remote ports and the RST and ACK bits
of `pl.flags`. -/
theorem outgoing_ports_and_flags {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    o.source_port = c.incarnation.ends.local_port ∧
    o.destination_port = c.incarnation.ends.remote_port ∧
    ∀ bit, bit = 2 ∨ bit = 4 → o.flags.val.testBit bit = pl.flags.val.testBit bit := by
  have hece (bit : Nat) (hbit : bit = 2 ∨ bit = 4) : arrive.ECE.val.testBit bit = false := by
    rcases hbit with rfl | rfl <;> (rewrite [arrive.ECE_eq]; decide)
  have hcwr (bit : Nat) (hbit : bit = 2 ∨ bit = 4) : arrive.CWR.val.testBit bit = false := by
    rcases hbit with rfl | rfl <;> (rewrite [arrive.CWR_eq]; decide)
  have hurg (bit : Nat) (hbit : bit = 2 ∨ bit = 4) : arrive.URG.val.testBit bit = false := by
    rcases hbit with rfl | rfl <;> (rewrite [arrive.URG_eq]; decide)
  unfold output.Conn.outgoing at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨c1, _⟩, hc1, h⟩ := bind_ok_inv h
  have hc1_eq : c1 = c := by
    split at hc1
    · obtain ⟨_, _, hc1⟩ := bind_ok_inv hc1
      exact (Prod.mk.inj (ok_inj hc1)).1.symm
    · exact (Prod.mk.inj (ok_inj hc1)).1.symm
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, fl0⟩, hfl0, h⟩ := bind_ok_inv h
  have hfl0_b (bit : Nat) (hbit : bit = 2 ∨ bit = 4) :
      fl0.val.testBit bit = pl.flags.val.testBit bit := by
    have hececwr : (arrive.ECE ||| arrive.CWR).val.testBit bit = false := by
      rw [UScalar.val_or, Nat.testBit_or, hece bit hbit, hcwr bit hbit]; rfl
    split at hfl0
    · obtain ⟨i3, hi3, hfl0⟩ := bind_ok_inv hfl0
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
      split at hi3
      · rw [← ok_inj hi3]; exact TcpLayerSegmentOut.or_preserves_bit _ _ bit hececwr
      · split at hi3
        · rw [← ok_inj hi3]; exact TcpLayerSegmentOut.or_preserves_bit _ _ bit (hece bit hbit)
        · rw [← ok_inj hi3]
    · split at hfl0
      · obtain ⟨fl_a, hfla, hfl0⟩ := bind_ok_inv hfl0
        have hfla_b : fl_a.val.testBit bit = pl.flags.val.testBit bit := by
          split at hfla
          · rw [← ok_inj hfla]; exact TcpLayerSegmentOut.or_preserves_bit _ _ bit (hece bit hbit)
          · rw [← ok_inj hfla]
        obtain ⟨i3, hi3, hfl0⟩ := bind_ok_inv hfl0
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl0)
        split at hi3
        · rw [← ok_inj hi3, TcpLayerSegmentOut.or_preserves_bit _ _ bit (hcwr bit hbit), hfla_b]
        · rw [← ok_inj hi3, hfla_b]
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hfl0); rfl
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨fl1, _⟩, hfl1, h⟩ := bind_ok_inv h
  have hfl1_b (bit : Nat) (hbit : bit = 2 ∨ bit = 4) :
      fl1.val.testBit bit = pl.flags.val.testBit bit := by
    split at hfl1
    · obtain ⟨_, _, hfl1⟩ := bind_ok_inv hfl1
      obtain ⟨_, _, hfl1⟩ := bind_ok_inv hfl1
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hfl1)
      rw [TcpLayerSegmentOut.or_preserves_bit _ _ bit (hurg bit hbit), hfl0_b bit hbit]
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hfl1); exact hfl0_b bit hbit
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h, hc1_eq]
  exact ⟨rfl, rfl, hfl1_b⟩

/-- `output.Conn.outgoing` writes the window it is given. -/
theorem outgoing_window {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (win : U16)
    (o : fictionet_proto_tcp.segment.Outgoing)
    (h : output.Conn.outgoing iR iM eR eM c pl win = ok o) :
    o.window = win := by
  unfold output.Conn.outgoing at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair, lift, bind_ok] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]

/-- A plan flag byte with bit 1 set has the SYN bit. -/
theorem and_syn_ne_of_testBit (f : U8) (h : f.val.testBit 1 = true) :
    ((f &&& arrive.SYN) != 0#u8) = true := by
  have hne : f &&& arrive.SYN ≠ 0#u8 := by
    intro e
    have := congrArg UScalar.val e
    rw [UScalar.val_and] at this
    have h2 : (arrive.SYN : U8).val = 2 ^ 1 := arrive.SYN_val
    rw [h2, Nat.and_two_pow, h] at this
    simp at this
  simpa using hne

/-- `output.Conn.build` keeps the window `window_field` computes for the plan's flags. -/
theorem build_window {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pl : output.Plan) (b : output.Built)
    (hb : output.Conn.build iR iM eR eM c pl = ok (some b)) :
    output.Conn.window_field iR iM eR eM c pl.flags = ok b.window := by
  unfold output.Conn.build at hb
  obtain ⟨win, hwin, hb⟩ := bind_ok_inv hb
  suffices same : b.window = win by rw [same]; exact hwin
  simp only [lift, bind_ok] at hb
  obtain ⟨nf, -, hb⟩ := bind_ok_inv hb
  cases nf with
  | true =>
    simp only [↓reduceIte] at hb
    obtain ⟨o_hl, -, hb⟩ := bind_ok_inv hb
    cases o_hl with
    | none => cases ok_inj hb
    | some hl => obtain rfl := Option.some.inj (ok_inj hb); rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨⟨_, _⟩, -, hb⟩ := bind_ok_inv hb
    simp only [uncurry_apply_pair] at hb
    obtain ⟨_, -, hb⟩ := bind_ok_inv hb
    obtain ⟨_, -, hb⟩ := bind_ok_inv hb
    split at hb
    · obtain rfl := Option.some.inj (ok_inj hb); rfl
    · obtain ⟨o_hl, -, hb⟩ := bind_ok_inv hb
      cases o_hl with
      | none => cases ok_inj hb
      | some hl => obtain rfl := Option.some.inj (ok_inj hb); rfl

/-- `window_offered` with the right edge at RCV.NXT, far below the lifted ceiling, and an
empty receive buffer: the free room, the whole buffer (conn.rs `window_offered`: the room
grows by at least `update_step`, at most half the buffer, over the empty window). -/
theorem window_offered_closed_edge {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful iR iM) (c : conn.Conn B E)
    (hring : RingWf lw c.recv_buffer) (hempty : c.recv_buffer.len.val = 0)
    (hnext : c.incarnation.recv.next = seq.CYCLE)
    (hedge : c.incarnation.recv.edge = c.incarnation.recv.next) :
    ∃ wo : U64, conn.Conn.window_offered iR iM eR eM c = ok wo ∧
      wo.val = (lw.view c.recv_buffer.storage).length := by
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hnv : c.incarnation.recv.next.val = 4294967296 := by rw [hnext]; exact hcyc
  have hkept0 : (core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next).val = 0 := by
    rw [TcpLayerScoreboard.sat_val, hedge]; simp
  obtain ⟨rm, hrm, hrmv⟩ := TcpLayerTopDataUser.conn_room_spec eR eM lw c hring
  rw [hempty, Nat.sub_zero] at hrmv
  rewrite [conn.Conn.window_offered_eq, conn.Conn.receive_window_eq]; simp only [TcpEffect.sub0_eq]
  simp only [lift, bind_ok]
  rw [hrm, bind_ok]
  by_cases heq : rm = core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next
  · simp only [heq, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    have h1 := congrArg UScalar.val heq
    rw [hkept0] at h1 ⊢
    omega
  · simp only [heq, ↓reduceIte]
    rewrite [conn.Conn.update_step_eq]
    simp only [lw.as_ref, TcpEffect.capacity_lawful lw, bind_ok]
    obtain ⟨half, hhalf, _, hhalf_hi⟩ := ok_of_spec
      (core.num.Usize.div_ceil.spec_bounds (Slice.len (lw.view c.recv_buffer.storage)) 2#usize (by decide))
    rw [hhalf, bind_ok]
    simp only [lift, bind_ok]
    obtain ⟨step, hstep, hstepv⟩ := TcpEffect.min64_exists
      (UScalar.cast .U64 half) c.incarnation.agreed.send_mss
    rw [hstep, bind_ok]
    have h2 : (2#usize : Usize).val = 2 := by scalar_tac
    rw [h2, Slice.len_val] at hhalf_hi
    have hcast : (UScalar.cast .U64 half).val ≤ half.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
    have hmin := Nat.min_le_left (UScalar.cast .U64 half).val c.incarnation.agreed.send_mss.val
    have hstep_le : step.val ≤ (lw.view c.recv_buffer.storage).length := by
      rw [hstepv]; omega
    obtain ⟨sum, hsum, hsumv⟩ := ok_of_spec
      (UScalar.add_spec (x := core.num.U64.saturating_sub c.incarnation.recv.edge c.incarnation.recv.next)
        (y := step) (by
          have hu64 : UScalar.max .U64 = 18446744073709551615 := by
            simp only [UScalar.max, UScalarTy.numBits]; decide
          rw [hkept0, hu64]
          have := step.hBounds
          simp only [UScalarTy.numBits] at this
          omega))
    rw [hsum, bind_ok]
    have hge : rm >= sum := by
      rw [TcpLayerTopTimersTickRow.uscalar_ge_iff]
      rw [hkept0] at hsumv
      omega
    simp only [hge, ↓reduceIte]
    obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_IScalar_spec 1#u64 31#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have hi2_eq : i2.val = 2147483648 := by
      rw [hi2v, Nat.shiftLeft_eq]
      have h1 : (1#u64 : U64).val = 1 := rfl
      have h31 : (31#i32 : I32).toNat = 31 := by decide
      have hsz : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
      rw [h1, h31, hsz]
      norm_num
    have hi2_le : i2.val ≤ seq.LIMIT.val := by omega
    obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := i2) hi2_le)
    rw [hi2, bind_ok, hi3, bind_ok]
    have hnl : ¬ (c.incarnation.recv.next >= i3) := by
      rw [TcpLayerTopTimersTickRow.uscalar_ge_iff]
      omega
    simp only [hnl, ↓reduceIte]
    exact ⟨rm, rfl, hrmv⟩

/-- output.rs `window_field` on a SYN: `window_offered`, at most 65535 (RFC 7323 section
2.2: the window of a SYN is never scaled). With the right edge at RCV.NXT and the buffer
empty, that is the buffer's capacity. -/
theorem window_field_syn {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful iR iM) (c : conn.Conn B E) (flags : U8) (w : U16)
    (hbit : flags.val.testBit 1 = true) (hring : RingWf lw c.recv_buffer)
    (hempty : c.recv_buffer.len.val = 0)
    (hnext : c.incarnation.recv.next = seq.CYCLE)
    (hedge : c.incarnation.recv.edge = c.incarnation.recv.next)
    (h : output.Conn.window_field iR iM eR eM c flags = ok w) :
    w.val = min (lw.view c.recv_buffer.storage).length 65535 := by
  unfold output.Conn.window_field at h
  simp only [lift, bind_ok, and_syn_ne_of_testBit flags hbit, ↓reduceIte] at h
  obtain ⟨wo, hwo, hwov⟩ := window_offered_closed_edge iR iM eR eM lw c hring hempty hnext hedge
  rw [hwo, bind_ok] at h
  obtain ⟨m, hm, h⟩ := bind_ok_inv h
  have hmv := TcpEffect.min64_val hm
  obtain rfl := ok_inj h
  have h65535 : (65535#u64 : U64).val = 65535 := rfl
  rw [h65535, hwov] at hmv
  have hle : m.val ≤ 65535 := by rw [hmv]; exact Nat.min_le_right _ _
  rw [UScalar.cast_val_eq, hmv]
  exact Nat.mod_eq_of_lt (by
    show min (lw.view c.recv_buffer.storage).length 65535 < 2 ^ 16
    have : (2 : Nat) ^ 16 = 65536 := by norm_num
    omega)

end SendLocalAndWire

section EndpointDischarges

/-! ## Section 2: Unconditional `SentEndpointObl`, `ISN`, and `IncReopens` Discharges -/

/-- Unconditional discharge of `SentEndpointObl.open_local_addr`:
`(rowSendMore row pair).localAddress = net.localAddress` whenever `network pair = some net`. -/
theorem emit_open_local_addr {B E : Type} (row : conn.Conn B E)
    (pair : Lookup.Pair Address) (net : Network)
    (hnet : network pair = some net) :
    (rowSendMore row pair).localAddress = net.localAddress := by
  unfold rowSendMore
  dsimp only
  simp only [network] at hnet
  cases ha : pair.localSocket.address <;> cases hb : pair.remoteSocket.address <;>
    simp [ha, hb] at hnet
  · subst hnet; rfl
  · subst hnet; rfl

/-- Unconditional discharge of `SentEndpointObl.open_source_sel` whenever `entries inc.log`
contains no wildcard `openActive none` call (every native `openActive` supplies `some addr`,
`RfcFormTcpReading.kept_activeOpen_local`). -/
theorem emit_open_source_sel_of_no_wildcard {M : Type}
    (net : Network) (tr : List (Entry M)) (x : Tx) (m : SendMore)
    (hno_wild : ∀ t b r, Entry.user t (.openActive none b r) ∉ tr) :
    ∀ i t b r, i < tr.length → tr[i]? = some (.user t (.openActive none b r)) →
      b = false → net.remoteInvalid = false →
      x.seg.header.flags.syn = true →
      (∀ k, i < k → k < tr.length → ∀ y n, tr[k]? = some (.sent y n) →
        y.seg.header.flags.syn = false) →
      ∃ k s addr, i < k ∧ k < tr.length ∧ tr[k]? = some (.sourceSelected s addr) ∧
        m.localAddress = addr := by
  intro i t b r _ hi
  exact absurd (List.mem_of_getElem? hi) (hno_wild t b r)

/-- Unconditional discharge of `SentEndpointObl.locAddr_new` when every prior `.sent` and
`.received` entry in `tr` recorded `net.localAddress` (`Ev.Ok net`). -/
theorem emit_locAddr_of_consistent {B E M : Type}
    (row : conn.Conn B E) (pair : Lookup.Pair Address) (net : Network)
    (tr : List (Entry M))
    (hnet : network pair = some net)
    (hsent : ∀ i y n, i < tr.length → tr[i]? = some (.sent y n) →
      n.localAddress = net.localAddress)
    (hrecv : ∀ i y n, i < tr.length → tr[i]? = some (.received y n) →
      n.localAddress = net.localAddress) :
    let m := rowSendMore row pair
    (∀ i y n, i < tr.length → tr[i]? = some (.sent y n) → m.localAddress = n.localAddress) ∧
    (∀ i y n, i < tr.length → tr[i]? = some (.received y n) → m.localAddress = n.localAddress) := by
  have hloc := emit_open_local_addr row pair net hnet
  exact ⟨fun i y n hi h => hloc.trans (hsent i y n hi h).symm,
    fun i y n hi h => hloc.trans (hrecv i y n hi h).symm⟩

/-- Unconditional discharge of `SentEndpointObl.isn_new` (`IsnFormulaOk`) whenever
`tx.seg.header.flags.syn = false ∨ (sndState a p).iss.isSome = true` (all non-SYN send
kinds plus SYN / SYN-ACK retransmissions once `iss` is already on the trace). -/
theorem emit_isn_non_first_syn (net : Network) (lcfg : LocalConfig)
    (a : Agreed) (p : List Event) (tx : Tx)
    (hnot_first : tx.seg.header.flags.syn = false ∨ (sndState a p).iss.isSome = true) :
    IsnFormulaOk net lcfg a p tx := by
  intro hsyn hiss_none
  rcases hnot_first with hsf | hsome
  · rw [hsf] at hsyn; cases hsyn
  · rw [hiss_none] at hsome; cases hsome

/-- Unconditional discharge of `SentEndpointObl.isn_new` (`IsnFormulaOk`) for a fresh
(non-reopened) first `<SYN>` whose recorded selection clock matches `seat_syn_iss_spec`. -/
theorem emit_isn_seated_at_clock (rb : Usize) (key : Std.Array U8 32#usize)
    (ends : conn.Ends) (a : Agreed) (p : List Event) (tx : Tx) (start clock : U64)
    (hsrc : tx.seg.header.srcPort = UInt16.ofNat ends.local_port.val)
    (hdst : tx.seg.header.dstPort = UInt16.ofNat ends.remote_port.val)
    (hchosen : tx.isnChosenAt.getD tx.t = clock.val)
    (htime : clock.val ≤ tx.t)
    (hseq : tx.seg.header.seq = UInt32.ofNat start.val)
    (hseat : UInt32.ofNat start.val =
      UInt32.ofNat (250 * clock.val +
        tcpIsnOffset key (rowNet ends.network)
          (UInt16.ofNat ends.local_port.val)
          (UInt16.ofNat ends.remote_port.val))) :
    IsnFormulaOk (rowNet ends.network) (tcpLocalConfigOf rb key) a p tx := by
  intro _ _
  refine ⟨by rwa [hchosen], ?_⟩
  rw [hseq, hseat, hsrc, hdst, hchosen]
  rfl

/-- An emitted fresh SYN uses the retained selection clock. Once the
trace already has an ISS, retransmissions require no new selection. -/
theorem emit_isn_of_selected_row {B E : Type}
    (rb : Usize) (key : Std.Array U8 32#usize) (row : conn.Conn B E)
    (a : Agreed) (p : List Event) (tx : Tx)
    (iss_le_max : row.send.iss.val ≤ row.send.max.val)
    (sent_iss : row.send.iss.val < row.send.max.val →
      (sndState a p).iss = some (UInt32.ofNat row.send.iss.val))
    (ports : tx.seg.header.srcPort = UInt16.ofNat row.ends.local_port.val ∧
      tx.seg.header.dstPort = UInt16.ofNat row.ends.remote_port.val)
    (wire_iss : tx.seg.header.flags.syn = true → tx.seg.header.seq = UInt32.ofNat row.send.iss.val)
    (recorded : tx.isnChosenAt = TcpLayerTopTimersRowEmit.emitIsnChosenAt row tx.seg)
    (selection : tx.seg.header.flags.syn = true → row.send.max = row.send.iss →
      TcpLayerTopTimersEmitRow.FreshIssSelected key row ∧ row.incarnation.isn_chosen_at.val ≤ tx.t) :
    IsnFormulaOk (rowNet row.ends.network) (tcpLocalConfigOf rb key) a p tx := by
  intro syn unsent
  have first : row.send.max = row.send.iss := by
    apply UScalar.eq_of_val_eq
    by_contra unequal
    have sent := sent_iss (Nat.lt_of_le_of_ne iss_le_max (Ne.symm unequal))
    rw [unsent] at sent
    cases sent
  obtain ⟨formula, before_send⟩ := selection syn first
  have chosen : tx.isnChosenAt.getD tx.t = row.incarnation.isn_chosen_at.val := by
    rw [recorded]
    simp [TcpLayerTopTimersRowEmit.emitIsnChosenAt, syn, first]
  exact emit_isn_seated_at_clock rb key row.ends a p tx
    row.send.iss row.incarnation.isn_chosen_at ports.1 ports.2 chosen before_send
    (wire_iss syn) formula syn unsent

/-- `ReopenOkUntimed` preservation across appending `.sent tx` to an active reopened
incarnation (`rest = []`). -/
theorem reopenOkUntimed_snoc_sent_opened {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {aOld aNew : Agreed} {old opened : List Event} {tx : Tx}
    (hro : ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew opened [])
    (hvu' : ValidTraceUntimed cfgOf secret net tolPpm aNew (opened ++ [.sent tx]))
    (hnew_syn : tx.seg.isSyn = true → tx.seg.header.flags.rst = false →
      (sndState aNew opened).iss = none → ReopenIsnOk aOld old tx.seg.header.seq) :
    ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew (opened ++ [.sent tx]) [] := by
  rcases hro with ⟨hOld, _, ⟨x, y, tail, hlast, hact, hopen, ht, hb, ha⟩, hisn, _, hstamps⟩
  refine ⟨hOld, hvu',
    ⟨x, y, tail ++ [.sent tx], hlast, hact, by rw [hopen]; simp, ht, hb, ha⟩,
    ?_, fun h => by rcases h with ⟨z, hz, _⟩ | ⟨t0, hz⟩ <;> simp at hz, hstamps⟩
  intro iss hiss'
  rw [TcpLayerTopTimersSendRfc.sndState_snoc_sent] at hiss'
  unfold sndStep at hiss'
  dsimp only at hiss'
  split at hiss'
  · exact hisn iss hiss'
  · rename_i hnrst
    have hrst_f : tx.seg.header.flags.rst = false := by
      cases hr : tx.seg.header.flags.rst <;> simp [hr] at hnrst
      rfl
    cases hiss0 : (sndState aNew opened).iss with
    | some iss0 =>
      simp only [hiss0, Option.some.injEq] at hiss'
      subst hiss'
      exact hisn iss0 hiss0
    | none =>
      cases hsyn : tx.seg.isSyn with
      | false =>
        simp [hiss0, hsyn] at hiss'
      | true =>
        simp only [hiss0, hsyn, ↓reduceIte, Option.some.injEq] at hiss'
        subst hiss'
        exact hnew_syn hsyn hrst_f hiss0

end EndpointDischarges

section FrameAndRecords

/-! ## Section 3: Post-`PLAN_AGAIN` `aux = []`, Frame Observers, and `RowRecords` (`RowsInvPlus`) -/

/-- On `PLAN_AGAIN`, `restart_after_idle` executes in `plan_row` during `Layer.prepare`
and never in `output.Conn.sent` during `Layer.emit`; hence the post-send `aux` list
is identically `[]`. -/
def emitAuxNil : List TimerAuxEntry := []

/-- Every host-log event produced by `emitCallsEvs ... emitAuxNil` is a non-OPEN event
of record `nm`. -/
theorem emitCallsEvs_nonOpenOf (nm : Nat) (pair : Lookup.Pair Address) (t : Nat)
    (tx : Tx) (more : SendMore) :
    ∀ h0 ∈ toHostLog (emitCallsEvs nm pair t tx more emitAuxNil), NonOpenOf nm h0 := by
  intro h0 hh0
  simp only [emitCallsEvs, emitAuxNil, TcpLayerTopTimersRowEmit.emitTags, List.map_nil,
    List.map_cons, toHostLog, List.mem_singleton] at hh0
  subst hh0
  exact ⟨TcpLayerTopTimersRowEmit.emitSentTag pair tx more, rfl, rfl⟩

/-- Universal base observer groups preserved unconditionally across any single emitted
segment `[.entry (.sent tx more)]` (`emitAuxNil`). -/
def emitBaseKeptObs : List Obs :=
  [.names, .awaits, .rxProc, .pfx, .pathRoom, .closures]

/-- `SentCorePreserved` preserves `HasFourTuple` and `≠ .TimeWait` backwards from `row'`
to `row` (handling `after_fin_sent` transitions `.SynReceived`/`.Established` -> `.FinWait1`
and `.CloseWait` -> `.LastAck`, none of which enter `.TimeWait`). -/
theorem sentCore_four_not_tw {B E : Type} {row row' : conn.Conn B E}
    (hcore : SentCorePreserved row row') :
    HasFourTuple row'.state → row'.state ≠ .TimeWait →
      HasFourTuple row.state ∧ row.state ≠ .TimeWait := by
  intro hft' hntw'
  have hft : HasFourTuple row.state := hcore.hasFourTuple_iff.mp hft'
  refine ⟨hft, ?_⟩
  rcases hcore.state_step with e | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
  · intro htw
    apply hntw'
    change row'.incarnation.state = .TimeWait
    rw [e]
    exact htw
  · intro htw; change row.incarnation.state = .TimeWait at htw; rw [e1] at htw; cases htw
  · intro htw; change row.incarnation.state = .TimeWait at htw; rw [e1] at htw; cases htw
  · intro htw; change row.incarnation.state = .TimeWait at htw; rw [e1] at htw; cases htw

/-- `ReopenKept` across `SentCorePreserved` whenever `reopen.from_tw` and `reopen.saved`
are unchanged while in `.SynReceived` (`SentCorePreserved.state_step` never transitions
into `.SynReceived`). -/
theorem reopenKept_of_emit {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    (hcore : SentCorePreserved row row')
    (hreop_sr : row'.state = .SynReceived →
      row'.reopen.from_tw = true →
      row.reopen.from_tw = true ∧ row'.reopen.saved = row.reopen.saved) :
    ReopenKept row row' := by
  intro hsr' hftw'
  obtain ⟨hftw, hsaved⟩ := hreop_sr hsr' hftw'
  rcases hcore.state_step with e | ⟨_, e2⟩ | ⟨_, e2⟩ | ⟨_, e2⟩
  · exact ⟨by change row.incarnation.state = .SynReceived; rw [← e]; exact hsr',
      hftw, hsaved, by rw [hcore.now_eq]⟩
  · change row'.incarnation.state = .SynReceived at hsr'; rw [e2] at hsr'; cases hsr'
  · change row'.incarnation.state = .SynReceived at hsr'; rw [e2] at hsr'; cases hsr'
  · change row'.incarnation.state = .SynReceived at hsr'; rw [e2] at hsr'; cases hsr'

/-- Unconditional preservation of `RowPathCong` across `Layer.emit` whenever `path_mss`
and `congestion.mss` are unchanged (as holds on every `output.Conn.sent` path). -/
theorem rowPathCong_after_emit {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hp : RowPathCong row inc)
    (hcore : SentCorePreserved row row')
    (hpm : row'.send_cold.path_mss = row.send_cold.path_mss)
    (hcm : row'.congestion.mss = row.congestion.mss) :
    RowPathCong row' (Inc.appendOwn inc [.entry (.sent tx more)]) :=
  hp.of_append (sentCore_four_not_tw hcore)
    (congrArg conn.Ends.network hcore.ends_eq)
    hpm hcm
    (congrArg conn.Agreed.stamps hcore.agreed_eq)
    (by rw [appendOwn_entries])
    (fun e he t0 n0 => by
      simp only [entries, List.mem_singleton] at he
      subst he
      refine ⟨?_, ?_⟩ <;> intro h <;> cases h)

/-- Preservation of `RowSackCong` across `Layer.emit`: the board, SND.UNA and the
dropped marker are kept (`SentCorePreserved`), and SND.MAX does not go down
(`hmax`, `SentCursor.max_val`). -/
theorem rowSackCong_after_emit {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hs : RowSackCong lwE row inc)
    (hcore : SentCorePreserved row row')
    (hmax : row.send.max.val ≤ row'.send.max.val)
    (hkept : row'.resend = .First →
      row.resend = .First ∧ row'.send_cold.rxt = row.send_cold.rxt ∧
      row'.congestion.recovery = row.congestion.recovery ∧
      row'.congestion.mss = row.congestion.mss ∧
      row'.send.next = row.send.next ∧ row'.send.max = row.send.max ∧
      tx.seg.isSyn = false ∧ ∀ y, retransmits inc.agreed (proj (entries inc.log)) tx.seg y = false) :
    RowSackCong lwE row' (Inc.appendOwn inc [.entry (.sent tx more)]) :=
  hs.of_append
    (first := TcpLayerTopRowSack.FirstOwed.after_sent hs.first_owed
      (fun four => hcore.hasFourTuple_iff.mp four) hcore.send_una_eq
      hcore.sacked_eq hkept rfl (by rw [appendOwn_entries]; rfl))
    (fun four => hcore.hasFourTuple_iff.mp four)
    (by rw [hcore.sacked_eq])
    rfl
    (by rw [appendOwn_entries])
    (fun e he t0 => by
      simp only [entries, List.mem_singleton] at he
      subst he
      intro hc; cases hc)
    (fun e he x m => by
      simp only [entries, List.mem_singleton] at he
      subst he
      intro hc; cases hc)
    hcore.send_una_eq hmax (by rw [hcore.sacked_eq])

end FrameAndRecords

#print axioms outgoing_ports_and_flags
#print axioms outgoing_window
#print axioms and_syn_ne_of_testBit
#print axioms build_window
#print axioms window_offered_closed_edge
#print axioms window_field_syn
#print axioms emit_open_local_addr
#print axioms emit_open_source_sel_of_no_wildcard
#print axioms emit_locAddr_of_consistent
#print axioms emit_isn_non_first_syn
#print axioms emit_isn_seated_at_clock
#print axioms reopenOkUntimed_snoc_sent_opened
#print axioms emitCallsEvs_nonOpenOf
#print axioms sentCore_four_not_tw
#print axioms reopenKept_of_emit
#print axioms rowPathCong_after_emit
#print axioms rowSackCong_after_emit
end TcpLayerTopTimersRowEmitInputs
