import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynRxNative
import TcpLayer.Effect.Output.PlanSynReceived

/-! # Bare-IP loopback TCP SYN-ACK wire helpers and two-row `choose_len` lemmas

Provides the 32-byte loopback SYN-ACK outgoing header and RFC specification,
the 8192-byte window and outgoing-header lemmas for `SynReceived`, and the
two-row `Tcp.choose_len` helpers for selecting `row 0` and checking quietness
from `turn = 1`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

/-- Outgoing TCP SYN-ACK header emitted by the listening server over `192.0.2.1`
(MTU 1500, 8192-byte receive buffer). -/
def loopbackSynAckOutgoing (serverPort clientPort : U16) (srvIss32 cliAck32 : U32) :
    fictionet_proto_tcp.segment.Outgoing :=
  { source_port := serverPort
    destination_port := clientPort
    sequence := srvIss32
    acknowledgment := cliAck32
    flags := arrive.SYN ||| arrive.ACK
    window := 8192#u16
    urgent := 0#u16
    options :=
      { mss := some 1460#u16
        window_scale := some 0#u8
        timestamps := none
        sack_permitted := .Yes
        sack := Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
        sack_len := 0#u8 } }

/-- RFC TCP segment corresponding to `loopbackSynAckOutgoing`. -/
def loopbackSynAckSpec (serverPort clientPort : U16) (srvIss32 cliAck32 : U32) :
    TcpProtoSpec.Segment :=
  TcpSegmentRfc.segOf (loopbackSynAckOutgoing serverPort clientPort srvIss32 cliAck32) [] []

theorem loopback_syn_ack_header_len (serverPort clientPort : U16) (srvIss32 cliAck32 : U32) :
    fictionet_proto_tcp.segment.header_len
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      (loopbackSynAckOutgoing serverPort clientPort srvIss32 cliAck32) 0#usize 0#usize =
      ok (some 32#usize) := by
  obtain ⟨r, hr, hspec⟩ := Library.ok_of_spec
    (TcpSegmentRfc.header_len_spec (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      (loopbackSynAckOutgoing serverPort clientPort srvIss32 cliAck32) 0#usize 0#usize)
  have hHl : TcpSegmentRfc.HlOut (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      (loopbackSynAckOutgoing serverPort clientPort srvIss32 cliAck32) 0 0 (some 32#usize) := by
    refine ⟨by simp [loopbackSynAckOutgoing], ?_, ?_, ?_⟩
    · simp [loopbackSynAckOutgoing, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
        TcpSegmentRfc.wsR, TcpSegmentRfc.spR, TcpSegmentRfc.tsR, TcpSegmentRfc.sackR]
    · simp [loopbackSynAckOutgoing, TcpSegmentRfc.optBytesR, TcpSegmentRfc.mssR,
        TcpSegmentRfc.wsR, TcpSegmentRfc.spR, TcpSegmentRfc.tsR, TcpSegmentRfc.sackR]
    · simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  cases r with
  | none => exact absurd hHl (fun h => TcpSegmentRfc.hl_none_some hspec h)
  | some n =>
    have hEq : n = 32#usize := UScalar.eq_of_val_eq (TcpSegmentRfc.hl_some_unique hspec hHl)
    rwa [hEq] at hr

theorem loopback_syn_ack_window_8192 (row : LoopbackTcpRow) (cliNext64 cliEdge64 : U64)
    (hBuf : row.recv_buffer.storage = loopbackTcpBuf)
    (hLen : row.recv_buffer.len = 0#usize)
    (hNext : row.incarnation.recv.next = cliNext64)
    (hEdge : row.incarnation.recv.edge = cliEdge64)
    (hDiff : cliEdge64.val = cliNext64.val + 8192) :
    output.Conn.window_field bRef bMut eRef eMut row (arrive.SYN ||| arrive.ACK) = ok 8192#u16 := by
  have hWin : conn.Conn.window_offered bRef bMut eRef eMut row = ok 8192#u64 := by
    have hAsRef : bRef.as_ref row.recv_buffer.storage = ok row.recv_buffer.storage.slice := rfl
    have hSLen : row.recv_buffer.storage.slice.len = 8192#usize := by
      apply UScalar.eq_of_val_eq; rw [Slice.len_val, hBuf]; exact loopback_tcp_buf_len
    have hRoom8192 : ring.Ring.room bRef bMut row.recv_buffer = ok 8192#usize := by
      unfold ring.Ring.room; rw [hAsRef, Std.bind_ok, hSLen, hLen]
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := 8192#usize) (y := 0#usize) (by change 0 ≤ 8192; omega))
      rwa [show v = 8192#usize from UScalar.eq_of_val_eq (by simpa using hvv)] at hv
    have hSat8192 : core.num.U64.saturating_sub cliEdge64 cliNext64 = 8192#u64 :=
      UScalar.eq_of_val_eq (by rw [TcpLayerScoreboard.sat_val]; change cliEdge64.val - cliNext64.val = 8192; omega)
    have hCast : UScalar.cast .U64 (8192#usize : Usize) = 8192#u64 :=
      UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by change 8192 < 2 ^ 64; decide)]; rfl)
    simp only [conn.Conn.window_offered_eq, conn.Conn.receive_window_eq, conn.Conn.room_eq,
      TcpEffect.sub0_eq, Std.bind_ok, hRoom8192, hNext, hEdge, hSat8192, hCast, ↓reduceIte]
  refine (TcpEffect.window_field_effect bRef bMut eRef eMut row (arrive.SYN ||| arrive.ACK) 8192#u16).mpr ?_
  have hCast16 : UScalar.cast .U16 (8192#u64 : U64) = 8192#u16 :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  rw [← hCast16]
  exact .syn (by unfold arrive.SYN arrive.ACK; decide) hWin (by rw [TcpEffect.min64_eq]; congr 1)

theorem loopback_syn_ack_outgoing_eq (row : LoopbackTcpRow) (serverPort clientPort : U16)
    (srvIss32 cliAck32 : U32) (start : U64)
    (hEnds : row.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address
        local_port := serverPort, remote_port := clientPort })
    (hStamps : row.incarnation.agreed.stamps = .Off)
    (hScaling : row.incarnation.agreed.scaling = .On)
    (hSack : row.incarnation.agreed.sack = .On)
    (hEcnOn : row.incarnation.agreed.ecn = .Off)
    (hEcnEn : row.incarnation.ecn.enabled = .Off)
    (hUrg : row.incarnation.send_cold.urgent_active = false)
    (hTsOff : row.settings.offer_timestamps = false)
    (hActTs : row.incarnation.send_cold.active_ts_offer = .Current)
    (hShift : row.incarnation.agreed.receive_shift = 0#u8)
    (hMss : row.incarnation.agreed.receive_mss = 1460#u64)
    (hWireSeq : seq.wire start = ok srvIss32)
    (hWireAck : seq.wire row.incarnation.recv.next = ok cliAck32) :
    output.Conn.outgoing bRef bMut eRef eMut row
      { seq := start, text := 0#u64, flags := arrive.SYN ||| arrive.ACK } 8192#u16 =
      ok (loopbackSynAckOutgoing serverPort clientPort srvIss32 cliAck32) := by
  let fl := arrive.SYN ||| arrive.ACK
  have hOpts : output.Conn.options bRef bMut eRef eMut row fl false =
      ok (loopbackSynAckOutgoing serverPort clientPort srvIss32 cliAck32).options := by
    have hSynTs : conn.Conn.syn_timestamp_offer bRef bMut eRef eMut row = ok false := by
      unfold conn.Conn.syn_timestamp_offer; rw [hTsOff, hActTs]
    have hBase : TcpEffect.OptionsBase bRef bMut eRef eMut row fl TcpEffect.optionsAbsent :=
      .no_timestamps hSynTs (by simp [TcpEffect.optionsStampsOn, hStamps])
    refine (TcpEffect.options_effect bRef bMut eRef eMut row fl false _).mpr ?_
    have hRun := TcpEffect.OptionsRun.syn (has_text := false) (by unfold fl arrive.SYN arrive.ACK; decide) hBase
    convert hRun using 1
    simp [loopbackSynAckOutgoing, TcpEffect.optionsAbsent, TcpEffect.optionsSynWindowScale,
      TcpEffect.optionsSynSackPermitted, TcpEffect.optionsScalingOn, TcpEffect.optionsSackOn,
      hScaling, hSack, hShift, hMss]
    exact UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  refine (TcpEffect.outgoing_effect bRef bMut eRef eMut row _ 8192#u16 _).mpr ?_
  have hBaseFlags : TcpEffect.outgoingBaseFlags row { seq := start, text := 0#u64, flags := fl } = fl := by
    simp [TcpEffect.outgoingBaseFlags, TcpEffect.outgoingEcnEnabled, hEcnEn,
      TcpEffect.outgoingEcnOn, hEcnOn, fl, arrive.SYN, arrive.ACK]
  have hAckBit : (((arrive.SYN ||| arrive.ACK) &&& arrive.ACK) != 0#u8) = true := by
    unfold arrive.SYN arrive.ACK; decide
  have hRun := TcpEffect.OutgoingRun.mk (iR := bRef) (iM := bMut) (eR := eRef) (eM := eMut)
    (self := row) (plan := { seq := start, text := 0#u64, flags := fl }) (window := 8192#u16)
    (.ack hAckBit hWireAck)
    (.off (by simp [TcpEffect.outgoingUrgentCond, hUrg]))
    hWireSeq
    (by simpa [show ¬ ((0#u64 : U64) > 0#u64) by decide] using hOpts)
  convert hRun using 1
  simp [loopbackSynAckOutgoing, hEnds, hBaseFlags, fl]

theorem loopback_choose_len_two_pick0 (h h1 : AppVecTcpHost) (r0 r1 : LoopbackTcpRow)
    (hOwed : h.owed_len = 0#usize) (hDef : h.deferred_mask = 0#u8)
    (hRows : h.rows = loopbackTwoTcpRows r0 r1) (hTurn : h.turn = 0#usize)
    (n : Usize) (hP0 : Tcp.offer vecTcpMemory h 0#usize 0#u64 = ok (some n, h1)) :
    Tcp.choose_len vecTcpMemory h 0#u64 = ok (some n, h1) := by
  have hClk0 : seq.clock_at 0#u64 = ok 0#u64 := by
    unfold seq.clock_at
    rw [ite_eq_left (by unfold seq.FAR core.num.U64.MAX U64.rMax; decide)]
  rw [TcpEffect.Tcp.choose_len_eq]
  apply thenOk hClk0
  rw [hOwed, hDef]
  rw [ite_eq_right (by decide : ¬ (((0#usize : Usize) > 0#usize) || (0#u8 != 0#u8)) = true)]
  apply thenOk (by rw [hRows]; exact loopback_row_count r0 r1)
  rw [ite_eq_left (by decide : (2#usize : Usize) > 0#usize)]
  apply thenOk (a := 0#usize) (by rw [hTurn, ite_eq_left (by decide)])
  rw [TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 h 2#usize 0#usize 0#usize
    (by decide) (by decide)]
  exact thenOk2 hP0 rfl

theorem loopback_choose_len_two_turn1_quiet (h : AppVecTcpHost) (r0 r1 : LoopbackTcpRow)
    (hOwed : h.owed_len = 0#usize) (hDef : h.deferred_mask = 0#u8)
    (hRows : h.rows = loopbackTwoTcpRows r0 r1) (hTurn : h.turn = 1#usize)
    (hQ0 : Tcp.offer vecTcpMemory h 0#usize 0#u64 = ok (none, h))
    (hQ1 : Tcp.offer vecTcpMemory h 1#usize 0#u64 = ok (none, h)) :
    Tcp.choose_len vecTcpMemory h 0#u64 = ok (none, { h with prepared := .Nothing }) := by
  have hClk0 : seq.clock_at 0#u64 = ok 0#u64 := by
    unfold seq.clock_at
    rw [ite_eq_left (by unfold seq.FAR core.num.U64.MAX U64.rMax; decide)]
  rw [TcpEffect.Tcp.choose_len_eq]
  apply thenOk hClk0
  rw [hOwed, hDef]
  rw [ite_eq_right (by decide : ¬ (((0#usize : Usize) > 0#usize) || (0#u8 != 0#u8)) = true)]
  apply thenOk (by rw [hRows]; exact loopback_row_count r0 r1)
  rw [ite_eq_left (by decide : (2#usize : Usize) > 0#usize)]
  apply thenOk (a := 1#usize) (by rw [hTurn, ite_eq_left (by decide)])
  rw [TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 h 2#usize 1#usize 1#usize
    (by decide) (by decide)]
  apply thenOk2 hQ1
  apply thenOk (StackDifftest.usize_add_eq 1#usize 1#usize 2#usize rfl)
  apply thenOk (a := 0#usize) (by rw [ite_eq_left rfl])
  rw [ite_eq_right (by decide : ¬ (0#usize : Usize) = 1#usize)]
  rw [TcpEffect.Tcp.choose_len_loop1_eq vecTcpMemory 0#u64 h 2#usize 1#usize 0#usize
    (by decide) (by decide)]
  apply thenOk2 hQ0
  apply thenOk (StackDifftest.usize_add_eq 0#usize 1#usize 1#usize rfl)
  apply thenOk (a := 1#usize) (by rw [ite_eq_right (by decide)])
  rw [ite_eq_left rfl, hOwed, hDef]

#print axioms loopbackSynAckOutgoing
#print axioms loopbackSynAckSpec
#print axioms loopback_syn_ack_header_len
#print axioms loopback_syn_ack_window_8192
#print axioms loopback_syn_ack_outgoing_eq
#print axioms loopback_choose_len_two_pick0
#print axioms loopback_choose_len_two_turn1_quiet

end StackGlue.Poll
