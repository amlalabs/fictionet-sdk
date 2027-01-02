import StorageLaws
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TakeGeneralLooked
import TcpLayer.Lemmas.Scoreboard
import RfcAcceptance
import TcpLayer.Acceptance.SliceFixtures
import TcpSegmentCheck
import LayerTcpAcceptance.Segments
import TcpSegmentRfc.Constants

/-! # Examples: ingress dispatch and reset egress

The examples of the `TcpLayerCalls` checks in `LayerTcpAcceptance`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

def emptyRows : fictionet_core.layer.Rows Unit (conn.Conn (Slice U8) (Slice assemble.Run)) where
  count := fun _ => ok 0#usize
  row := fun _ _ => ok none
  row_mut := fun _ _ => ok (none, fun _ => ())


def topMem : memory.Memory Unit (Slice U8) (Slice assemble.Run) Unit (Slice Owed) where
  coreconvertAsRefSelf_BufferSliceU8Inst := asRef
  coreconvertAsMutSelf_BufferSliceU8Inst := asMut
  coreconvertAsRefSelf_RunsSliceRunInst := asRefRuns
  coreconvertAsMutSelf_RunsSliceRunInst := asMutRuns
  fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst := emptyRows
  fictionet_corelayerPlacesSelf_RowsConnInst.place := fun _ _ x => ok (.Err x, ())
  fictionet_corelayerPlacesSelf_RowsConnInst.take := fun _ _ => ok (none, ())
  coreconvertAsRefSelf_OwedSliceOwedInst := asRefOwed
  coreconvertAsMutSelf_OwedSliceOwedInst := asMutOwed
  more_sent := memory.Memory.more_sent.default Unit (Slice U8) (Slice assemble.Run) (Slice Owed)


/-- The host with no rows: what `Tcp::new` answers on no connection and one
owed-reset place (`top_new`). -/
def topHost : Tcp Unit (Slice U8) (Slice assemble.Run) Unit (Slice Owed) :=
  { testHost with rows := (), owed_len := 0#usize, built := output.Built.NONE }


/-- `topHost` with one reset owed. -/
def owingHost : Tcp Unit (Slice U8) (Slice assemble.Run) Unit (Slice Owed) :=
  { topHost with owed_len := 1#usize }

theorem owing_start : owingHost.owed_start.val < (lawfulOwed.view owingHost.owed).length := by
  simp [owingHost, topHost, testHost, lawfulOwed, sl1]

theorem owing_len : owingHost.owed_len.val ≤ (lawfulOwed.view owingHost.owed).length := by
  simp [owingHost, topHost, testHost, lawfulOwed, sl1]

theorem owing_some : 0 < owingHost.owed_len.val := by decide

theorem owing_oldest : (lawfulOwed.view owingHost.owed).val[
    (owingHost.owed_start.val + 0) % (lawfulOwed.view owingHost.owed).length]? = some owedRst := by
  simp [owingHost, topHost, testHost, lawfulOwed, sl1]

theorem sl20_length : (sl (List.replicate 20 0#u8)).length = if owedRst.syn_mss = 0#u16 then 20 else 24 := by
  simp [sl, Slice.length, owedRst]


theorem emptyRows_lawful : Machines.Storage.RowsLawful emptyRows :=
  ⟨fun _ _ => ⟨none, fun _ => (), rfl, rfl⟩,
   fun _ _ _ _ h => by simp [emptyRows] at h,
   fun _ _ _ _ _ => rfl,
   fun t _ _ _ => Subsingleton.elim _ _⟩


theorem buffer_lawful : Machines.Storage.SliceLawful asRef asMut :=
  fun x => ⟨x, fun y => y, rfl, rfl, fun _ _ => rfl⟩


theorem top_take_empty_dropped :
    Tcp.take topMem topHost unicastNetwork (sl []) .Taken 0#u8 0#u64 0#u32 = ok (.Dropped, topHost) := by
  have clock : Tcp.step_clock topMem topHost 0#u64 = ok (0#u64, topHost) :=
    TcpLayerStepClock.step_clock_at_clock topMem rfl
  have decode : fictionet_proto_tcp.segment.decode_received unicastNetwork (sl []) = ok (.Err .TooShort) := by
    simp [fictionet_proto_tcp.segment.decode_received, fictionet_proto_tcp.segment.FIXED_LEN_eq, sl]
  have general := TcpLayerTakeGeneral.of_run topMem (syns := .Taken) (traffic := 0#u8) (mtu := 0#u32) (.dropped clock decode)
  rw [← TcpLayerTakeGeneralLooked.general_unlooked topMem topHost 0#u64 unicastNetwork (sl []) .Taken 0#u8
    rfl] at general
  simpa [TcpEffect.Tcp.take_eq, clock, sl] using general



theorem take_empty_dropped :
    Tcp.take testMem testHost v4 (sl []) .Taken 0#u8 0#u64 0#u32 = ok (.Dropped, testHost) := by
  have clock : Tcp.step_clock testMem testHost 0#u64 = ok (0#u64, testHost) :=
    TcpLayerStepClock.step_clock_at_clock testMem rfl
  have decode : fictionet_proto_tcp.segment.decode_received v4 (sl []) = ok (.Err .TooShort) := by
    simp [fictionet_proto_tcp.segment.decode_received, fictionet_proto_tcp.segment.FIXED_LEN_eq, sl]
  have general := TcpLayerTakeGeneral.of_run testMem (syns := .Taken) (traffic := 0#u8) (mtu := 0#u32) (.dropped clock decode)
  rw [← TcpLayerTakeGeneralLooked.general_unlooked testMem testHost 0#u64 v4 (sl []) .Taken 0#u8
    rfl] at general
  simpa [TcpEffect.Tcp.take_eq, clock, sl] using general


theorem plain_syns_of : syns_of plainDatagram = ok .Taken := by
  rw [TcpLayerHost.syns_of_eq]
  rfl


theorem row_cache : ∀ r, some r ∈ [some row] → r.state = .Established →
    (∃ pc, fictionet_proto_tcp.segment.pseudo_const r.ends.network = ok pc ∧
      r.tx_base_sum.val = pc.val + r.ends.local_port.val + r.ends.remote_port.val) ∧
    fictionet_proto_tcp.segment.max_segment_len r.ends.network = ok r.tx_max_len := by
  intro r hr _
  simp only [List.mem_singleton, Option.some.injEq] at hr
  subst hr
  exact ⟨⟨6#u64, pseudo_const_v4_zero, by simp [row, conn.Conn.tx_base_sum, conn.Conn.ends]⟩,
    by simp [row, v4, conn.Conn.tx_max_len, conn.Conn.ends, fictionet_proto_tcp.segment.max_segment_len]⟩


end TcpLayerAcceptance
