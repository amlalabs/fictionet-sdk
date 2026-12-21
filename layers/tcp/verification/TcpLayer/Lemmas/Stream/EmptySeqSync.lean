import TcpLayer.Effect.Output.EmptySeq
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Stream.EmptySeqSpec
import TcpLayer.Lemmas.Stream.ProbeRto

/-! # The position of a segment that takes no sequence number, in the row and in the log

`Conn::empty_seq` (`emptySeqOf`) and the spec's `emptySeq` name the same position: SND.UNA
into a closed window, otherwise SND.NXT. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

namespace TcpLayerTopEmptySeq

variable {deviceMtu : U32} {Bf Rn : Type}
  {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- `empty_seq`'s position is the log's `emptySeq`. -/
theorem emptySeq_eq_row (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (sent : row.send.iss.val < row.send.max.val)
    (una_le_max : row.send.una.val ≤ row.send.max.val) :
    emptySeq inc.agreed inc.proto = UInt32.ofNat (TcpEffect.emptySeqOf row.send).val := by
  have hs := hm.snd_sync hft sent
  by_cases htw : row.state = .TimeWait
  · have same := hm.tw_una_max htw
    rw [emptySeq_of_idle (by rw [hs.2.1, hs.2.2.1, same]), TcpEffect.emptySeqOf_idle same.symm]
    exact hs.2.2.1
  · by_cases acked : row.send.iss.val < row.send.una.val
    · have zero := TcpLayerTopRowEmitRecords.adoptedZero_iff_window hm hft htw acked una_le_max
      have hsa : (sndState inc.agreed inc.proto).synAcked = true := by
        rw [hs.2.2.2.1]; exact decide_eq_true acked
      unfold emptySeq
      by_cases closed : row.send.window = 0#u64
      · rw [TcpEffect.emptySeqOf_closed closed acked]
        simp only [hsa, zero.mpr closed, Bool.and_self, ↓reduceIte]
        exact hs.2.1
      · have open_ : adoptedZero inc.agreed inc.proto = false := by
          cases h : adoptedZero inc.agreed inc.proto
          · rfl
          · exact absurd (zero.mp h) closed
        rw [TcpEffect.emptySeqOf_open closed]
        simp only [hsa, open_, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact hs.2.2.1
    · rw [emptySeq_of_syn (by rw [hs.2.2.2.1]; exact decide_eq_false acked),
        TcpEffect.emptySeqOf_syn (Nat.not_lt.mp acked)]
      exact hs.2.2.1

/-- The sequence number `queue_active_reset` stores is the log's `emptySeq`. -/
theorem reset_seq_eq (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (iss_le_max : row.send.iss.val ≤ row.send.max.val)
    (una_le_max : row.send.una.val ≤ row.send.max.val) {w : U32}
    (value : w.val = if row.send.iss.val < row.send.max.val
      then (TcpEffect.emptySeqOf row.send).val % 4294967296 else 0) :
    UInt32.ofNat w.val = emptySeq inc.agreed inc.proto := by
  by_cases sent : row.send.iss.val < row.send.max.val
  · rw [ite_eq_left sent] at value
    rw [emptySeq_eq_row hm hft sent una_le_max, value]
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    exact Nat.mod_mod _ _
  · rw [ite_eq_right sent] at value
    have none := (hm.unsent_syn_no_syns hft (by omega)).1
    have init := TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil inc.agreed inc.proto none
    rw [emptySeq_of_syn (by rw [init]; rfl), init, value]
    rfl

end TcpLayerTopEmptySeq
