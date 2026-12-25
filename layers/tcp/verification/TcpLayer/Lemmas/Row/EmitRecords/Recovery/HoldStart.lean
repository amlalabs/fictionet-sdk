import TcpLayer.Lemmas.Emit.Sent.TimerMoves
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitDupIdle
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.Timed
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict

/-! # The hold's start across a row emit

A segment that takes sequence space is in flight after it, and a segment that takes none keeps the timer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries)
open TcpLayerTopRowRecovery (RowRecovery HoldStart)

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **`RowRecovery.hold_start` across the emit.** -/
theorem emit_hold_start (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) : HoldStart row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have connected := (C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour
  have una : row'.send.una = row.send.una := C.hcur.una
  have top : row'.send.max.val = max end1.val row.send.max.val := C.hcur.max_val
  have length := emit_segLen C
  have low := connected.una_le_next.trans connected.next_le_max
  refine h.hold_start.of_append rfl (es := [.sent tx more]) (by rw [appendOwn_entries]; rfl)
    (·.quiet (by simp)) (by simp [Entry.ecnHoldExpiry?]) (by simp [List.takeWhile, Entry.isReaction])
    (emit_timed C) ⟨C.hpost.ecn_hold_kept, C.hpost.ecn_hold_end_kept⟩ (fun idle => ?_) (fun _ put => ?_)
  · have flat : row.send.una.val = max end1.val row.send.max.val := by rw [← una, idle, top]
    refine ⟨UScalar.eq_of_val_eq (by omega), ?_⟩
    rcases sent_timer_cases _ _ _ _ s'.clock row row' s'.built C.hsent with same | ⟨occupied, -⟩
    · exact same
    · -- the segment ends past SND.UNA
      have above : row.send.una.val ≤ s'.built.plan.seq.val :=
        C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una connected.una_le_next connected.next_le_max occupied
      have ends : end1.val ≠ s'.built.plan.seq.val := fun e =>
        C.hcur.end_ne.mpr occupied (UScalar.eq_of_val_eq e)
      omega
  · refine ⟨?_, by rw [show row'.rtt = row.rtt from C.hcore.rtt_eq]⟩
    rcases C.hpost.first_handoff_cleared_or_kept with cleared | kept
    · exact nomatch cleared.symm.trans put
    · exact kept.symm.trans put

end TcpLayerTopRowEmitRecords
