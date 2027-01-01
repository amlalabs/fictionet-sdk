import TcpLayer.Lemmas.Row.EmitRecords.Recovery.B.EmitQuiet
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.Timed
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict

/-! # The hold's start across a row emit

A segment that takes sequence space is in flight after it, and a segment that takes none keeps the timer,
but for the first probe of a closed window without a hold. -/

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
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **`RowRecovery.hold_start` across the emit.** -/
theorem emit_hold_start (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) : HoldStart row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  refine h.hold_start.of_append rfl (es := [.sent tx more]) (by rw [appendOwn_entries]; rfl)
    (·.quiet (by simp)) (by simp [Entry.ecnHoldExpiry?]) (by simp [List.takeWhile, Entry.isReaction])
    (emit_timed C) ⟨C.hpost.ecn_hold_kept, C.hpost.ecn_hold_end_kept⟩ (fun idle => ?_) (fun _ put => ?_)
  · refine ⟨(emit_quiet C idle).1, fun waits => ?_⟩
    rcases emit_quiet_retrans C idle with ⟨-, none_, timer⟩ | ⟨-, -, kept⟩
    · have on := waits.resolve_right fun put => nomatch none_.symm.trans put
      exact timer.trans (ite_eq_right fun stops => nomatch stops.2.symm.trans on)
    · exact kept
  · refine ⟨?_, by rw [show row'.rtt = row.rtt from C.hcore.rtt_eq]⟩
    rcases C.hpost.first_handoff_cleared_or_kept with cleared | kept
    · exact nomatch cleared.symm.trans put
    · exact kept.symm.trans put

end TcpLayerTopRowEmitRecords
