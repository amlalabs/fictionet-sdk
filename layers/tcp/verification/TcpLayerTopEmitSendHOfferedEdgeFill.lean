import TcpLayerTopEmitSendCtx

/-! # Row emit: `OfferedEdgeOk` for the segment a row emits

`offeredEdge_of_ctx` is the `offeredEdge` case of `TcpLayerTopEmitSendOk.sendOk_of_ctx`.

NOT PROVED. `OfferedEdgeOk` compares every emitted octet with `maxOfferedEdge inc.agreed inc.proto`,
the `lt32`-maximum of every edge the peer offered over the whole log. No fact in `EmitSendCtx`
(nor any invariant in `TcpLayerTopInv`, `RowReads`, `RowRecovery`, `RowSackCong`) mentions
`maxOfferedEdge`: the row is synced only to `sndState` (`snd_sync`: SND.UNA, and
`effWnd = row.send.window` once a window is adopted). The missing fact is the trace invariant
`EffEdgeBelowMax` below (every octet of the effective window `[SND.UNA, SND.UNA + effWnd)` lies
`lt32`-before the highest offered edge). `TcpProtoSpec.OfferedEdgeWitnesses` says the range
bounds it rests on are "not yet proved over `ValidTrace`".

`offeredEdgeOk_of_effWindow` reduces the clause to that invariant plus the native fact that the
emitted octets lie in the effective window or form an effective-window probe. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx

set_option autoImplicit false

namespace TcpLayerTopEmitSendHOfferedEdgeFill

/-- The trace fact `OfferedEdgeOk` needs and no invariant carries: every octet of the effective
send window lies before the highest edge the peer offered. -/
def EffEdgeBelowMax (a : Agreed) (p : List Event) : Prop :=
  ∀ e, maxOfferedEdge a p = some e →
    ∀ j < (sndState a p).effWnd,
      lt32 ((sndState a p).una + UInt32.ofNat j) e = true

/-- `OfferedEdgeOk` from `EffEdgeBelowMax` and the segment's octets lying in the effective
window (or the segment being an effective-window probe). -/
theorem offeredEdgeOk_of_effWindow (a : Agreed) (p : List Event) (s : Segment)
    (hcov : EffEdgeBelowMax a p)
    (hin : ∀ i < s.data.length,
      (∃ j < (sndState a p).effWnd,
        s.firstDataSeq + UInt32.ofNat i = (sndState a p).una + UInt32.ofNat j) ∨
      isEffProbe a p s = true) :
    OfferedEdgeOk a p s := by
  unfold OfferedEdgeOk
  split
  · trivial
  · intro _
    split
    · trivial
    · rename_i e he
      intro i hi
      rcases hin i hi with ⟨j, hj, heq⟩ | hp
      · left; rw [heq]; exact hcov e he j hj
      · right; exact hp

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- NOT PROVED: needs `EffEdgeBelowMax inc.agreed inc.proto`, a fact not in `EmitSendCtx`. -/
theorem offeredEdge_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    OfferedEdgeOk inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg := by
  sorry

end TcpLayerTopEmitSendHOfferedEdgeFill
