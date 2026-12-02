import TcpLayerTopEmitSendHeader

/-! # Row emit: the offered-edge clause of `SendRules`

`OfferedEdgeOk` (RFC 9293 section 3.8, 3.8.6): no data octet of the emitted segment lies at or
past the highest right edge the peer has offered, the one-octet effective zero-window probe
(`isEffProbe`) excepted. The statement is the clause itself, at `a := inc.agreed` and
`p := inc.proto`, the log before the emit. It reads only `seg`, so the `Tx` fields `t`, `bytes`,
`ect`, `dontFragment`, `loc` and `isnChosenAt` do not enter it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersRowEmitResidual (PlanFlagFacts)

namespace TcpLayerTopEmitSendOfferedEdge

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
  {pl : output.Plan} {seg : Segment}

/-- **Offered edge of the emitted segment** (RFC 9293 section 3.8.6). Premises, with their
sources in `rowEmitStepResidual_of_minimal` (TcpLayerTopTimersRowEmitResidualAssembly):

* `hrm0 : RowMatchesInc ...` is the assembly's `hrm0`.
* `hft : HasFourTuple row.state` is `ready.live` (the assembly's `hft`).
* `hlt : row.send.iss < row.send.max` selects the `snd_sync` arm of `RowMatchesInc`.
* `hspan : PlanTextSpan row pl` is the assembly's `hspan` (`s'.built.plan`).
* `hseq`, `hdlen`, `hsyn`, `hfin` are the assembly's `hseq`, `hdlen`, `hsyn`, `hfin`.
* `hno_rst` is the assembly's `hno_rst` (from `hff.no_rst`).

STATUS: not proved. See the `sorry` note in the proof. -/
theorem offeredEdge_clause (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (hlt : row.send.iss.val < row.send.max.val)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row pl)
    (hseq : seg.header.seq = UInt32.ofNat pl.seq.val)
    (hdlen : seg.data.length = pl.text.val)
    (hsyn : seg.header.flags.syn = pl.flags.val.testBit 1)
    (hfin : seg.header.flags.fin = pl.flags.val.testBit 0)
    (hno_rst : seg.header.flags.rst = false) :
    OfferedEdgeOk inc.agreed inc.proto seg := by
  -- sorry: not closed. The chain needed, with the existing lemma for each step:
  --  1. the native plan window: `TcpLayerTopStreamCwndBndPlan.plan_cwnd_walk` (new text) and
  --     `plan_first_room` / `plan_lost_room` (retransmissions) give pl.seq + pl.text within
  --     SND.UNA + SND.WND, and `TcpLayerTopTimersPlanZeroWindow.plan_zero_window_una` gives the
  --     one-octet probe at SND.UNA on a zero window;
  --  2. `snd_sync` (TcpLayerTopInv) ties SND.UNA, SND.NXT and `st.effWnd` to the row;
  --  3. missing: `sndState` edge invariant, SND.UNA + effWnd is an offered edge, so it is at most
  --     `maxOfferedEdge a p` (sequence order, via `offeredEdge_received_post_una`, `laterEdge`);
  --  4. missing: old octets (below SND.NXT) stay below the maximum edge, since the maximum over
  --     a prefix never moves left (induction over `withPrefix`, `sentOctets`);
  --  5. missing: sequence-space comparison under mod 2^32 wrap, with `lt32`/`le32`.
  sorry

end TcpLayerTopEmitSendOfferedEdge
