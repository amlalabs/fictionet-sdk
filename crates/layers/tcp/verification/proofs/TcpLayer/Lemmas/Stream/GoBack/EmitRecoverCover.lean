import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitDupIdle
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitLimitedSync
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Stream.GoBack.Emit
import TcpLayer.Lemmas.Cookie.Tag

/-! # `RowRecovery.recover_cover` across the emit

The emit keeps SND.UNA and `recover` and moves SND.MAX up to the end of the send: a new
position is the send's own. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries appendOwn_agreed)
open TcpLayerTopRowRecovery (RowRecovery RecoverCover)
open TcpLayerTopRowEmitRecords
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopStreamGoBack

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- **`RowRecovery.recover_cover` across the emit.** -/
theorem emit_recover_cover
    (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    RecoverCover row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have htxseg : tx.seg = seg := by rw [C.htx]
  have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
  have hcg : row'.incarnation.congestion.recover = row.incarnation.congestion.recover :=
    congrArg (·.recover) C.hpost.congestion_eq
  have hseq_le : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  have hend := emit_end_val C
  have hseglen := emit_segLen C
  have hmax := C.hcur.max_val
  refine h.recover_cover.of_sent (fun _ z hz1 hz2 hz3 => ?_) (appendOwn_agreed _ _) hent
  change row'.incarnation.congestion.recover.val < z at hz1
  change row'.incarnation.send.una.val ≤ z at hz2
  change z < row'.incarnation.send.max.val at hz3
  rw [hcg] at hz1
  rw [hu] at hz2
  rw [hmax] at hz3
  by_cases hold : z < row.incarnation.send.max.val
  · exact Or.inl ⟨C.hfour, hz1, hz2, hold⟩
  · right
    have hocc : ¬ end1 = s'.built.plan.seq := by
      intro e
      have ev : end1.val = s'.built.plan.seq.val := congrArg UScalar.val e
      dsimp only [conn.Conn.send] at *
      omega
    refine ⟨emit_stream C hocc, ?_⟩
    apply occupies_lift (σ := s'.built.plan.seq.val) (by rw [htxseg]; exact C.hseq)
    · dsimp only [conn.Conn.send] at *; omega
    · dsimp only [conn.Conn.send] at *; omega

end TcpLayerTopStreamGoBack

#print axioms TcpLayerTopStreamGoBack.emit_recover_cover
