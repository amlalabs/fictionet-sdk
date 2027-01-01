import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Emit.Send.H.TsFill.TsValsOfCtx
import TcpLayer.Lemmas.Emit.Send.IncTrace
import TcpLayer.Lemmas.Emit.Send.Sack.Board
import TcpLayer.Lemmas.Emit.Send.Sack.Wire
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.SackEcn.JoinEarlyHeldEcnEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit: the SACK-block and held clauses of `SendRules`

`held_of_ctx` is the held-octet clause of `TcpProtoSpec.SendRules` for the emitted
transmission: `emitSendLocal` reads `held` off the receive queue, so it holds with no premise.

`sackBlocks_of_ctx` is the SACK-option clause (RFC 2018 sections 4 and 8). The option is the one
`fill_sack` writes (`TcpLayerTopEmitSendSackWire.write_sack`): on an ACK without SYN, with SACK
agreed (so the peer's SYN permitted it, `agreed_sack_sync`; a TIME-WAIT row holds no runs,
`closing_tw_early`) and runs held (so the row is past SYN-SENT and synchronized). Each block is a
held run, which meets `SackBlockOk`, and the first is the run at `early_last`, which holds the
triggering segment (`TcpLayerTopEmitSendSackBoard`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmit (rowNet)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitSendHSackFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- The held clause of `SendRules`: every octet the emitted segment's witness holds is queued
above RCV.NXT and is not the peer's FIN. -/
theorem held_of_ctx
    (_C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    ∀ (y : UInt32), (emitTx s' row inc hd out' seg).loc.held y = true →
      ∃ q, receiveState inc.agreed inc.proto = some q ∧ y ∈ q.queued ∧ q.fin ≠ some y :=
  TcpLayerTopTimersRowEmitInputs.emitSendLocal_held_ok inc.agreed inc.proto row
    s'.built.plan.seq seg

/-- A row past SYN-SENT that matches its incarnation is synchronized: the peer's SYN is processed. -/
theorem synced_of_row {Bf Rn : Type} (a : Agreed) (tr : List Event) (row : conn.Conn Bf Rn)
    (hp : phase a tr = rowPhase row) (hft : HasFourTuple row.state) (hnss : row.state ≠ .SynSent) :
    synced a tr = true := by
  unfold synced
  rw [hp]
  unfold rowPhase
  cases h : row.state <;> simp_all [HasFourTuple]

/-- The SACK-block clause of `SendRules` (RFC 2018 sections 4 and 8). -/
theorem sackBlocks_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    ∀ bs ∈ (emitTx s' row inc hd out' seg).seg.sackValues,
      synced inc.agreed inc.proto = true ∧
        (emitTx s' row inc hd out' seg).seg.header.flags.ack = true ∧
          (emitTx s' row inc hd out' seg).seg.header.flags.syn = false ∧
            (emitTx s' row inc hd out' seg).seg.header.flags.rst = false ∧
              (match peerSyn inc.proto with
                | some ps => ps.seg.hasSackPermitted = true
                | none => False) ∧
                SackOptionOk
                  { held := (emitTx s' row inc hd out' seg).loc.held,
                    trigger := sackTrigger inc.agreed inc.proto,
                    priorHeld := sackPriorQueued inc.agreed inc.proto }
                  (emitTx s' row inc hd out' seg).seg.header.ack bs := by
  dsimp only [emitTx]
  intro bs hbs
  obtain ⟨hsyn1, hack4, hon, hlen, s, rfl, h1, hruns, blk0, hb0, hl0, hr0⟩ :=
    TcpLayerTopEmitSendSackWire.write_sack _ _ _ _ (runsLaw laws) row s'.built hd.len out out' seg
      C.ready C.hspan C.hwr C.hencs bs hbs
  have hft := C.hft
  have hack : seg.header.flags.ack = true := C.hack_bit.trans hack4
  have hnss := TcpLayerTopEmitSendHTsFill.CtxTs.not_synSent_of_ack C hack
  have hntw : row.state ≠ .TimeWait := fun h => by
    have h0 := C.hreads.closing_tw_early (Or.inr h)
    rw [h0] at hlen
    simp at hlen
  have hackv : seg.header.ack = UInt32.ofNat row.recv.next.val := C.hack hack
  have hwf := C.hRows.slot_wf at_ row C.hslot
  have R : TcpLayerTopEmitSendSackBoard.SackRows deviceMtu (bufLaw laws) (runsLaw laws) l
      (slotRecordId at_ row) row inc (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key
      (rowNet row.ends.network) _ :=
    { hrm := C.hrm0, hft := hft, hnss := hnss, hruns := hwf.early_runs,
      hhi := Nat.min_le_left _ _, hwin := (hwf.connected hft).window_limit,
      hevs := (TcpLayerTopEmitSendIncTrace.inc_trace C).events_ok }
  refine ⟨synced_of_row _ _ row C.hrm0.phase_eq hft hnss, hack, C.hsyn.trans hsyn1, C.hno_rst,
    ?_, ?_⟩
  · have hps := (C.hrm0.agreed_sack_sync hft hnss hntw).1.mp hon
    cases hp : peerSyn inc.proto with
    | none => rw [hp] at hps; simp at hps
    | some ps => rw [hp] at hps; exact hps
  · change SackOptionOk (TcpLayerTopEmitSendSackBoard.stateOf inc.agreed inc.proto) seg.header.ack
      ((s.sack.val.take s.sack_len.val).map TcpSegmentRfc.blk)
    rw [hackv]
    have hall : ∀ bk ∈ (s.sack.val.take s.sack_len.val).map TcpSegmentRfc.blk,
        SackBlockOk (TcpLayerTopEmitSendSackBoard.stateOf inc.agreed inc.proto)
          (UInt32.ofNat row.recv.next.val) bk := by
      intro bk hbk
      obtain ⟨blk', hmem, rfl⟩ := List.mem_map.mp hbk
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
      rw [List.getElem?_take] at hk
      split at hk
      · rename_i hklt
        obtain ⟨blk2, j, r, hblk2, hj, hrj, hl, hr⟩ := hruns k hklt
        rw [hk] at hblk2
        obtain rfl := Option.some.inj hblk2
        have hbe : TcpSegmentRfc.blk blk' =
            { left := UInt32.ofNat r.start.val, right := UInt32.ofNat r.«end».val } := by
          unfold TcpSegmentRfc.blk
          rw [hl, hr, TcpLayerArrive.ofNat_mod, TcpLayerArrive.ofNat_mod]
        rw [hbe]
        exact R.blockOk_of_run (TcpLayerTopEmitSendSackBoard.mem_board hj hrj) hlen
      · cases hk
    have hL0 : ((s.sack.val.take s.sack_len.val).map TcpSegmentRfc.blk)[0]? =
        some (TcpSegmentRfc.blk blk0) := by
      have hpos0 : 0 < s.sack_len.val := by omega
      simp only [List.getElem?_map, List.getElem?_take, hpos0, ↓reduceIte, hb0]
      rfl
    have hf : ∀ r, row.recv_cold.early_last.val < row.early.len.val →
        ((runsLaw laws).view row.early.rows).val[row.recv_cold.early_last.val]? = some r →
        TcpSegmentRfc.blk blk0 =
          { left := UInt32.ofNat r.start.val, right := UInt32.ofNat r.«end».val } := by
      intro r hlt hr
      have hlt' : row.incarnation.recv_cold.early_last.val < row.early.len.val := hlt
      have hr' : ((runsLaw laws).view row.early.rows).val[row.incarnation.recv_cold.early_last.val]? =
          some r := hr
      unfold TcpSegmentRfc.blk
      rw [hl0, hr0]
      simp only [hlt', ↓reduceIte, hr', Option.getD_some, TcpLayerArrive.ofNat_mod]
    generalize (s.sack.val.take s.sack_len.val).map TcpSegmentRfc.blk = L at hall hL0 ⊢
    cases L with
    | nil => cases hL0
    | cons f rest =>
      rw [List.getElem?_cons_zero, Option.some.injEq] at hL0
      subst hL0
      exact Or.inl ⟨hall _ List.mem_cons_self, fun b hb => hall b (List.mem_cons_of_mem _ hb),
        R.first_rule hlen _ hf⟩

end TcpLayerTopEmitSendHSackFill
