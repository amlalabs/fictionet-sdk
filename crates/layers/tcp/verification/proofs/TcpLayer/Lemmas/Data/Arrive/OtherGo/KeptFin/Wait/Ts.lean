import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.PeerFin.GoRow.Walk
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.RecvFields
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Data.Arrive.OtherGo.KeptFin.Wait
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.KeptJoinFw
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.General.Go.Ts.Frame
import TcpLayer.Lemmas.Data.General.Go.Ts.Sync
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Cookie.Tag

/-! # Timestamps of the FIN-WAIT row whose text reaches a retained FIN
(`TcpLayerTopDataArriveOtherGoKeptFinWaitTs`)

`arrive_text` keeps the Timestamps receive state (`tsKeep`: when TS.Recent was recorded,
TS.Recent and Last.ACK.sent, RFC 7323 section 4.3) on a synchronized row
(`TcpLayerTopDataGeneralGo.arrive_text_ts_at_synced`). The FIN-WAIT
kept join ends in CLOSING or TIME-WAIT with RCV.NXT one past the retained FIN, inside the window,
so its `ts_sync` follows (`kept_join_ts_sync_fw`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopCloseArrivePeerFinInputs (FinTailKeep)
open TcpLayerTopDataGeneralGoKeptJoinFw (KeptFinWaitMove)
open TcpLayerTopDataArriveOtherGoKeptFinWait (KeptJoinTextFw kept_join_step_fw)
open TcpLayerTopCloseArrivePeerFinGoRow (Synced synced_ne)
open TcpLayerTopFrame (Fld)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitTs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **`ts_sync` of the FIN-WAIT row whose text reaches a retained FIN**: the moved row (CLOSING
or TIME-WAIT, RCV.NXT one past the FIN, below the window edge) keeps the Timestamps receive state
`note_timestamp` left (`arrive_text_ts_at_synced`). -/
theorem kept_join_ts_sync_fw
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {nm' : Nat} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {es : List (Entry Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hrfin : c.recv.fin = false)
    (hslice : KeptJoinTextFw laws c arv sg)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hes : ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e) :
    Fld.ts_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) := by
  have hfw : c.state = .FinWait1 ∨ c.state = .FinWait2 := hslice.1
  have hkept : TcpLayerArrive.KeptFin c := hslice.2.1
  have hverd : rxVerd c arv.segment = .accept := hslice.2.2.1
  have hopen : IsOpenDataState c.state := by
    rcases hfw with h | h <;> simp [IsOpenDataState, h]
  have hpass :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hverd
  obtain ⟨htk, hmove, -, -, hnext', -, hedge', -, -, hnow', -⟩ :=
    kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin hslice
  have hnext_ge : c.recv.next.val ≤ c'.recv.next.val := by
    rw [hnext']; exact Nat.le_succ_of_le hkept.1
  -- The ACK check left FIN-WAIT-1 or FIN-WAIT-2; the row moved to CLOSING or TIME-WAIT.
  have hs2 : Synced c2.state = true ∧ c'.state ≠ .SynSent := by
    rcases hmove with ⟨e2, -, e', -⟩ | ⟨e2, e', -⟩
    · refine ⟨by rw [e2]; rfl, by rw [e']; intro h0; cases h0⟩
    · refine ⟨?_, by rw [e']; intro h0; cases h0⟩
      rcases e2 with ⟨e2, -⟩ | e2 <;> rw [e2] <;> rfl
  refine TcpLayerTopCloseArrivePeerFinResidual.peerFin_ts_sync hRows hslot hopen hmatch0 env hseg
    hrst hsyn hack hverd hpass hgo hrun htk hnow' hedge' hnext_ge hs2.2 ?_ ceHon q samp hes
  intro _ c4 c5 c6 h5st _ hc6 h54a h54b h54c hc'eq
  obtain ⟨hat, hrec6, hlas⟩ := TcpLayerTopDataGeneralGo.arrive_text_ts_at_synced _ _ _ _ hc6
    (by rw [h5st]; exact hs2.1)
  rw [hc'eq]
  exact ⟨hrec6.trans h54a, hlas.trans h54b, hat.trans h54c⟩

end TcpLayerTopDataArriveOtherGoKeptFinWaitTs
