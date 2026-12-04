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

/-! # Timestamps of the FIN-WAIT row whose text reaches a retained FIN
(`TcpLayerTopDataArriveOtherGoKeptFinWaitTs`)

`arrive_text` keeps the Timestamps receive state (`tsKeep`: when TS.Recent was recorded,
TS.Recent and Last.ACK.sent, RFC 7323 section 4.3) on a synchronized row whose final RCV.NXT is
below `seq.LIMIT`: the closing `reset` did not run (`arrive_text_ts_at_synced`). The FIN-WAIT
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

namespace TcpLayerTopDataArriveOtherGoKeptFinWaitTs

section Walk

open TcpLayerArrive (ok_inj bind_ok_inv)

variable {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- **`arrive_text` keeps the Timestamps receive state** of a synchronized row when the final
RCV.NXT is below `seq.LIMIT`: the closing `reset` (which keeps RCV.NXT outside SYN-RECEIVED) did
not run, and every other callee keeps `tsKeep`. -/
theorem arrive_text_ts_at_synced {c c' : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8}
    (h : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok c')
    (hgood : Synced c.state = true) (hlim : c'.recv.next.val < seq.LIMIT.val) :
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧
      c'.ts_recent = c.ts_recent ∧ c'.last_ack_sent = c.last_ack_sent := by
  suffices hk : TcpLayerTopDataGeneralGo.tsKeep c' = TcpLayerTopDataGeneralGo.tsKeep c by
    have hp := Prod.mk.inj hk
    have hq := Prod.mk.inj hp.2
    exact ⟨hp.1, hq.1, hq.2⟩
  unfold arrive.Conn.arrive_text at h
  obtain ⟨⟨st, _⟩, hst, h⟩ := bind_ok_inv h
  have hs : st = c.incarnation.state := by
    cases hx : c.incarnation.state <;> simp only [hx] at hst <;>
      exact (Prod.mk.inj (ok_inj hst)).1.symm
  subst hs
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  have h1 : TcpLayerTopDataGeneralGo.tsKeep c1 = TcpLayerTopDataGeneralGo.tsKeep c ∧
      (Synced c.state = true → Synced c1.state = true) := by
    split at hc1
    · exact ⟨(TcpLayerTopDataGeneralGo.note_urgent_ts_at iR iM eR eM hc1).1,
        (TcpLayerTopCloseArrivePeerFinGoRow.note_urgent_host iR iM eR eM hc1).2⟩
    · rw [← ok_inj hc1]; exact ⟨rfl, id⟩
  obtain ⟨⟨c2, _⟩, hc2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have h2 : TcpLayerTopDataGeneralGo.tsKeep c2 = TcpLayerTopDataGeneralGo.tsKeep c1 ∧
      (Synced c1.state = true → Synced c2.state = true) := by
    split at hc2
    · obtain ⟨_, -, hc2⟩ := bind_ok_inv hc2
      split at hc2
      · obtain ⟨⟨_, c3⟩, hc3, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]
        exact ⟨TcpLayerTopDataGeneralGo.take_text_ts_at iR iM eR eM hc3,
          (TcpLayerTopCloseArrivePeerFinGoRow.take_text_host iR iM eR eM hc3).live⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, id⟩
    · split at hc2
      · obtain ⟨⟨_, _⟩, -, hc2⟩ := bind_ok_inv hc2
        simp only [uncurry_apply_pair] at hc2
        rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, id⟩
      · rw [← (Prod.mk.inj (ok_inj hc2)).1]; exact ⟨rfl, id⟩
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  have h3 : TcpLayerTopDataGeneralGo.tsKeep c3 = TcpLayerTopDataGeneralGo.tsKeep c2 ∧
      (Synced c2.state = true → Synced c3.state = true) := by
    split at hc3
    · split at hc3
      · exact ⟨(TcpLayerTopDataGeneralGo.arrive_fin_ts_at iR iM eR eM hc3).1,
          (TcpLayerTopCloseArrivePeerFinGoRow.arrive_fin_host iR iM eR eM hc3).live⟩
      · rw [← ok_inj hc3]; exact ⟨rfl, id⟩
    · split at hc3
      · obtain ⟨_, -, hc3⟩ := bind_ok_inv hc3
        rcases TcpLayerTier1.hold_fin_cases iR iM eR eM _ _ _ hc3 with eq | ⟨_, _, eq, _, _⟩ |
          ⟨_, _, -, eq, _⟩ <;> (rw [eq]; exact ⟨rfl, id⟩)
      · rw [← ok_inj hc3]; exact ⟨rfl, id⟩
  have live3 : Synced c3.state = true := h3.2 (h2.2 (h1.2 hgood))
  split at h
  · rename_i hge
    exfalso
    have hns : c3.incarnation.state ≠ .SynReceived := (synced_ne live3).2.2
    have e := TcpLayerArrive.reset_next iR iM eR eM c3 c' hns h
    have hge' : seq.LIMIT.val ≤ c3.recv.next.val := hge
    have e' : c'.recv.next.val = c3.recv.next.val := congrArg UScalar.val e
    omega
  · rw [← ok_inj h]
    exact h3.1.trans (h2.1.trans h1.1)

end Walk

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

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
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
    Fld.ts_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m :: es)) := by
  have hfw : c.state = .FinWait1 ∨ c.state = .FinWait2 := hslice.1
  have hkept : TcpLayerArrive.KeptFin c := hslice.2.1
  have hverd : rxVerd c arv.segment = .accept := hslice.2.2.1
  have hopen : IsOpenDataState c.state := by
    rcases hfw with h | h <;> simp [IsOpenDataState, h]
  obtain ⟨hm, hpass⟩ :=
    TcpLayerTopDataGeneralGo.accept_checks (bufLaw laws) (runsLaw laws) env hseg hrst hverd
  obtain ⟨htk, hmove, -, -, hnext', -, hedge', -, -, hnow', -⟩ :=
    kept_join_step_fw hRows hslot env hseg hrst hsyn hack hfin hgo hrun hbytes hkf1 hrfin hslice
  have hft : HasFourTuple c.state := TcpLayerTopCloseArrivePeerFin.open_data_has_four_tuple hopen
  have hedgeL := ((hRows.slot_wf at_ c hslot).connected hft).edge_lt_limit
  have hlimE : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedgeL (Nat.sub_le _ _)
  have hlim' : c'.recv.next.val < seq.LIMIT.val := by
    rw [hnext']
    have : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2
    omega
  have hnext_ge : c.recv.next.val ≤ c'.recv.next.val := by
    rw [hnext']; exact Nat.le_succ_of_le hkept.1
  -- The ACK check left FIN-WAIT-1 or FIN-WAIT-2; the row moved to CLOSING or TIME-WAIT.
  have hs2 : Synced c2.state = true ∧ c'.state ≠ .SynSent := by
    rcases hmove with ⟨e2, -, e', -⟩ | ⟨e2, e', -⟩
    · refine ⟨by rw [e2]; rfl, by rw [e']; intro h0; cases h0⟩
    · refine ⟨?_, by rw [e']; intro h0; cases h0⟩
      rcases e2 with ⟨e2, -⟩ | e2 <;> rw [e2] <;> rfl
  refine TcpLayerTopCloseArrivePeerFinResidual.peerFin_ts_sync hRows hslot hopen hmatch0 env hseg
    hrst hsyn hack hverd hm hpass hgo hrun htk hnow' hedge' hnext_ge hs2.2 ?_ ceHon q samp hes
  intro _ c4 c5 c6 h5st _ hc6 h54a h54b h54c hc'eq
  have h6next : c6.recv.next = c'.recv.next := by rw [hc'eq]
  obtain ⟨hat, hrec6, hlas⟩ := arrive_text_ts_at_synced _ _ _ _ hc6 (by rw [h5st]; exact hs2.1)
    (by rw [h6next]; exact hlim')
  rw [hc'eq]
  exact ⟨hrec6.trans h54a, hlas.trans h54b, hat.trans h54c⟩

end TcpLayerTopDataArriveOtherGoKeptFinWaitTs
