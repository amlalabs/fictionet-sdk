import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Keep
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.SendAgreed
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

/-! # TcpLayerTopOpenGoSettle: SND.UNA and the agreement after an open-state `Go` arrival

On an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2 or CLOSE-WAIT row whose segment passes the ACK
check (`Go`) and leaves the row open, the processed row keeps the agreed options and its
SND.UNA is the lifted SEG.ACK whenever it advanced (`open_go_una_agreed`): the ACK stage sets
SND.UNA to SEG.ACK on an advancing ACK and keeps the agreement (`arrive_ack_with_sync_total_spec`,
`ack_go_facts`), the pre-text steps and the final row keep both (`aogw_go_tail_keep`), and the
text stage keeps both (`arrive_text_send_agreed`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopAssembly (IsOpenDataState)
open TcpLayerTopDataGeneralClassify (OpenEnv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false


/-! ## Helpers moved here from `TcpLayerTopDataArriveQuietResidual` and
`TcpLayerTopDataArriveQuietInputs` (their namespaces kept), so that the open-state settle sites
upstream of those modules can read them. -/

namespace TcpLayerTopDataArriveQuietResidual

open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

section Moved

variable {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Any segment passing `rxVerd ≠ .rejectSendAck` and `rxVerd ≠ .dropMissingTs` has
`rxVerd = .accept ∨ rxVerd = .outsideWindow`. -/
theorem rxVerd_accept_or_outsideWindow {B E : Type} (c : conn.Conn B E) (seg : Segment)
    (hv1 : rxVerd c seg ≠ .rejectSendAck) (hv2 : rxVerd c seg ≠ .dropMissingTs) :
    rxVerd c seg = .accept ∨ rxVerd c seg = .outsideWindow := by
  cases h : rxVerd c seg with
  | accept => exact Or.inl rfl
  | outsideWindow => exact Or.inr rfl
  | rejectSendAck => exact (hv1 h).elim
  | dropMissingTs => exact (hv2 h).elim

/-- On the `.outsideWindow` (zero-window allowance) case of `other_go`, `ActionOk` forces
zero receive window (`rxRcvWnd c = 0`) and `SEG.SEQ ∈ {RCV.NXT, RCV.NXT + 1}`
(`TcpLayerTopCloseArriveClosingGoStep.zeroWindow_of_actionOk`). -/
theorem outsideWindow_zeroWindow_of_actionOk {net : TcpProtoSpec.Network} {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (t : Nat) (bts : Bytes) (arv : Arrival)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hact : ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) a p
      (openRx c t bts arv .process ceHon q samp))
    (hout : rxVerd c arv.segment = .outsideWindow)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) :
    rxRcvWnd c = 0 ∧
      ((arv.segment.header.seq = rxRcvNxt c ∧
          (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
       (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true)) :=
  TcpLayerTopCloseArriveClosingGoStep.zeroWindow_of_actionOk config.receive_bytes key
    (Or.inl env.phase) env.time_wait t bts arv ceHon q samp hact hout hrst hsyn hack

open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass) in
/-- On any open-row `.Go` arrival passing `rxVerd ≠ .rejectSendAck`, `rxVerd ≠ .dropMissingTs`,
and `ActionOk` for `.process` with `RST = false`, `SYN = false`, `ACK = true`,
`ChecksPass iR iM eR eM c sg` holds automatically. -/
theorem open_go_checksPass {net : TcpProtoSpec.Network} {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (t : Nat)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32)
    (hseg : SegRel sg arv.segment)
    (hv1 : rxVerd c arv.segment ≠ .rejectSendAck)
    (hv2 : rxVerd c arv.segment ≠ .dropMissingTs)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hact : ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) a p
      (openRx c t bts arv .process ceHon q samp)) :
    TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hv := rxVerd_accept_or_outsideWindow c arv.segment hv1 hv2
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · rcases hv with hv | hv <;> simp [rxVerd, h0] at hv
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  refine ⟨hp', fun L W isAcc ls hL hW hacc hls => ?_⟩
  obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
  rw [hW] at hW'
  obtain rfl := TcpLayerArrive.ok_inj hW'
  rcases hv with h0 | hout
  · have hin : rxInWin c arv.segment = true := by
      cases h1 : rxInWin c arv.segment
      · simp [rxVerd, hrej, h1] at h0
      · rfl
    left
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  · obtain ⟨hw0, hseq⟩ := outsideWindow_zeroWindow_of_actionOk (config := config) (key := key)
      env t bts arv ceHon q samp hact hout hrst hsyn hack
    right
    exact (zeroWindowAllow_iff c hseg env.next_lo hB2 W ls hWv hls).mpr ⟨hw0, hsyn, hseq⟩

end Moved

end TcpLayerTopDataArriveQuietResidual

namespace TcpLayerTopDataArriveQuietInputs

open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

section Moved

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem}

/-- Every `.Go` answer of `arrive_ack_with` on an open-data (`OpenEnv`) row lifts
`sg.ack` into `[SND.UNA - MAX.SND.WND, SND.MAX]`. -/
theorem open_go_ack_lift {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2)) :
    ∃ ack : U64,
      seq.lift_seq c.send.una sg.ack = ok ack ∧
      c.send.una.val - c.send.max_window.val ≤ ack.val ∧
      ack.val ≤ c.send.max.val := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    (TcpEffect.AckInside.of_out hout (by intro h; cases h)).window_range
  exact ⟨ack, hlift, hrange.1, hrange.2⟩

/-- At SND.UNA = ISS (the row a CLOSE in SYN-RECEIVED left) every `.Go` answer advances SND.UNA:
the check takes only an ACK of our SYN (`TcpEffect.covers_of_go`). -/
theorem open_go_advances {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64}
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (atIss : c.send.una = c.send.iss) :
    c.send.una.val < ack.val :=
  lt_of_eq_of_lt (congrArg UScalar.val atIss) (TcpEffect.covers_of_go _ _ _ _ hgo hlift fun h => by
    rcases env.state with e | e | e | e | e | e <;> cases e.symm.trans h)

end Moved

end TcpLayerTopDataArriveQuietInputs

namespace TcpLayerTopOpenGoSettle

open TcpLayerArrive (ok_inj)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **SND.UNA and the agreement after an open-state `Go` arrival.** -/
theorem open_go_una_agreed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hopen : IsOpenDataState c.state)
    (noRst : (Flags.ofNat sg.flags.val).rst = false)
    (checks : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (hasAck : (Flags.ofNat sg.flags.val).ack = true)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sackLen = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sackLen ce =
      ok (arrive.Reply.None, c'))
    (live : c'.state ≠ .Closed) :
    c'.agreed = c.agreed ∧
      ∀ ack, seq.lift_seq c.send.una sg.ack = ok ack →
        c.send.una.val < c'.send.una.val → c'.send.una = ack := by
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] <;> omega
  obtain ⟨ack0, step, post, ackRun, lifted, outside, inside⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked env.iss_lo
      (env.iss_le_una.trans_lt (env.una_le_max.trans_lt env.max_lim))
      env.iss_le_una env.una_le_max env.max_lim.le (env.una_le_max.trans_lt env.max_lim)
      env.next_lim env.send_shift env.cong env.rtt_valid env.rtt_bounded flight
  rw [go] at ackRun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ackRun)
  have hrangeInside : TcpEffect.AckInside c ack0 :=
    TcpEffect.AckInside.of_out outside (by intro h; cases h)
  have ackUna := (inside hrangeInside).una_after
  obtain ⟨-, ackRecv, -, ackAgreed, -, -, -, -, ackState⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts lwB lwE env go
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, -, -, -, hc3, hc4a, hc4b, hc5a, hc5b, hc6, hcl, htail⟩ :=
    TcpLayerTopCloseArriveClosingGoStep.aogw_go_tail_keep iR iM eR eM c sg bytes sack sackLen ce
      _ c' c2 run noRst checks noSyn hasAck go
  have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [ackRecv]; exact env.next_lim
  have k25 := TcpLayerTopCloseArriveClosingGoStep.pre_text_keep iR iM eR eM hlim2 hc3 hc4a hc4b
    hc5a hc5b
  have hncl6 : c6.state ≠ .Closed := fun e => live (hcl e)
  obtain ⟨-, k6⟩ := htail hncl6
  have hcns : c.incarnation.state ≠ .SynReceived := by
    intro e
    have h := hopen
    change IsOpenDataState c.incarnation.state at h
    rw [e] at h
    exact h
  have hns5 : c5.incarnation.state ≠ .SynReceived := by
    have e5 : c5.incarnation.state = c2.incarnation.state := k25.state
    rw [e5]
    rcases ackState with e | ⟨-, e⟩ | ⟨-, e⟩
    · change c2.incarnation.state = c.incarnation.state at e
      rw [e]; exact hcns
    · change c2.incarnation.state = .FinWait2 at e
      rw [e]; intro h; cases h
    · change c2.incarnation.state = .TimeWait at e
      rw [e]; intro h; cases h
  obtain ⟨sendE, agE⟩ :=
    TcpLayerTopDataGeneralGoSendAgreed.arrive_text_send_agreed iR iM eR eM hc6 hns5 hncl6
  have send' : c'.incarnation.send = c2.incarnation.send :=
    k6.keep.send.trans (sendE.trans k25.keep.send)
  refine ⟨k6.keep.agreed.trans (agE.trans (k25.keep.agreed.trans ackAgreed)), fun ack hl adv => ?_⟩
  have hack : ack = ack0 := by
    rw [lifted] at hl
    exact (ok_inj hl).symm
  subst hack
  have una' : c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) := by
    change c'.incarnation.send.una = _
    rw [send']
    exact ackUna
  by_cases hadv : c.send.una.val < ack.val
  · rw [una', ite_eq_left hadv]
  · rw [una', ite_eq_right hadv] at adv
    exact absurd adv (Nat.lt_irrefl _)

#print axioms open_go_una_agreed

end TcpLayerTopOpenGoSettle
