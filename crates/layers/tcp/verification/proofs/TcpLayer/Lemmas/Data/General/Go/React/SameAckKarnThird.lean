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
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Karn
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReact

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoReads (reactTag)

section ThirdDuplicate

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopCloseArriveAckSpec in
/-- The SACK and ECE steps before the duplicate decision keep the last
window the row heard. -/
theorem prepared_window (lwE : PoolProofs.Lawful eR eM)
    {c before : conn.Conn B E} {mw newUna : U64} {seg : arrive.Seg} {inspect : Bool}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (hrun : (do
        let initial := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
        let (prepared, _) ← if (sack_len > 0#u8) &&
            (match c.agreed.sack with | .Off => false | .On => true) then
          do
            let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initial sack sack_len inspect newUna
            ok (next, found)
          else ok (initial, false)
        if (match c.agreed.ecn with | .Off => false | .On => true) &&
            ((seg.flags &&& arrive.ECE) != 0#u8) then
          arrive.Conn.handle_ece iR iM eR eM prepared
          else ok prepared) = ok before) :
    before.has_rx_ack_window = c.has_rx_ack_window ∧
      before.last_rx_ack_window = c.last_rx_ack_window := by
  obtain ⟨⟨prepared, checked⟩, hp, hf⟩ := TcpLayerArrive.bind_ok_inv hrun
  simp only [uncurry_apply_pair] at hf
  have hprep : prepared.has_rx_ack_window = c.has_rx_ack_window ∧
      prepared.last_rx_ack_window = c.last_rx_ack_window ∧
      prepared.congestion = c.congestion := by
    by_cases hA : (decide (sack_len > 0#u8) &&
        (match c.agreed.sack with | .Off => false | .On => true)) = true
    · simp only [hA, ↓reduceIte] at hp
      obtain ⟨found, sk, segments, cm, _, h, -⟩ := ingest_sack_blocks_total_spec iR iM eR eM lwE
        ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
        sack sack_len inspect newUna hsacked hlim
      rw [h, bind_ok] at hp
      simp only [uncurry_apply_pair] at hp
      have same := (Prod.mk.inj (TcpLayerArrive.ok_inj hp)).1
      subst prepared
      exact ⟨rfl, rfl, rfl⟩
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte] at hp
      have same := (Prod.mk.inj (TcpLayerArrive.ok_inj hp)).1
      subst prepared
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hw1, hw2, hcg⟩ := hprep
  by_cases hE : ((match c.agreed.ecn with | .Off => false | .On => true) &&
      ((seg.flags &&& arrive.ECE) != 0#u8)) = true
  · simp only [hE, ↓reduceIte] at hf
    obtain ⟨c', he, hshape, -⟩ := TcpLayerTopDataCong.arrive_handle_ece_spec iR iM eR eM prepared
      (by change prepared.congestion.mss.val ≤ 65535; rw [hcg]; exact hmss)
    rw [he] at hf
    obtain rfl := TcpLayerArrive.ok_inj hf
    rw [hshape]
    exact ⟨hw1, hw2⟩
  · simp only [Bool.eq_false_iff.mpr hE, Bool.false_eq_true, ↓reduceIte] at hf
    obtain rfl := TcpLayerArrive.ok_inj hf
    exact ⟨hw1, hw2⟩

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveUnaSpec in
/-- The row `before` the SACK and ECE steps prepare passes the duplicate
test's `DuplicateFirstGuard` exactly when the old row does: those steps keep
the window heard (`prepared_window`), SND.UNA, the recovery state, the
recovery point and the duplicate count (`EceAckFrame`). On any state. -/
theorem dupGuard_prepared_iff (lwE : PoolProofs.Lawful eR eM)
    {c before : conn.Conn B E} {mw newUna : U64} {seg : arrive.Seg} {inspect : Bool}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (hprep : (do
        let initial := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
        let (prepared, _) ← if (sack_len > 0#u8) &&
            (match c.agreed.sack with | .Off => false | .On => true) then
          do
            let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initial sack sack_len inspect newUna
            ok (next, found)
          else ok (initial, false)
        if (match c.agreed.ecn with | .Off => false | .On => true) &&
            ((seg.flags &&& arrive.ECE) != 0#u8) then
          arrive.Conn.handle_ece iR iM eR eM prepared
          else ok prepared) = ok before)
    (hbu : before.send.una = c.send.una)
    (hframe : EceAckFrame c.congestion before.congestion) :
    DuplicateFirstGuard before seg.window ↔ DuplicateFirstGuard c seg.window := by
  obtain ⟨hw1, hw2⟩ := prepared_window lwE hsacked hlim hmss hprep
  have hrecover := hframe.recover_kept
  have hrecovery := hframe.recovery_kept
  have hcount := hframe.duplicate_acks_kept
  constructor
  · rintro ⟨g1, g2, g3, g4, g5⟩
    refine ⟨hw1.symm.trans g1, hw2.symm.trans g2, ?_, ?_, ?_⟩
    · rw [← hrecovery]; exact g3
    · rw [← hcount]; exact g4
    · rw [← hrecover, ← hbu]; exact g5
  · rintro ⟨g1, g2, g3, g4, g5⟩
    refine ⟨hw1.trans g1, hw2.trans g2, ?_, ?_, ?_⟩
    · rw [hrecovery]; exact g3
    · rw [hcount]; exact g4
    · rw [hrecover, hbu]; exact g5

#print axioms dupGuard_prepared_iff

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveAckSyncSpec
  TcpLayerTopCloseArriveUnaSpec in
/-- The duplicate decision of the ACK check when the ACK advances no data, read from
`go_slice_duplicate_ack_outcome`: the row `before` after the SACK and ECE
steps keeps SND.UNA, SND.MAX, the Karn marker, the algorithm and the cold
send state; its congestion changes only as `EceAckFrame` allows; it passes
`DuplicateFirstGuard` exactly when the old row does; and the returned row
`c2` is its duplicate outcome. -/
theorem same_ack_decision (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs0 : ReceiveState}
    {seg : arrive.Seg} {s : Segment}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c a p rs0) (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c seg)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg s) (hnoadv : lt32 (UInt32.ofNat c.send.una.val) s.header.ack = false) :
    ∃ (ack : U64) (before : conn.Conn B E),
      (s.header.ack = UInt32.ofNat c.send.una.val ↔ ack = c.send.una) ∧
      before.send.una = c.send.una ∧ before.send.max = c.send.max ∧ before.send.iss = c.send.iss ∧
      before.karn = c.karn ∧
      before.settings.algorithm = c.settings.algorithm ∧
      before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧
      EceAckFrame c.congestion before.congestion ∧
      (DuplicateFirstGuard before seg.window ↔ DuplicateFirstGuard c seg.window) ∧
      AckDuplicateOutcome before c2 seg ack
        ((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8)) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨ack, lifted, unadvanced, same⟩ := same_ack_lift lwB lwE env hseg hnoadv
  obtain ⟨mw, before, -, hprep, hbu, hbm, hbi, hbk, hba, hbs, hframe, hout⟩ :=
    TcpLayerTopDataGeneralGo.go_slice_duplicate_ack_outcome lwB lwE env hest hkf1 hgo lifted
      unadvanced
  exact ⟨ack, before, same, hbu, hbm, hbi, hbk, hba, hbs, hframe,
    dupGuard_prepared_iff lwE env.sacked hlim env.cong.1 hprep hbu hframe, hout⟩

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveAckSyncSpec
  TcpLayerTopCloseArriveUnaSpec in
/-- The reaction of a third duplicate ACK that starts fast retransmit, read
from the actual ACK check: after the receive and any urgent report, the log
with `lossSuffix c c2 x.t reduced` appended still meets the endpoint rules
and owes nothing pending. `c2` is the row `arrive_ack_with` returned; the
branch is a segment without text or FIN acknowledging SND.UNA with data in
flight, on a row whose last heard window is the segment's and whose
congestion state passes `DupFirstGuard` (`DuplicateFirstGuard c`). -/
theorem go_slice_third_duplicate_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx} {m : RecvMore} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c seg) (hiu : c.send.iss.val < c.send.una.val)
    (hrfin : c.recv.fin = false)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg x.seg)
    (hact : x.d.action = .process)
    (hverd : x.d.verdict = .accept ∨ x.d.verdict = .outsideWindow)
    (hack : x.seg.header.flags.ack = true) (hsyn : x.seg.header.flags.syn = false)
    (hfin : x.seg.header.flags.fin = false)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hempty : seg.text = 0#usize)
    (hflight : c.send.una.val < c.send.max.val)
    (hguard : DuplicateFirstGuard c seg.window)
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (reduced : Bool) (optUrg : Option Nat)
    (hnewreno : ∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      c.send.una.val ≤ c.congestion.recover.val + 1)
    (hlimited : limitedSent inc.agreed (entries inc.log) ≤ c.send_cold.limited_sent.val)
    (hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log ++ [Entry.received x m])) :
    ReactionStep deviceMtu rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (lossSuffix c c2 x.t reduced) := by
  intro offer handed cookie htr hnp
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  -- the duplicate decision the ACK check took, on the row after its SACK and ECE steps
  obtain ⟨_, before, same, hbu, hbm, hbi, -, hba, hbs, hframe, hiff, hout⟩ :=
    same_ack_decision lwB lwE env hest hkf1 hgo hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at hout
  have hdup := same_ack_duplicate_test hseg hfin hbu hbm hbi hiu hempty hflight
  -- the log after the receive and the optional report
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  have hproj : proj (entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) =
      inc.proto ++ [.received x] := by
    rw [show entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
        (entries inc.log ++ [Entry.received x m]) ++
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) by simp,
      TcpProtoSpec.SendStream.proj_append, urgent_proj, List.append_nil,
      TcpProtoSpec.SendStream.proj_append]
    rfl
  obtain ⟨hended, hawait, habort⟩ : ended (inc.proto ++ [.received x]) = false ∧
      awaitingRstClose (inc.proto ++ [.received x]) = false ∧
      pendingAbort inc.agreed (inc.proto ++ [.received x]) = false := by
    rcases hverd with hv | hv
    · obtain ⟨a1, a2, a3, -⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open
        inc.agreed inc.proto x hact hv env.phase hm.not_ended
      exact ⟨a1, a2, a3⟩
    · obtain ⟨a1, a2, a3, -⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside
        inc.agreed inc.proto x hact hv env.phase hm.not_ended
      exact ⟨a1, a2, a3⟩
  have hpf : peerFinSeq inc.agreed (inc.proto ++ [.received x]) = none :=
    empty_ack_peerFinSeq_none lwB lwE env hm hest hrfin runs hseg hsyn hfin hempty
  have hla : lastAck inc.agreed (inc.proto ++ [.received x]) = false := by
    unfold lastAck; simp [hpf]
  have htw : timeWait inc.agreed (inc.proto ++ [.received x]) = false := by
    unfold timeWait; simp [hpf]
  have htime' : ∀ y ∈ entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)),
      y.time ≤ x.t := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact htime y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_refl _
    cases optUrg with
    | none => cases hy
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at hy
      rw [hy]; exact Nat.le_refl _
  have hempty_x : x.seg.data.isEmpty = true := by
    have h := hseg.text
    rw [hempty] at h
    simp only [List.isEmpty_iff]
    exact List.eq_nil_of_length_eq_zero h.symm
  have hwindow : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val := by
    rw [hseg.window]
    exact congrArg (fun w : U16 => UInt16.ofNat w.val) hguard.2.1.symm
  have h := TcpLayerTopDataGeneralGo.go_slice_third_duplicate_loss rb key net lwB lwE
    (m := m) (optUrg := optUrg) (reduced := reduced) env hm hft hestL hact hack hsyn hfin
    hempty_x hak hguard.1 hwindow hbu hbm hbs hba hframe hdup (hiff.mpr hguard) hout
    hnewreno hlimited hsmssCap (by exact_flag htr) (by exact_flag hnp) htime'
    (by rw [hproj]; exact hended) (by rw [hproj]; exact hawait) (by rw [hproj]; exact habort)
    (by rw [hproj]; exact fun h => by rw [hla] at h; cases h) (by rw [hproj]; exact htw)
  exact (by exact_flag h)

#print axioms go_slice_third_duplicate_step

end ThirdDuplicate

section Karn

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopFrame
open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopCloseArriveUnaSpec

/-- `RowMatchesInc.karn_sync` of the processed row on the same-ACK slice when
the arrival starts no fast retransmit (`hquiet`: SND.UNA = ISS, or the duplicate test or
`DuplicateFirstGuard` fails): the ACK check leaves the Karn marker, and the
log gains only the arrival (and the optional urgent report). `hsame` (SND.UNA
and SND.MAX of the processed row, `go_slice_tail_owes`) and `hstamps` (the
Timestamps agreement, `go_slice_tail_owes`) are the receive tail's. -/
theorem same_ack_karn_quiet (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hquiet : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      c.send.iss.val < c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hsame : c'.send.una = c.send.una ∧ c'.send.max = c.send.max)
    (hstamps : c'.agreed.stamps = c.agreed.stamps)
    {rs : List (Entry Msg)} (hrs : ∀ e ∈ rs, Reaction e) :
    Fld.karn_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m ::
      (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
        rs))) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  obtain ⟨hk', -, -⟩ := same_ack_tail_karn lwB lwE env hm hwf hruns hroom hle hedge hseg hrst
    hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨ack, before, same, hbu, hbm, hbi, hbk, -, -, -, hiff, hout⟩ :=
    same_ack_decision lwB lwE env hest hkf1 hgo hseg hnoadv
  have hnot : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
      (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) ≠ true ∨
      ¬ DuplicateFirstGuard before sg.window := by
    by_cases guard : DuplicateFirstGuard before sg.window
    · left
      intro checks
      simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
      obtain ⟨⟨⟨⟨ackEq, empty⟩, nofin⟩, flight⟩, past⟩ := checks
      rw [hbu] at ackEq
      rw [hbu, hbm] at flight
      rw [hbu, hbi] at past
      exact hquiet (same.mpr ackEq) past ⟨empty, flight, hiff.mp guard,
        by revert nofin; cases ((sg.flags &&& arrive.FIN) != 0#u8) <;> simp⟩
    · exact Or.inr guard
  obtain ⟨hseq, hsent, hactive, -, -⟩ := hout
  have hka : c'.karn.active = c.karn.active := by rw [hk', hactive hnot, hbk]
  have hks : c'.karn.seq = c.karn.seq := by rw [hk', hseq, hbk]
  have hkt : c'.karn.sent_at = c.karn.sent_at := by rw [hk', hsent, hbk]
  have before_holds : Fld.karn_sync.holds deviceMtu lwB lwE l nm c' inc := by
    dsimp only [Fld.holds]
    intro _
    obtain ⟨activeBefore, inactiveBefore⟩ := hm.karn_sync hft
    rw [hka, hks, hkt, hsame.1, hsame.2, hstamps]
    exact ⟨activeBefore, inactiveBefore⟩
  have hreact : ∀ e ∈ TcpLayerTopDataProcBurst.optEntry optUrg
      (fun n => Entry.report (Message := Msg) x.t (.urgent n)) ++ rs,
      TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    swap
    · exact reaction_ackObs (hrs e he)
    cases optUrg with
    | none => cases he
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
      rw [he]
      exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  have kept : FieldKept deviceMtu .karn_sync nm l l' inc (procInc inc [.received x m]) :=
    rxQuiet_karn (nm := nm) (l := l) (l' := l') (inc := inc) (x := x) (m := m)
  have received := kept B E iR iM eR eM lwB lwE c' before_holds
  have result := karn_reaction_append_any lwB lwE hreact received
  simp only [procInc, List.map_cons, List.map_nil, List.nil_append, List.append_assoc,
    List.singleton_append] at result ⊢
  exact result

/-- The Karn marker's activity on the same-ACK slice when the arrival starts no fast
retransmit (`same_ack_karn_quiet`'s first step): the ACK check and the receive tail keep it. -/
theorem same_ack_karn_active_quiet (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hquiet : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      c.send.iss.val < c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c sg.window ∧ (sg.flags &&& arrive.FIN != 0#u8) = false))
    : c'.karn.active = c.karn.active := by
  obtain ⟨hk', -, -⟩ := same_ack_tail_karn lwB lwE env hm hwf hruns hroom hle hedge hseg hrst
    hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨ack, before, same, hbu, hbm, hbi, hbk, -, -, -, hiff, hout⟩ :=
    same_ack_decision lwB lwE env hest hkf1 hgo hseg hnoadv
  have hnot : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
      (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) ≠ true ∨
      ¬ DuplicateFirstGuard before sg.window := by
    by_cases guard : DuplicateFirstGuard before sg.window
    · left
      intro checks
      simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
      obtain ⟨⟨⟨⟨ackEq, empty⟩, nofin⟩, flight⟩, issLt⟩ := checks
      rw [hbu] at ackEq
      rw [hbu, hbm] at flight
      rw [hbu, hbi] at issLt
      exact hquiet (same.mpr ackEq) issLt ⟨empty, flight, hiff.mp guard, by
        revert nofin; cases (sg.flags &&& arrive.FIN != 0#u8) <;> simp⟩
    · exact Or.inr guard
  obtain ⟨-, -, hactive, -, -⟩ := hout
  have hka : c'.karn.active = c.karn.active := by rw [hk', hactive hnot, hbk]
  exact hka

/-- `RowMatchesInc.karn_sync` of the processed row on the same-ACK slice when
the arrival starts fast retransmit (a third duplicate ACK: no text, data in
flight, `DuplicateFirstGuard`): the ACK check clears the marker, and every
earlier send is followed by the `.lossDetected` entry of `lossSuffix`. -/
theorem same_ack_karn_third (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {optUrg : Option Nat} (reduced : Bool)
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hempty : sg.text = 0#usize) (hflight : c.send.una.val < c.send.max.val)
    (hguard : DuplicateFirstGuard c sg.window) :
    Fld.karn_sync.holds deviceMtu lwB lwE l' nm' c' (procInc inc (Entry.received x m ::
      (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
        lossSuffix c c2 x.t reduced))) := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  obtain ⟨hk', -, -⟩ := same_ack_tail_karn lwB lwE env hm hwf hruns hroom hle hedge hseg hrst
    hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨_, before, same, hbu, hbm, hbi, -, -, -, -, hiff, hout⟩ :=
    same_ack_decision lwB lwE env hest hkf1 hgo hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at hout
  have hdup := same_ack_duplicate_test hseg hfin0 hbu hbm hbi hiu hempty hflight
  have h := TcpLayerTopDataGeneralGo.go_slice_third_duplicate_karn_field (deviceMtu := deviceMtu) (l := l') (nm := nm') (inc := inc)
    (x := x) (m := m) (urgent := optUrg) (reduced := reduced) lwB lwE hdup (hiff.mpr hguard) hout hk'
  simp only [hbu] at h
  simpa only [lossSuffix, List.cons_append, List.append_assoc] using h

end Karn
end TcpLayerTopDataGeneralGoReact
