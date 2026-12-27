import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.OpenGo.RowRecords.AckSackNew
import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
import TcpLayer.Lemmas.OpenGo.RowRecords.GoRtoArmed
import TcpLayer.Lemmas.OpenGo.RowRecords.NoLoss
import TcpLayer.Lemmas.Row.Iw.Count

/-! # A Limited Transmit credit after the ACK stage is one the rule allows

With SACK the ACK brought a new block and is the first or second to do so (RFC 6675 section 5), and
without SACK it is the first or second duplicate ACK (RFC 3042 section 2). Any other ACK leaves the
credit and the log's answer as they were. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopAckStageSackCount
open TcpLayerTopCloseArriveAckSyncSpec (CountedDuplicate)
open TcpLayerTopCloseArriveDuePlus (IsCloseOrOpenState)
open TcpLayerTopDataGeneralClassify TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGo (ProcOut)
open TcpLayerTopDataGeneralRx (openRx)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopOpenGoFacts
open TcpLayerTopRowRecovery TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopOpenGoRowRecords

section Go

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs0 : ReceiveState}
  {bts : Bytes} {arv : Arrival} {m : RecvMore}
  {sg : arrive.Seg}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
  {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
  {rest : List (CallsEv Msg)} {urg : Option Nat}

variable
  (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
  (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
  (hslot : SlotSome mem s at_ c) (hst : IsCloseOrOpenState c.state)
  (hcs : cs (slotRecordId at_ c) = init ++ [inc])
  (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
  (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
  (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
  (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
  (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l
    ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
    (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg)
  (x : Rx) (hx : x = openRx c c.now.val bts arv .process ceHon q samp)
  (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
  (hes : ∀ e ∈ es, ReactEntry e)

include hR hRows hslot hst hcs hm hrec henv hack hout hx hlog hes

theorem ack_lt_credit (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true)
    {decoded : fictionet_proto_tcp.segment.Summary}
    (options : TcpSegmentRfc.Rep decoded arv.segment.options)
    (sackArg : (sack = decoded.sack ∧ sack_len = decoded.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = .Off ∨ decoded.sack_len = 0#u8))) :
    TcpLayerTopRowIwCount.LtCredit c2 inc' := by
  intro four2 _ live active
  have four := hst.four
  have gate := ack_fastGate hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes segment
    ackFlag
  have slow : c2.congestion.recovery ≠ .Fast :=
    fun fast => active (((gate.1 four2).2.2.2 fast).2.1)
  have liveBefore :=
    ack_established hR hRows hslot hst hcs hm henv hout x hx es hlog hes notSyn ackFlag
  have processed : x.d.action = .process := by rw [hx]; rfl
  have isAck : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have noSyn : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have seg : SegRel sg x.seg := by rw [hx]; exact segment
  obtain ⟨-, -, -, inOrder, -, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨ack, prepared, hasSack, learned, lifted, news⟩ := ack_sack_news hR hRows hslot hst hcs hm
    hrec henv hack processed seg isAck (by rw [hx]; exact options) sackArg
  obtain ⟨-, -, -, -, smax, -, ack1, lifted1, -, -, -, -, wire, -⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (bufLaw laws) (runsLaw laws) henv hm sent
      seg processed isAck hack
  cases Library.ok_inj (lifted1.symm.trans lifted)
  obtain ⟨ack2, lifted2, -, row, stage, finished, -⟩ := ack_stage_after henv hack
  cases Library.ok_inj (lifted2.symm.trans lifted)
  have go := TcpLayerTopAckStageGate.after_ack_go_gate _ _ _ _ row c2 finished
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> exact fun h => nomatch h
  have agreedAfter : sackAgreed (proj (entries inc.log ++ [.received x m])) =
      sackAgreed (proj (entries inc.log)) := by
    rw [TcpLayerTopDataRfcRx.proj_snoc_received]
    unfold sackAgreed
    rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received,
      TcpLayerTopDataGeneralGoSameAckFields.peerSyn_snoc_nonsyn _ _ noSyn]
  have newsAfter := newSackInfo_snoc_received inc.agreed (entries inc.log) x m
  suffices ready : limitedTransmitAllowed inc.agreed (entries inc.log ++ [.received x m]) = true ∧
      entersFastRecovery inc.agreed (entries inc.log) x = false by
    have quiet : ∀ e ∈ es, LtQuiet e := fun e member => by
      rcases reaction_of_react (hes e member) with quiet | ⟨t, y, rfl⟩
      · exact quiet.ltQuiet
      · exact absurd rfl (go_no_loss hout (by rw [← hx]; exact hlog) hes (by rw [k.cong]; exact slow) _ member t y)
    rw [go_agreed henv hout, hlog, List.append_cons]
    exact LtOpen.append_ltQuiet ⟨ready.1, by rw [fastRetransmitRecord_snoc_received]; exact ready.2⟩
      quiet
  by_cases still : ¬ c.send.una.val < ack.val
  case neg =>
    -- an ACK of new data starts the count again: its own new block is the first
    have moves := not_not.mp still
    have moved := news.acks.trans (decide_eq_true moves)
    have on : c.agreed.sack = .On := by
      cases agreed : c.agreed.sack with
      | On => rfl
      | Off => exact absurd (gate.2.1 (by rw [news.una, unaAfter, ite_eq_left moves]; exact moves) agreed) active
    rcases news.count.credit slow (by rw [on]; exact fun h => nomatch h) active with
      ⟨new, left, -⟩ | ⟨stays, -⟩
    · have dup := news.new new left
      constructor
      · unfold limitedTransmitAllowed
        simp [agreedAfter, news.agreed.mpr on, newsAfter, dup, news.counted slow dup m, moves,
          TcpLayerTopDataProcSnd.inRecovery_snoc_rx, moved]
      · unfold entersFastRecovery
        rw [Bool.eq_false_iff.mpr fun duplicate =>
          Bool.false_ne_true ((acksNew_false_of_duplicate duplicate).symm.trans moved)]
        simp only [Bool.false_and]
    · exact absurd moves stays
  have stagnant : acksNew inc.agreed (proj (entries inc.log)) x = false :=
    news.acks.trans (decide_eq_false still)
  have before : established inc.agreed inc.proto = true := by
    rw [live, show acksNew inc.agreed inc.proto x = false from stagnant, Bool.or_false] at liveBefore
    exact liveBefore.symm
  have synced : c.send.iss.val < c.send.una.val := by
    have acked := (Bool.and_eq_true_iff.mp before).2
    rwa [(hm.snd_sync four sent).2.2.2.1, decide_eq_true_eq] at acked
  obtain ⟨-, -, -, -, -, fastSync, -⟩ := hm.cong_sync four before
  have wasSlow : c.congestion.recovery ≠ .Fast := fun fast => still (news.count.exits slow fast).1
  have outside : inRecovery inc.agreed (entries inc.log ++ [.received x m]) = false := by
    rw [TcpLayerTopDataProcSnd.inRecovery_snoc_rx, stagnant]
    exact Bool.eq_false_iff.mpr fun inside => wasSlow (fastSync.mpr (.inl inside))
  have countAfter : dupAcks inc.agreed (entries inc.log ++ [.received x m]) =
      if isDuplicateAck inc.agreed (proj (entries inc.log)) x then
        dupAcks inc.agreed (entries inc.log) + 1 else dupAcks inc.agreed (entries inc.log) := by
    rw [TcpLayerTopDataProcSnd.dupAcks_snoc_rx, stagnant]
    rfl
  -- the row counts the duplicate ACKs of RFC 5681 that the log counts
  have counted : CountedDuplicate c sg ack ↔
      isDuplicateAck inc.agreed (proj (entries inc.log)) x = true :=
    TcpLayerTopDataGeneralGoReactCong.counted_duplicate_iff_log (bufLaw laws) (runsLaw laws) henv hm
      four synced seg processed isAck noSyn wire
  -- an ACK the log takes as the third duplicate enters fast recovery in the row
  have noEntry : entersFastRecovery inc.agreed (entries inc.log) x = false := by
    refine Bool.eq_false_iff.mpr fun enters => ?_
    have entry := (TcpLayerTopDataGeneralGoReactCong.duplicate_entry_iff_log (bufLaw laws)
      (runsLaw laws) henv hm four hrec.1 sent seg processed isAck noSyn wire).mpr enters
    rcases stage.nonadvancing_recovery _ _ _ _ still (by omega) with ⟨-, fast, -⟩ | ⟨none, -⟩
    · exact slow (by rw [go.congestion]; exact fast)
    · exact none entry
  refine ⟨?_, noEntry⟩
  have old (kept : c2.send_cold.limited_credit = c.send_cold.limited_credit) :
      limitedTransmitAllowed inc.agreed (entries inc.log) = true :=
    (hrec.1.lt_credit four notTimeWait before (by rw [← kept]; exact active)).1
  unfold limitedTransmitAllowed at old ⊢
  dsimp only at old ⊢
  rw [outside, agreedAfter, newsAfter, countAfter]
  cases on : c.agreed.sack with
  | Off =>
    have off : sackAgreed (proj (entries inc.log)) = false :=
      Bool.eq_false_iff.mpr fun agreed => by
        have := news.agreed.mp agreed
        rw [on] at this
        cases this
    simp only [off, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq] at old ⊢
    obtain ⟨ack3, lifted3, credit⟩ :=
      ack_nonadvancing_credit henv hack (by rw [news.una, unaAfter, ite_eq_right still]) slow on active
    cases Library.ok_inj (lifted3.symm.trans lifted)
    rcases credit with ⟨none, kept⟩ | ⟨counts, few⟩
    · rw [ite_eq_right (mt counted.mpr none)]
      exact (old kept).1
    · obtain ⟨_, _, matched⟩ := go_matched hout
      have sync := (matched.cong_sync (go_four hout) live).2.2.2.2.1 (by rw [k.cong]; exact few)
      rw [go_agreed henv hout, hlog, List.append_cons,
        append_reaction_of_snoc _ (dupAcks_snoc_reaction inc.agreed) _ _
          fun e member => reaction_of_react (hes e member),
        countAfter, k.cong, ite_eq_left (counted.mp counts)] at sync
      rw [ite_eq_left (counted.mp counts)]
      omega
  | On =>
    have agreed := news.agreed.mpr on
    simp only [agreed, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_or, Bool.and_true,
      Bool.and_eq_true, decide_eq_true_eq] at old ⊢
    have upper := (news.dups smax (hrec.2.2.2.sack_dups four) m).full slow
    rcases news.count.credit slow (by rw [on]; exact fun h => nomatch h) active with
      ⟨new, left, few, sure⟩ | ⟨-, notNew, sure, notCounted, kept⟩
    · have dup := news.new new left
      have grows := news.counted slow dup m
      have := upper (by rw [news.una]; exact sure) fun same => Nat.ne_of_lt left.2 (by
        rw [← news.una, same, smax])
      rw [dup, Bool.or_true]
      simp only [↓reduceIte, and_true]
      omega
    · have notDup : isSackDupAck inc.agreed (entries inc.log) x = false := by
        refine Bool.eq_false_iff.mpr fun dup => ?_
        obtain ⟨lower, reads, left, learns⟩ := news.seen dup
        exact notNew ⟨learns slow (sure lower reads left), left⟩
      have same := TcpLayerTopRowSackDup.sackDupAcks_snoc_received_bounds inc.agreed
        (entries inc.log) x m
      rw [stagnant, notDup] at same
      rw [notDup, Bool.eq_false_iff.mpr (mt counted.mpr notCounted)]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_self] at same ⊢
      rw [Nat.le_antisymm same.2 same.1]
      exact ⟨(old kept).1.1, (old kept).2⟩

end Go
end TcpLayerTopOpenGoRowRecords
