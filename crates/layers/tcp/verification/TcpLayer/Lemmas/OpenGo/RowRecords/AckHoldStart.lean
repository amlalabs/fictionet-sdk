import TcpLayer.Lemmas.OpenGo.RowRecords.AckHoldStep
import TcpLayer.Lemmas.OpenGo.RowRecords.AckTimerStart

/-! # The hold's start after the ACK stage of an open row

An ECN-Echo at a congestion window of one segment starts a hold for one timeout (RFC 3168 section
6.1.2). Every other ACK keeps the hold and its end. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopCloseArriveDuePlus
open TcpLayerTopRowRecoveryAck TcpLayerTopOpenGoFacts TcpLayerEcnEcho
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoRowRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Go

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs0 : ReceiveState}
  {bts : Bytes} {arv : Arrival} {m : RecvMore}
  {sg : arrive.Seg} {bytes : Slice U8}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
  {rest : List (CallsEv Msg)} {urg : Option Nat}

variable
  (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
  (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
  (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
  (hDue : DueInv deviceMtu mem laws s cs l)
  (hslot : SlotSome mem s at_ c) (hst : IsCloseOrOpenState c.state)
  (hcs : cs (slotRecordId at_ c) = init ++ [inc])
  (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
  (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
  (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
  (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
  (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c'))
  (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l
    ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
    (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg)
  (x : Rx) (hx : x = openRx c c.now.val bts arv .process ceHon q samp)
  (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
  (hes : ∀ e ∈ es, ReactEntry e)

include hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes

omit hrel hNB hDue hrun in
/-- **`HoldStart` after the ACK stage.** -/
theorem ack_hold_start (k : TailKeep c2 c') (reduced : c'.ecn.reduced_until = c2.ecn.reduced_until)
    (segment : SegRel sg arv.segment) (ackFlag : arv.segment.header.flags.ack = true) :
    HoldStart c2 inc' := by
  by_cases timeWait : c2.state = .TimeWait
  · exact .of_not_timed fun f => f.2 timeWait
  have hagreed := go_agreed henv hout
  have decoded : SegRel sg x.seg := by rw [hx]; exact segment
  have processed : x.d.action = .process := by rw [hx]; rfl
  have time : x.t = c.now.val := by rw [hx]; rfl
  have timed : Timed c := timed_of_open hst henv
  have old := hrec.1.hold_start
  obtain ⟨_, _, _, _, _, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  have oneSegment := echo_at_one_iff hR hst hcs hm hrec henv sent decoded processed
  have noArrival : ∀ y n, .received y n ∉ es := fun y n member => by
    rcases hes _ member with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
  have noExpiry : ∀ e ∈ es, e.ecnHoldExpiry? = none := fun e member => by
    rcases hes _ member with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  obtain ⟨_, -, -, trace⟩ := go_inc_ok hout
  obtain ⟨-, times, -⟩ := id trace
  rw [hlog] at times
  have before : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := fun e member => by
    obtain ⟨i, inside, at_⟩ := List.getElem_of_mem member
    rw [← time]
    exact times i _ inside e (.received x m)
      (by rw [List.getElem?_append_left inside, List.getElem?_eq_getElem inside, at_]) (by simp)
  obtain ⟨_, _, _, _, smax, _, ack, lifted, una, -, high, -⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
      henv hm sent decoded processed (by rw [hx]; exact ackFlag) hack
  obtain ⟨reacts, quiet⟩ :=
    ack_hold_step hR hst hcs hm hrec henv sent hack lifted una high timeWait before
  by_cases echo : eceCut c sg ∧ c.congestion.cwnd.val ≤ c.congestion.mss.val
  · -- the echo starts the hold
    obtain ⟨on, ends, covers, idle⟩ := reacts echo
    obtain ⟨_, _, matched⟩ := go_matched hout
    have four' := go_four hout
    have samples := go_samples hout
    have rto := (matched.rto_sync four').2.2
    have cut : CountedAt inc.agreed (entries inc.log ++ .received x m :: es)
        (sentNew inc.agreed (entries inc.log)) := by
      have covered : (TcpLayerTier1.eceDataEnd c'.send).val ≤ c'.ecn.reduced_until.val := by
        rw [k.send, reduced, TcpLayerTier1.eceDataEnd_congr (ack_fin henv hack) smax]
        exact covers
      obtain ⟨-, -, -, -, -, -, -, -, marker, -⟩ := matched.ecn_sync four'
      obtain ⟨off, last, -, most⟩ := marker (Or.inr covered)
      rw [hagreed, hlog] at last most
      exact ⟨off, last, (sentNew_append_le _ _ _).trans (most covered)⟩
    rw [hagreed, hlog] at samples
    rw [k.rtt] at rto
    exact old.start hagreed hlog (oneSegment.mpr echo) cut noArrival noExpiry
      (rtoAfter_arrival samples hes) (no_sample_after_loss samples hes) rto (fun _ => timed) on
      (by rw [ends, time]; exact deadline_le c.now c2) idle
  · -- no echo at one segment: the hold and its end stay
    obtain ⟨hold, held, free⟩ := quiet echo
    refine ⟨fun _ => ?_, fun _ on => ?_, fun _ on => (held (hold.symm.trans on)).2,
      fun _ off idle put => ?_⟩
    · rw [hagreed, hlog]
      exact (old.counted timed).arrival noArrival fun one => absurd (oneSegment.mp one) echo
    · rw [hagreed, hlog, (held (hold.symm.trans on)).1]
      exact (old.held timed (hold.symm.trans on)).append (List.forall_mem_cons.mpr ⟨rfl, noExpiry⟩)
        (by simp [List.takeWhile, Entry.isReaction])
    · obtain ⟨was, waited, timer, rto⟩ := free (hold.symm.trans off) idle put
      obtain ⟨e, member, bound⟩ := old.soon timed (hold.symm.trans off) was waited
      exact ⟨e, by rw [hlog]; exact List.mem_append_left _ member, by rw [timer, rto]; exact bound⟩

end Go
end TcpLayerTopOpenGoRowRecords
