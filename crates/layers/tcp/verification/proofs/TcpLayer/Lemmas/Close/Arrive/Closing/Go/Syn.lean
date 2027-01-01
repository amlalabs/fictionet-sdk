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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Replies.CloseGoAliveSync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Replies.CloseGoUrgentSync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoAckArmedOwed
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoProcRowOk
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoReceivedSender
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # The processed CLOSING or LAST-ACK row with our SYN not yet acknowledged

A CLOSE in SYN-RECEIVED sends our FIN (FIN-WAIT-1, RFC 9293 section 3.10.4),
and the peer's FIN at SEG.ACK = SND.UNA = ISS moves the row to CLOSING with
SND.UNA = ISS (section 3.10.7.4, fifth and eighth checks). The reply fields of
the processed row read two facts of the old row there, carried in its row
reads (`TcpLayerTopRowReads.RowReads.synack_head` and `syn_unseen`):

* `hnoSynAck` of `close_go_owed_sync`: no <SYN,ACK> is owed. With our FIN sent
  the log owes none (`SynAckOwedHead`); with it only queued, or on a LAST-ACK
  row, SND.UNA is past ISS (`iss_lt_una_of_peerFin`) and SND.NXT with it
  (`noSynAck_of_synAcked`).
* `hunseen` of `close_go_syn_probe_unanswered` and `close_go_alive_sync`: no
  probe was seen while SND.UNA = ISS (`SynUnackedUnseen`).

`close_go_procRowOk_reads` is `close_go_procRowOk` with these three
`CloseGoOpenFields` fields produced, and `urgent_sync` (`close_go_urgent_sync`,
from the old row's slot facts). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopFrame (Fld)
open TcpLayerTopRowSynUnacked

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoSyn

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Fields

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **A CLOSING or LAST-ACK row owes no <SYN,ACK>.** An owed <SYN,ACK> means
our FIN is not in the log (`hhead`), so the row's FIN is not sent
(`fin_sent_iff`); in CLOSING and LAST-ACK it is then queued
(`fin_in_closing`), and a row that took the peer's FIN with its own FIN not
sent has SND.UNA past ISS (`iss_lt_una_of_peerFin`), which rules the
<SYN,ACK> out (`noSynAck_of_synAcked`). `hEvs` is the record's endpoint trace,
`hiss_max` SND.MAX past ISS, `hun_nx` the slot's SND.UNA <= SND.NXT. -/
theorem noSynAck_of_head {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    (hEvs : ∀ pe ∈ withPrefix inc.proto, EventOk net (cfgOf secret) inc.agreed pe)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hiss_max : c.send.iss.val < c.send.max.val) (hrfin : c.recv.fin = true)
    (hun_nx : c.send.una.val ≤ c.send.next.val) (hhead : SynAckOwedHead inc) :
    Reply.synAck ∉ owedReplies inc.agreed inc.proto := by
  intro h
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnone : ourFinSeq inc.proto = none :=
    TcpLayerTopRowSynUnacked.SynAckHeadLog.before_fin hhead h
  cases hf : c.send.fin with
  | None =>
    rcases hst with h0 | h0 | h0
    · have hiu := TcpLayerTopRowPeerFinSynAcked.iss_lt_una_of_peerFin lwB lwE hEvs hm hft hnss
        hiss_max hrfin (Or.inr (Or.inl hf))
      exact TcpLayerTopCloseArriveClosingGoReplies.noSynAck_of_synAcked hm hft hiu hun_nx h
    · exact hm.fin_in_closing (by simp [h0]) hf
    · exact hm.fin_in_closing (by simp [h0]) hf
  | Sent at' =>
    have hs := (hm.fin_sent_iff hft).1 at' hf
    rw [hnone] at hs
    cases hs
  | Queued =>
    have hiu := TcpLayerTopRowPeerFinSynAcked.iss_lt_una_of_peerFin lwB lwE hEvs hm hft hnss
      hiss_max hrfin (Or.inr (Or.inr hf))
    exact TcpLayerTopCloseArriveClosingGoReplies.noSynAck_of_synAcked hm hft hiu hun_nx h

#print axioms noSynAck_of_head

/-- `hunseen` of the reply fields, from the old row's `SynUnackedUnseen`. -/
theorem unseen_of_reads {c : conn.Conn B E} (hu : SynUnackedUnseen c)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) :
    c.send.una = c.send.iss → c.retrans.probe_seen = false := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  exact hu hft

#print axioms unseen_of_reads

end Fields

section ProcRow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopCloseArriveClosingGoRest (CloseGoOpenFields close_go_procRowOk)
open TcpLayerTopDataGeneralProcRow (ProcRowOk)

/-- The fields of `CloseGoOpenFields` other than `owed_sync`, `alive_sync`,
`syn_probe_unanswered` and `urgent_sync`, which `close_go_procRowOk_reads`
produces, and `no_pending_obl`, which it takes on its own (it reads only the
record's log, the caller's reactions). -/
structure CloseGoRestFields (deviceMtu : Aeneas.Std.U32) {B E : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn B E) (inc : Inc Msg) : Prop where
  ts_sync : Fld.ts_sync.holds deviceMtu lwB lwE l nm row inc
  cong_sync : Fld.cong_sync.holds deviceMtu lwB lwE l nm row inc
  ecn_sync : Fld.ecn_sync.holds deviceMtu lwB lwE l nm row inc
  retrans_sync : Fld.retrans_sync.holds deviceMtu lwB lwE l nm row inc
  rto_sync : Fld.rto_sync.holds deviceMtu lwB lwE l nm row inc
  retrans_timer_ge_lastSend : Fld.retrans_timer_ge_lastSend.holds deviceMtu lwB lwE l nm row inc
  last_send_rto : Fld.last_send_rto.holds deviceMtu lwB lwE l nm row inc
  karn_sync : Fld.karn_sync.holds deviceMtu lwB lwE l nm row inc

variable {M Bf Rn Rw Ow : Type}

/-- **`ProcRowOk` of the processed CLOSE-WAIT, CLOSING or LAST-ACK row, its reply fields
read from the old row** (`RowReads.synack_head` and `syn_unseen`, SND.UNA =
ISS included):
`close_go_procRowOk` with `owed_sync` (`close_go_owed_sync`, `hnoSynAck` by
`noSynAck_of_head`), `alive_sync` (`close_go_alive_sync`) and
`syn_probe_unanswered` (`close_go_syn_probe_unanswered`), `hunseen` by
`unseen_of_reads`. The record's endpoint trace comes from `hR`, SND.MAX past
ISS from `iss_lt_max_of_slot`, SND.UNA <= SND.NXT from the slot. -/
theorem close_go_procRowOk_reads {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l r : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hacc : x.d.verdict = rxVerd c arv.segment)
    (hxt : x.t = c.now.val)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val) (hq : x.d.queued = rs.queued)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (holdClock : EcnHoldClock c s.clock)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hr_names : ∀ n ∈ names (toHostLog r), n = slotRecordId at_ c)
    (hawaits : awaitsAt (slotRecordId at_ c) (toHostLog (l ++ r)) =
      awaitsAt (slotRecordId at_ c) (toHostLog l))
    (hcw_rto : c.state = .CloseWait → c'.send.una.val < c'.send.max.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock)
    (hretx : c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock ∨
        c'.state = .Listen)
    (hreads : TcpLayerTopRowReads.RowReads deviceMtu c inc)
    (hnpo : Fld.no_pending_obl.holds deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)))
    (rest : CloseGoRestFields deviceMtu (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)))
    (hecn_hold_clock : EcnHoldClock c' s'.clock)
    (issued : c.send.iss.val < c.send.una.val ∨
      (c'.state ≠ .TimeWait → c'.cc.cubic.epoch_active = false))
    (single : c'.cc.cubic.epoch_active = true → (es.filter Entry.isCongestion).length ≤ 1)
    (saved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821)
    (hscRx : TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (Entry.received x m :: es) 0 (Entry.received x m))
    (hscEs : ∀ j e, es[j]? = some e → TcpLayerTopStreamClosed.QuietEntry e ∨
      TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log) (Entry.received x m :: es)
        (j + 1) e)
    (hxp : x.d.throttled = rxReplyPaced c x.seg .process := by rfl) :
    ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' (l ++ r) at_ c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h <;> simp [h]
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
  have w_four := (hRows.slot_wf at_ c hslot).connected
  obtain ⟨-, -, hun_nx, -⟩ := w_four hft
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot hst6 hlast
    hmatch0
  obtain ⟨_, _, _, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (List.mem_of_getLast? hlast)
  have hntw : c.state ≠ .TimeWait := by
    rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnoSynAck := noSynAck_of_head (bufLaw laws) (runsLaw laws)
    htr.events_ok hmatch0 hst hiss_max hrfin hun_nx (hreads.synack_head hft hntw)
  have hunseen := unseen_of_reads (hreads.syn_unseen hntw) hst
  -- `urgent_sync`, from the old row's slot facts
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfinpos, -⟩ :=
    w_four hft
  have hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val := by
    by_cases hsa : c.send.iss.val < c.send.una.val
    · exact TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR hst6 hlast hmatch0 hsa
        env.una_le_max
    · exact TcpLayerTopCloseArriveClosingGoRest.close_shift hR hlast hmatch0 hst hreads.shift_off
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases hst with h | h | h
    · intro at' hs
      exact absurd hs
        (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hmatch0 h hrfin at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0
        (Or.inl h)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0
        (Or.inr (Or.inl h))
  have hurg := TcpLayerTopCloseArriveClosingGoReplies.close_go_urgent_sync (l' := l ++ r)
    (nm' := slotRecordId at_ c) (x := x) (m := m) (es := es) (bufLaw laws) (runsLaw laws) htr env
    hmatch0 hst hrfin hseg hrst hsyn hack hverd hxa hact hgo hrun hes hiss_max hshift (hRows.send_max_le_buf at_ c hslot hft)
    hfinpos hfin_flight
  have cubic := TcpLayerTopCloseArriveClosingGoRest.close_go_cubic_sync (x := x) (m := m)
    (bufLaw laws) (runsLaw laws) env hmatch0 hst hrfin issued hshift hseg hrst hsyn hack hverd
      hxa hact hgo hrun hes single saved rest.cong_sync
  refine close_go_procRowOk (hawaits := hawaits) hR hRows hNB hDue hslot hcs_nm hmatch0 env hst hrfin hseg hrst hsyn
    hack hverd hxa hact hacc hxt hnxt hq hgo hrun hes holdClock hclk hr_names hcw_rto hretx hreads
    { no_pending_obl := hnpo
      ts_sync := rest.ts_sync
      cong_sync := rest.cong_sync
      ecn_sync := rest.ecn_sync
      owed_sync := TcpLayerTopCloseArriveClosingGoReplies.close_go_owed_sync (bufLaw laws)
        (runsLaw laws) env hmatch0 hst hrfin hseg hrst hsyn hack hverd hact hacc hnxt hgo hrun hes
        hnoSynAck hxa hxp
      urgent_sync := hurg
      alive_sync := TcpLayerTopCloseArriveClosingGoReplies.close_go_alive_sync hR hRows hslot
        hcs_nm hmatch0 env hst hrfin hseg hrst hsyn hack hverd hxa hact hxt hgo hrun hes
        hreads hunseen
      syn_probe_unanswered :=
        TcpLayerTopCloseArriveClosingGoReplies.close_go_syn_probe_unanswered (bufLaw laws)
          (runsLaw laws) env hmatch0 hst hrfin hseg hrst hsyn hack hverd hgo hrun hunseen
      retrans_sync := rest.retrans_sync
      rto_sync := rest.rto_sync
      retrans_timer_ge_lastSend := rest.retrans_timer_ge_lastSend
      last_send_rto := rest.last_send_rto
      karn_sync := rest.karn_sync } hecn_hold_clock cubic hscRx hscEs hxp

#print axioms close_go_procRowOk_reads

end ProcRow

end TcpLayerTopCloseArriveClosingGoSyn
