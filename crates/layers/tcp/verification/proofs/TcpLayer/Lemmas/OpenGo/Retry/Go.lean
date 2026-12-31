import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.PathRetry.AckHistory
import TcpLayer.Lemmas.OpenGo.TailOut
import TcpLayer.Lemmas.OpenGo.Retry.Flight
import TcpLayer.Lemmas.Cookie.Tag

/-! # The path retry of a processed open row (`TcpLayerTopOpenGoRetry`)

An open row `c` (ESTABLISHED, FIN-WAIT-1/2, CLOSE-WAIT, CLOSING, LAST-ACK)
processes an arrival: the ACK stage answers `Go` with `c2` and the receive tail
leaves `c'`; the record's last log grows by the arrival and its reaction
entries (`ProcOut.burst`), none a segment of ours or a path confirmation.

The table changes only by `Flight::acknowledge` on an ACK that advances
SND.UNA (`ack_go_flight`; the tail keeps it, `go_tail_flight`); SND.MAX, our
FIN and the MSS are kept. So the path retry of `c'` against the new log is
`RowPathRetry.after_ack` of the old one, with the packet history of
`FlightAtWireCut.of_acknowledge`, on an advancing ACK, and its frame
`RowPathRetry.quiet` on any other (`open_go_retry`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify (OpenEnv)
open TcpLayerTopDataGeneralGo (ProcOut)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopRowRecovery (TailKeep)
open TcpLayerPathRetry (RowRetry RowPathRetry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoRetry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- The arrival and its reaction entries are not segments of ours. -/
theorem burst_unsent {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (react : ∀ e ∈ es, ReactEntry e) :
    ∀ e ∈ (Entry.received x m :: es), ∀ z m', e ≠ .sent z m' := by
  intro e member z m'
  rcases List.mem_cons.mp member with rfl | inner
  · intro same; cases same
  · rcases react e inner with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      intro same <;> cases same

/-- The arrival and its reaction entries confirm no path MTU. -/
theorem burst_unconfirmed {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (react : ∀ e ∈ es, ReactEntry e) :
    ∀ e ∈ (Entry.received x m :: es), ∀ t n, e ≠ .wire (.pathMtuConfirmed t n) := by
  intro e member t n
  rcases List.mem_cons.mp member with rfl | inner
  · intro same; cases same
  · rcases react e inner with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      intro same <;> cases same

/-- **The path retry across a processed arrival on an open row.** -/
theorem open_go_retry {net : TcpProtoSpec.Network}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
    {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c) (four : HasFourTuple c.state)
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
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
      (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg) :
    RowRetry (runsLaw laws) c (init ++ [inc]) → RowRetry (runsLaw laws) c' (init ++ [inc']) := by
  intro retry
  have old := retry.last four
  have gv := TcpLayerTopOpenGoTail.goVerdict_of (config.receive_bytes (slotRecordId at_ c)) key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  have tail := TcpLayerTopOpenGoRowRecords.tail_out hRows hslot four hm hrec henv hack hrun hseg
    hflags hverd hact hbytes
  have flight' := TcpLayerTopOpenGoRetryFlight.go_tail_flight (bufLaw laws) (runsLaw laws) henv
    hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun tail
  have keep : TailKeep c2 c' := by
    rcases tail with ⟨closing, peerFin⟩ | ⟨opened, -, out⟩
    · exact (TcpLayerTopOpenGoTail.close_tail_facts (bufLaw laws) (runsLaw laws) henv closing
        peerFin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun).1
    · exact (TcpLayerTopOpenGoTail.open_tail_facts (bufLaw laws) (runsLaw laws) henv hack
        opened out).1
  obtain ⟨-, -, -, agreed2, -, -, iss2, max2, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have fin2 := (TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack).2.2.1
  obtain ⟨ack, una2, advanced, kept⟩ :=
    TcpLayerTopOpenGoRetryFlight.ack_go_flight (bufLaw laws) (runsLaw laws) henv hack
  have una' : c'.send.una = (if c.send.una.val < ack.val then ack else c.send.una) :=
    (congrArg (·.una) keep.send).trans una2
  have max' : c'.send.max = c.send.max := (congrArg (·.max) keep.send).trans max2
  have fin' : c'.incarnation.send.fin = c.incarnation.send.fin :=
    (congrArg (·.fin) keep.send).trans fin2
  have iss' : c'.send.iss = c.send.iss := (congrArg (·.iss) keep.send).trans iss2
  have mss' : c'.agreed.send_mss = c.agreed.send_mss := by rw [keep.agreed, agreed2]
  have unaUp : c.send.una.val ≤ c'.send.una.val := by
    rw [una']
    split
    · omega
    · exact le_refl _
  have agreed : inc'.agreed = inc.agreed :=
    hout.agreed (TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ henv.phase)
  obtain ⟨es, log, react⟩ := hout.burst
  have unsent := burst_unsent (x := openRx c c.now.val bts arv .process ceHon q samp) (m := m) react
  have unconfirmed := burst_unconfirmed (x := openRx c c.now.val bts arv .process ceHon q samp)
    (m := m) react
  refine TcpLayerPathRetry.RowRetry.snoc fun four' => ?_
  have matched' := ((hout.ok.slot_wf.connected four').matched).1
  have outstanding := TcpLayerPathRetry.outstanding_of_matched matched' four'
    (by rw [iss']; exact le_trans henv.iss_le_una unaUp)
    (by rw [max']; have := henv.flight_le; omega)
  rw [agreed, log] at outstanding ⊢
  by_cases adv : c.send.una.val < ack.val
  · obtain ⟨pending, run⟩ := advanced adv
    have origin := TcpLayerFlight.flight_acknowledge_origin henv.flight.planning.bounds run
    rw [← flight'] at origin
    have history := TcpLayerPathRetry.FlightAtWireCut.of_acknowledge old.history origin unaUp
      (fun at_ sent => fin' ▸ sent) outstanding unsent
    exact old.after_ack history origin
      (fun retryFin => TcpLayerPathRetry.acknowledge_retry_fin run (by rw [← flight']; exact retryFin))
      unaUp (by rw [una']; exact ite_eq_left adv) (by rw [max']) mss' (fun _ => by rw [show c'.send.fin = c.send.fin from fin']) unsent
      unconfirmed
  · have tracked : c'.flight = c.flight := flight'.trans (kept adv)
    have una : c'.send.una = c.send.una := by rw [una']; simp only [adv, ↓reduceIte]
    exact old.quiet tracked una max' fin' mss' outstanding unsent unconfirmed

#print axioms open_go_retry

end TcpLayerTopOpenGoRetry
