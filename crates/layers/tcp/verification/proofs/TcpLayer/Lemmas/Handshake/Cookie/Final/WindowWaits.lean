import TcpLayer.Effect.Arrive.OpenTimerStep
import TcpLayer.Lemmas.Handshake.Cookie.Final.ProcRowOk
import TcpLayer.Lemmas.Handshake.Cookie.Host.IncOk
import TcpLayer.Lemmas.Late.Window.Arrival

/-! # Nothing waits for the window on a row that a cookie confirmation opened

The log of the seated row holds no SEND and no CLOSE, so its first <ACK> leaves nothing that waits
(`seated_window_waits`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerCookieSeatedPremises TcpLayerCookieShape
open TcpLayerTopDataGeneralProcRow (ProcRowOk)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

namespace TcpLayerCookieFinal

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s0 s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {at_ : Usize}
  {row accepted seatedRow c' : conn.Conn Bf Rn} {eff free sent : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16}
  {peerIsn : U32} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
  {es : List (Entry Msg)}

theorem openInc_nothing_asked {config : RowPlaces} (op : Opening deviceMtu laws config key l nm row inc eff sg ends peerMss peerIsn net tag
      localMss p a r rm s sm y) (react : ∀ e ∈ es, ReactEntry e) :
    written (entries (openInc inc p a r rm s sm y ym es).log) = 0 ∧
      (entries (openInc inc p a r rm s sm y ym es).log).any Entry.closeCall = false := by
  rw [TcpLayerCookieHost.openInc_entries]
  constructor
  · unfold written sendStream
    rw [List.append_assoc, List.filterMap_append, List.flatten_append]
    rw [show ((entries inc.log).filterMap _).flatten = [] from
      TcpLayerTopHandshakeArriveListenSyn.sendStream_nil_of_listenClean op.clean.2.2.1]
    rw [List.filterMap_eq_nil_iff.mpr fun e inside => ?_]
    · rfl
    · obtain ⟨⟩ | ⟨_, ⟨⟩ | ⟨_, ⟨⟩ | ⟨_, inside⟩⟩⟩ := inside <;> try rfl
      rcases react e inside with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · refine List.any_eq_false.mpr fun e inside => ?_
    rw [List.append_assoc] at inside
    rcases List.mem_append.mp inside with old | inside
    · have := TcpLayerCookieTrace.listenEntry_of_listenEntryOk (op.clean.2.2.1 e old)
      cases e with
      | user _ call => cases call <;> simp_all [TcpLayerCookieTrace.ListenEntry, Entry.closeCall, UserCall.isSetting]
      | _ => simp [Entry.closeCall]
    · obtain ⟨⟩ | ⟨_, ⟨⟩ | ⟨_, ⟨⟩ | ⟨_, inside⟩⟩⟩ := inside <;> try simp [Entry.closeCall]
      rcases react e inside with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

theorem seated_window_waits
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening deviceMtu laws (config.places (slotRecordId at_ row)) key l nm row inc eff sg ends peerMss peerIsn net tag localMss p a r rm s sm y)
    (localPort : ends.local_port = row.ends.local_port) {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool} {reply : arrive.Reply}
    (arrived : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent eff) sg
      bytes sack sackLen ce = ok (reply, c'))
    {sizes : RowPlaces} (hok : ProcRowOk mem laws (config.places nm) sizes key cookieKey deviceMtu s' l' at_ c' (openInc inc p a r rm s sm y ym es))
    (opened : c'.state = .Established)
    (wake : PersistWake c'.now c') (react : ∀ e ∈ es, ReactEntry e) (dated : ∀ e ∈ es, e.time = y.t) :
    WindowWaits c' (openInc inc p a r rm s sm y ym es).agreed (entries (openInc inc p a r rm s sm y ym es).log) := by
  obtain ⟨seated, -, -, -, -, clock, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) run.listening run.accept run.seatIss run.synAckEnd
  have state : (TcpEffect.cookieSynAckSent seatedRow sent eff).state = .SynReceived := seated
  obtain ⟨wf, -⟩ := seated_slotWfWith run (matched := True) fun _ => trivial
  obtain ⟨start, first, last, closed⟩ := run.closed
  have matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (seatCalls l nm p r rm s sm) nm
      (TcpEffect.cookieSynAckSent seatedRow sent eff) (seatInc inc p a r rm s sm) :=
    closed ▸ seat_rowMatchesInc (run.seat op.toSeating first last localPort) run.r1
  have four : HasFourTuple (TcpEffect.cookieSynAckSent seatedRow sent eff).state := by rw [state]; trivial
  have four' : HasFourTuple c'.state := by rw [opened]; trivial
  have una : (TcpEffect.cookieSynAckSent seatedRow sent eff).send.una =
      (TcpEffect.cookieSynAckSent seatedRow sent eff).send.iss := by rw [closed]; rfl
  have step := TcpEffect.arrive_open_general_with_timer arrived (fun _ => una) wf.sack_board
  have now_ : c'.now = eff := (step.now : c'.now = _).trans clock
  have wf' := hok.slot_wf.connected four'
  have matched' := wf'.matched.1
  obtain ⟨unwritten, unclosed⟩ := openInc_nothing_asked (ym := ym) op react
  have fin : c'.send.fin = .None := by
    by_contra some_
    rw [(matched'.fin_called_iff four').mp some_] at unclosed
    cases unclosed
  have started : Started c' := fun _ _ _ idle acked waits => by
    have text := matched'.written_eq four'
    have := congrArg UScalar.val idle
    rw [unwritten] at text
    unfold textStart at text
    rcases waits with text_ | fin_
    · simp only [conn.Conn.send] at *
      omega
    · unfold TcpEffect.finUnsent at fin_
      rw [show c'.incarnation.send.fin = .None from fin] at fin_
      cases fin_
  have past : ∀ e ∈ entries (seatInc inc p a r rm s sm).log, e.time ≤ c'.now.val := fun e inside => by
    rw [now_]
    rw [seatInc_entries] at inside
    obtain old | new := List.mem_append.mp inside
    · exact op.before e old
    · obtain rfl | rfl := List.mem_pair.mp new
      · exact (op.synAt.trans op.ackAt).le
      · exact (op.synAckAt.trans op.ackAt).le
  exact (WindowWaits.of_opening matched (.inr (.inr state))).of_arrival matched matched' four four' (wf.connected four) wf'
    step.at_now started wake (fun _ => una) (fun over => nomatch state.symm.trans over)
    (fun opens => nomatch opened.symm.trans opens) (fun _ sent => nomatch fin.symm.trans sent) past wf.deferred_first
    (by rw [closed]; exact (congrArg UScalar.val run.rowFacts.stamped).trans_le (Nat.zero_le _))
    (clock.trans now_.symm).le (fun over => nomatch opened.symm.trans over)
    (by rw [TcpLayerCookieInv.openInc_eq_procInc, TcpLayerTopDataGeneralGoLog.procInc_entries]; rfl) react
    (by rw [now_, op.ackAt]) dated (fun _ => TcpLayerTopAgreedSameBase.same_refl _ _)
    fun live rested counts => absurd counts (uncounted_of_processed matched matched' four four' wf' step.at_now live rested
      (by rw [TcpLayerCookieInv.openInc_eq_procInc, TcpLayerTopDataGeneralGoLog.procInc_entries]; rfl) react
      op.ackTaken fun acked => absurd (congrArg UScalar.val una) acked.ne')

end TcpLayerCookieFinal
