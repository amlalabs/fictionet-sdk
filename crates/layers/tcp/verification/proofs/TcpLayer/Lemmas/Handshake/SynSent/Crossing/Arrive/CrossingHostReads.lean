import RfcFormTcpHeldReadings
import FictionetLayerTcp
import RfcFormTcpReading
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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Keep
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Handshake.Host.ReadsSwap
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Trace
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Ok
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Effect.Arrive.Agree
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.SynTrace
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # SYN-SENT: a crossing `<SYN>` (simultaneous open), the arrival

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN>` without RST and
without ACK, on a SYN-SENT connection whose SYN was sent, sets RCV.NXT =
SEG.SEQ + 1 and IRS = SEG.SEQ, enters SYN-RECEIVED and answers
`<SEQ=ISS><ACK=RCV.NXT><CTL=SYN,ACK>`.

* `crossing_row_frames`: the native row keeps the deferred-work bits of its
  cold mask and the owed negative advice (`heard` and `agree` touch neither).
* `ourSyns_initial_of_noProc`: before a segment is processed every SYN this
  side sent is an initial `<SYN>` (a SYN,ACK needs the peer's SYN first,
  `SendRules`).
* `start_fresh_or_listen_of_noProc`: a log in which no segment was processed
  starts fresh or from LISTEN (a reopened log starts with the processed
  TIME-WAIT SYN, a resumed one with the TIME-WAIT log's events).
-/

/-! ## The native row -/

/-- What `agree` leaves of the retransmission state and the window scale
(RFC 7323 section 2.3: a shift above 14 is used as 14). -/
theorem agree_crossing_parts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree bR bM eR eM c mss ws stamps sack shift = ok c') :
    c'.retrans = c.retrans ∧
    (ws = none → c'.agreed.send_shift = 0#u8 ∧ c'.agreed.receive_shift = 0#u8) ∧
    (∀ sh, ws = some sh →
      c'.agreed.send_shift = (if sh > 14#u8 then 14#u8 else sh) ∧
      c'.agreed.receive_shift = shift) := by
  cases (TcpEffect.agree_effect bR bM eR eM c mss ws stamps sack shift c').mp h with
  | agreed _ _ _ _ refresh_ok =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ c' refresh_ok
    refine ⟨rfl, fun hn => ?_, fun sh hs => ?_⟩
    · subst hn; exact ⟨rfl, rfl⟩
    · subst hs
      unfold TcpEffect.agreePreRefresh TcpEffect.agreeSendShift TcpEffect.agreeReceiveShift
      dsimp only
      exact ⟨rfl, rfl⟩

#print axioms agree_crossing_parts

/-- The crossing row keeps the deferred-work bits of the cold mask and the owed
negative advice of the SYN-SENT row: `heard` keeps both, `agree` keeps the
retransmission state and the deferred bits, and the mask the crossing branch
refreshes keeps the deferred bits. -/
theorem crossing_row_frames {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (bytes : Slice U8) (shift : U8) (v : U64)
    (noAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v)
    (positive : v ≠ 0#u64) (hshift : shift.val ≤ 14) (after : conn.Conn B E)
    (harr : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift =
      ok (.None, after)) :
    (after.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    after.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, ⟨hmask, -⟩, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM c mss ws
      sack_perm seg bytes shift v noAck noRst synSet room positive hshift
      (TcpLayerTopHandshakeSynSentCrossingRow.crossing_reads_window bR bM eR eM
        noAck noRst synSet room positive hshift harr)
  obtain ⟨_, _, _, harr'⟩ := harr'
  unfold TcpLayerTopHandshakeSynSentCrossingRow.crossingRow at harr'
  rw [harr] at harr'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj harr')
  have hk := TcpLayerTopCloseArriveClosingGoStep.heard_keep bR bM eR eM _ _ _ hheard
  obtain ⟨c2', ha, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hdef2, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec bR bM eR eM
      { c1 with
        incarnation :=
          { c1.incarnation with
            last_ack_sent := nxt
            recv := { c1.incarnation.recv with next := nxt, edge := nxt, irs := irs, urgent := nxt }
            recv_cold := { c1.incarnation.recv_cold with consumed := nxt } } }
      mss ws seg.stamps sack_perm shift hshift
  rw [hagree] at ha
  obtain rfl := ok_inj ha
  have hret := (agree_crossing_parts bR bM eR eM _ _ _ _ _ _ _ hagree).1
  refine ⟨?_, ?_⟩
  · have hm := congrArg UScalar.val hmask
    rw [UScalar.val_and, UScalar.val_and] at hm
    show (mask.val &&& conn.COLD_DEFERRED.val) = _
    rw [hm, hdef2]
    exact hk.deferred
  · show c2.retrans.negative_advice_owed = _
    rw [hret]
    exact hk.advice

#print axioms crossing_row_frames

/-! ## The log before the crossing `<SYN>` -/

/-- Before a segment is processed every SYN this side sent is an initial
`<SYN>`: a SYN carrying ACK needs the peer's SYN (`SendRules`). -/
theorem ourSyns_initial_of_noProc (net : Network) (cfg : LocalConfig) (a : Agreed) :
    ∀ (p : List Event), (∀ pe ∈ withPrefix p, EventOk net cfg a pe) → NoProc p →
      ∀ s ∈ ourSyns p, s.isInitialSyn = true := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ _ s hs; simp [ourSyns, txs] at hs
  | append_singleton q e ih =>
    intro hev hnp s hs
    rw [TcpProtoSpec.Progress.withPrefix_append] at hev
    have hnpq : NoProc q := noProc_append_left hnp
    unfold ourSyns txs at hs
    rw [List.filterMap_append, List.map_append, List.filter_append, List.mem_append] at hs
    rcases hs with hs | hs
    · exact ih (fun pe hpe => hev pe (List.mem_append_left _ hpe)) hnpq s hs
    · cases e with
      | sent tx =>
        simp only [List.filterMap_cons, List.filterMap_nil, Event.tx?, List.map_cons,
          List.map_nil, List.filter_cons, List.filter_nil] at hs
        split at hs
        · rename_i hsyn
          rw [List.mem_singleton] at hs
          subst hs
          have hok := hev (q, .sent tx) (List.mem_append_right _ (List.mem_singleton_self _))
          have hsend : SendOk net cfg a q tx := hok.2.2.2.2.2.2
          have hrule := hsend.2.1.2.2.2.2.2.1
          have hsyn' : tx.seg.header.flags.syn = true := hsyn
          unfold Segment.isInitialSyn
          cases hack : tx.seg.header.flags.ack
          · simp [hsyn']
          · have hps := (hrule hsyn' hack).1
            rw [peerSyn_none_of_noProc hnpq] at hps
            cases hps
        · simp at hs
      | _ => simp [Event.tx?] at hs

#print axioms ourSyns_initial_of_noProc

private theorem follows_of_linked_getLast {M : Type} :
    ∀ (b : Option (Conn M)) (init : List (Inc M)) (prev last : Inc M),
      Linked b ((init ++ [last]).map Inc.toConn) →
      init.getLast? = some prev →
      ∃ b', Follows b' prev.toConn last.toConn
  | _, [], _, _, _, hprev => by simp at hprev
  | b, [a], prev, last, hlink, hprev => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hprev
    subst hprev
    exact ⟨b, hlink.1⟩
  | b, a :: c :: rest, prev, last, hlink, hprev => by
    have hprev' : (c :: rest).getLast? = some prev := by
      simpa [List.getLast?_cons_cons] using hprev
    exact follows_of_linked_getLast (some a.toConn) (c :: rest) prev last hlink.2 hprev'

/-- A log in which no received segment was processed starts fresh or from
LISTEN: a reopened log starts with the TIME-WAIT SYN processed (`Follows`), and
a resumed log carries the TIME-WAIT log's processed SYN (`resumed_shape`). -/
theorem start_fresh_or_listen_of_noProc {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {offer : Inc Msg → Nat → List (Option Bool)} {handed : Inc Msg → Bool}
    (hrec : RecReads cfgOf secret tolPpm cfg log (init ++ [inc]) offer handed)
    (hnp : NoProc inc.proto) :
    inc.start = .fresh ∨ inc.start = .listen := by
  cases hs : inc.start with
  | fresh => exact Or.inl rfl
  | listen => exact Or.inr rfl
  | resumed r =>
    exfalso
    obtain ⟨-, -, B, -, -, -, -, hz, -, hpB, -⟩ :=
      TcpProtoSpec.HostCalls.Uniq.resumed_shape hrec (k := init.length) (z := inc) (by simp) hs
    rw [hz] at hnp
    rw [peerSyn_none_of_noProc (noProc_append_left hnp)] at hpB
    cases hpB
  | reopened =>
    exfalso
    cases hlast : init.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at hlast
      subst hlast
      have := (TcpProtoSpec.HostCalls.Uniq.first_of_recReads hrec (z := inc) (by simp)).1
      rw [hs] at this
      cases this
    | some prev =>
      obtain ⟨b', -, -, hfol⟩ := follows_of_linked_getLast none init prev inc hrec.2.1 hlast
      change match inc.start with
        | .fresh => _
        | .listen => _
        | .reopened => ∃ x y m, prev.log.getLast? = some (.entry (.received x m)) ∧
            y.d.action = .process ∧ inc.carried = reopenCarried prev.log y m
        | .resumed r => _ at hfol
      rw [hs] at hfol
      obtain ⟨_, y, m, -, hy_proc, hcar⟩ := hfol
      have hy : y ∈ rxs inc.proto := by
        show y ∈ rxs (proj (entries (inc.carried ++ inc.own)))
        rw [TcpLayerTopHandshakeHostLog.entries_append_hl,
          TcpLayerTopHandshakeSynSentAgreedUserCommon.proj_append,
          hcar, reopenCarried_proj]
        simp [rxs, Event.rx?]
      exact hnp y hy hy_proc

#print axioms start_fresh_or_listen_of_noProc

/-! ## The host's reading after the crossing `<SYN>` -/

/-- The host reads the crossing `<SYN>` into the record's last log, which is
read from then on under the `Agreed` `a'` the peer's SYN fixes
(`hostReads_snoc_conn_received_swap_of_tcb`): the log after the arrival meets
the endpoint rules (`endpointTraceUntimed_crossingSyn`). -/
theorem crossing_hostReads {rb : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network} {x : Rx} {m : RecvMore}
    (a' : Agreed)
    (hR : HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hnm : nm ∈ names (toHostLog l)) (hcs : cs nm = init ++ [inc])
    (hnet : network inc.pair = some net)
    (htime : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hps : peerSyn inc.proto = none)
    (hph : phase inc.agreed inc.proto = .synSent ∨
      (activeOpening (entries inc.log) = true ∧ listens inc.log = false ∧
        activeOpen inc.log = true))
    (hend : ended inc.proto = false) (hawait : awaitingRstClose inc.proto = false)
    (hpab : pendingAbort inc.agreed inc.proto = false)
    (hnab : (entries inc.log).any Entry.abortCall = false)
    (hno : NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened (inc.own.any Ev.isRebuilt))
    (hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648)
    (hact : x.d.action = .process) (hact_open : x.d.activeOpen = true)
    (hreopen : x.d.reopen = false)
    (hinit : x.seg.isInitialSyn = true)
    (hrr : x.arrival.returnRoute = none)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (rb nm) deviceMtu key) tcpEndpointConfig a'
      (entries inc.log) x)
    (hag : AgreedOk net.version (tcpLocalConfigOf (rb nm) deviceMtu key).rcvShiftWanted
      (inc.proto ++ [.received x]) a')
    (hrecv : RecvOk net (tcpLocalConfigOf (rb nm) deviceMtu key) a' inc.proto x)
    (hzero : ∀ t, bytesSent inc.proto t = 0)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l)) :
    HostReads (tcpNamedConfigOf rb deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [TcpLayerTopDataGeneralProcEvs.procEv nm inc.pair x m]))
      (Function.update cs nm
        (init ++ [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m])) (tcpCookieTags cookieKey) := by
  have hinc_mem : inc ∈ cs nm := by rw [hcs]; simp
  obtain ⟨net0, hnet0, hown0, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hinc_mem
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj hnet0
  have hnp : NoProc inc.proto :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none
      htr0.events_ok hps
  have quietEntries : NoProc (proj (entries inc.log)) := hnp
  have offered := htr0.congr_staleOffer (s₂ := fun _ => []) (fun i x m _ dropped => by
    exfalso
    have quietPrefix := TcpLayerTopHandshakeSynSentAgreedRttFns.noProc_take quietEntries i
    simp [isTwSynDrop,
      TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false inc.agreed quietPrefix] at dropped)
  have htrDefault := offered.replace_isnClockDrivenOk (h₂ := false)
    (fun _ ck => htr0.isnClockDrivenOk
      (TcpLayerTopFrameHostNoProcAgreed.hostHandedOff_false_of_noProc hnp) ck)
  have hrecs := hR.1 nm hnm
  rw [hcs] at hrecs
  have hstart := start_fresh_or_listen_of_noProc hrecs hnp
  have ht : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htime hnm inc hinc_mem
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx hR hnm hinc_mem
    ⟨hfits.1, hfits.2.1⟩
  have hloc : m.localAddress = net.localAddress := by
    rw [hfits.2.2]
    unfold network at hnet
    cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
      simp [hla, hra] at hnet
    · subst hnet; rfl
    · subst hnet; rfl
  obtain ⟨htr', -⟩ := TcpLayerTopHandshakeSynSentSynTrace.endpointTraceUntimed_crossingSyn
    (hclk := TcpLayerTopHandshakeSynSentAgreedEventTrace.tsClockClause_of_bytes_zero (tcpLocalConfigOf (rb nm) deviceMtu) key a' _ rfl hzero)
    (tcpLocalConfigOf (rb nm) deviceMtu) key net 0 tcpEndpointConfig inc.agreed a' (entries inc.log)
    inc.start.isReopened x m htrDefault hno hps (hph.imp id And.left) hend hawait hpab hnab hflt ht
    hact hact_open hreopen hchallenge hinit
    hloc hrr hports (fun cap hcap => by simp [tcpLocalConfigOf] at hcap) hag hrecv
  have hlast_ok : ({ inc with agreed := a', own := inc.own ++ [.entry (.received x m)] } : Inc Msg).Ok
      (tcpLocalConfigOf (rb nm) deviceMtu) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun e0 he0 => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at he0
      rcases he0 with he0 | rfl
      · exact hown0 e0 he0
      · trivial
    · show EndpointTraceUntimed (tcpLocalConfigOf (rb nm) deviceMtu) key net 0 tcpEndpointConfig a'
        (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)]))) inc.start.isReopened
        (fun _ => []) false ((inc.own ++ [Ev.entry (Entry.received x m)]).any Ev.isRebuilt)
      rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
      exact_flag htr'
  have hsw := TcpLayerTopHandshakeHostReadsSwap.hostReads_snoc_conn_received_swap_of_tcb a' hR hnm hcs
    hstart hnp hend (hph.imp (fun h => by rw [h]; decide) And.right) htime hlast_ok hfits
    ⟨by rw [hact]; decide, by rw [hact]; decide⟩ hdispatch complete
  rw [toHostLog_append]
  have hfun : (Function.update cs nm
        (init ++ [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m])) =
      (fun n => if n = nm then
        init ++ [{ inc with agreed := a', own := inc.own ++ [.entry (.received x m)] }] else cs n) := by
    funext n
    by_cases hn : n = nm
    · subst hn; simp only [Function.update_self, ↓reduceIte]; rfl
    · simp only [Function.update_of_ne hn, hn, ↓reduceIte]
  rw [hfun]
  exact hsw

#print axioms crossing_hostReads

/-! ## The arrival -/

variable {M Bf Rn Rw Ow : Type}

/-- The native crossing `<SYN>` branch of `arrive.Conn.arrive_syn_sent`: no ACK,
no RST, a SYN, and a nonzero effective send MSS (RFC 9293 section 3.7.1; the
zero case is `TcpLayerTopHandshakeSynSentZeroMss.SynSentZeroBareGuard`). -/
def SynSentCrossingGuard (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∧
  ∃ v : U64, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps) = ok v ∧ v ≠ 0#u64

/-- The decision of a crossing `<SYN>`: processed, accepted, in window, with the
TSval it carries (RFC 7323 section 3.2: TS.Recent from the SYN). -/
def crossingRx {B E : Type} (row : conn.Conn B E) (t : Nat) (bytes : Bytes) (arr : Arrival)
    (tsVal : Option UInt32) : Rx :=
  { t := t
    bytes := bytes
    arrival := arr
    d :=
      { rcvNxt := TcpLayerTopDataGeneralRx.rxRcvNxt row
        rcvWnd := TcpLayerTopDataGeneralRx.rxRcvWnd row
        inWindow := true
        tsVal := tsVal
        invalidate := false
        verdict := .accept
        action := .process
        ceHonored := false
        queued := []
        rttSampleTicks := none
        rstEcho := none
        activeOpen := true } }

/-- The `Agreed` the peer's crossing SYN fixes: the send MSS from its MSS
option (or the default, RFC 9293 section 3.7.1), the window shifts and the
timestamps the native row agreed. -/
def crossingAgreed {B E : Type} (mss : Option U16) (v : IpVersion) (after : conn.Conn B E) :
    Agreed :=
  { sendMss := match mss with | none => defaultSendMss v | some m => max m.val 48
    rcvShift := after.agreed.receive_shift.val
    sndShift := after.agreed.send_shift.val
    tsOk := match after.agreed.stamps with | .On => true | .Off => false
    pawsEnabled := true }

/-- Named: the per-slot clauses of the row a crossing `<SYN>` leaves
(`ProcRowOk`), from the relation before the arrival, the SYN-SENT row and its
match, the decoded segment, the native run of the crossing branch
(`SynSentCrossingGuard`), the network the row is on, and what the new log
agrees and receives (`AgreedOk`, `RecvOk`). -/
def CrossingRowOk (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row after : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {clock : U64} {x : Rx} {m : RecvMore} {rowsFinal : Rw},
    TcpTopRel mem laws config key cookieKey deviceMtu base l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu base cs l →
    NotBeforeInv deviceMtu mem laws base cs l →
    DueInv deviceMtu mem laws base cs l →
    TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws base cs →
    SlotSome mem base at_ row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    base.clock.val ≤ clock.val → row.now.val ≤ clock.val → x.t = clock.val →
    ¬ (row.timers.wake ≤ clock ∧ row.timers.wake < seq.FAR) →
    fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    Received (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)) x.bytes
      (.accept x.seg) →
    TcpSegmentRfc.hdrOf decoded.fields = x.seg.header →
    TcpSegmentRfc.Rep decoded.options x.seg.options →
    x = crossingRx { row with now := clock } x.t x.bytes x.arrival
      (decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val) →
    x.arrival.returnRoute = none →
    (x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address) →
    arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted sg bytes
      row.agreed.receive_shift = ok (.None, after) →
    SynSentCrossingGuard mem row decoded →
    NetMatches net row.ends.network →
    network inc.pair = some (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)) →
    AgreedOk (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)).version
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).rcvShiftWanted (inc.proto ++ [.received x])
      (crossingAgreed decoded.options.mss
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)).version after) →
    RecvOk (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net))
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key)
      (crossingAgreed decoded.options.mss
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)).version after)
      inc.proto x →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rowsFinal =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count base.rows →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsFinal at_ = ok (some after) →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rowsFinal j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base.rows j) →
    ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu
      { base with
        clock := clock
        rows := rowsFinal
        reports_owed := after.reports.pending || (row.reports.pending || base.reports_owed)
        advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
      (l ++ [TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m]) at_ after
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc
        (crossingAgreed decoded.options.mss
          (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)).version after) x m)

private theorem any_eq_of_forall {α : Type} {l : List α} {f : α → Bool} {c : Bool}
    (hne : l ≠ []) (h : ∀ a ∈ l, f a = c) : l.any f = c := by
  cases c
  · rw [List.any_eq_false]; intro a ha hfa; rw [h a ha] at hfa; cases hfa
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    exact List.any_eq_true.mpr ⟨a, ha, h a ha⟩

private theorem ite14_val (sh : U8) : (if sh > 14#u8 then 14#u8 else sh).val = min sh.val 14 := by
  split <;> rename_i hc <;> scalar_tac

/-- `AgreedOk` of the `Agreed` a crossing `<SYN>` fixes (RFC 7323 sections 2.2,
2.3, 3.2; RFC 9293 section 3.7.1): our SYNs are initial `<SYN>`s offering the
shift `r` and our Timestamps offer, the native agreement sets the shifts from
the SYN's Window Scale option and Timestamps on exactly when both sides carry
them. -/
theorem crossing_agreedOk {B E : Type} {p : List Event} {x : Rx} (v : IpVersion) (r : Nat)
    (after : conn.Conn B E) (offer : Bool) (mss : Option U16) (ws : Option U8)
    (ts : Option fictionet_proto_tcp.segment.Timestamps)
    (hnp : NoProc p) (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hne : ourSyns p ≠ [])
    (hours : ∀ s ∈ ourSyns p,
      s.isInitialSyn = true ∧ s.wsValues = [r] ∧ (!s.tsValues.isEmpty) = offer)
    (hmss : OptionChoice x.seg.mssValues (mss.map (·.val)))
    (hwsH : ws.map (·.val) = x.seg.wsValues.head?)
    (htsH : ts.map TcpSegmentRfc.tsPair = x.seg.tsValues.head?)
    (hnone : ws = none → after.agreed.send_shift = 0#u8 ∧ after.agreed.receive_shift = 0#u8)
    (hsome : ∀ sh, ws = some sh →
      after.agreed.send_shift = (if sh > 14#u8 then 14#u8 else sh) ∧
      after.agreed.receive_shift.val = r)
    (hoff : offer = false → after.agreed.stamps = .Off)
    (hts_none : offer = true → ts = none → after.agreed.stamps = .Off)
    (hts_some : offer = true → ∀ t, ts = some t → after.agreed.stamps = .On) :
    AgreedOk v r (p ++ [.received x]) (crossingAgreed mss v after) := by
  have offerAny : (ourSyns p).any (fun o => !o.tsValues.isEmpty) = offer :=
    any_eq_of_forall hne (fun o ho => (hours o ho).2.2)
  refine TcpLayerTopHandshakeSynSentAgreedOk.agreedOk_snoc_peerSyn v r _ hnp hact hsyn hne
    (fun o ho => ⟨(hours o ho).1, (hours o ho).2.1, by rw [offerAny]; exact (hours o ho).2.2⟩)
    ?_ ?_ ?_
  · have h0 := TcpLayerTopHandshakeListenSynTrace.sendMss_of_decode v x.seg mss hsyn hmss
    unfold crossingAgreed
    revert h0 hmss
    cases mss <;> intro _ h0 <;> exact h0
  · cases hw : ws with
    | none =>
      obtain ⟨h1, h2⟩ := hnone hw
      rw [hw] at hwsH
      left
      exact ⟨List.head?_eq_none_iff.mp hwsH.symm, by simp [crossingAgreed, h2],
        by simp [crossingAgreed, h1]⟩
    | some sh =>
      obtain ⟨h1, h2⟩ := hsome sh hw
      rw [hw] at hwsH
      right
      refine ⟨h2, sh.val, List.mem_of_mem_head? (by rw [← hwsH]; rfl), ?_⟩
      show after.agreed.send_shift.val = min sh.val maxShift
      rw [h1, ite14_val]
      rfl
  · show (match after.agreed.stamps with | .On => true | .Off => false) = _
    rw [offerAny]
    cases ho : offer
    · rw [hoff ho]; rfl
    · cases ht : ts with
      | none =>
        rw [hts_none ho ht]
        rw [ht] at htsH
        rw [List.head?_eq_none_iff.mp htsH.symm]
        rfl
      | some t =>
        rw [hts_some ho t ht]
        rw [ht] at htsH
        cases hv : x.seg.tsValues with
        | nil => rw [hv] at htsH; cases htsH
        | cons _ _ => rfl

#print axioms crossing_agreedOk

end TcpLayerTopHandshakeSynSentCrossingArrive
