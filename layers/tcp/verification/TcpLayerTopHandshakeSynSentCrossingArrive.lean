import TcpLayerTopHandshakeSynSentCrossingStep
import TcpLayerTopHandshakeSynSentCrossingRecv
import TcpLayerTopHandshakeSynSentSynTrace
import TcpLayerTopDataPhaseSelectPlus
import TcpLayerTopHandshakeHostReadsSwap
import TcpLayerTopHandshakeSynSentZeroMss
import TcpLayerTopHandshakeSynSentFolded
import TcpLayerTopCloseArriveClosingGoStep
import TcpLayerTopDataGeneralGo
import RfcFormTcpHeldReadings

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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentCrossingArrive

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
  unfold arrive.Conn.agree at h
  obtain ⟨ours, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨i, i1, s⟩, hws, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b0, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨i2, s1, kr, rc, stamps1⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b1, -, h⟩ := bind_ok_inv h
  obtain ⟨s2, -, h⟩ := bind_ok_inv h
  obtain ⟨i3, -, h⟩ := bind_ok_inv h
  obtain ⟨b3, -, h⟩ := bind_ok_inv h
  obtain ⟨repair, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s3, b4⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b5, -, h⟩ := bind_ok_inv h
  obtain ⟨cg, -, h⟩ := bind_ok_inv h
  obtain ⟨cg1, -, h⟩ := bind_ok_inv h
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ c' h
  refine ⟨rfl, fun hn => ?_, fun sh hs => ?_⟩
  · subst hn
    simp only [ok.injEq, Prod.mk.injEq] at hws
    obtain ⟨rfl, rfl, rfl⟩ := hws
    exact ⟨rfl, rfl⟩
  · subst hs
    dsimp only at hws
    obtain ⟨i4, hi4, hws⟩ := bind_ok_inv hws
    simp only [ok.injEq, Prod.mk.injEq] at hws
    obtain ⟨rfl, rfl, rfl⟩ := hws
    refine ⟨?_, rfl⟩
    show i4 = _
    split at hi4 <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> exact (ok_inj hi4).symm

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
  obtain ⟨c1, c2, irs, nxt, wnd, wl2, mask, -, -, -, -, hheard, hagree, hmask, harr'⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec bR bM eR eM c mss ws
      sack_perm seg bytes shift v noAck noRst synSet room positive hshift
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

private theorem reopens_get_last_reopened {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc M)} {last prev : Inc M}
    (hre : IncReopens cfgOf secret tolPpm (init ++ [last]))
    (hprev : init.getLast? = some prev)
    (hstart : last.start = .reopened)
    {net : Network} (hnet : network prev.pair = some net) :
    ReopenOkUntimed cfgOf secret net tolPpm prev.agreed prev.proto last.agreed last.proto [] := by
  induction init with
  | nil => simp at hprev
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hprev
      subst hprev
      simp only [List.cons_append, List.nil_append, IncReopens] at hre
      have h1 := hre.1 hstart net hnet
      simpa [resumedOwn, entries, proj] using h1
    | cons b rest' =>
      have hprev' : (b :: rest').getLast? = some prev := by
        simpa [List.getLast?_cons_cons] using hprev
      simp only [List.cons_append, IncReopens] at hre
      exact ih hre.2 hprev'

/-- The arrival `x` of the last event `.received x` of a valid log, with
`x.d.action = .reopen`, was not discarded: `RecvOk` answers a discarded SYN
with `.dropSilent`. -/
private theorem reopen_not_discarded {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {a : Agreed} {B : List Event} {x : Rx}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a (B ++ [.received x]))
    (hr : x.d.action = .reopen) :
    (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false ∧
      ActionOk (cfgOf secret) a B x := by
  have hev := hv.2.2.2.2.2.2.2.2.2.2 (B, .received x)
    (TcpProtoSpec.HostCalls.Uniq.mem_withPrefix_split B _ [])
  have hrecv : RecvOk net (cfgOf secret) a B x := hev.2.2.2.2.2.2
  have hif := hrecv.2.2.2.2.2.2.2.1
  split at hif
  · rw [hr] at hif; cases hif
  · rename_i hc
    exact ⟨Bool.eq_false_iff.mpr hc, hif⟩

/-- A log in which no received segment was processed starts fresh or from
LISTEN: a reopened log starts with the TIME-WAIT SYN processed
(`ReopenOkUntimed`: the same arrival, not discarded, at phase `.start`), and a
resumed log carries the TIME-WAIT log's processed SYN (`resumed_shape`). -/
theorem start_fresh_or_listen_of_noProc {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    (hrec : RecReads cfgOf secret tolPpm cfg log (init ++ [inc]))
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
      obtain ⟨-, -, -, hre, -, -, -, -, hok⟩ := hrec
      have hprev_mem : prev ∈ init ++ [inc] :=
        List.mem_append_left _ (List.mem_of_getLast? hlast)
      obtain ⟨net, hnet, -, -⟩ := hok prev hprev_mem
      obtain ⟨hvOld, hvNew, ⟨x, y, tail, hgl, hxr, hopened, -, -, harr⟩, -⟩ :=
        reopens_get_last_reopened hre hlast hs hnet
      obtain ⟨B, hB⟩ := List.getLast?_eq_some_iff.mp hgl
      rw [hB] at hvOld
      obtain ⟨hdisc, hxact⟩ := reopen_not_discarded hvOld hxr
      obtain ⟨hinit, hrst, -⟩ :=
        TcpProtoSpec.HostCalls.Uniq.actionOk_reopen_isInitialSyn _ _ _ _ hxact hxr
      have hseg : y.seg = x.seg := by
        show y.arrival.segment = x.arrival.segment
        rw [harr]
      rw [hopened] at hvNew
      have hev := hvNew.2.2.2.2.2.2.2.2.2.2 ([], .received y)
        (TcpProtoSpec.HostCalls.Uniq.mem_withPrefix_split [] _ tail)
      have hrecv : RecvOk net (cfgOf secret) inc.agreed [] y := hev.2.2.2.2.2.2
      have hif := hrecv.2.2.2.2.2.2.2.1
      rw [harr, hseg, hdisc] at hif
      simp only [Bool.false_eq_true, ↓reduceIte] at hif
      have hph : phase inc.agreed [] = .start := rfl
      have hsyn : x.seg.header.flags.syn = true := by
        unfold Segment.isInitialSyn at hinit
        exact (Bool.and_eq_true _ _ |>.mp hinit).1
      have hack : x.seg.header.flags.ack = false := by
        unfold Segment.isInitialSyn at hinit
        simpa using (Bool.and_eq_true _ _ |>.mp hinit).2
      unfold ActionOk at hif
      rw [hph, hseg] at hif
      simp only [hrst, hack, hsyn, bne_self_eq_false, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte] at hif
      have hy : y ∈ rxs inc.proto := by
        rw [hopened]; simp [rxs, Event.rx?]
      exact hnp y hy hif

#print axioms start_fresh_or_listen_of_noProc

/-! ## The host's reading after the crossing `<SYN>` -/

/-- The host reads the crossing `<SYN>` into the record's last log, which is
read from then on under the `Agreed` `a'` the peer's SYN fixes
(`hostReads_snoc_conn_received_swap`): the log after the arrival meets the
endpoint rules (`endpointTraceUntimed_crossingSyn`). -/
theorem crossing_hostReads {rb : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {init : List (Inc Msg)} {inc : Inc Msg} {net : Network} {x : Rx} {m : RecvMore}
    (a' : Agreed)
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hnm : nm ∈ names (toHostLog l)) (hcs : cs nm = init ++ [inc])
    (hnet : network inc.pair = some net)
    (htime : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hps : peerSyn inc.proto = none) (hph : phase inc.agreed inc.proto = .synSent)
    (hend : ended inc.proto = false) (hawait : awaitingRstClose inc.proto = false)
    (hpab : pendingAbort inc.agreed inc.proto = false)
    (hnab : (entries inc.log).any Entry.abortCall = false)
    (hno : NoPendingEndpointObligations tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened)
    (hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648)
    (hact : x.d.action = .process) (hinit : x.seg.isInitialSyn = true)
    (hrr : x.arrival.returnRoute = none)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig a'
      (entries inc.log) x)
    (hag : AgreedOk net.version (tcpLocalConfigOf rb key).rcvShiftWanted
      (inc.proto ++ [.received x]) a')
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) a' inc.proto x) :
    HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig
      (toHostLog (l ++ [TcpLayerTopDataGeneralProcEvs.procEv nm inc.pair x m]))
      (Function.update cs nm
        (init ++ [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m])) := by
  have hinc_mem : inc ∈ cs nm := by rw [hcs]; simp
  obtain ⟨net0, hnet0, hown0, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hinc_mem
  rw [hnet] at hnet0
  obtain rfl := Option.some.inj hnet0
  have hnp : NoProc inc.proto :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none
      htr0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hps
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
    (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed a' (entries inc.log)
    inc.start.isReopened x m htr0 hno hps hph hend hawait hpab hnab hflt ht hact hchallenge hinit
    hloc hrr hports (fun cap hcap => by simp [tcpLocalConfigOf] at hcap) hag hrecv
  have hlast_ok : ({ inc with agreed := a', own := inc.own ++ [.entry (.received x m)] } : Inc Msg).Ok
      (tcpLocalConfigOf rb) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun e0 he0 => ?_, ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at he0
      rcases he0 with he0 | rfl
      · exact hown0 e0 he0
      · trivial
    · show EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig a'
        (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)]))) inc.start.isReopened
      rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
      exact htr'
  have hsw := TcpLayerTopHandshakeHostReadsSwap.hostReads_snoc_conn_received_swap a' hR hnm hcs
    hstart hnp hend (by rw [hph]; decide) htime hlast_ok hfits
    ⟨by rw [hact]; decide, by rw [hact]; decide⟩ hdispatch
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

/-- The native crossing `<SYN>` branch of `arrive.Conn.arrive_syn_sent`: no ACK,
no RST, a SYN, and a nonzero effective send MSS (RFC 9293 section 3.7.1; the
zero case is `TcpLayerTopHandshakeSynSentZeroMss.SynSentZeroBareGuard`). -/
def SynSentCrossingGuard {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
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
        rstEcho := none } }

/-- The `Agreed` the peer's crossing SYN fixes: the send MSS from its MSS
option (or the default, RFC 9293 section 3.7.1), the window shifts and the
timestamps the native row agreed. -/
def crossingAgreed {B E : Type} (mss : Option U16) (v : IpVersion) (after : conn.Conn B E) :
    Agreed :=
  { sendMss := match mss with | none => defaultSendMss v | some m => m.val
    rcvShift := after.agreed.receive_shift.val
    sndShift := after.agreed.send_shift.val
    tsOk := match after.agreed.stamps with | .On => true | .Off => false
    pawsEnabled := true }

/-- Named: the per-slot clauses of the row a crossing `<SYN>` leaves
(`ProcRowOk`), from the relation before the arrival, the SYN-SENT row and its
match, the decoded segment, the native run of the crossing branch
(`SynSentCrossingGuard`), the network the row is on, and what the new log
agrees and receives (`AgreedOk`, `RecvOk`). -/
def CrossingRowOk : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row after : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {clock : U64} {x : Rx} {m : RecvMore} {rowsFinal : Rw},
    TcpTopRel mem laws config key base l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key base cs l →
    NotBeforeInv mem laws base cs l →
    DueInv mem laws base cs l →
    TcpLayerTopRowsInvPlus.RecordsInv laws base cs →
    SlotSome mem base at_ row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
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
      (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted (inc.proto ++ [.received x])
      (crossingAgreed decoded.options.mss
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)).version after) →
    RecvOk (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net))
      (tcpLocalConfigOf config.receive_bytes key)
      (crossingAgreed decoded.options.mss
        (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)).version after)
      inc.proto x →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count rowsFinal =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count base.rows →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row rowsFinal at_ = ok (some after) →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rowsFinal j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j) →
    ProcRowOk mem laws config key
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

/-- A quiet SYN-SENT row whose SYN was sent takes a crossing `<SYN>` (RFC 9293
section 3.10.7.3, fourth check): the row moves to SYN-RECEIVED owing the
SYN,ACK, and the record's log takes the processed arrival, read from then on
under the `Agreed` the SYN fixes. `rowOk` names the row clauses of the new row. -/
theorem arrive_synSent_crossing {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentCrossingGuard mem row decoded)
    (rowOk : CrossingRowOk) :
    ArriveObl mem laws config key s l h now b := by
  refine TcpLayerTopDataPhaseSelectPlus.arrive_selected_of_general_step_unicast_plus H target ?_
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseH clock selected
  have baseRel := baseH.toRel
  obtain ⟨p, packet, source, destination, selectedNet, selectedBytes, decoded, selectedSyns,
    input, addr, network, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by
    have equal := input.symm.trans hb
    cases equal
    rfl
  subst packet
  rw [addresses] at addr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at network
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network)
  rw [datagram] at data
  obtain rfl := TcpLayerArrive.ok_inj data
  rw [synsRead] at syns
  obtain rfl := TcpLayerArrive.ok_inj syns
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := baseH.witness_records
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, ackBits, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨noAck, noRst, synSet, v, room0, positive⟩ := controls hb addresses netRead datagram decode
  rw [← flags] at noAck noRst synSet
  obtain ⟨spec, received, header, optionsRep, _, _, _, _, _, _, stampsEq, flagSpec, _, _, _,
    sourcePort, destPort⟩ := decode_received_ok_spec_facts decode segment
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerTopCloseArriveSpec.arrive_has_spec sg.flags arrive.SYN))
  have specAckOff : spec.header.flags.ack = false := wireAck.trans noAck
  have specRstOff : spec.header.flags.rst = false := wireRst.trans noRst
  have specSynOn : spec.header.flags.syn = true := wireSyn.trans synSet
  obtain ⟨destEq, sourceEq, networkMatch⟩ :=
    find_for_conn_ends mem base net _ _ at_ row find slot fourTuple
  have reverseNetwork : NetMatches net row.ends.network := by
    cases first : net <;> cases second : row.ends.network <;>
      rw [first, second] at networkMatch <;> unfold NetMatches at networkMatch ⊢ <;>
      first | exact False.elim networkMatch | exact ⟨networkMatch.2.symm, networkMatch.1.symm⟩
  obtain ⟨_, _, _, addrRead, matchedNet, _, _, families⟩ := dg_addresses_ok dg
  rw [addresses] at addrRead
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addrRead)
  rw [netRead] at matchedNet
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj matchedNet)
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
    rcases families with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨remoteAddr, localAddr, pairNetwork⟩ :=
    pair_addrs_and_network_of_match families reverseNetwork
  have pair := matched.pair_eq fourTuple
  rw [pair] at remoteAddr localAddr pairNetwork
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ :=
    TcpLayerTopHandshakeSpecs.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max effective.val base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have callTime : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]
    exact clock
  let x : Rx := crossingRx { row with now := nativeClock } t (tcpOcts bytes.val)
    (dgArrival dg net spec) (decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, crossingRx, m, dgArrival, source]
  have ports : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address := by
    refine ⟨?_, ?_, localAddr.symm⟩
    · show spec.header.dstPort = inc.pair.localSocket.port
      rw [← pair, destPort, ← destEq]
      cases row.ends.network <;> rfl
    · show spec.header.srcPort = inc.pair.remoteSocket.port
      rw [← pair, sourcePort, ← sourceEq]
      cases row.ends.network <;> rfl
  obtain ⟨noIgnore, localAdmitted⟩ := syn_ignored_false_facts synsRead notIgnored flagSpec
  have heldPair := (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads rows inc.pair).mpr
    ⟨at_, row, slot, fourTuple, pair⟩
  have dispatch : Lookup.Dispatch (held cs (toHostLog (l ++ prelude))) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨by
      unfold Lookup.discardsIngress discardsBroadcast
      refine Bool.or_eq_false_iff.mpr ⟨?_, noIgnore⟩
      show (dgArrival dg net spec).broadcastDestination = false
      unfold dgArrival
      cases net <;> exact unicast, rfl, heldPair⟩
  have bound := (rows.slot_wf at_ row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 fourTuple
  obtain ⟨cycle, _, unaNext, nextMax, maxLimit, _, _, _, _, shiftBound, _⟩ := bound
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have maxBound := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.1
  have shiftWanted := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.2.1
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due
    rw [callTime] at dueTime
    exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have notTimeWait : row.state ≠ .TimeWait := by
    rw [state]
    intro impossible
    cases impossible
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false := (notBefore.time_wait_only at_ row slot notTimeWait).2
    rw [twFar] at flag
    cases flag
  have room : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v := by
    rw [TcpLayerTopHandshakeSynSentZeroMss.send_mss_for_frame, stampsEq,
      TcpLayerTopHandshakeSynSentZeroMss.isSome_map]
    exact room0
  -- The native run.
  obtain ⟨after, rowsFinal, arrival, take, count, atRow, other⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.take_general_synSent_crossing mem laws base net bytes sy
      ce effective decode segment notIgnored nativeFind slot state sent clockAtMax oldClock
      quietAtClock far unaLimit noAck noRst synSet room positive shiftBound
  obtain ⟨after', arrival', stateAfter, genAfter, endsAfter, _, nowAfter, _, _, _, reportsAfter,
      -⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := nativeClock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
      positive shiftBound
  rw [arrival] at arrival'
  obtain rfl := (Prod.mk.inj (TcpLayerArrive.ok_inj arrival')).2
  obtain ⟨deferredAfter, adviceAfter⟩ := crossing_row_frames
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    { row with now := nativeClock } decoded.options.mss decoded.options.window_scale
    decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
    positive shiftBound after arrival
  -- What the native agreement fixes.
  obtain ⟨c1, c2, _, _, _, _, _, _, _, _, _, hheard, hagree, _, arrival''⟩ :=
    TcpLayerTopHandshakeSynSentCrossingRow.arrive_syn_sent_crossing_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := nativeClock } decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes row.agreed.receive_shift v noAck noRst synSet room
      positive shiftBound
  rw [arrival] at arrival''
  have afterShape := (Prod.mk.inj (TcpLayerArrive.ok_inj arrival'')).2
  have agreedAfter : after.agreed =
      (if TcpLayerTopHandshakeSynSentCrossingRow.CrossingEcnSetup c2 sg.flags then
        { c2.incarnation.agreed with ecn := .On } else c2.incarnation.agreed) := by
    rw [afterShape]
  have receiveShiftAfter : after.agreed.receive_shift = c2.agreed.receive_shift := by
    rw [agreedAfter]; split <;> rfl
  have sendShiftAfter : after.agreed.send_shift = c2.agreed.send_shift := by
    rw [agreedAfter]; split <;> rfl
  have stampsAfter : after.agreed.stamps = c2.agreed.stamps := by
    rw [agreedAfter]; split <;> rfl
  have wsParts := agree_crossing_parts _ _ _ _ _ _ _ _ _ _ _ hagree
  have tsParts := (TcpLayerTier1.agree_parts _ _ _ _ _ _ _ _ _ _ _ hagree).2
  have heardOffer : TcpLayerUser.connSynTimestampOffer c1 = TcpLayerUser.connSynTimestampOffer row := by
    obtain ⟨d, hd, hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { ({ row with now := nativeClock } : conn.Conn Bf Rn) with owes := true } nativeClock
    rw [hheard] at hd
    obtain rfl := TcpLayerArrive.ok_inj hd
    cases hid : row.incarnation.idle
    · rw [hoff hid]; rfl
    · obtain ⟨tm, heq, -⟩ := hon hid
      rw [heq]; rfl
  -- The decoded options.
  have choice {α : Type} (values : List α) : OptionChoice values values.head? := by
    cases values <;> simp [OptionChoice]
  have mssChoice : OptionChoice spec.mssValues (decoded.options.mss.map (·.val)) := by
    rw [optionsRep.mss]
    exact choice spec.mssValues
  have wsHead : decoded.options.window_scale.map (·.val) = spec.wsValues.head? := optionsRep.ws
  have tsChoice : OptionChoice spec.tsValues (decoded.options.timestamps.map fun ts =>
      (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)) := by
    change OptionChoice spec.tsValues (decoded.options.timestamps.map TcpSegmentRfc.tsPair)
    rw [optionsRep.ts]
    exact choice spec.tsValues
  have tsHead : decoded.options.timestamps.map TcpSegmentRfc.tsPair = spec.tsValues.head? :=
    optionsRep.ts
  -- The log before the arrival.
  have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
  have phaseEq := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
  have incMember : inc ∈ cs (slotRecordId at_ row) := by rw [list]; simp
  obtain ⟨_, _, _, traceOld⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc incMember
  have eventsOld := traceOld.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  have noProc : NoProc inc.proto :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none eventsOld noPeer
  have oursNe : ourSyns inc.proto ≠ [] := by
    intro syns
    have ph := phaseEq
    unfold phase at ph
    rw [syns] at ph
    split at ph
    · cases ph
    · split at ph
      · cases ph
      · simp at ph
  have offerAll : ∀ o ∈ ourSyns inc.proto,
      (!o.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row :=
    fun o member => (matched.syn_sent_syns state o member).2.1
  let net' := TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)
  let a' : Agreed := crossingAgreed decoded.options.mss net'.version after
  have specSyn : spec.isSyn = true := specSynOn
  rw [stampsEq] at tsParts
  have agreedOk : AgreedOk net'.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
      (inc.proto ++ [.received x]) a' :=
    crossing_agreedOk net'.version _ after (TcpLayerUser.connSynTimestampOffer row)
      decoded.options.mss decoded.options.window_scale decoded.options.timestamps noProc rfl specSyn
      oursNe
      (fun o member => ⟨ourSyns_initial_of_noProc _ _ _ _ eventsOld noProc o member,
        by rw [(matched.syn_sent_syns state o member).1, shiftWanted]; rfl, offerAll o member⟩)
      mssChoice wsHead tsHead
      (fun hw => by rw [sendShiftAfter, receiveShiftAfter]; exact wsParts.2.1 hw)
      (fun sh hw => by
        rw [sendShiftAfter, receiveShiftAfter]
        obtain ⟨h1, h2⟩ := wsParts.2.2 sh hw
        exact ⟨h1, by rw [h2]; exact shiftWanted⟩)
      (fun ho => by rw [stampsAfter]; exact (tsParts.1 (by exact heardOffer.trans ho)).1)
      (fun ho ht => by
        rw [stampsAfter]; exact (tsParts.2 (by exact heardOffer.trans ho)).1 (by rw [ht]; rfl))
      (fun ho t ht => by
        rw [stampsAfter]
        exact ((tsParts.2 (by exact heardOffer.trans ho)).2 t.value t.echo (by rw [ht]; rfl)).1)
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      a' (entries inc.log) x := by
    simp [ChallengeArrivalOk, x, crossingRx]
  have admitted : (discardsSyn x.arrival || (x.seg.header.flags.syn && net'.localGroup)) = false := by
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicastSyn : (x.seg.header.flags.syn && net'.localGroup) = false := localAdmitted
    rw [kept, unicastSyn]
    rfl
  have receive : RecvOk net' (tcpLocalConfigOf config.receive_bytes key) a' inc.proto x :=
    TcpLayerTopHandshakeSynSentCrossingRecv.recvOk_crossingSyn net' _ a' inc.proto x noProc noPeer
      ((TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed a' inc.agreed noProc).trans phaseEq)
      rfl rfl rfl rfl rfl rfl rfl rfl specSynOn specRstOff specAckOff received admitted
      (TcpLayerTopHandshakeListenSynTrace.optionChoice_tsVal_of_decode spec _ tsChoice)
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro _
    have sync := matched.snd_sync fourTuple sent
    rw [sync.2.1, sync.2.2.1, UInt32.toNat_sub]
    simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
    omega
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ x.t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    show te ≤ t
    rw [← callTime, clockAtMax]
    exact Nat.le_trans before (Nat.le_max_right _ _)
  have readsAfter := crossing_hostReads (m := m) a' reads matched.in_names list pairNetwork
    hostTimes noPeer phaseEq matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
    matched.no_abort_call matched.no_pending_obl flightBound rfl
    (by show spec.isInitialSyn = true; simp [Segment.isInitialSyn, specSynOn, specAckOff])
    rfl ports dispatch challenge agreedOk receive
  have rowClauses := rowOk (x := x) (m := m) baseRel reads rows notBefore due records slot state sent list matched
    (by rw [clockAtMax]; exact Nat.le_max_right _ _) oldClock callTime.symm quietAtClock decode
    segment received header optionsRep rfl rfl ports arrival
    (controls hb addresses netRead datagram decode) reverseNetwork pairNetwork agreedOk receive count atRow other
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { base with
      clock := nativeClock
      rows := rowsFinal
      reports_owed := after.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
  obtain ⟨related, atTime, onTime⟩ :=
    TcpLayerTopHandshakeSynSentCrossingStep.synSent_crossing_step_rel (s' := afterHost) (x := x) (m := m)
      baseRel reads rows notBefore due slot state list matched rfl specSynOn
      clock.symm reading readsAfter clockAtMax rfl rfl rfl rfl rfl rfl rfl rfl rfl count other
      atRow genAfter endsAfter stateAfter (by rw [nowAfter]) deferredAfter
      reportsAfter adviceAfter rowClauses
  rw [clock] at atTime onTime
  exact ⟨at_, afterHost, _, take, related, atTime, onTime⟩

#print axioms arrive_synSent_crossing

end TcpLayerTopHandshakeSynSentCrossingArrive
