import TcpProtoSpec.SendStream
import TcpLayer.Lemmas.Data.Rfc.HostRx.TcbsStateOfAppendLastSnocSub
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.Host.Log.HostReadsSnocExistingConn
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Step

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopHandshakeHostLog
open TcpLayerTopRecoverable (HandoffIssChange subLog_length_last csSnoc extendLast
  current_key_csSnoc_prefix stateOf_congr handoffRead_eq_of_current_key tsForNewAt_eq_of_current_key)

set_option autoImplicit false

namespace TcpLayerTopDataRfcHostRx

variable {Message : Type}

/-- Read a non-stale received packet using the host observations of the
updated log. Historical observations are transported through the shared
current-record read frame. -/
theorem incOk_snoc_received_non_stale {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {x : Rx} {m : RecvMore}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (named : nm ∈ names log) (records : cs nm = init ++ [last])
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (notStale : isTwSynDrop last.agreed last.proto x = false)
    (before : (extendLast last (.entry (.received x m))).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last)) :
    let tag : Tagged Message := ⟨some last.pair, none, .entry (.received x m)⟩
    let after := extendLast last tag.ev
    let next := csSnoc cs nm init last tag.ev
    after.Ok (ownConfig cfgOf nm) secret tolPpm cfg (hostStaleOffer (log ++ [.conn nm tag]) next nm after)
      (hostHandedOff (log ++ [.conn nm tag]) next nm after) := by
  intro tag after next
  have old := reads.1 nm named
  have atLength := subLog_length_last reads named records
  have freshRecords : next nm = init ++ [after] := ite_eq_left rfl
  have frame := current_key_csSnoc_prefix records atLength tag.ev
  have listening (i n : Nat) :
      (recordAt next (log.take i) n).listening = (recordAt cs (log.take i) n).listening :=
    congrArg (·.listening) (stateOf_congr (awaitsAt n (log.take i)) (frame i n))
  have handed := incOk_replace_handedOff_extendLast
    (suf := [.conn nm tag]) (tail' := []) records freshRecords (by simp)
    old.ownEvents rfl rfl rfl rfl old.incOk before complete
    (by
      intro i _ _ _ _ outside _ _ successor
      have bound := (List.getElem?_eq_some_iff.mp successor).1
      simp only [List.length_append, List.length_singleton] at bound
      omega)
    (fun i n _ _ _ _ _ => handoffRead_eq_of_current_key (frame i n))
    (fun i _ n _ => listening i n)
  obtain ⟨net, networkRead, events, trace⟩ := handed
  obtain ⟨_, _, _, priorTrace⟩ := before
  have appended : entries after.log = entries last.log ++ [.received x m] := by
    change entries (last.carried ++ (last.own ++ [.entry (.received x m)])) = _
    rw [← List.append_assoc, entries_snoc_entry]
    rfl
  refine ⟨net, networkRead, events, trace.replace_timestampOfferOk ?_⟩
  refine timestampOfferOkWith_extendLast (tail := [tag.ev]) records freshRecords
    old.ownEvents rfl rfl rfl rfl rfl
    (fun d member => by
      obtain ⟨_, _, _, trace⟩ := old.incOk d member
      exact trace.timestampOfferOk)
    (fun i _ n _ => ⟨listening i n, tsForNewAt_eq_of_current_key (frame i n)⟩)
    priorTrace.timestampOfferOk ?_
  intro i r more afterPrefix received relevant
  rw [appended, List.getElem?_append_right afterPrefix] at received
  have atEnd : i = (entries last.log).length := by
    have bound := (List.getElem?_eq_some_iff.mp received).1
    simp only [List.length_singleton] at bound
    omega
  subst i
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at received
  obtain ⟨rfl, rfl⟩ := received
  have entryPrefix : (entries after.log).take (entries last.log).length = entries last.log := by
    rw [appended, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have agreed : after.agreed = last.agreed := rfl
  have start : after.start = last.start := rfl
  rw [entryPrefix, agreed] at relevant
  rw [entryPrefix, agreed, start]
  change isTwSynDrop last.agreed (proj (entries last.log)) x = false at notStale
  simp only [notStale, Bool.false_eq_true, ↓reduceIte]
  have timestamp : TimestampOfferOkWith (hostStaleOffer log cs nm last)
      last.agreed (entries after.log) last.start.isReopened := priorTrace.timestampOfferOk
  have accepted := timestamp.2 (entries last.log).length x m
    (by simp only [appended, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero])
    (by rwa [entryPrefix])
  simpa only [entryPrefix, notStale, Bool.false_eq_true, ↓reduceIte] using accepted

/-- Append a received packet to the existing TCB selected by native dispatch. -/
theorem hostReads_snoc_conn_received_of_tcb {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {x : Rx} {m : RecvMore}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (hend : ended last.proto = false)
    (hopen : phase last.agreed last.proto ≠ .start ∨
      listens last.log = false ∧ activeOpen last.log = true)
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ x.t)
    (hfits : x.seg.header.dstPort = last.pair.localSocket.port ∧
      x.seg.header.srcPort = last.pair.remoteSocket.port ∧
      m.localAddress = last.pair.localSocket.address)
    (hno_reopen_act : x.d.action ≠ .toListen ∧ x.d.action ≠ .reopen)
    (hreopen : IncReopens (ownConfig cfgOf nm) secret tolPpm
      (init ++ [{ last with own := last.own ++ [.entry (.received x m)] }]))
    (hdispatch : Lookup.Dispatch (held cs log) last.pair x.arrival (.tcb last.pair))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (afterOk :
      let ev := HostEv.conn nm (⟨some last.pair, none, .entry (.received x m)⟩ : Tagged Message)
      let extended := TcpLayerTopRecoverable.extendLast last (.entry (.received x m))
      let records := fun n => if n = nm then init ++ [extended] else cs n
      extended.Ok (ownConfig cfgOf nm) secret tolPpm cfg (hostStaleOffer (log ++ [ev]) records nm extended)
        (hostHandedOff (log ++ [ev]) records nm extended)) :
    let ev : HostEv Message := .conn nm ⟨some last.pair, none, .entry (.received x m)⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.received x m)] }] else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' cookies := by
  intro ev cs'
  let tag : Tagged Message := ⟨some last.pair, none, .entry (.received x m)⟩
  have proto : ({ last with own := last.own ++ [tag.ev] } : Inc Message).proto =
      last.proto ++ [.received x] := by
    change proj (entries (last.carried ++ (last.own ++ [.entry (.received x m)]))) = _
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
    rfl
  have length : (subLog nm log).length = totalOwn init + last.own.length := by
    exact subLog_length_last hreads hmem hcs_nm
  have oldTcb := tcb_stateOf_last init last (awaitsAt nm log) hend hopen
  have samePair : pairOf last.pair x = last.pair := by
    cases pairEq : last.pair with
    | mk ls rs =>
      cases ls with
      | mk la lp =>
        cases rs with
        | mk ra rp =>
          simp only [pairEq, pairOf] at hfits ⊢
          rw [hfits.1, hfits.2.1]
  have tagOk : TagOk last.pair tag := by
    refine ⟨fun _ eq => (Option.some.inj eq).symm, fun _ => rfl, ?_, trivial⟩
    intro lp rp la eq
    simp only [tag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    exact hfits
  have arrivalOk : EvOk (cfgOf secret).host.mmsSAtOpen cs log (.conn nm tag) (cfgOf secret).host.dropListenSynFin := by
    refine ⟨.tcb last.pair, ?_, ?_, fun _ impossible => nomatch impossible⟩
    · rw [samePair]
      exact hdispatch
    · simpa only [Holds, recordAt, hcs_nm, length, totalOwn] using oldTcb
  have ⟨_, _, exclusive, _, _, _, _⟩ := hreads.2
  have iss : HandoffIssChange log cs nm last { last with own := last.own ++ [tag.ev] } := by
    apply HandoffIssChange.of_eq
    change (sndState last.agreed ({ last with own := last.own ++ [tag.ev] } : Inc Message).proto).iss =
      (sndState last.agreed last.proto).iss
    rw [proto]
    cases old : (sndState last.agreed last.proto).iss with
    | none => exact SendStream.iss_none_quiet old rfl
    | some _ => exact SendStream.iss_stays _ _ old
  refine hostReads_snoc_existing_conn hreads nm tag init last hmem hcs_nm ?_ hreopen tagOk
    complete (fun _ impossible => nomatch impossible) iss afterOk arrivalOk
    (fun _ _ impossible => nomatch impossible) ?_ ?_ (fun _ _ _ _ _ impossible => nomatch impossible)
  · intro _
    change ({ last with own := last.own ++ [tag.ev] } : Inc Message).toConn.proto =
      last.proto ++ [.received x] at proto
    rw [nextStart, proto, List.getLast?_concat]
    simp [hno_reopen_act]
  · intro a member ta tb timeA timeB
    have same : x.t = tb := Option.some.inj timeB
    exact same ▸ htime a member ta timeA
  · intro other pair distinct member
    rw [awaitsAt_snoc_nonOpen nm nm log tag rfl, length] at member
    have old := tcbs_stateOf_append_last_snoc_sub_of_tcb init last tag.ev (awaitsAt nm log) oldTcb
      pair member
    have heldBefore : pair ∈ (recordAt cs log nm).tcbs := by
      simpa only [recordAt, hcs_nm, length, totalOwn] using old
    exact (by simpa only [List.take_length] using
      exclusive log.length nm other pair (Ne.symm distinct) (by simpa only [List.take_length] using heldBefore))

#print axioms hostReads_snoc_conn_received_of_tcb

end TcpLayerTopDataRfcHostRx
