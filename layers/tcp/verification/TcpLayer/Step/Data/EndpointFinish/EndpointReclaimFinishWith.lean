import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.EndpointFinish.FinishClosedNormal
import TcpLayer.Lemmas.Data.EndpointFinish.ValidFinishEntry
import TcpLayer.Lemmas.Data.Reclaim.Core.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Data.Reclaim.EndpointTraceUntimedSnocReclaimStep
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

open TcpProtoSpec TcpProtoSpec.Progress TcpProtoSpec.ResetProgress TcpProtoSpec.WireRoundTrip
open TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataReclaimCore TcpLayerTopDataReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataEndpointFinish

variable {Message : Type}

private theorem abortRst_drain_owed {cookie : Bool}{Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {p : Lookup.Pair Address}
    {D : Rx → Prop} {a : Agreed} {reopened : Bool} {t : Nat}
    (n : Nat) :
    ∀ (tr : List (Entry Message)),
      (owedReplies a (proj tr)).length ≤ n →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie) →
      NoPendingEndpointObligations cfg a tr reopened (cookie := cookie) →
      AckDeadlinesOkWith D a (proj tr) →
      ended (proj tr) = false →
      awaitingRstClose (proj tr) = false →
      pendingAbort a (proj tr) = false →
      abortMayRst a (proj tr) = true →
      (∀ y ∈ tr, y.time ≤ t) →
      (∀ ep ∈ (proj tr).filterMap (fun e => match e with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
        | _ => none), ep = (p.localSocket.port, p.remoteSocket.port)) →
      (∀ y ∈ tr,
        (∀ s m, y = Entry.sent s m → m.localAddress = p.localSocket.address) ∧
        (∀ x m, y = Entry.received x m → m.localAddress = p.localSocket.address)) →
      (∃ j < tr.length, ∃ t', tr[j]? = some (Entry.reclaimed t') ∧
        ∀ i ti ic, tr[i]? = some (Entry.icmp ti ic) → i < j) →
      (∀ i r, (proj tr)[i]? = some (.received r) → needsAck a ((proj tr).take i) r = true →
        r.t + ackDelayMs ≤ t →
        (∃ k tx, i < k ∧ k < (proj tr).length ∧ (proj tr)[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx a ((proj tr).take i) r tx = true) ∨ D r) →
      ∃ rsts : List (Entry Message),
        (∀ e ∈ rsts, ValidFinishEntry net p t e) ∧
        EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ rsts) reopened (cookie := cookie) ∧
        NoPendingEndpointObligations cfg a (tr ++ rsts) reopened (cookie := cookie) ∧
        AckDeadlinesOkWith D a (proj (tr ++ rsts)) ∧
        ended (proj (tr ++ rsts)) = false ∧
        awaitingRstClose (proj (tr ++ rsts)) = false ∧
        pendingAbort a (proj (tr ++ rsts)) = true ∧
        lastAck a (proj (tr ++ rsts)) = false ∧
        timeWait a (proj (tr ++ rsts)) = false ∧
        (∀ y ∈ tr ++ rsts, y.time ≤ t) ∧
        (∀ y ∈ tr ++ rsts,
          (∀ s m, y = Entry.sent s m → m.localAddress = p.localSocket.address) ∧
          (∀ x m, y = Entry.received x m → m.localAddress = p.localSocket.address)) ∧
        (∃ j < (tr ++ rsts).length, ∃ t', (tr ++ rsts)[j]? = some (Entry.reclaimed t') ∧
          ∀ i ti ic, (tr ++ rsts)[i]? = some (Entry.icmp ti ic) → i < j) ∧
        (∀ i r, (proj (tr ++ rsts))[i]? = some (.received r) →
          needsAck a ((proj (tr ++ rsts)).take i) r = true →
          r.t + ackDelayMs ≤ t →
          (∃ k tx, i < k ∧ k < (proj (tr ++ rsts)).length ∧
            (proj (tr ++ rsts))[k]? = some (.sent tx) ∧
            tx.t < r.t + ackDelayMs ∧ acksRx a ((proj (tr ++ rsts)).take i) r tx = true) ∨ D r) := by
  induction n with
  | zero =>
    intro tr hlen htr hnp hdead hend haw hpa hab htime hports hloc hrec hfresh
    have howed_nil : owedReplies a (proj tr) = [] := List.eq_nil_of_length_eq_zero (by omega)
    let tx := abortRstTx net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t
    let more := abortRstMore cfg p.localSocket.address tr
    have hseg := abortRstTx_seg net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t
    change tx.seg.header.flags = _ ∧ tx.seg.options = [] ∧ tx.seg.data = [] ∧
      tx.seg.header.window = 0 ∧ tx.seg.header.srcPort = p.localSocket.port ∧
      tx.seg.header.dstPort = p.remoteSocket.port ∧
      tx.seg.header.seq = (sndState a (proj tr)).nxt ∧ tx.seg.header.ack = 0 at hseg
    obtain ⟨hf, _, _, _, hsp, hdp, _, _⟩ := hseg
    have hrst : tx.seg.header.flags.rst = true := by rw [hf]
    have hsyn : tx.seg.isSyn = false := by simp [Segment.isSyn, hf]
    have hproj1 : proj (tr ++ [.sent tx more]) = proj tr ++ [.sent tx] := by
      rw [proj_append]; rfl
    have htime_p : ∀ last, (proj tr).getLast? = some last → last.time ≤ t := by
      intro last hl
      have hmem := List.mem_of_getLast? hl
      obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp hmem
      have hle := htime ent hent
      cases ent with
      | wire _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | sent _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | received _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | user _ c =>
        cases c with
        | close => simp [Entry.event?] at hev; subst hev; exact hle
        | _ => simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
    have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.sent tx more])) := by
      rw [hproj1]
      exact validTraceUntimed_snoc_abortRst htr.2.2.2.2.1 hend haw hpa hab hports htime_p
    have hsync : synced a (proj tr) = true := by
      unfold abortMayRst at hab; simp only [Bool.and_eq_true] at hab; exact hab.1.1.1
    have htr' : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.sent tx more]) reopened (cookie := cookie) :=
      endpointTraceUntimed_snoc_reclaimStep (Or.inr (Or.inl rfl)) htr hnp hend htime hvalid'
        hloc (fun i t0 c l hi hl _ => open_loc_of_synced htr hloc hsync i t0 c l hi hl)
        (fun _ => hrec) (fun _ => hrst)
    have hnp' : NoPendingEndpointObligations cfg a (tr ++ [.sent tx more]) reopened cookie :=
      noPending_snoc_nonClosed hnp rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
    have hdead' : AckDeadlinesOkWith D a (proj (tr ++ [.sent tx more])) := by
      rw [hproj1]; exact ackDeadlinesOkWith_snoc_noRx (e := .sent tx) rfl a (proj tr) hdead hfresh
    have hab_parts : lastAck a (proj tr) = false ∧ timeWait a (proj tr) = false := by
      unfold abortMayRst at hab; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab
      exact ⟨hab.1.2, hab.2⟩
    refine ⟨[.sent tx more], ?_, htr', hnp', hdead', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he
      exact ⟨rfl, rfl, rfl, trivial, (fun x m hx => by cases hx; exact ⟨hsp, hdp, rfl, hrst, hsyn⟩),
        Or.inr (Or.inl ⟨tx, more, rfl⟩)⟩
    · rw [hproj1, ended_snoc_sent haw]; exact hend
    · rw [hproj1]; exact awaitingRstClose_snoc_sent _ _
    · rw [hproj1]; unfold pendingAbort
      simp [hrst, howed_nil]
    · rw [hproj1, lastAck_snoc_rst hrst]; exact hab_parts.1
    · rw [hproj1, timeWait_snoc_rst hrst]; exact hab_parts.2
    · intro y hy; rcases List.mem_append.mp hy with hy | hy
      · exact htime y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact Nat.le_refl _
    · intro y hy; rcases List.mem_append.mp hy with hy | hy
      · exact hloc y hy
      · simp only [List.mem_singleton] at hy; subst hy
        exact ⟨(fun s m h => by cases h; rfl), (fun x m h => by cases h)⟩
    · obtain ⟨j, hjl, t', hj, hij⟩ := hrec
      refine ⟨j, by simp; omega, t', by rw [getElem?_snoc_lt hjl]; exact hj, fun i ti ic hi => ?_⟩
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
      exact hij i ti ic hi'
    · intro i r hi hn hle
      rw [hproj1] at hi hn ⊢
      have hlti : i < (proj tr).length := by
        have h1 := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at h1
        by_contra hge
        have heq : i = (proj tr).length := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi
      rw [List.getElem?_append_left hlti] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hn ⊢
      rcases hfresh i r hi hn hle with ⟨k, tx0, hik, hkl, hk, htk, hacks⟩ | hd
      · exact Or.inl ⟨k, tx0, hik, by simp; omega, by rw [List.getElem?_append_left hkl]; exact hk, htk, hacks⟩
      · exact Or.inr hd
  | succ n ih =>
    intro tr hlen htr hnp hdead hend haw hpa hab htime hports hloc hrec hfresh
    let tx := abortRstTx net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t
    let more := abortRstMore cfg p.localSocket.address tr
    have hseg := abortRstTx_seg net p.localSocket.port p.remoteSocket.port (sndState a (proj tr)).nxt t
    change tx.seg.header.flags = _ ∧ tx.seg.options = [] ∧ tx.seg.data = [] ∧
      tx.seg.header.window = 0 ∧ tx.seg.header.srcPort = p.localSocket.port ∧
      tx.seg.header.dstPort = p.remoteSocket.port ∧
      tx.seg.header.seq = (sndState a (proj tr)).nxt ∧ tx.seg.header.ack = 0 at hseg
    obtain ⟨hf, _, _, _, hsp, hdp, _, _⟩ := hseg
    have hrst : tx.seg.header.flags.rst = true := by rw [hf]
    have hsyn : tx.seg.isSyn = false := by simp [Segment.isSyn, hf]
    have hproj1 : proj (tr ++ [.sent tx more]) = proj tr ++ [.sent tx] := by
      rw [proj_append]; rfl
    have htime_p : ∀ last, (proj tr).getLast? = some last → last.time ≤ t := by
      intro last hl
      have hmem := List.mem_of_getLast? hl
      obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp hmem
      have hle := htime ent hent
      cases ent with
      | wire _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | sent _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | received _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | user _ c =>
        cases c with
        | close => simp [Entry.event?] at hev; subst hev; exact hle
        | _ => simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
    have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.sent tx more])) := by
      rw [hproj1]
      exact validTraceUntimed_snoc_abortRst htr.2.2.2.2.1 hend haw hpa hab hports htime_p
    have hsync : synced a (proj tr) = true := by
      unfold abortMayRst at hab; simp only [Bool.and_eq_true] at hab; exact hab.1.1.1
    have htr1 : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.sent tx more]) reopened (cookie := cookie) :=
      endpointTraceUntimed_snoc_reclaimStep (Or.inr (Or.inl rfl)) htr hnp hend htime hvalid'
        hloc (fun i t0 c l hi hl _ => open_loc_of_synced htr hloc hsync i t0 c l hi hl)
        (fun _ => hrec) (fun _ => hrst)
    have hnp1 : NoPendingEndpointObligations cfg a (tr ++ [.sent tx more]) reopened cookie :=
      noPending_snoc_nonClosed hnp rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
    have hdead1 : AckDeadlinesOkWith D a (proj (tr ++ [.sent tx more])) := by
      rw [hproj1]; exact ackDeadlinesOkWith_snoc_noRx (e := .sent tx) rfl a (proj tr) hdead hfresh
    have hend1 : ended (proj (tr ++ [.sent tx more])) = false := by
      rw [hproj1, ended_snoc_sent haw]; exact hend
    have haw1 : awaitingRstClose (proj (tr ++ [.sent tx more])) = false := by
      rw [hproj1]; exact awaitingRstClose_snoc_sent _ _
    have hab1 : abortMayRst a (proj (tr ++ [.sent tx more])) = true := by
      rw [hproj1, abortMayRst_snoc_rst hrst hsyn]; exact hab
    have htime1 : ∀ y ∈ tr ++ [Entry.sent tx more], y.time ≤ t := by
      intro y hy; rcases List.mem_append.mp hy with hy | hy
      · exact htime y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact Nat.le_refl _
    have hports1 : ∀ ep ∈ (proj (tr ++ [.sent tx more])).filterMap (fun e => match e with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
        | _ => none), ep = (p.localSocket.port, p.remoteSocket.port) := by
      intro ep hep
      rw [hproj1, List.filterMap_append] at hep
      rcases List.mem_append.mp hep with hep | hep
      · exact hports ep hep
      · simp only [List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hep
        rw [hep, hsp, hdp]
    have hloc1 : ∀ y ∈ tr ++ [Entry.sent tx more],
        (∀ s m, y = Entry.sent s m → m.localAddress = p.localSocket.address) ∧
        (∀ x m, y = Entry.received x m → m.localAddress = p.localSocket.address) := by
      intro y hy; rcases List.mem_append.mp hy with hy | hy
      · exact hloc y hy
      · simp only [List.mem_singleton] at hy; subst hy
        exact ⟨(fun s m h => by cases h; rfl), (fun x m h => by cases h)⟩
    have hrec1 : ∃ j < (tr ++ [Entry.sent tx more]).length, ∃ t',
        (tr ++ [Entry.sent tx more])[j]? = some (Entry.reclaimed t') ∧
        ∀ i ti ic, (tr ++ [Entry.sent tx more])[i]? = some (Entry.icmp ti ic) → i < j := by
      obtain ⟨j, hjl, t', hj, hij⟩ := hrec
      refine ⟨j, by simp; omega, t', by rw [getElem?_snoc_lt hjl]; exact hj, fun i ti ic hi => ?_⟩
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)
      exact hij i ti ic hi'
    have hfresh1 : ∀ i r, (proj (tr ++ [.sent tx more]))[i]? = some (.received r) →
        needsAck a ((proj (tr ++ [.sent tx more])).take i) r = true →
        r.t + ackDelayMs ≤ t →
        (∃ k tx0, i < k ∧ k < (proj (tr ++ [.sent tx more])).length ∧
          (proj (tr ++ [.sent tx more]))[k]? = some (.sent tx0) ∧
          tx0.t < r.t + ackDelayMs ∧ acksRx a ((proj (tr ++ [.sent tx more])).take i) r tx0 = true) ∨ D r := by
      intro i r hi hn hle
      rw [hproj1] at hi hn ⊢
      have hlti : i < (proj tr).length := by
        have h1 := (List.getElem?_eq_some_iff.mp hi).1
        simp only [List.length_append, List.length_singleton] at h1
        by_contra hge
        have heq : i = (proj tr).length := by omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp at hi
      rw [List.getElem?_append_left hlti] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hn ⊢
      rcases hfresh i r hi hn hle with ⟨k, tx0, hik, hkl, hk, htk, hacks⟩ | hd
      · exact Or.inl ⟨k, tx0, hik, by simp; omega, by rw [List.getElem?_append_left hkl]; exact hk, htk, hacks⟩
      · exact Or.inr hd
    have hvfe1 : ValidFinishEntry (Message := Message) net p t (.sent tx more) :=
      ⟨rfl, rfl, rfl, trivial, (fun x m hx => by cases hx; exact ⟨hsp, hdp, rfl, hrst, hsyn⟩),
        Or.inr (Or.inl ⟨tx, more, rfl⟩)⟩
    by_cases hpa1 : pendingAbort a (proj (tr ++ [.sent tx more])) = true
    · have hab_parts : lastAck a (proj (tr ++ [.sent tx more])) = false ∧
          timeWait a (proj (tr ++ [.sent tx more])) = false := by
        unfold abortMayRst at hab1; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hab1
        exact ⟨hab1.1.2, hab1.2⟩
      exact ⟨[.sent tx more], fun e he => by simp at he; subst he; exact hvfe1,
        htr1, hnp1, hdead1, hend1, haw1, hpa1, hab_parts.1, hab_parts.2,
        htime1, hloc1, hrec1, hfresh1⟩
    · have hpa1_f : pendingAbort a (proj (tr ++ [.sent tx more])) = false :=
        Bool.eq_false_iff.mpr hpa1
      have hlen1 : (owedReplies a (proj (tr ++ [.sent tx more]))).length ≤ n := by
        rw [hproj1] at hpa1_f ⊢
        unfold pendingAbort at hpa1_f
        have hdl : (proj tr ++ [Event.sent tx]).dropLast = proj tr := by simp
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton, hdl] at hpa1_f
        simp only [hrst, Bool.true_and, Bool.not_eq_false'] at hpa1_f
        unfold owedReplies at hlen hpa1_f ⊢
        rw [withPrefix_append, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil, owedStep]
        cases how : (withPrefix (proj tr)).foldl (owedStep a) [] with
        | nil => rw [how] at hpa1_f; cases hpa1_f
        | cons r rest =>
          rw [how] at hlen
          have hrem_len : ∀ (xs o' : List Reply), removeAnsweredRst tx.seg xs = some o' →
              o'.length + 1 = xs.length := by
            intro xs
            induction xs with
            | nil => intro o' h; cases h
            | cons hd tl ih_r =>
              intro o' h
              cases hd with
              | rst orig =>
                unfold removeAnsweredRst at h
                split at h
                · cases h; rfl
                · cases h1 : removeAnsweredRst tx.seg tl with
                  | none => rw [h1] at h; cases h
                  | some tl' =>
                    rw [h1] at h; cases h; simp [ih_r tl' h1]
              | ack _ | ackData | synAck =>
                unfold removeAnsweredRst at h
                cases h1 : removeAnsweredRst tx.seg tl with
                | none => rw [h1] at h; cases h
                | some tl' =>
                  rw [h1] at h; cases h; simp [ih_r tl' h1]
          have hfl : (rest.filter (fun q => !q.isAck)).length ≤ rest.length := List.length_filter_le _ _
          cases hr : r.isAck <;> simp only [hr, hrst, Bool.false_eq_true, ↓reduceIte] <;>
            cases hrm : removeAnsweredRst tx.seg (r :: rest) with
            | none => dsimp only; simp only [List.length_cons] at hlen; omega
            | some o' =>
              dsimp only
              have ho' := hrem_len (r :: rest) o' hrm
              simp only [List.length_cons] at hlen ho'; omega
      obtain ⟨rsts2, hvf2, htr2, hnp2, hdead2, hend2, haw2, hpa2, hla2, htw2,
              htime2, hloc2, hrec2, hfresh2⟩ :=
        ih (tr ++ [Entry.sent tx more]) hlen1 htr1 hnp1 hdead1 hend1 haw1 hpa1_f hab1
          htime1 hports1 hloc1 hrec1 hfresh1
      refine ⟨.sent tx more :: rsts2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he; rcases List.mem_cons.mp he with rfl | hmem
        · exact hvfe1
        · exact hvf2 e hmem
      · simpa [List.append_assoc] using htr2
      · simpa [List.append_assoc] using hnp2
      · simpa [List.append_assoc] using hdead2
      · simpa [List.append_assoc] using hend2
      · simpa [List.append_assoc] using haw2
      · simpa [List.append_assoc] using hpa2
      · simpa [List.append_assoc] using hla2
      · simpa [List.append_assoc] using htw2
      · simpa [List.append_assoc] using htime2
      · simpa [List.append_assoc] using hloc2
      · simpa [List.append_assoc] using hrec2
      · simpa [List.append_assoc] using hfresh2

theorem endpoint_reclaim_finish_with {cookie : Bool}{Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {p : Lookup.Pair Address}
    {D : Rx → Prop} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hdead : AckDeadlinesOkWith D a (proj tr))
    (hend : ended (proj tr) = false)
    (haw : awaitingRstClose (proj tr) = false)
    (hpa : pendingAbort a (proj tr) = false)
    (hab_compat : tr.any Entry.abortCall = true →
      ¬ (lastAck a (proj tr) = true ∧ ourFinAcked a (proj tr) = true) ∧
      ¬ (timeWait a (proj tr) = true ∧ twAnchor a (proj tr) + 2 * mslMs ≤ t))
    (htime : ∀ y ∈ tr, y.time ≤ t)
    (hports : ∀ ep ∈ (proj tr).filterMap (fun e => match e with
      | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), ep = (p.localSocket.port, p.remoteSocket.port))
    (hloc : ∀ y ∈ tr,
      (∀ s m, y = Entry.sent s m → m.localAddress = p.localSocket.address) ∧
      (∀ x m, y = Entry.received x m → m.localAddress = p.localSocket.address))
    (hfresh : ∀ i r, (proj tr)[i]? = some (.received r) → needsAck a ((proj tr).take i) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, i < k ∧ k < (proj tr).length ∧ (proj tr)[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a ((proj tr).take i) r tx = true) ∨ D r) :
    ∃ suf : List (Entry Message), ∃ c : CloseCause,
      c ≠ .toListenTimeout ∧
      (∀ e ∈ suf, ValidFinishEntry net p t e) ∧
      EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ suf) reopened (cookie := cookie) ∧
      AckDeadlinesOkWith D a (proj (tr ++ suf)) ∧
      owedReplies a (proj (tr ++ suf)) = [] ∧
      pendingAbort a (proj (tr ++ suf)) = false ∧
      FinishedAckOkWith D a (proj (tr ++ suf)) ∧
      NoPendingEndpointObligations cfg a (tr ++ suf) reopened (cookie := cookie) ∧
      ended (proj (tr ++ suf)) = true ∧
      (proj (tr ++ suf)).getLast? = some (.closed t c) := by
  by_cases h1 : lastAck a (proj tr) = true ∧ ourFinAcked a (proj tr) = true
  · obtain ⟨suf, hvf, htr', hdead', how', hpa', hfinAck', hnp', hend', hlast⟩ :=
      finish_closed_normal (c := .finished) (Or.inl rfl) htr hnp hdead hend haw hpa
        (fun _ _ => rfl)
        (fun htw _ => by
          unfold lastAck at h1; unfold timeWait at htw
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1 htw
          rw [htw.1.1] at h1; cases h1.1.1.1)
        h1 (Bool.eq_false_iff.mpr fun ha => (hab_compat ha).1 h1) htime hloc hfresh
    exact ⟨suf, .finished, by decide, hvf, htr', hdead', how', hpa', hfinAck', hnp', hend', hlast⟩
  · by_cases h2 : timeWait a (proj tr) = true ∧ twAnchor a (proj tr) + 2 * mslMs ≤ t
    · obtain ⟨suf, hvf, htr', hdead', how', hpa', hfinAck', hnp', hend', hlast⟩ :=
        finish_closed_normal (c := .timeWaitDone) (Or.inr rfl) htr hnp hdead hend haw hpa
          (fun hla hoa => absurd ⟨hla, hoa⟩ h1)
          (fun _ _ => rfl)
          h2 (Bool.eq_false_iff.mpr fun ha => (hab_compat ha).2 h2) htime hloc hfresh
      exact ⟨suf, .timeWaitDone, by decide, hvf, htr', hdead', how', hpa', hfinAck', hnp', hend', hlast⟩
    · have hproj_rec : proj (tr ++ [Entry.reclaimed t]) = proj tr := by
        rw [proj_append]; simp [proj, Entry.event?]
      have htr_rec : EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [Entry.reclaimed t]) reopened (cookie := cookie) :=
        endpointTraceUntimed_snoc_reclaimStep (Or.inl rfl) htr hnp hend htime
          (by rw [hproj_rec]; exact htr.2.2.2.2.1) hloc
          (fun _ _ _ _ _ _ h => by rcases h with ⟨_, _, h⟩; cases h)
          (fun h => by rcases h with ⟨_, _, h⟩ | h <;> cases h)
          (fun _ => trivial)
      have hnp_rec : NoPendingEndpointObligations cfg a (tr ++ [Entry.reclaimed t]) reopened cookie :=
        noPending_snoc_nonClosed hnp rfl (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
      have htime_rec : ∀ y ∈ tr ++ [Entry.reclaimed t], y.time ≤ t := by
        intro y hy; rcases List.mem_append.mp hy with hy | hy
        · exact htime y hy
        · simp only [List.mem_singleton] at hy; subst hy; exact Nat.le_refl _
      have hloc_rec : ∀ y ∈ tr ++ [Entry.reclaimed t],
          (∀ s m, y = Entry.sent s m → m.localAddress = p.localSocket.address) ∧
          (∀ x m, y = Entry.received x m → m.localAddress = p.localSocket.address) := by
        intro y hy; rcases List.mem_append.mp hy with hy | hy
        · exact hloc y hy
        · simp only [List.mem_singleton] at hy; subst hy
          exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      have hrec_after : ∃ j < (tr ++ [Entry.reclaimed t]).length, ∃ t',
          (tr ++ [Entry.reclaimed t])[j]? = some (Entry.reclaimed t') ∧
          ∀ i ti ic, (tr ++ [Entry.reclaimed t])[i]? = some (Entry.icmp ti ic) → i < j := by
        refine ⟨tr.length, by simp, t, by simp, fun i ti ic hi => ?_⟩
        exact (lt_length_of_getElem?_snoc_ne hi (by intro h; cases h)).1
      cases hab : abortMayRst a (proj tr) with
      | false =>
        let tr1 := tr ++ [Entry.reclaimed t]
        have hproj_cl : proj (tr1 ++ [.wire (.closed t .abort)]) = proj tr ++ [.closed t .abort] := by
          rw [proj_append, hproj_rec]; rfl
        have htime_p : ∀ last, (proj tr).getLast? = some last → last.time ≤ t := by
          intro last hl
          obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp (List.mem_of_getLast? hl)
          have hle := htime ent hent
          cases ent with
      | wire _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | sent _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | received _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | user _ c =>
        cases c with
        | close => simp [Entry.event?] at hev; subst hev; exact hle
        | _ => simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
        have hvalid_cl : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr1 ++ [.wire (.closed t .abort)])) := by
          rw [hproj_cl]
          exact validTraceUntimed_snoc_closed htr.2.2.2.2.1 hend haw
            (fun _ => rfl)
            (fun hla hoa => absurd ⟨hla, hoa⟩ h1)
            (fun htw hle => absurd ⟨htw, hle⟩ h2)
            (fun h => by rw [hab] at h; cases h) htime_p
        have htr_cl : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
            (tr1 ++ [.wire (.closed t .abort)]) reopened (cookie := cookie) :=
          endpointTraceUntimed_snoc_reclaimStep (Or.inr (Or.inr ⟨.abort, rfl, Or.inl rfl⟩))
            htr_rec hnp_rec (by rw [hproj_rec]; exact hend) htime_rec hvalid_cl hloc_rec
            (fun _ _ _ _ _ _ h => by rcases h with ⟨_, _, h⟩; cases h)
            (fun _ => hrec_after)
            (fun _ => rfl)
        have htr_cl' : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
            (tr ++ [.reclaimed t, .wire (.closed t .abort)]) reopened (cookie := cookie) := by
          simpa [tr1, List.append_assoc] using htr_cl
        have hproj_cl' : proj (tr ++ [.reclaimed t, .wire (.closed t .abort)]) = proj tr ++ [.closed t .abort] := by
          simpa [tr1, List.append_assoc] using hproj_cl
        have hend' : ended (proj (tr ++ [.reclaimed t, .wire (.closed t .abort)])) = true := by
          rw [hproj_cl', ended_append]; simp
        have hnp' : NoPendingEndpointObligations cfg a (tr ++ [.reclaimed t, .wire (.closed t .abort)]) reopened cookie := by
          simpa [tr1, List.append_assoc] using noPending_snoc_closed_abort (t := t) hnp_rec
        refine ⟨[.reclaimed t, .wire (.closed t .abort)], .abort, by decide, ?_, htr_cl',
          by rw [hproj_cl']; exact ackDeadlinesOkWith_snoc_noRx (e := .closed t .abort) rfl a (proj tr) hdead hfresh,
          by rw [hproj_cl', owedReplies_append]; rfl,
          by rw [hproj_cl']; simp [pendingAbort],
          by rw [hproj_cl']; exact finishedAckOkWith_snoc_closed a (proj tr) t .abort hfresh,
          hnp', hend', by rw [hproj_cl']; simp⟩
        intro e he; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨rfl, rfl, rfl, trivial, (fun _ _ h => by cases h), Or.inl ⟨t, rfl⟩⟩
        · exact ⟨rfl, rfl, rfl, trivial, (fun _ _ h => by cases h), Or.inr (Or.inr (Or.inl ⟨t, .abort, rfl⟩))⟩
      | true =>
        let tr1 := tr ++ [Entry.reclaimed t]
        obtain ⟨rsts, hvf_r, htr_r, hnp_r, hdead_r, hend_r, haw_r, hpa_r, hla_r, htw_r,
                htime_r, hloc_r, hrec_r, hfresh_r⟩ :=
          abortRst_drain_owed (D := D) (owedReplies a (proj tr)).length tr1
            (by rw [hproj_rec])
            htr_rec hnp_rec (by rw [hproj_rec]; exact hdead)
            (by rw [hproj_rec]; exact hend) (by rw [hproj_rec]; exact haw)
            (by rw [hproj_rec]; exact hpa) (by rw [hproj_rec]; exact hab)
            htime_rec (by rw [hproj_rec]; exact hports) hloc_rec hrec_after
            (by rw [hproj_rec]; exact hfresh)
        let tr2 := tr1 ++ rsts
        have hproj_cl : proj (tr2 ++ [.wire (.closed t .abort)]) = proj tr2 ++ [.closed t .abort] := by
          rw [proj_append]; rfl
        have htime_p2 : ∀ last, (proj tr2).getLast? = some last → last.time ≤ t := by
          intro last hl
          obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp (List.mem_of_getLast? hl)
          have hle := htime_r ent hent
          cases ent with
      | wire _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | sent _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | received _ _ => simp [Entry.event?] at hev; subst hev; simpa [Entry.time, Event.time] using hle
      | user _ c =>
        cases c with
        | close => simp [Entry.event?] at hev; subst hev; exact hle
        | _ => simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
        have hvalid_cl : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr2 ++ [.wire (.closed t .abort)])) := by
          rw [hproj_cl]
          exact validTraceUntimed_snoc_closed htr_r.2.2.2.2.1 hend_r haw_r
            (fun _ => rfl) (fun h _ => by rw [hla_r] at h; cases h)
            (fun h _ => by rw [htw_r] at h; cases h) (fun _ => hpa_r) htime_p2
        have htr_cl : EndpointTraceUntimed cfgOf secret net tolPpm cfg a
            (tr2 ++ [.wire (.closed t .abort)]) reopened (cookie := cookie) :=
          endpointTraceUntimed_snoc_reclaimStep (Or.inr (Or.inr ⟨.abort, rfl, Or.inl rfl⟩))
            htr_r hnp_r hend_r htime_r hvalid_cl hloc_r
            (fun _ _ _ _ _ _ h => by rcases h with ⟨_, _, h⟩; cases h)
            (fun _ => hrec_r)
            (fun _ => rfl)
        let suf : List (Entry Message) := [.reclaimed t] ++ rsts ++ [.wire (.closed t .abort)]
        have heq_tr : tr ++ suf = tr2 ++ [.wire (.closed t .abort)] := by
          simp [suf, tr2, tr1, List.append_assoc]
        have hproj_cl' : proj (tr ++ suf) = proj tr2 ++ [.closed t .abort] := by
          rw [heq_tr, hproj_cl]
        have hend' : ended (proj (tr ++ suf)) = true := by
          rw [hproj_cl', ended_append]; simp
        have hnp' : NoPendingEndpointObligations cfg a (tr ++ suf) reopened cookie := by
          rw [heq_tr]; exact noPending_snoc_closed_abort hnp_r
        refine ⟨suf, .abort, by decide, ?_, by rw [heq_tr]; exact htr_cl,
          by rw [hproj_cl']; exact ackDeadlinesOkWith_snoc_noRx (e := .closed t .abort) rfl a (proj tr2) hdead_r hfresh_r,
          by rw [hproj_cl', owedReplies_append]; rfl,
          by rw [hproj_cl']; simp [pendingAbort],
          by rw [hproj_cl']; exact finishedAckOkWith_snoc_closed a (proj tr2) t .abort hfresh_r,
          hnp', hend', by rw [hproj_cl']; simp⟩
        intro e he
        simp only [suf, List.mem_append, List.mem_singleton] at he
        rcases he with (rfl | hmem) | rfl
        · exact ⟨rfl, rfl, rfl, trivial, (fun _ _ h => by cases h), Or.inl ⟨t, rfl⟩⟩
        · exact hvf_r e hmem
        · exact ⟨rfl, rfl, rfl, trivial, (fun _ _ h => by cases h), Or.inr (Or.inr (Or.inl ⟨t, .abort, rfl⟩))⟩

#print axioms endpoint_reclaim_finish_with

end TcpLayerTopDataEndpointFinish
