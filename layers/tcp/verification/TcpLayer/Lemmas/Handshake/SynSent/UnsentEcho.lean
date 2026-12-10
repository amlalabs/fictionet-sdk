import TcpLayer.Lemmas.TsSynAckPrefix
import TcpProtoSpec.ResetProgress
import TcpLayer.Lemmas.Recoverable.Ports
import FictionetLayerTcp
import RfcFormTcpReading
import TcpLayer.Effect.Arrive.EchoesUnsent
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common
import TcpLayer.Lemmas.Cookie.Tag

/-! # SYN-SENT unsent timestamp echo bridge

Connects the native `TcpEffect.echoesUnsent` / `TcpEffect.echoesUnsentAt` check
to the specification's `TcpProtoSpec.synSentUnsentEcho` for a `SYN-SENT` row
whose opening SYN has been sent (`row.send.iss < row.send.max`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTsSynAckPrefix (txs_append)
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc noProc_append_left peerSyn_none_of_noProc)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentUnsentEcho

variable {cookieKey : Option TcpCookieKey}

private theorem ourSyns_empty_of_find_none {p : List Event}
    (h : (txs p).find? (fun t => t.seg.isSyn) = none) :
    ourSyns p = [] := by
  unfold ourSyns
  rw [List.filter_eq_nil_iff]
  intro s hs
  rw [List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  intro hsyn
  have hnone := List.find?_eq_none.mp h t ht
  exact hnone hsyn

private theorem eventOk_send_len_le {net : Network} {cfg : LocalConfig} {a : Agreed}
    {q : List Event} {tx : Tx}
    (hok : EventOk net cfg a (q, .sent tx))
    (hnp : NoProc q) (hsyn : tx.seg.header.flags.syn = true)
    (hnrst : tx.seg.header.flags.rst = false) :
    1 ≤ tx.seg.segLen ∧ tx.seg.segLen ≤ 1241 := by
  obtain ⟨_, rules, _, _, _, hsize⟩ := hok.sent_ok
  obtain ⟨hseq, _⟩ := rules
  have hka : keepAliveForm (sndState a q) tx.seg = false := by
    unfold keepAliveForm
    simp [hsyn]
  have hnofin : tx.seg.header.flags.fin = false := by
    unfold SendSequenceOk at hseq
    rw [ite_eq_right (by simp [hka])] at hseq
    exact (hseq hnrst).1 hsyn
  have hdata : tx.seg.data.length ≤ 1240 := by
    unfold SegmentSizeOk effSndMss sendMssNow at hsize
    rw [peerSyn_none_of_noProc hnp] at hsize
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsize
    have hdef : defaultSendMss net.version ≤ 1220 := by
      cases net.version <;> decide
    omega
  unfold Segment.segLen
  simp only [hsyn, hnofin, ↓reduceIte, Bool.false_eq_true]
  omega

private theorem inRange32_self (lo : UInt32) {n : Nat} (hn : 0 < n) :
    inRange32 lo n lo = true := by
  rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq]
  unfold TcpProtoSpec.Before.inRange32
  have hsub0 : (lo - lo).toNat = 0 := by simp [UInt32.sub_self]
  rw [hsub0]
  exact decide_eq_true hn

private theorem sndState_non_wire_entry {M : Type} (a : Agreed) (q : List (Entry M)) (e : Entry M)
    (hshape : ShapeOk [e]) (hns : ∀ tx m, e ≠ .sent tx m) (hnr : ∀ r m, e ≠ .received r m) :
    (txs (proj (q ++ [e]))).find? (fun t => t.seg.isSyn) =
      (txs (proj q)).find? (fun t => t.seg.isSyn) ∧
    sndState a (proj (q ++ [e])) = sndState a (proj q) := by
  rw [TcpLayerTopHandshakeSynSentAgreedUserCommon.proj_append]
  have hproj_nil : ∀ {e0 : Entry M}, proj [e0] = [] →
      (txs (proj q ++ proj [e0])).find? (fun t => t.seg.isSyn) =
        (txs (proj q)).find? (fun t => t.seg.isSyn) ∧
      sndState a (proj q ++ proj [e0]) = sndState a (proj q) := by
    intro e0 hp; rw [hp, List.append_nil]; exact ⟨rfl, rfl⟩
  cases e with
  | sent tx m => exact absurd rfl (hns tx m)
  | received r m => exact absurd rfl (hnr r m)
  | wire ev =>
    have hp : proj [Entry.wire ev (Message := M)] = [ev] := rfl
    rw [hp, txs_append, List.find?_append, TcpProtoSpec.ZeroWindow.sndState_append]
    cases ev with
    | sent _ => exact False.elim (hshape _ (List.mem_singleton_self _))
    | received _ => exact False.elim (hshape _ (List.mem_singleton_self _))
    | _ => exact ⟨by simp [txs, Event.tx?], rfl⟩
  | user t c =>
    cases c with
    | close =>
      have hp : proj [Entry.user t UserCall.close (Message := M)] = [Event.closeRequested t] := rfl
      rw [hp, txs_append, List.find?_append, TcpProtoSpec.ZeroWindow.sndState_append]
      exact ⟨by simp [txs, Event.tx?], rfl⟩
    | _ => exact hproj_nil rfl
  | _ => exact hproj_nil rfl

private theorem stalledSince_of_noProc {M : Type} {net : Network} {cfg : LocalConfig}
    {a : Agreed} :
    ∀ (tr : List (Entry M)),
      ShapeOk tr →
      (∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) →
      NoProc (proj tr) →
      match (txs (proj tr)).find? (fun t => t.seg.isSyn) with
      | none => ∀ y, stalledSince a tr y = none
      | some firstSyn =>
        stalledSince a tr firstSyn.seg.header.seq = some firstSyn.t ∧
        (sndState a (proj tr)).iss = some firstSyn.seg.header.seq ∧
        (sndState a (proj tr)).una = firstSyn.seg.header.seq ∧
        1 ≤ ((sndState a (proj tr)).nxt - firstSyn.seg.header.seq).toNat := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil =>
    intro _ _ _ y
    rfl
  | append_singleton q e ih =>
    intro hshape hev hnp
    have hshape_q : ShapeOk q := fun x hx => hshape x (List.mem_append_left _ hx)
    have hshape_e : ShapeOk [e] := fun x hx => hshape x (List.mem_append_right _ hx)
    have hproj_eq : proj (q ++ [e]) = proj q ++ proj [e] := TcpLayerTopHandshakeSynSentAgreedUserCommon.proj_append q [e]
    have hnpq : NoProc (proj q) := by
      rw [hproj_eq] at hnp
      exact noProc_append_left hnp
    have hevq : ∀ pe ∈ withPrefix (proj q), EventOk net cfg a pe := by
      intro pe hpe
      apply hev
      rw [hproj_eq]
      exact TcpProtoSpec.SendStream.withPrefix_append_mem (m := proj [e]) hpe
    have ihq := ih hshape_q hevq hnpq
    cases hfind : (txs (proj q)).find? (fun t => t.seg.isSyn) with
    | none =>
      rw [hfind] at ihq
      cases e with
      | sent tx m =>
        have hproj1 : proj (q ++ [.sent tx m]) = proj q ++ [.sent tx] := by
          rw [hproj_eq]; rfl
        have hok : EventOk net cfg a (proj q, .sent tx) := by
          apply hev
          rw [hproj1, TcpProtoSpec.Progress.withPrefix_append]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have htxs : (txs (proj (q ++ [.sent tx m]))).find? (fun t => t.seg.isSyn) =
            if tx.seg.isSyn then some tx else none := by
          rw [hproj1, txs_append, List.find?_append, hfind]
          simp [txs, Event.tx?]
        rw [htxs]
        cases hsyn : tx.seg.isSyn with
        | true =>
          simp only [↓reduceIte]
          have hfsyn : tx.seg.header.flags.syn = true := hsyn
          have hnrst : tx.seg.header.flags.rst = false := TcpProtoSpec.SendStream.syn_no_rst hok.sent_rules hfsyn
          have hka : keepAliveForm (sndState a (proj q)) tx.seg = false := by
            unfold keepAliveForm; simp [hfsyn]
          have hlen := eventOk_send_len_le hok hnpq hfsyn hnrst
          have hss : streamSend a (proj q) tx.seg = true := by
            unfold streamSend; simp [hnrst, hka]
          have hocc : occupies tx.seg tx.seg.header.seq = true := by
            unfold occupies
            exact inRange32_self tx.seg.header.seq (by omega)
          have hiss0 : (sndState a (proj q)).iss = none := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil _ (ourSyns_empty_of_find_none hfind)
          have hsnd : sndState a (proj (q ++ [.sent tx m])) =
              { sndState a (proj q) with
                iss := some tx.seg.header.seq,
                nxt := tx.seg.header.seq + UInt32.ofNat tx.seg.segLen,
                una := tx.seg.header.seq,
                maxWnd := max (sndState a (proj q)).maxWnd
                  ((peerSyn (proj q)).elim 0 fun r => peerWindow r.seg 0) } := by
            rw [hproj1, TcpProtoSpec.ZeroWindow.sndState_append]
            unfold sndStep
            simp [hnrst, hka, hiss0, hsyn]
          refine ⟨?_, by rw [hsnd], by rw [hsnd], ?_⟩
          · rw [TcpProtoSpec.stalledSince_append_singleton]; dsimp only; rw [ihq, hss, hocc]; rfl
          · rw [hsnd]; dsimp only
            rw [UInt32.add_comm, UInt32.add_sub_cancel]
            simp only [UInt32.toNat_ofNat']
            rw [Nat.mod_eq_of_lt (by omega)]; exact hlen.1
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro y
          rw [TcpProtoSpec.stalledSince_append_singleton]; dsimp only; rw [ihq]
          have hrst : tx.seg.header.flags.rst = true := by
            cases hr : tx.seg.header.flags.rst with
            | true => rfl
            | false =>
              have hnsyn : tx.seg.header.flags.syn = false := hsyn
              have hsynced := (hok.sent_rules.synchronized_form hnsyn hr).synchronized
              change synced a (proj q) = true at hsynced
              rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.synced_false a hnpq] at hsynced
              cases hsynced
          have hss : streamSend a (proj q) tx.seg = false := by
            unfold streamSend; simp [hrst]
          simp [hss]
      | received r m =>
        have hproj1 : proj (q ++ [.received r m]) = proj q ++ [.received r] := by
          rw [hproj_eq]; rfl
        have htxs : (txs (proj (q ++ [.received r m]))).find? (fun t => t.seg.isSyn) = none := by
          rw [hproj1, txs_append, List.find?_append, hfind]; rfl
        rw [htxs]
        intro y
        have hnp_r : r.d.action ≠ .process := by
          apply hnp
          rw [hproj1]
          simp [rxs, List.filterMap_append, Event.rx?]
        have hbeq : (r.d.action == .process) = false := beq_false_of_ne hnp_r
        have hsnd : sndState a (proj (q ++ [.received r m])) = sndState a (proj q) := by
          rw [hproj1, TcpProtoSpec.ZeroWindow.sndState_append]
          unfold sndStep
          simp [hbeq]
        rw [TcpProtoSpec.stalledSince_append_singleton]; dsimp only; rw [ihq, hsnd]
        simp [hbeq]
      | _ =>
        obtain ⟨hfind1, _⟩ := sndState_non_wire_entry a q _ hshape_e
          (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        rw [hfind1, hfind]
        intro y
        rw [TcpProtoSpec.stalledSince_append_singleton]; dsimp only; rw [ihq]
        split <;> rfl
    | some firstSyn =>
      rw [hfind] at ihq
      obtain ⟨hst_q, hiss_q, huna_q, hlo_q⟩ := ihq
      have hfind_after : (txs (proj (q ++ [e]))).find? (fun t => t.seg.isSyn) = some firstSyn := by
        rw [hproj_eq, txs_append, List.find?_append, hfind]
        rfl
      rw [hfind_after]
      cases e with
      | sent tx m =>
        have hproj1 : proj (q ++ [.sent tx m]) = proj q ++ [.sent tx] := by
          rw [hproj_eq]; rfl
        have hok : EventOk net cfg a (proj q, .sent tx) := by
          apply hev
          rw [hproj1, TcpProtoSpec.Progress.withPrefix_append]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        have hst' : stalledSince a (q ++ [.sent tx m]) firstSyn.seg.header.seq = some firstSyn.t := by
          rw [TcpProtoSpec.stalledSince_append_singleton]; dsimp only; rw [hst_q]
          split <;> rfl
        refine ⟨hst', ?_⟩
        rw [hproj1, TcpProtoSpec.ZeroWindow.sndState_append]
        unfold sndStep
        by_cases hskip : (tx.seg.header.flags.rst || keepAliveForm (sndState a (proj q)) tx.seg) = true
        · simp only [hskip, ↓reduceIte]
          exact ⟨hiss_q, huna_q, hlo_q⟩
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte, hiss_q]
          have hnrst : tx.seg.header.flags.rst = false := by
            cases hr : tx.seg.header.flags.rst with
            | false => rfl
            | true => simp [hr] at hskip
          have hfsyn : tx.seg.header.flags.syn = true := by
            cases hs : tx.seg.header.flags.syn with
            | true => rfl
            | false =>
              have hsynced := (hok.sent_rules.synchronized_form hs hnrst).synchronized
              change synced a (proj q) = true at hsynced
              rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.synced_false a hnpq] at hsynced
              cases hsynced
          have hseq_eq : tx.seg.header.seq = firstSyn.seg.header.seq :=
            hok.sent_rules.syn_uses_iss hfsyn hiss_q
          have hlen := eventOk_send_len_le hok hnpq hfsyn hnrst
          refine ⟨trivial, huna_q, ?_⟩
          split
          · rw [hseq_eq, UInt32.add_comm, UInt32.add_sub_cancel]
            simp only [UInt32.toNat_ofNat']
            rw [Nat.mod_eq_of_lt (by omega)]; exact hlen.1
          · exact hlo_q
      | received r m =>
        have hproj1 : proj (q ++ [.received r m]) = proj q ++ [.received r] := by
          rw [hproj_eq]; rfl
        have hnp_r : r.d.action ≠ .process := by
          apply hnp
          rw [hproj1]
          simp [rxs, List.filterMap_append, Event.rx?]
        have hbeq : (r.d.action == .process) = false := beq_false_of_ne hnp_r
        have hsnd : sndState a (proj (q ++ [.received r m])) = sndState a (proj q) := by
          rw [hproj1, TcpProtoSpec.ZeroWindow.sndState_append]
          unfold sndStep
          simp [hbeq]
        have hout : outstanding (sndState a (proj q)) firstSyn.seg.header.seq = true := by
          unfold outstanding
          rw [hiss_q, huna_q]
          exact inRange32_self firstSyn.seg.header.seq (by omega)
        refine ⟨?_, by rw [hsnd]; exact hiss_q, by rw [hsnd]; exact huna_q,
          by rw [hsnd]; exact hlo_q⟩
        rw [TcpProtoSpec.stalledSince_append_singleton]; dsimp only; rw [hsnd, hout, hst_q]
        simp [hbeq]
      | _ =>
        obtain ⟨_, hsnd1⟩ := sndState_non_wire_entry a q _ hshape_e
          (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        have hout : outstanding (sndState a (proj q)) firstSyn.seg.header.seq = true := by
          unfold outstanding
          rw [hiss_q, huna_q]
          exact inRange32_self firstSyn.seg.header.seq (by omega)
        refine ⟨?_, by rw [hsnd1]; exact hiss_q, by rw [hsnd1]; exact huna_q,
          by rw [hsnd1]; exact hlo_q⟩
        rw [TcpProtoSpec.stalledSince_append_singleton]; dsimp only; rw [hsnd1, hout, hst_q]
        rfl

private theorem mem_withPrefix_of_mem_txs {p : List Event} {tx : Tx}
    (member : tx ∈ txs p) : ∃ q, (q, Event.sent tx) ∈ withPrefix p := by
  obtain ⟨event, mem, someTx⟩ := List.mem_filterMap.mp member
  cases event <;> simp [Event.tx?] at someTx
  case sent actual =>
    subst actual
    exact TcpProtoSpec.ResetProgress.withPrefixAux_mem [] p (.sent tx) mem

private theorem net_of_ends_eq {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg} {net : Network}
    (hpair : endsToPair row.ends = inc.pair)
    (hnet : network inc.pair = some net) :
    net = (match row.ends.network with
      | .V4 l r => Network.ipv4 l.bv r.bv
      | .V6 l r => Network.ipv6 l.bv r.bv) := by
  rw [← hpair] at hnet
  unfold endsToPair network at hnet
  cases hnw : row.ends.network with
  | V4 l r =>
    simp only [hnw] at hnet
    exact (Option.some.inj hnet).symm
  | V6 l r =>
    simp only [hnw] at hnet
    exact (Option.some.inj hnet).symm

/-- For a `SYN-SENT` row whose opening SYN has been sent, `TcpEffect.echoesUnsentAt`
at arrival time `x.t` agrees exactly with the specification's
`TcpProtoSpec.synSentUnsentEcho` under `tcpLocalConfigOf`. -/
theorem echoesUnsentAt_eq_synSentUnsentEcho {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {d : fictionet_proto_tcp.segment.Decoded} {len : Usize} {sg : arrive.Seg}
    {x : Rx}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey s cs l)
    (slot : SlotSome mem s at_ row)
    (list : cs (slotRecordId at_ row) = init ++ [inc])
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (hts : d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)) =
      x.seg.tsValues.head?)
    (hseg : arrive.seg_of d len = ok sg)
    (noCookie : cookieKey = none := by first | rfl | assumption) :
    TcpEffect.echoesUnsentAt row x.t sg.stamps =
      synSentUnsentEcho (tcpLocalConfigOf config.receive_bytes key) inc.proto x := by
  subst noCookie
  try simp only [tcpCookieTags_none, tcpCodecs_none] at *
  have hft : HasFourTuple row.state := by rw [state]; trivial
  have huna : row.send.una = row.send.iss := (rows.syn_una_iss_sync at_ row slot hft).1 (Or.inl state)
  have hphase : phase inc.agreed inc.proto = .synSent := by
    rw [matched.phase_eq]
    simp only [rowPhase, conn.Conn.state, conn.Conn.send, state, sent, ↓reduceIte]
  have hnm : slotRecordId at_ row ∈ names (toHostLog l) := matched.in_names
  have hrec := reads.1 (slotRecordId at_ row) hnm
  have hincOk := hrec.incOk inc (by rw [list]; simp)
  obtain ⟨net, hnet, -, hep⟩ := hincOk
  have hshape : ShapeOk (entries inc.log) := hep.1
  have hvalid : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      inc.proto := hep.valid_trace
  have hnp : NoProc inc.proto :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none
      (fun pe hpe => hvalid.event_ok hpe) (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_phase (Or.inl hphase))
  have hstalled := stalledSince_of_noProc (entries inc.log) hshape
    (fun pe hpe => hvalid.event_ok hpe) hnp
  have huna_lt : row.send.una.val < row.send.max.val := by rw [huna]; exact sent
  have hretrans := (matched.retrans_sync hft huna_lt).1
  have hsyns_ne : (txs inc.proto).find? (fun t => t.seg.isSyn) ≠ none := by
    intro hnone
    have hnil := ourSyns_empty_of_find_none hnone
    unfold phase at hphase
    split at hphase
    · cases hphase
    · split at hphase
      · cases hphase
      · simp [hnil] at hphase
  obtain ⟨firstSyn, hfirst⟩ := Option.ne_none_iff_exists'.mp hsyns_ne
  change match (txs inc.proto).find? (fun t => t.seg.isSyn) with
    | none => _
    | some _ => _ at hstalled
  rw [hfirst] at hstalled
  obtain ⟨hst_first, hiss_first, -, -⟩ := hstalled
  have hmem_first : firstSyn ∈ txs inc.proto := List.mem_of_find?_eq_some hfirst
  have hsyn_first : firstSyn.seg.isSyn = true := List.find?_some (p := fun t : Tx => t.seg.isSyn) hfirst
  have hmem_our : firstSyn.seg ∈ ourSyns inc.proto := by
    unfold ourSyns
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨firstSyn, hmem_first, rfl⟩, hsyn_first⟩
  obtain ⟨hiss_w, -, -, -⟩ := matched.snd_sync hft sent
  have hseq_eq : UInt32.ofNat row.send.una.val = firstSyn.seg.header.seq := by
    rw [huna]
    exact Option.some.inj (hiss_w.symm.trans hiss_first)
  rw [hseq_eq] at hretrans
  have htime_eq : row.incarnation.retrans.una_since.val = firstSyn.t :=
    Option.some.inj (hretrans.symm.trans hst_first)
  have hts_nonempty : (!firstSyn.seg.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row :=
    (matched.syn_sent_syns state firstSyn.seg hmem_our).2.1
  have hstamps : sg.stamps = d.options.timestamps.map (fun t => (t.value, t.echo)) := by
    unfold arrive.seg_of at hseg
    obtain ⟨_, _, hseg⟩ := Library.bind_ok_inv hseg
    obtain ⟨_, _, hseg⟩ := Library.bind_ok_inv hseg
    obtain ⟨stamps, hst, hseg⟩ := Library.bind_ok_inv hseg
    obtain ⟨_, _, hseg⟩ := Library.bind_ok_inv hseg
    have h := Result.ok_injective hseg
    rw [← h]
    cases hd : d.options.timestamps with
    | none => simp [hd] at hst; exact hst.symm
    | some ts => simp [hd] at hst; exact hst.symm
  unfold TcpEffect.echoesUnsentAt synSentUnsentEcho
  rw [hfirst]
  cases htsFirst : firstSyn.seg.tsValues.head? with
  | none =>
    have hempty : firstSyn.seg.tsValues = [] := List.head?_eq_none_iff.mp htsFirst
    have hoff_false : TcpLayerUser.connSynTimestampOffer row = false := by
      rw [← hts_nonempty, hempty]; rfl
    simp [hoff_false, htsFirst]
  | some pFirst =>
    rcases pFirst with ⟨first, firstEcho⟩
    have hne : firstSyn.seg.tsValues ≠ [] := by
      intro h; rw [h] at htsFirst; cases htsFirst
    have hoff_true : TcpLayerUser.connSynTimestampOffer row = true := by
      rw [← hts_nonempty]
      cases h : firstSyn.seg.tsValues with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    simp only [hoff_true, ↓reduceIte]
    have hfirst_mem : (first, firstEcho) ∈ firstSyn.seg.tsValues := List.mem_of_head? htsFirst
    obtain ⟨q0, hq0⟩ := mem_withPrefix_of_mem_txs hmem_first
    have hok := hvalid.event_ok hq0
    have hnrst : firstSyn.seg.header.flags.rst = false :=
      TcpProtoSpec.SendStream.syn_no_rst hok.sent_rules hsyn_first
    have htsVal_eq := hok.sent_timestamp hnrst hfirst_mem
    change first = _ at htsVal_eq
    obtain ⟨historyPrefix, message, sentPrefix⟩ := TcpProtoSpec.SendStream.txs_entry hshape hmem_first
    have sentMember : Entry.sent firstSyn message ∈ entries inc.log :=
      TcpLayerTopInv.prefixesAux_snd_mem [] (entries inc.log) (historyPrefix, .sent firstSyn message) sentPrefix
    have incarnationMember : inc ∈ cs (slotRecordId at_ row) := by rw [list]; simp
    have ports := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr reads hnm inc incarnationMember
    obtain ⟨hsrc, hdst, _⟩ := ports.1 firstSyn message sentMember
    have hpair := matched.pair_eq hft
    have hnet_eq := net_of_ends_eq hpair hnet
    have hsrc_eq : firstSyn.seg.header.srcPort = UInt16.ofNat row.ends.local_port.val := by
      rw [hsrc, ← hpair]; rfl
    have hdst_eq : firstSyn.seg.header.dstPort = UInt16.ofNat row.ends.remote_port.val := by
      rw [hdst, ← hpair]; rfl
    have htsoff : row.incarnation.send_cold.ts_offset.val =
        tcpTsOffset key net (UInt16.ofNat row.ends.local_port.val)
          (UInt16.ofNat row.ends.remote_port.val) % 4294967296 := by
      rw [hnet_eq]
      have syncedOffset := rows.ts_offset_sync at_ row slot hft (Or.inr ⟨state, hoff_true⟩)
      cases hn : row.ends.network <;> simpa only [hn] using syncedOffset
    have hfirst_val : UInt32.ofNat row.incarnation.retrans.una_since.val +
        UInt32.ofNat row.incarnation.send_cold.ts_offset.val = first := by
      rw [htsVal_eq, hsrc_eq, hdst_eq, htime_eq, htsoff]
      exact tcpLocalConfigOf_tsValue config.receive_bytes key net _ _ firstSyn.t
    rw [hstamps, ← hts, htsFirst]
    cases hd : d.options.timestamps with
    | none => rfl
    | some ts =>
      simp only [Option.map_some]
      rw [hfirst_val, htime_eq]
      unfold tcpLocalConfigOf
      dsimp only [id]
      by_cases hz : ts.echo = 0#u32
      · simp [hz]
      · have hne0 : (UInt32.ofNat ts.echo.val != 0) = true := by
          apply bne_iff_ne.mpr
          intro heq
          apply hz
          apply UScalar.eq_of_val_eq
          have hval := congrArg UInt32.toNat heq
          simp only [UInt32.toNat_ofNat', UInt32.toNat_zero] at hval
          have hb : ts.echo.val < 4294967296 := ts.echo.hBounds
          rw [Nat.mod_eq_of_lt hb] at hval
          exact hval
        simp only [hz, ↓reduceIte, hne0, Bool.true_and]

/-- Clock-stepped form of `echoesUnsentAt_eq_synSentUnsentEcho`. -/
theorem echoesUnsent_eq_synSentUnsentEcho {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {d : fictionet_proto_tcp.segment.Decoded} {len : Usize} {sg : arrive.Seg}
    {x : Rx} {clock : U64}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey s cs l)
    (slot : SlotSome mem s at_ row)
    (list : cs (slotRecordId at_ row) = init ++ [inc])
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (state : row.state = .SynSent)
    (sent : row.send.iss.val < row.send.max.val)
    (hclock : clock.val = x.t)
    (hts : d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)) =
      x.seg.tsValues.head?)
    (hseg : arrive.seg_of d len = ok sg)
    (noCookie : cookieKey = none := by first | rfl | assumption) :
    TcpEffect.echoesUnsent { row with now := clock } sg.stamps =
      synSentUnsentEcho (tcpLocalConfigOf config.receive_bytes key) inc.proto x := by
  subst noCookie
  try simp only [tcpCookieTags_none, tcpCodecs_none] at *
  change TcpEffect.echoesUnsentAt row clock.val sg.stamps = _
  rw [hclock]
  exact echoesUnsentAt_eq_synSentUnsentEcho reads rows slot list matched state sent hts hseg

end TcpLayerTopHandshakeSynSentUnsentEcho
