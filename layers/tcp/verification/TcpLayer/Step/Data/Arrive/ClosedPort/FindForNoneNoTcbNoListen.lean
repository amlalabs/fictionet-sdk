import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Data.Arrive.ClosedPort.HostQueueInvSnocClosedNone
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Dispatch.FindDispatchRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataKept

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveClosedPort

variable {cookieKey : Option TcpCookieKey}

open TcpLayerArrive (ok_inj bind_ok_inv add_ok)
open TcpLayerAcceptable (ok_of_spec)

theorem owedItemMatches_of_closed_reply (o : Owed) (arr : Arriving)
    (htos : o.tos = 0#u8) (hhop : o.hop_limit = none) (hts : o.ts_present = false)
    (hdest : arr.destination = match o.ends.network with
      | .V4 l _ => AddressesRoutes.Address.v4 l.bv
      | .V6 l _ => AddressesRoutes.Address.v6 l.bv)
    (hsrc : arr.source = match o.ends.network with
      | .V4 _ r => AddressesRoutes.Address.v4 r.bv
      | .V6 _ r => AddressesRoutes.Address.v6 r.bv)
    (hitem_mss : o.syn_mss = 0#u16 := by first | rfl | assumption) :
    OwedItemMatches o (.reply arr (owedSentSeg o) (owedBytes o)) := by
  unfold OwedItemMatches
  dsimp only
  refine {
    destination := hdest, source := hsrc, zero_tos := htos, no_hop_limit := hhop, source_port := rfl
    destination_port := rfl, sequence := rfl, acknowledgment := rfl, flags := rfl, window := rfl
    urgent := rfl, payload := rfl,
    options := (by rw [owedOptions_reset hitem_mss, hts]; rfl), bytes := ?_, encodes := ?_
  }
  · cases hnet : o.ends.network with
    | V4 l r =>
      simpa only [owedBytes, owedSentSeg, hnet, TcpSegmentRfc.netOf] using
        (encode_sent_eq (TcpProtoSpec.Network.ipv4 l.bv r.bv) (owedBaseSeg o)).symm
    | V6 l r =>
      simpa only [owedBytes, owedSentSeg, hnet, TcpSegmentRfc.netOf] using
        (encode_sent_eq (TcpProtoSpec.Network.ipv6 l.bv r.bv) (owedBaseSeg o)).symm
  · cases hnet : o.ends.network with
    | V4 l r =>
      have h := owed_encodes o
      simp only [hnet, TcpSegmentRfc.netOf] at h
      exact h
    | V6 l r =>
      have h := owed_encodes o
      simp only [hnet, TcpSegmentRfc.netOf] at h
      exact h

variable {M Bf Rn Rw Ow : Type}

theorem hostQueueInv_snoc_closedOwe
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (hq : HostQueueInv mem laws s l)
    (hs' : s' = { s with owed := s'.owed, owed_len := s'.owed_len })
    (hlen' : s'.owed_len.val = s.owed_len.val + 1)
    (hcap' : ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length)
    (o : Owed) (t : Nat) (arr : Arriving)
    (hold : ∀ k, k < s.owed_len.val →
      let cap := ((owedLaw laws).view s.owed).length
      ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % cap]? =
        ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % cap]?)
    (hnew : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) %
      ((owedLaw laws).view s.owed).length]? = some o)
    (hmatch : OwedItemMatches o (.reply arr (owedSentSeg o) (owedBytes o))) :
    HostQueueInv mem laws s' (l ++ [.closedOwe t arr (owedSentSeg o) (owedBytes o)]) := by
  have hslot_eq : ∀ i row, SlotSome mem s' i row ↔ SlotSome mem s i row := fun i row => by
    unfold SlotSome; rw [hs']
  obtain ⟨ost, host, hlen, hent, hnd, hab1, hab2⟩ := hq.owed_match
  obtain ⟨prs, hprs, hpnd, hpp, hpiff⟩ := hq.pending_reports_match
  let ev : CallsEv Msg := .closedOwe t arr (owedSentSeg o) (owedBytes o)
  let qentry : QueuedReply := .reply arr (owedSentSeg o) (owedBytes o)
  have host' : owedState (l ++ [ev]) = some { ost with replies := ost.replies ++ [qentry] } := by
    unfold owedState at host ⊢
    rw [owedFrom_append, host]
    rfl
  have hprs' : pendingReports (l ++ [ev]) = some prs := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs]
    rfl
  have hst_eq : s'.owed_start = s.owed_start := by rw [hs']
  refine
    { owed_match := ⟨{ ost with replies := ost.replies ++ [qentry] }, host',
        by simp [hlen, hlen'], ?_, hnd, ?_, ?_⟩
      deferred_rows_sync := fun ⟨i, row, h1, h2, h3⟩ => by
        rw [hs']; exact hq.deferred_rows_sync ⟨i, row, (hslot_eq i row).mp h1, h2, h3⟩
      deferred_row_logged := fun i row h1 h2 h3 => by
        rw [hs']
        exact List.mem_append_left _ (hq.deferred_row_logged i row ((hslot_eq i row).mp h1) h2 h3)
      deferred_tw_live := fun i row h1 h2 h3 => by
        rw [hs']
        deferred_tw (hq.deferred_tw_live i row ((hslot_eq i row).mp h1) h2 h3)
      deferred_owed_imp := fun hd => by
        have : 0 < s.owed_len.val := hq.deferred_owed_imp (by rw [hs'] at hd; exact hd)
        omega
      deferred_mask_bits := by rw [hs']; exact hq.deferred_mask_bits
      deferred_at_far := by rw [hs']; exact hq.deferred_at_far
      reports_owed_sound := fun h0 i row h1 => by
        rw [hs'] at h0; exact hq.reports_owed_sound h0 i row ((hslot_eq i row).mp h1)
      advice_owed_sound := fun h0 i row h1 => by
        rw [hs'] at h0; exact hq.advice_owed_sound h0 i row ((hslot_eq i row).mp h1)
      pending_reports_match := ⟨prs, hprs', hpnd,
        fun i row h1 => hpp i row ((hslot_eq i row).mp h1),
        fun nm r => by
          rw [hpiff]
          constructor
          · rintro ⟨i, row, h1, h2, h3⟩; exact ⟨i, row, (hslot_eq i row).mpr h1, h2, h3⟩
          · rintro ⟨i, row, h1, h2, h3⟩; exact ⟨i, row, (hslot_eq i row).mp h1, h2, h3⟩⟩ }
  · intro k hk
    dsimp only
    rw [hcap', hst_eq]
    by_cases hlt : k < s.owed_len.val
    · rw [hold k hlt, List.getElem?_append_left (by omega)]
      exact hent k hlt
    · have hkeq : k = s.owed_len.val := by omega
      subst hkeq
      refine ⟨o, qentry, hnew, ?_, hmatch⟩
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      rfl
  · intro nm entry hm
    obtain ⟨i, row, e0, sq, tos, hop, tsp, tsv, tse, h1, h2, h3, h4⟩ := hab1 nm entry hm
    exact ⟨i, row, e0, sq, tos, hop, tsp, tsv, tse, (hslot_eq i row).mpr h1, h2, h3, h4⟩
  · intro i row e0 sq tos hop tsp tsv tse h1 h2
    exact hab2 i row e0 sq tos hop tsp tsv tse ((hslot_eq i row).mp h1) h2

theorem find_for_none_no_tcb_no_listen
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey s cs l)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of net sp dp = ok ends)
    (hfind : Tcp.find_for mem s net sp dp = ok none) :
    endsToPair ends ∉ (held cs (toHostLog l)).tcbs ∧
    ∀ lw ∈ (held cs (toHostLog l)).listening, ¬ lw.takes (endsToPair ends) := by
  have hall_no : ∀ i row, SlotSome mem s i row → matches_row row ends = ok .No := by
    intro i row ⟨n', hcnt', hi, hrow⟩
    obtain ⟨_, readCount, picks⟩ := (TcpLayerFindFor.find_for_effect _ _ _ _ _).mp hfind
    cases picks with
    | none unmatched =>
      rw [readCount] at hcnt'; obtain rfl := ok_inj hcnt'
      have hmp := TcpLayerFindFor.answers_row hrow (unmatched i hi)
      rwa [← TcpLayerCalls.matches_peer_eq_matches_row row net sp dp ends hends]
  have hcur_owns : ∀ nm, nm ∈ names (toHostLog l) → ∀ c evs,
      current (cs nm) (subLog nm (toHostLog l)).length = some (c, evs) →
      ended (proj (entries evs)) = false →
      evs = c.log ∧ ActiveRowOwns mem laws s l nm c := by
    intro nm hnm c evs hcur hend_f
    have hrec := hR.1 nm hnm
    have hne : cs nm ≠ [] := by
      obtain ⟨c0, r0, heq, -⟩ := hrec.1; rw [heq]; exact List.cons_ne_nil _ _
    obtain ⟨pre, last, hsplit⟩ := (List.eq_nil_or_concat (cs nm)).resolve_left hne
    rw [List.concat_eq_append] at hsplit
    have hcur_last := TcpLayerTopRecoverable.current_of_recReads_last hrec
      (by rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton])
    rw [hcur] at hcur_last
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcur_last)
    refine ⟨rfl, ?_⟩
    by_contra hno
    have hend_t := (hRows.closed_inc_ended nm hnm c (by rw [hsplit]; simp) hno).1
    change ended c.proto = false at hend_f
    rw [hend_f] at hend_t; cases hend_t
  have hends_eq : ∀ e : conn.Ends,
      endsToPair e =
        { localSocket :=
            { address := match e.network with
                | .V4 s _ => AddressesRoutes.Address.v4 s.bv
                | .V6 s _ => AddressesRoutes.Address.v6 s.bv
              port := UInt16.ofNat e.local_port.val }
          remoteSocket :=
            { address := match e.network with
                | .V4 _ d => AddressesRoutes.Address.v4 d.bv
                | .V6 _ d => AddressesRoutes.Address.v6 d.bv
              port := UInt16.ofNat e.remote_port.val } } := by
    intro e; cases e with | mk n lp rp => cases n <;> rfl
  constructor
  · intro hmem
    simp only [held, List.mem_flatMap] at hmem
    obtain ⟨nm, hnm, hmem_rec⟩ := hmem
    unfold recordAt stateOf at hmem_rec
    cases hcur : current (cs nm) (subLog nm (toHostLog l)).length with
    | none => simp [hcur] at hmem_rec
    | some p =>
      rcases p with ⟨c, evs⟩
      rw [hcur] at hmem_rec
      dsimp only at hmem_rec
      by_cases hend_t : ended (proj (entries evs)) = true
      · simp [hend_t] at hmem_rec
      · have hend_f : ended (proj (entries evs)) = false := Bool.eq_false_iff.mpr hend_t
        obtain ⟨rfl, i, row, hslot, hne_cl, -, hrmi⟩ := hcur_owns nm hnm c evs hcur hend_f
        simp only [hend_f, Bool.false_eq_true, ↓reduceIte] at hmem_rec
        rw [show proj (entries c.log) = c.proto from rfl] at hmem_rec
        cases hph : phase c.agreed c.proto with
        | start =>
          simp only [hph, beq_self_eq_true, ↓reduceIte] at hmem_rec
          cases hli : listens c.log with
          | true =>
            simp only [hli, ↓reduceIte] at hmem_rec
            cases haw_eq : awaitsAt nm (toHostLog l) <;> simp [haw_eq] at hmem_rec
          | false =>
            simp only [hli, Bool.false_eq_true, ↓reduceIte] at hmem_rec
            cases hao : activeOpen c.log with
            | false => simp [hao] at hmem_rec
            | true =>
              simp only [hao, ↓reduceIte, List.mem_singleton] at hmem_rec
              have hne_li : row.state ≠ .Listen := fun hst => by
                have := (hrmi.listen_sync hst).1; rw [hli] at this; cases this
              have hft : HasFourTuple row.state := by
                cases hst : row.state with
                | Closed => exact absurd hst hne_cl
                | Listen => exact absurd hst hne_li
                | _ => trivial
              have hpair : endsToPair row.ends = endsToPair ends :=
                (hrmi.pair_eq hft).trans hmem_rec.symm
              obtain ⟨m, hm, hm_conn, -⟩ := TcpLayerDispatch.matches_row_spec row ends
              rw [hall_no i row hslot] at hm
              obtain rfl := ok_inj hm
              have hbad := hm_conn.mpr ⟨hne_cl, hne_li, by
                rw [hends_eq row.ends, hends_eq ends] at hpair; exact hpair⟩
              cases hbad
        | synSent | synReceived | synchronized =>
          simp [hph] at hmem_rec
          have hft : HasFourTuple row.state := by
            cases hst : row.state with
            | Closed => exact absurd hst hne_cl
            | Listen =>
              have hp := hrmi.phase_eq
              simp [rowPhase, hst, hph] at hp
            | _ => trivial
          have hpair : endsToPair row.ends = endsToPair ends :=
            (hrmi.pair_eq hft).trans hmem_rec.symm
          obtain ⟨m, hm, hm_conn, -⟩ := TcpLayerDispatch.matches_row_spec row ends
          rw [hall_no i row hslot] at hm
          obtain rfl := ok_inj hm
          have hne_li : row.state ≠ .Listen := fun h => by rw [h] at hft; exact hft
          have hbad := hm_conn.mpr ⟨hne_cl, hne_li, by
            rw [hends_eq row.ends, hends_eq ends] at hpair; exact hpair⟩
          cases hbad
  · intro lw hmem htakes
    simp only [held, List.mem_flatMap] at hmem
    obtain ⟨nm, hnm, hmem_rec⟩ := hmem
    unfold recordAt stateOf at hmem_rec
    cases hcur : current (cs nm) (subLog nm (toHostLog l)).length with
    | none => simp [hcur] at hmem_rec
    | some p =>
      rcases p with ⟨c, evs⟩
      rw [hcur] at hmem_rec
      dsimp only at hmem_rec
      by_cases hend_t : ended (proj (entries evs)) = true
      · simp [hend_t] at hmem_rec
      · have hend_f : ended (proj (entries evs)) = false := Bool.eq_false_iff.mpr hend_t
        obtain ⟨rfl, i, row, hslot, hne_cl, hnm_eq, hrmi⟩ := hcur_owns nm hnm c evs hcur hend_f
        simp only [hend_f, Bool.false_eq_true, ↓reduceIte] at hmem_rec
        rw [show proj (entries c.log) = c.proto from rfl] at hmem_rec
        cases hph : phase c.agreed c.proto with
        | synSent | synReceived | synchronized =>
          simp [hph] at hmem_rec
        | start =>
          simp [hph] at hmem_rec
          cases hli : listens c.log with
          | false =>
            simp only [hli, Bool.false_eq_true, ↓reduceIte] at hmem_rec
            split at hmem_rec <;> simp at hmem_rec
          | true =>
            have hst_li : row.state = .Listen := by
              by_contra hne_li
              have hst_ss : row.state = .SynSent := by
                have hp := hrmi.phase_eq
                cases hst : row.state with
                | Closed => exact absurd hst hne_cl
                | Listen => exact absurd hst hne_li
                | SynSent => rfl
                | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
                  simp [rowPhase, hst, hph] at hp
              have hft : HasFourTuple row.state := by rw [hst_ss]; trivial
              have hlf := (hrmi.live_sync hft).2 hst_ss
              rw [hli] at hlf; cases hlf
            have haw := (hrmi.listen_sync hst_li).2.2.2.1
            simp only [hli, ↓reduceIte, hnm_eq, haw, List.mem_singleton] at hmem_rec
            subst hmem_rec
            obtain ⟨m, hm, -, hm_li⟩ := TcpLayerDispatch.matches_row_spec row ends
            rw [hall_no i row hslot] at hm
            obtain rfl := ok_inj hm
            have hbad := hm_li.mpr ⟨hst_li, by
              rw [hends_eq ends] at htakes
              cases hbd_r : row.bound <;> simp only [hbd_r, boundToAddr] at htakes ⊢ <;> exact htakes⟩
            cases hbad

#print axioms owedItemMatches_of_closed_reply
#print axioms hostQueueInv_snoc_closedOwe
#print axioms find_for_none_no_tcb_no_listen

end TcpLayerTopDataArriveClosedPort
