import TcpLayerTopCloseUserRfc2
import TcpLayerTopRecoverable

/-! # Pure `TcpProtoSpec` & `HostForm` RFC lemmas for Phase 3 arrival (`arrive_close_fin`)

Zero Aeneas/Rust dependence; covers the Phase-3-exclusive protocol transitions:
* `activeClose_snoc_received`, `ourFinSeq_snoc_received`: invariant across any `.received r`.
* `peerFinSeq_mono`: once `peerFinSeq a p = some fs`, it stays `some fs` across any `.received r`.
* `activeClose_of_ourFinSeq_before_peerFinSeq`: if `ourFinSeq p = some _` and `peerFinSeq a p = none`, then `activeClose a p = true`.
* `twAnchor_snoc_received_enter`: entering `TIME-WAIT` sets `twAnchor = r.t`.
* `twAnchor_snoc_received_stay`: staying in `TIME-WAIT` sets `twAnchor = r.t` iff `restartsTimeWait a p r = true`, else keeps `twAnchor a p`.
* `closing_to_timeWait`, `finWait2_to_timeWait`, `finWait1_to_closing`, `finWait1_to_timeWait`, `established_to_closeWait`, `lastAck_fin_acked`: exact `state_sync` updates across `.received r`.
* `reopen_hostReads_snoc`: `HostReads` & `IncReopens` across a `TIME-WAIT` RFC 6191 §2 reopen (ending the `TimeWait` incarnation with `action = .reopen` and starting a fresh `Start.reopened` incarnation with `carried = [.entry (.received x_syn m)]`, `own = []`).
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopCloseUserRfc TcpLayerTopCloseUserRfc2

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveRfc

private theorem withPrefixAux_snoc (acc xs : List Event) (e : Event) :
    withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons u v ih =>
    simp only [List.cons_append, withPrefixAux]
    rw [ih (acc ++ [u])]
    simp [List.append_assoc]

private theorem withPrefix_snoc (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  simpa [withPrefix] using withPrefixAux_snoc [] p e

/-! ## `ourFinSeq`, `activeClose`, `peerFinSeq`, and `twAnchor` across `.received r` -/

theorem ourFinSeq_snoc_received (p : List Event) (r : Rx) :
    ourFinSeq (p ++ [.received r]) = ourFinSeq p := by
  unfold ourFinSeq txs
  rw [List.filterMap_append]
  simp [Event.tx?]

theorem activeClose_snoc_received (a : Agreed) (p : List Event) (r : Rx) :
    activeClose a (p ++ [.received r]) = activeClose a p := by
  unfold activeClose
  rw [withPrefix_snoc, List.find?_append]
  cases List.find? (fun pe => match pe.2 with | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst | _ => false) (withPrefix p) <;>
    simp

theorem receiveState_finDone_snoc_received (a : Agreed) (p : List Event) (r : Rx)
    {rs : ReceiveState} (hrs : receiveState a p = some rs) (hdone : rs.finDone = true) :
    ∃ rs', receiveState a (p ++ [.received r]) = some rs' ∧
      rs'.next = rs.next ∧ rs'.fin = rs.fin ∧ rs'.finDone = true := by
  unfold receiveState at hrs ⊢
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hrs]
  unfold receiveStep receiveArrival
  have hf : rs.fin.filter (fun _ => true) = rs.fin := by cases rs.fin <;> rfl
  by_cases ht : r.taken = true
  · simp [ht, hdone, hf]
  · have htf : r.taken = false := by cases h0 : r.taken <;> simp [h0] at ht ⊢
    simp [htf, hdone, hf]

theorem peerFinSeq_snoc_received_of_some (a : Agreed) (p : List Event) (r : Rx)
    {fs : UInt32} (hpf : peerFinSeq a p = some fs) :
    peerFinSeq a (p ++ [.received r]) = some fs := by
  unfold peerFinSeq at hpf ⊢
  cases hrs : receiveState a p with
  | none => simp [hrs] at hpf
  | some rs =>
    simp only [hrs, Option.bind_some] at hpf
    cases hdone : rs.finDone with
    | false => simp [hdone] at hpf
    | true =>
      simp only [hdone, ↓reduceIte] at hpf
      obtain ⟨rs', hrs', -, hfin', hdone'⟩ := receiveState_finDone_snoc_received a p r hrs hdone
      simp [hrs', hdone', hfin', hpf]

theorem receiveState_finDone_mono_step (a : Agreed) (st : Option ReceiveState)
    (pe : List Event × Event) {rs : ReceiveState} (hst : st = some rs) (hdone : rs.finDone = true) :
    ∃ rs', receiveStep a st pe = some rs' ∧ rs'.fin = rs.fin ∧ rs'.finDone = true := by
  subst hst
  unfold receiveStep
  cases pe.2 with
  | received r =>
    unfold receiveArrival
    have hf : rs.fin.filter (fun _ => true) = rs.fin := by cases rs.fin <;> rfl
    by_cases ht : r.taken = true
    · simp [ht, hdone, hf]
    · have htf : r.taken = false := by cases h0 : r.taken <;> simp [h0] at ht ⊢
      simp [htf, hdone, hf]
  | sent t =>
    exact ⟨_, rfl, rfl, hdone⟩
  | _ =>
    exact ⟨rs, rfl, rfl, hdone⟩

theorem peerFinSeq_prefix_none (a : Agreed) (p : List Event) (k : Nat)
    (hnone : peerFinSeq a p = none) :
    peerFinSeq a (p.take k) = none := by
  have haux : ∀ (acc : Option ReceiveState) (xs : List (List Event × Event)),
      (∃ rs, acc = some rs ∧ rs.finDone = true ∧ rs.fin.isSome = true) →
      ∃ rs', xs.foldl (receiveStep a) acc = some rs' ∧ rs'.finDone = true ∧ rs'.fin.isSome = true := by
    intro acc xs
    induction xs generalizing acc with
    | nil => exact id
    | cons x rest ih =>
      rintro ⟨rs, rfl, hdone, hfin⟩
      obtain ⟨rs1, hstep, hfin1, hdone1⟩ := receiveState_finDone_mono_step a (some rs) x rfl hdone
      rw [List.foldl_cons, hstep]
      exact ih (some rs1) ⟨rs1, rfl, hdone1, by rw [hfin1]; exact hfin⟩
  by_contra hne
  cases hpf : peerFinSeq a (p.take k) with
  | none => exact hne hpf
  | some fs =>
    unfold peerFinSeq at hpf
    cases hrs : receiveState a (p.take k) with
    | none => simp [hrs] at hpf
    | some rs =>
      simp only [hrs, Option.bind_some] at hpf
      cases hdone : rs.finDone with
      | false => simp [hdone] at hpf
      | true =>
        simp only [hdone, ↓reduceIte] at hpf
        have hsp : p = p.take k ++ p.drop k := (List.take_append_drop k p).symm
        have hwp : withPrefix p = withPrefix (p.take k) ++ withPrefixAux (p.take k) (p.drop k) := by
          conv_lhs => rw [hsp]
          unfold withPrefix
          have hcat : ∀ acc xs ys, withPrefixAux acc (xs ++ ys) =
              withPrefixAux acc xs ++ withPrefixAux (acc ++ xs) ys := by
            intro acc xs ys
            induction xs generalizing acc with
            | nil => simp [withPrefixAux]
            | cons u v ihv =>
              simp only [List.cons_append, withPrefixAux, List.cons_append]
              rw [ihv (acc ++ [u]), List.append_assoc]; rfl
          simpa using hcat [] (p.take k) (p.drop k)
        unfold peerFinSeq receiveState at hnone
        rw [hwp, List.foldl_append] at hnone
        have hrs' : (withPrefix (p.take k)).foldl (receiveStep a) none = some rs := hrs
        rw [hrs'] at hnone
        obtain ⟨rs', hfold, hdone', hfin'⟩ := haux (some rs) (withPrefixAux (p.take k) (p.drop k))
          ⟨rs, rfl, hdone, by rw [hpf]; rfl⟩
        rw [hfold] at hnone
        simp only [Option.bind_some, hdone', ↓reduceIte] at hnone
        rw [hnone] at hfin'; cases hfin'

theorem activeClose_of_ourFinSeq_some_peerFinSeq_none (a : Agreed) (p : List Event)
    {fs_our : UInt32} (hof : ourFinSeq p = some fs_our) (hpf : peerFinSeq a p = none) :
    activeClose a p = true := by
  have htx_mem : ∃ pe ∈ withPrefix p,
      (match pe.2 with | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst | _ => false) = true := by
    unfold ourFinSeq at hof
    obtain ⟨tx, hfind_tx, _⟩ := Option.map_eq_some_iff.mp hof
    have hmem := List.mem_of_find?_eq_some hfind_tx
    have hpr := List.find?_some hfind_tx
    obtain ⟨ev, hev, heq⟩ := List.mem_filterMap.mp hmem
    cases ev with
    | sent t0 =>
      simp [Event.tx?] at heq
      rcases heq with rfl
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hev
      have hmem_wp : (p.take k, Event.sent t0) ∈ withPrefix p := by
        have haux : ∀ acc xs j e, xs[j]? = some e → (acc ++ xs.take j, e) ∈ withPrefixAux acc xs := by
          intro acc xs
          induction xs generalizing acc with
          | nil => intro _ _ h; cases h
          | cons u v ihv =>
            intro j e hj
            cases j with
            | zero => simp at hj; subst hj; simp [withPrefixAux]
            | succ j' =>
              simp only [List.getElem?_cons_succ] at hj
              simp only [withPrefixAux, List.mem_cons, List.take_succ_cons]
              right; simpa [List.append_assoc] using ihv (acc ++ [u]) j' e hj
        exact haux [] p k (.sent t0) hk
      exact ⟨(p.take k, .sent t0), hmem_wp, hpr⟩
    | _ => simp [Event.tx?] at heq
  unfold activeClose
  cases hfind : (withPrefix p).find? (fun pe =>
      match pe.2 with | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst | _ => false) with
  | none =>
    obtain ⟨pe, hpe_mem, hpe_pr⟩ := htx_mem
    have := List.find?_eq_none.mp hfind pe hpe_mem
    rw [hpe_pr] at this; exact absurd rfl this
  | some pe =>
    have hpe_mem := List.mem_of_find?_eq_some hfind
    have hex_k : ∃ k, pe.1 = p.take k := by
      have haux : ∀ acc xs q, q ∈ withPrefixAux acc xs → ∃ k, q.1 = acc ++ xs.take k := by
        intro acc xs
        induction xs generalizing acc with
        | nil => intro _ h; cases h
        | cons u v ihv =>
          intro q hq
          simp only [withPrefixAux, List.mem_cons] at hq
          rcases hq with rfl | hr
          · exact ⟨0, by simp⟩
          · obtain ⟨k, hk⟩ := ihv (acc ++ [u]) q hr
            exact ⟨k + 1, by simpa [List.take_succ_cons, List.append_assoc] using hk⟩
      obtain ⟨k, hk⟩ := haux [] p pe hpe_mem
      exact ⟨k, by simpa using hk⟩
    obtain ⟨k, hk⟩ := hex_k
    dsimp only
    rw [hk, peerFinSeq_prefix_none a p k hpf]; rfl

/-! ## `twAnchor` across `.received r` -/

theorem twAnchor_snoc_received_enter (a : Agreed) (p : List Event) (r : Rx)
    (hpre : timeWait a p = false) (hpost : timeWait a (p ++ [.received r]) = true) :
    twAnchor a (p ++ [.received r]) = r.t := by
  unfold twAnchor
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [hpre, hpost, Event.time]

theorem twAnchor_snoc_received_stay (a : Agreed) (p : List Event) (r : Rx)
    (hpre : timeWait a p = true) (hpost : timeWait a (p ++ [.received r]) = true) :
    twAnchor a (p ++ [.received r]) =
      if restartsTimeWait a p r then r.t else twAnchor a p := by
  unfold twAnchor
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [hpre, hpost]

theorem timeWait_snoc_received_of_timeWait (a : Agreed) (p : List Event) (r : Rx)
    (htw : timeWait a p = true)
    (hofa : ourFinAcked a (p ++ [.received r]) = true) :
    timeWait a (p ++ [.received r]) = true := by
  unfold timeWait at htw ⊢
  simp only [Bool.and_eq_true] at htw ⊢
  obtain ⟨⟨hac, _⟩, hpf_some⟩ := htw
  cases hpf : peerFinSeq a p with
  | none => rw [hpf] at hpf_some; cases hpf_some
  | some fs =>
    refine ⟨⟨?_, hofa⟩, ?_⟩
    · rw [activeClose_snoc_received]; exact hac
    · rw [peerFinSeq_snoc_received_of_some a p r hpf]; rfl

theorem closing_to_timeWait (a : Agreed) (p : List Event) (r : Rx)
    (hcl : closing a p = true)
    (hofa : ourFinAcked a (p ++ [.received r]) = true) :
    timeWait a (p ++ [.received r]) = true ∧
    closing a (p ++ [.received r]) = false ∧
    lastAck a (p ++ [.received r]) = false ∧
    twAnchor a (p ++ [.received r]) = r.t := by
  unfold closing at hcl
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcl
  obtain ⟨⟨hac, hpf_some⟩, hofa_pre⟩ := hcl
  have htw_pre : timeWait a p = false := by unfold timeWait; simp [hofa_pre]
  cases hpf : peerFinSeq a p with
  | none => rw [hpf] at hpf_some; cases hpf_some
  | some fs =>
    have hpf' := peerFinSeq_snoc_received_of_some a p r hpf
    have hac' : activeClose a (p ++ [.received r]) = true := by
      rw [activeClose_snoc_received]; exact hac
    have htw' : timeWait a (p ++ [.received r]) = true := by
      unfold timeWait; simp [hac', hofa, hpf']
    exact ⟨htw', by unfold closing; simp [hofa], by unfold lastAck; simp [hac'],
      twAnchor_snoc_received_enter a p r htw_pre htw'⟩

theorem lastAck_to_finished (a : Agreed) (p : List Event) (r : Rx)
    (hla : lastAck a p = true)
    (hofa : ourFinAcked a (p ++ [.received r]) = true) :
    lastAck a (p ++ [.received r]) = true ∧
    ourFinAcked a (p ++ [.received r]) = true := by
  unfold lastAck at hla ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hla ⊢
  obtain ⟨⟨hnac, hof_some⟩, hpf_some⟩ := hla
  cases hpf : peerFinSeq a p with
  | none => rw [hpf] at hpf_some; cases hpf_some
  | some fs =>
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hofa⟩
    · rw [activeClose_snoc_received]; exact hnac
    · rw [ourFinSeq_snoc_received]; exact hof_some
    · rw [peerFinSeq_snoc_received_of_some a p r hpf]; rfl

/-! ## `arrive_fin` state transitions (`peerFinSeq` flips `none → some fs`) -/

theorem ourFinAcked_false_of_ourFinSeq_none (a : Agreed) (p : List Event)
    (hof : ourFinSeq p = none) : ourFinAcked a p = false := by
  unfold ourFinAcked; simp [hof]

theorem activeClose_false_of_ourFinSeq_none (a : Agreed) (p : List Event)
    (hof : ourFinSeq p = none) : activeClose a p = false := by
  unfold activeClose
  cases hfind : (withPrefix p).find? (fun pe =>
      match pe.2 with | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst | _ => false) with
  | none => rfl
  | some pe =>
    exfalso
    have hmem := List.mem_of_find?_eq_some hfind
    have hpr := List.find?_some hfind
    have hmem_p : pe.2 ∈ p := by
      have haux : ∀ acc xs q, q ∈ withPrefixAux acc xs → q.2 ∈ xs := by
        intro acc xs
        induction xs generalizing acc with
        | nil => intro _ h; cases h
        | cons u v ihv =>
          intro q hq
          simp only [withPrefixAux, List.mem_cons] at hq
          rcases hq with rfl | hr
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ihv (acc ++ [u]) q hr)
      exact haux [] p pe hmem
    cases he : pe.2 with
    | sent tx =>
      rw [he] at hpr hmem_p
      have htx : tx ∈ txs p := List.mem_filterMap.mpr ⟨.sent tx, hmem_p, rfl⟩
      unfold ourFinSeq at hof
      rw [Option.map_eq_none_iff] at hof
      have h0 := List.find?_eq_none.mp hof tx htx
      dsimp only at hpr
      exact h0 hpr
    | _ => rw [he] at hpr; cases hpr

/-- Incoming in-order `<FIN>` when our FIN has NOT yet been sent (`Established`,
or `FinWait1` with `Fin::Queued`/`Fin::None`) enters `CloseWait`. -/
theorem arrive_fin_to_closeWait (a : Agreed) (p : List Event) (r : Rx)
    (hof : ourFinSeq p = none) :
    timeWait a (p ++ [.received r]) = false ∧
    closing a (p ++ [.received r]) = false ∧
    lastAck a (p ++ [.received r]) = false ∧
    ourFinAcked a (p ++ [.received r]) = false := by
  have hof' : ourFinSeq (p ++ [.received r]) = none := by rw [ourFinSeq_snoc_received, hof]
  have hac' : activeClose a (p ++ [.received r]) = false :=
    activeClose_false_of_ourFinSeq_none a _ hof'
  have hofa' : ourFinAcked a (p ++ [.received r]) = false :=
    ourFinAcked_false_of_ourFinSeq_none a _ hof'
  exact ⟨by unfold timeWait; simp [hac'], by unfold closing; simp [hac'],
    by unfold lastAck; simp [hof'], hofa'⟩

/-- Incoming in-order `<FIN>` when our FIN was already sent (`FinWait1` with
`Fin::Sent`, still unacknowledged after this segment) enters `Closing`. -/
theorem arrive_fin_to_closing (a : Agreed) (p : List Event) (r : Rx)
    {fs_our fs : UInt32}
    (hof : ourFinSeq p = some fs_our) (hpf_pre : peerFinSeq a p = none)
    (hpf_post : peerFinSeq a (p ++ [.received r]) = some fs)
    (hofa_post : ourFinAcked a (p ++ [.received r]) = false) :
    timeWait a (p ++ [.received r]) = false ∧
    closing a (p ++ [.received r]) = true ∧
    lastAck a (p ++ [.received r]) = false ∧
    ourFinAcked a (p ++ [.received r]) = false := by
  have hac : activeClose a p = true := activeClose_of_ourFinSeq_some_peerFinSeq_none a p hof hpf_pre
  have hac' : activeClose a (p ++ [.received r]) = true := by rw [activeClose_snoc_received]; exact hac
  exact ⟨by unfold timeWait; simp [hofa_post],
    by unfold closing; simp [hac', hpf_post, hofa_post],
    by unfold lastAck; simp [hac'], hofa_post⟩

/-- Incoming in-order `<FIN>` when our FIN was already sent and is now
acknowledged (`FinWait2`, or `FinWait1` whose FIN is ACKed by this same segment)
enters `TimeWait` with `twAnchor = r.t`. -/
theorem arrive_fin_to_timeWait (a : Agreed) (p : List Event) (r : Rx)
    {fs_our fs : UInt32}
    (hof : ourFinSeq p = some fs_our) (hpf_pre : peerFinSeq a p = none)
    (hpf_post : peerFinSeq a (p ++ [.received r]) = some fs)
    (hofa_post : ourFinAcked a (p ++ [.received r]) = true) :
    timeWait a (p ++ [.received r]) = true ∧
    closing a (p ++ [.received r]) = false ∧
    lastAck a (p ++ [.received r]) = false ∧
    ourFinAcked a (p ++ [.received r]) = true ∧
    twAnchor a (p ++ [.received r]) = r.t := by
  have hac : activeClose a p = true := activeClose_of_ourFinSeq_some_peerFinSeq_none a p hof hpf_pre
  have hac' : activeClose a (p ++ [.received r]) = true := by rw [activeClose_snoc_received]; exact hac
  have htw_pre : timeWait a p = false := by unfold timeWait; simp [hpf_pre]
  have htw_post : timeWait a (p ++ [.received r]) = true := by
    unfold timeWait; simp [hac', hofa_post, hpf_post]
  exact ⟨htw_post, by unfold closing; simp [hofa_post], by unfold lastAck; simp [hac'],
    hofa_post, twAnchor_snoc_received_enter a p r htw_pre htw_post⟩

end TcpLayerTopCloseArriveRfc
