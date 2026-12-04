import TcpLayer.Lemmas.Close.User.Rfc2
import TcpLayer.Lemmas.Close.Reopen
import TcpLayer.Lemmas.Recoverable.Tags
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
  split
  · rename_i pe hfind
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
    rw [hk, peerFinSeq_prefix_none a p k hpf]; rfl
  · rename_i hfind
    obtain ⟨pe, hpe_mem, hpe_pr⟩ := htx_mem
    have h0 := List.find?_eq_none.mp hfind pe hpe_mem
    cases hpe2 : pe.2 with
    | sent t => rw [hpe2] at hpe_pr h0; dsimp only at hpe_pr h0; rw [hpe_pr] at h0; exact absurd rfl h0
    | _ => rw [hpe2] at hpe_pr; cases hpe_pr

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

/-- An arrival leaves the TIME-WAIT anchor where it was or moves it to the
arrival's time (entering TIME-WAIT, or a restart). -/
theorem twAnchor_snoc_received_cases (a : Agreed) (p : List Event) (r : Rx) :
    twAnchor a (p ++ [.received r]) = r.t ∨ twAnchor a (p ++ [.received r]) = twAnchor a p := by
  unfold twAnchor
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  by_cases h1 : timeWait a (p ++ [.received r]) <;> by_cases h2 : timeWait a p <;>
    by_cases h3 : restartsTimeWait a p r <;> simp [h1, h2, h3, Event.time]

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
    (hof : ourFinSeq p = none) (hncr : ∀ t, Event.closeRequested t ∉ p) : activeClose a p = false := by
  unfold activeClose
  split
  · rename_i pe hfind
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
    | closeRequested t => rw [he] at hmem_p; exact hncr t hmem_p
    | sent tx =>
      rw [he] at hpr hmem_p
      have htx : tx ∈ txs p := List.mem_filterMap.mpr ⟨.sent tx, hmem_p, rfl⟩
      unfold ourFinSeq at hof
      rw [Option.map_eq_none_iff] at hof
      have h0 := List.find?_eq_none.mp hof tx htx
      dsimp only at hpr
      exact h0 hpr
    | _ => rw [he] at hpr; cases hpr
  · rfl

/-- Incoming in-order `<FIN>` when our FIN has NOT yet been sent and `CLOSE` was not
called (`Established`) enters `CloseWait`. -/
theorem arrive_fin_to_closeWait (a : Agreed) (p : List Event) (r : Rx)
    (hof : ourFinSeq p = none) (hncr : ∀ t, Event.closeRequested t ∉ p) :
    timeWait a (p ++ [.received r]) = false ∧
    closing a (p ++ [.received r]) = false ∧
    lastAck a (p ++ [.received r]) = false ∧
    ourFinAcked a (p ++ [.received r]) = false := by
  have hof' : ourFinSeq (p ++ [.received r]) = none := by rw [ourFinSeq_snoc_received, hof]
  have hncr' : ∀ t, Event.closeRequested t ∉ p ++ [.received r] := fun t h => by
    rw [List.mem_append, List.mem_singleton] at h
    rcases h with h1 | h2
    · exact hncr t h1
    · cases h2
  have hac' : activeClose a (p ++ [.received r]) = false :=
    activeClose_false_of_ourFinSeq_none a _ hof' hncr'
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

/-! ## `HostReads` & `IncReopens` across a `TIME-WAIT` RFC 6191 §2 reopen -/

section ReopenHost

variable {Message : Type}

/-- Replace `cs nm = pre ++ [c]` with `pre ++ [extendLast c xEv, cNew]` for a
`TIME-WAIT` RFC 6191 §2 reopen (`cNew.start = .reopened`, `cNew.own = []`). -/
def csReopen (cs : Nat → List (Inc Message)) (nm : Nat)
    (pre : List (Inc Message)) (c : Inc Message) (xEv : Ev Message) (cNew : Inc Message) :
    Nat → List (Inc Message) :=
  fun n => if n = nm then pre ++ [TcpLayerTopRecoverable.extendLast c xEv, cNew] else cs n

theorem incAt_pair_reopen (pre : List (Inc Message)) (c cNew : Inc Message) (e : Ev Message)
    (k : Nat) (hk : k < TcpLayerTopRecoverable.total pre + c.own.length) :
    (incAt (pre ++ [TcpLayerTopRecoverable.extendLast c e, cNew]) k).map Inc.pair =
      (incAt (pre ++ [c]) k).map Inc.pair := by
  rw [TcpLayerTopRecoverable.incAt_append, TcpLayerTopRecoverable.incAt_append]
  split
  · rfl
  · have h1 : k - TcpLayerTopRecoverable.total pre < c.own.length := by omega
    have hle : k ≤ c.own.length + TcpLayerTopRecoverable.total pre := by omega
    simp [incAt, h1, hle, TcpLayerTopRecoverable.extendLast]

theorem incAt_new_reopen (pre : List (Inc Message)) (c cNew : Inc Message) (e : Ev Message) :
    incAt (pre ++ [TcpLayerTopRecoverable.extendLast c e, cNew])
      (TcpLayerTopRecoverable.total pre + c.own.length) =
      some (TcpLayerTopRecoverable.extendLast c e) := by
  rw [TcpLayerTopRecoverable.incAt_append]
  have h : ¬ TcpLayerTopRecoverable.total pre + c.own.length < TcpLayerTopRecoverable.total pre := by omega
  simp [h, incAt, TcpLayerTopRecoverable.extendLast]

theorem current_key_reopen (c cNew : Inc Message) (e : Ev Message) :
    ∀ (pre : List (Inc Message)) (k : Nat), k ≤ TcpLayerTopRecoverable.total pre + c.own.length →
      (current (pre ++ [TcpLayerTopRecoverable.extendLast c e, cNew]) k).map TcpLayerTopRecoverable.key =
        (current (pre ++ [c]) k).map TcpLayerTopRecoverable.key
  | [], k, hk => by
    have hk' : k ≤ c.own.length := by simpa [TcpLayerTopRecoverable.total] using hk
    simp [current, TcpLayerTopRecoverable.key, TcpLayerTopRecoverable.extendLast, hk',
      List.take_append_of_le_length hk']
  | a :: pre, k, hk => by
    rw [List.cons_append, List.cons_append,
      TcpLayerTopRecoverable.current_cons_ne (by simp),
      TcpLayerTopRecoverable.current_cons_ne (by simp)]
    split
    · rfl
    · rw [TcpLayerTopRecoverable.total_cons] at hk
      exact current_key_reopen c cNew e pre (k - a.own.length) (by omega)

theorem current_after_reopen (c cNew : Inc Message) (e : Ev Message) :
    ∀ (pre : List (Inc Message)),
      current (pre ++ [TcpLayerTopRecoverable.extendLast c e, cNew])
        (TcpLayerTopRecoverable.total pre + c.own.length + 1) =
        some (cNew, cNew.carried)
  | [] => by
    have hge : ¬ (c.own.length + 1 < (TcpLayerTopRecoverable.extendLast c e).own.length) := by
      simp [TcpLayerTopRecoverable.extendLast]
    have hsub : c.own.length + 1 - (TcpLayerTopRecoverable.extendLast c e).own.length = 0 := by
      simp [TcpLayerTopRecoverable.extendLast]
    simp [TcpLayerTopRecoverable.total, current, hge, hsub]
  | a :: pre => by
    rw [List.cons_append, TcpLayerTopRecoverable.current_cons_ne (by simp),
      TcpLayerTopRecoverable.total_cons]
    have hge : ¬ (a.own.length + TcpLayerTopRecoverable.total pre + c.own.length + 1 < a.own.length) := by omega
    have hsub : a.own.length + TcpLayerTopRecoverable.total pre + c.own.length + 1 - a.own.length =
        TcpLayerTopRecoverable.total pre + c.own.length + 1 := by omega
    simp only [hge, ↓reduceIte, hsub]
    exact current_after_reopen c cNew e pre

private theorem linked_append_reopen (c c' cNew : Conn Message)
    (hs : c'.start = c.start) (hca : c'.carried = c.carried) (hag : c'.agreed = c.agreed)
    (hfol : ∀ b, Follows b c' cNew) :
    ∀ (b : Option (Conn Message)) (l : List (Conn Message)),
      Linked b (l ++ [c]) → Linked b (l ++ [c', cNew])
  | b, [], _ => by
    simp only [List.nil_append, Linked, and_true]
    exact hfol b
  | b, [a], h => by
    simp only [List.cons_append, List.nil_append, Linked, and_true] at h ⊢
    refine ⟨?_, hfol (some a)⟩
    unfold Follows at h ⊢
    rw [hs, hca, hag]
    exact h
  | b, a :: a2 :: l, h => by
    simp only [List.cons_append, Linked] at h ⊢
    exact ⟨h.1, by simpa using linked_append_reopen c c' cNew hs hca hag hfol (some a) (a2 :: l) (by simpa using h.2)⟩

private theorem pairsLinked_append_reopen (c c' cNew : Inc Message)
    (hp : c'.pair = c.pair) (hs : c'.start = c.start) (ho : c'.own ≠ [])
    (hpNew : cNew.pair = c'.pair) :
    ∀ (l : List (Inc Message)), PairsLinked (l ++ [c]) → PairsLinked (l ++ [c', cNew])
  | [], _ => by simp [PairsLinked, hpNew]
  | [a], h => by
    simp only [List.cons_append, List.nil_append, PairsLinked, and_true] at h ⊢
    refine ⟨?_, Or.inl hpNew⟩
    rw [hp, hs]
    rcases h with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, ho⟩
  | a :: a2 :: l, h => by
    simp only [List.cons_append, PairsLinked] at h ⊢
    exact ⟨h.1, by simpa using pairsLinked_append_reopen c c' cNew hp hs ho hpNew (a2 :: l) (by simpa using h.2)⟩

theorem sndState_snoc_received_iss (a : Agreed) (p : List Event) (r : Rx) :
    (sndState a (p ++ [.received r])).iss = (sndState a p).iss := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold sndStep
  cases h : (withPrefix p).foldl (sndStep a) SndState.init with
  | mk iss una nxt wnd wl1 wl2 =>
    dsimp only
    split_ifs <;> rfl

theorem sndState_singleton_received_iss (a : Agreed) (r : Rx) :
    (sndState a [.received r]).iss = none := by
  have := sndState_snoc_received_iss a [] r
  simpa [sndState, withPrefix, withPrefixAux, SndState.init] using this

private theorem entries_append_local {M : Type} (xs ys : List (Ev M)) :
    entries (xs ++ ys) = entries xs ++ entries ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases x <;> simp [entries, ih]

private theorem proj_append_local {M : Type} (xs ys : List (Entry M)) :
    proj (xs ++ ys) = proj xs ++ proj ys := by
  simp [proj, List.filterMap_append]

private theorem proj_entries_dropLast_reopen_local {M : Type} (b : Inc M) (x : Rx) (m : RecvMore)
    (hlast : b.log.getLast? = some (.entry (.received x m))) :
    proj (entries b.log.dropLast) = b.proto.dropLast := by
  obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hlast
  have h1 : b.log.dropLast = pre := by rw [hpre]; simp
  have h2 : b.proto = proj (entries pre) ++ [.received x] := by
    show proj (entries b.log) = _
    rw [hpre, entries_append_local, proj_append_local]
    simp [entries, proj, Entry.event?]
  rw [h1, h2]; simp

/-- `IncReopens` across a `TIME-WAIT` RFC 6191 §2 reopen: appends `x_reop`
(`x_reop.d.action = .reopen`) to `c` and appends fresh `cNew` (`start = .reopened`,
carried settings and the accepted SYN, `own = []`). -/
theorem incReopens_snoc_reopen {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv TcpLayerTopInv.Msg)} {cs : Nat → List (Inc TcpLayerTopInv.Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc TcpLayerTopInv.Msg)} {c : Inc TcpLayerTopInv.Msg} (hcs : cs nm = pre ++ [c])
    {x y : Rx} {m : RecvMore} {aNew : Agreed}
    (ht : ∀ ev ∈ L, ∀ ta, ev.time = some ta → ta ≤ x.t)
    (hx_reop : x.d.action = .reopen)
    (hy_proc : y.d.action = .process)
    (hyt : y.t = x.t) (hyb : y.bytes = x.bytes) (hyarr : y.arrival = x.arrival)
    (hok_c' : (TcpLayerTopRecoverable.extendLast c (.entry (.received x m))).Ok cfgOf secret tolPpm cfg)
    (hok_new : Inc.Ok cfgOf secret tolPpm cfg
      ({
        pair := c.pair,
        start := .reopened,
        agreed := aNew,
        carried := reopenCarried c.log y m,
        own := [] } : Inc TcpLayerTopInv.Msg))
    (htsNew : aNew.tsOk = (x.d.timestampOffer && !x.seg.tsValues.isEmpty)) :
    let c' := TcpLayerTopRecoverable.extendLast c (.entry (.received x m))
    let cNew : Inc TcpLayerTopInv.Msg :=
      { pair := c.pair, start := .reopened, agreed := aNew,
        carried := reopenCarried c.log y m, own := [] }
    IncReopens cfgOf secret tolPpm (pre ++ [c', cNew]) := by
  intro c' cNew
  have hrec := hR.1 nm hnm
  obtain ⟨hfirst, hlink, hpairs, hreop, -, hflat, -, -, hok0⟩ := hrec
  rw [hcs] at hlink hpairs hreop hflat
  obtain ⟨net_c, hnet_c', -, htr_c'⟩ := hok_c'
  have hnet_c : network c.pair = some net_c := hnet_c'
  obtain ⟨net_new, hnet_new, -, htr_new⟩ := hok_new
  have hnet_eq_new : net_new = net_c := by
    have : network c.pair = some net_new := hnet_new
    rw [hnet_c] at this; exact Option.some.inj this.symm
  subst net_new
  have hvu_c' : ValidTraceUntimed cfgOf secret net_c tolPpm c.agreed c'.proto :=
    htr_c'.2.2.2.2.1
  have hvu_new : ValidTraceUntimed cfgOf secret net_c tolPpm aNew cNew.proto :=
    htr_new.2.2.2.2.1
  have hproto_c' : c'.proto = c.proto ++ [.received x] := by
    show proj (entries (c.carried ++ (c.own ++ [.entry (.received x m)]))) = _
    rw [← List.append_assoc, entries_append_local, proj_append_local]
    simp [entries, proj, Entry.event?]; rfl
  have hproto_new : cNew.proto = [.received y] := by
    change proj (entries (reopenCarried c.log y m ++ [])) = _
    rw [List.append_nil, reopenCarried_proj]
  have hpair_reop_tail : IncReopens cfgOf secret tolPpm [c', cNew] := by
    simp only [IncReopens, and_true]
    intro _ net hnet_a
    have hnet_eq : net = net_c := by
      have h0 : network c.pair = some net := hnet_a
      rw [hnet_c] at h0; exact Option.some.inj h0.symm
    subst net
    refine ⟨hvu_c', hvu_new,
      ⟨x, y, [], by rw [hproto_c']; simp, hx_reop, by rw [hproto_new], hyt, hyb, hyarr⟩,
      ?_, ?_, ?_⟩
    · intro iss hiss
      change (sndState cNew.agreed cNew.proto).iss = some iss at hiss
      rw [hproto_new, sndState_singleton_received_iss] at hiss
      cases hiss
    · rintro (⟨z, hzlast, hzact⟩ | ⟨t0, ht0⟩)
      · rw [hproto_new] at hzlast; simp at hzlast; subst hzlast
        rw [hy_proc] at hzact; cases hzact
      · rw [hproto_new] at ht0; simp at ht0
    · intro x0 hx0
      rw [hproto_c'] at hx0
      simp at hx0
      subst hx0
      exact htsNew
  have hpre_time_le : ∀ b ∈ pre, ∀ last, b.proto.getLast? = some last → last.time ≤ x.t := by
    intro b hb last hlast
    have hb_mem : b ∈ cs nm := by rw [hcs]; exact List.mem_append_left _ hb
    have hmem_p : last ∈ b.proto := List.mem_of_getLast? hlast
    obtain ⟨en0, hen0, hpr⟩ := List.mem_filterMap.mp hmem_p
    have hle := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR ht hnm b hb_mem en0 hen0
    cases en0 with
    | sent s _ => simp [Entry.event?] at hpr; subst hpr; exact hle
    | received r _ => simp [Entry.event?] at hpr; subst hpr; exact hle
    | wire w => simp [Entry.event?] at hpr; subst hpr; exact hle
    | user t0 uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; exact hle
    | _ => simp [Entry.event?] at hpr
  suffices ∀ (before : Option (Conn TcpLayerTopInv.Msg)) (xs : List (Inc TcpLayerTopInv.Msg)),
      (∀ b ∈ xs, b ∈ pre) →
      Linked before ((xs ++ [c]).map Inc.toConn) →
      PairsLinked (xs ++ [c]) →
      IncReopens cfgOf secret tolPpm (xs ++ [c]) →
      IncReopens cfgOf secret tolPpm (xs ++ [c', cNew]) by
    exact this none pre (fun _ h => h) hlink hpairs hreop
  intro before xs
  induction xs generalizing before with
  | nil => intro _ _ _ _; exact hpair_reop_tail
  | cons a rest ih =>
    intro hsub hlk hpl hrp
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IncReopens] at hrp ⊢
      refine ⟨fun hreop_st net hnet_a => ?_, hpair_reop_tail⟩
      have hpair_eq : c.pair = a.pair := by
        simp only [List.cons_append, List.nil_append, PairsLinked] at hpl
        rcases hpl.1 with h | ⟨h, _⟩
        · exact h
        · rw [show c.start = .reopened from hreop_st] at h; rcases h with h | h <;> cases h
      have hnet_eq : net = net_c := by
        rw [← hpair_eq, hnet_c] at hnet_a; exact Option.some.inj hnet_a.symm
      subst net
      have hres_empty : resumedOwn ([cNew].map Inc.toConn) = [] := by
        simp [resumedOwn, cNew]
      rw [hres_empty]
      obtain ⟨h1, _, ⟨x0, y0, tail0, hx0last, hx0reop, hopen0, hy0t, hy0b, hy0arr⟩, h4, _, hTie⟩ :=
        hrp.1 hreop_st net_c hnet_a
      refine ⟨h1, hvu_c', ⟨x0, y0, tail0 ++ [.received x], hx0last, hx0reop, ?_, hy0t, hy0b, hy0arr⟩,
        ?_, ?_, hTie⟩
      · rw [hproto_c', hopen0, List.cons_append]
      · intro iss hiss'
        change (sndState c.agreed c'.proto).iss = some iss at hiss'
        rw [hproto_c', sndState_snoc_received_iss] at hiss'
        exact h4 iss hiss'
      · rintro (⟨z, hzlast, hzact⟩ | ⟨t0, ht0⟩)
        · rw [hproto_c'] at hzlast; simp at hzlast; subst hzlast
          rw [hx_reop] at hzact; cases hzact
        · rw [hproto_c'] at ht0; simp at ht0
    | cons d ds =>
      cases ds with
      | nil =>
        simp only [List.cons_append, List.nil_append, IncReopens] at hrp ⊢
        refine ⟨fun hd_reop net hnet_a => ?_, ih (some a.toConn)
          (fun b hb => hsub b (List.mem_cons_of_mem _ hb))
          (by simpa [Linked] using hlk.2) (by simpa [PairsLinked] using hpl.2) hrp.2⟩
        have hro0 := hrp.1 hd_reop net hnet_a
        cases hcr : c.start with
        | resumed r0 =>
          have hcr_is : c.start.isResumed = true := by simp [hcr, Start.isResumed]
          have hcr'_is : c'.start.isResumed = true := hcr_is
          simp only [List.map_cons, List.map_nil, resumedOwn, hcr'_is, ↓reduceIte]
          simp only [List.map_cons, List.map_nil, resumedOwn, hcr_is, ↓reduceIte] at hro0
          obtain ⟨h1, h2, h3, h4, h5, hTie⟩ := hro0
          refine ⟨h1, h2, h3, h4, ?_, hTie⟩
          intro htl
          obtain ⟨_, htim0⟩ := h5 htl
          have hfol_dc : Follows (some a.toConn) d.toConn c.toConn := by
            simp only [List.cons_append, List.nil_append, List.map_cons, Linked] at hlk
            exact hlk.2.1
          have hfol_ad : Follows before a.toConn d.toConn := by
            simp only [List.cons_append, List.nil_append, List.map_cons, Linked] at hlk
            exact hlk.1
          obtain ⟨_, _, hcar_c⟩ := hfol_dc
          simp only [hcr] at hcar_c
          obtain ⟨bf, hbf, hc_car, hc_ag, -⟩ := hcar_c
          cases hbf
          obtain ⟨_, _, hcar_d⟩ := hfol_ad
          simp only [hd_reop] at hcar_d
          obtain ⟨x0, _, m0, halast, -⟩ := hcar_d
          have hpair_cd : c.pair = d.pair := by
            simp only [List.cons_append, List.nil_append, PairsLinked] at hpl
            rcases hpl.2.1 with h | ⟨h, _⟩
            · exact h
            · rw [hcr] at h; rcases h with h | h <;> cases h
          have hpair_da : d.pair = a.pair := by
            simp only [List.cons_append, List.nil_append, PairsLinked] at hpl
            rcases hpl.1 with h | ⟨h, _⟩
            · exact h
            · rw [hd_reop] at h; rcases h with h | h <;> cases h
          have hnet_eq : net = net_c := by
            rw [← hpair_da, ← hpair_cd, hnet_c] at hnet_a; exact Option.some.inj hnet_a.symm
          subst net
          have hproto_eq : a.proto.dropLast ++ proj (entries c'.own) = c'.proto := by
            rw [← proj_entries_dropLast_reopen_local a x0 m0 halast]
            show proj (entries a.log.dropLast) ++ proj (entries c'.own) =
              proj (entries (c'.carried ++ c'.own))
            rw [show c'.carried = c.carried from rfl, hc_car, entries_append_local, proj_append_local, resumeCarried_proj]
          refine ⟨?_, ?_⟩
          · rw [hproto_eq, ← hc_ag]; exact hvu_c'
          · intro last hlast ev hev
            rw [show c'.own = c.own ++ [.entry (.received x m)] from rfl,
              entries_append_local, proj_append_local, List.mem_append] at hev
            rcases hev with h_old | h_new
            · exact htim0 last hlast ev h_old
            · simp [entries, proj, Entry.event?] at h_new
              subst h_new
              exact hpre_time_le d (hsub d (by simp)) last hlast
        | fresh | listen | reopened =>
          have hcr_is : c.start.isResumed = false := by simp [hcr, Start.isResumed]
          have hcr'_is : c'.start.isResumed = false := hcr_is
          simpa [resumedOwn, hcr_is, hcr'_is] using hro0
      | cons e0 es =>
        simp only [List.cons_append, IncReopens] at hrp ⊢
        refine ⟨?_, ih (some a.toConn)
          (fun b hb => hsub b (List.mem_cons_of_mem _ hb))
          (by simpa [Linked] using hlk.2) (by simpa [PairsLinked] using hpl.2) hrp.2⟩
        intro hd_reop net hnet_a
        have hro0 := hrp.1 hd_reop net hnet_a
        simpa [resumedOwn] using hro0

private theorem listens_reopenCarried {M : Type} (l : List (Ev M)) (y : Rx) (m : RecvMore) :
    listens (reopenCarried l y m) = false := by
  let openCall : UserCall → Option Bool := fun c => match c with
    | .openPassive _ => some true
    | .openActive .. => some false
    | _ => none
  have hsetting : lastCall (entries (settingsCarried l)) openCall = none := by
    induction l with
    | nil => rfl
    | cons e rest ih =>
      by_cases kept : e.setting = true
      · rw [show settingsCarried (e :: rest) = [e] ++ settingsCarried rest from
          List.filter_cons_of_pos kept, entries_append_local, lastCall_append, ih]
        cases e with
        | entry en =>
          cases en with
          | user t c => cases c <;> first | rfl | cases kept
          | _ => cases kept
        | _ => cases kept
      · rw [show settingsCarried (e :: rest) = settingsCarried rest from
          List.filter_cons_of_neg kept, ih]
  change (lastCall (entries (reopenCarried l y m)) openCall == some true) = false
  rw [reopenCarried, entries_append_local, lastCall_append, hsetting]
  rfl

/-- **RFC 6191 §2 `TIME-WAIT` reopen step for `HostReads`.** Appends the incoming
`<SYN>` event `xTag` (`xTag.ev = .entry (.received x m)`, `x.d.action = .reopen`)
to `c`, ending `c` with `nextStart = .reopened`, and opens the fresh reopened
incarnation `cNew` (`start = .reopened`, carried settings and the accepted SYN,
`own = []`, `y.d.action = .process`). -/
theorem hostReads_snoc_reopen {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv TcpLayerTopInv.Msg)} {cs : Nat → List (Inc TcpLayerTopInv.Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc TcpLayerTopInv.Msg)} {c : Inc TcpLayerTopInv.Msg} (hcs : cs nm = pre ++ [c])
    {x y : Rx} {m : RecvMore} {aNew : Agreed}
    (xTag : Tagged TcpLayerTopInv.Msg)
    (hxEv : xTag.ev = .entry (.received x m))
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ x.t)
    (hpair : TagOk c.pair xTag)
    (hevok : EvOk cs L (HostEv.conn nm xTag))
    (hx_reop : x.d.action = .reopen)
    (hy_proc : y.d.action = .process)
    (hyt : y.t = x.t) (hyb : y.bytes = x.bytes) (hyarr : y.arrival = x.arrival)
    (hc_tcb : c.pair ∈ (stateOf (pre ++ [c])
      (TcpLayerTopRecoverable.total pre + c.own.length) (awaitsAt nm L)).tcbs)
    (hok_c' : (TcpLayerTopRecoverable.extendLast c (.entry (.received x m))).Ok cfgOf secret tolPpm cfg)
    (hok_new : Inc.Ok cfgOf secret tolPpm cfg
      ({
        pair := c.pair,
        start := .reopened,
        agreed := aNew,
        carried := reopenCarried c.log y m,
        own := [] } : Inc TcpLayerTopInv.Msg))
    (htsNew : aNew.tsOk = (x.d.timestampOffer && !x.seg.tsValues.isEmpty)) :
    let cNew : Inc TcpLayerTopInv.Msg :=
      { pair := c.pair, start := .reopened, agreed := aNew,
        carried := reopenCarried c.log y m, own := [] }
    HostReads cfgOf secret tolPpm cfg (L ++ [HostEv.conn nm xTag])
      (csReopen cs nm pre c (.entry (.received x m)) cNew) := by
  intro cNew
  set c' := TcpLayerTopRecoverable.extendLast c (.entry (.received x m)) with hc'
  set cs' := csReopen cs nm pre c (.entry (.received x m)) cNew with hcs'
  have hre : IncReopens cfgOf secret tolPpm (pre ++ [c', cNew]) :=
    incReopens_snoc_reopen hR hnm hcs ht hx_reop hy_proc hyt hyb hyarr hok_c' hok_new htsNew
  obtain ⟨hrec, hrules⟩ := hR
  have hcs'nm : cs' nm = pre ++ [c', cNew] := by
    rw [hcs']; unfold csReopen; simp only [↓reduceIte, hc']
  have hcs'ne : ∀ n, n ≠ nm → cs' n = cs n := fun n h => by simp [cs', csReopen, h]
  have hnames : names (L ++ [HostEv.conn nm xTag]) = names L ++ [nm] := by
    rw [TcpLayerTopRecoverable.names_append]; rfl
  have hsub : ∀ n, subLog n (L ++ [HostEv.conn nm xTag]) =
      subLog n L ++ (if nm = n then [xTag] else []) := fun n => by
    rw [TcpLayerTopRecoverable.subLog_append, TcpLayerTopRecoverable.subLog_conn]
  have hnopen : xTag.ev.isOpen = false := by rw [hxEv]; rfl
  have hcall : xTag.ev.openCall = none := by rw [hxEv]; rfl
  have hxt : xTag.ev.time = some x.t := by rw [hxEv]; rfl
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9⟩ := hrec nm hnm
  rw [hcs] at hR1 hR2 hR3 hR4 hR5 hR6 hR8 hR9
  have hlen : (subLog nm L).length = TcpLayerTopRecoverable.total pre + c.own.length := by
    have := congrArg List.length hR6
    simp only [List.length_map] at this
    rw [this]; simp [TcpLayerTopRecoverable.total]
  have hrecAt : ∀ i n, recordAt cs' (L.take i) n = recordAt cs (L.take i) n := by
    intro i n
    unfold recordAt
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply TcpLayerTopRecoverable.stateOf_congr
      apply current_key_reopen
      have := TcpLayerTopRecoverable.subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have hcurr : ∀ i n, (current (cs' n) (subLog n (L.take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n (L.take i)).length).map TcpLayerTopRecoverable.key := by
    intro i n
    by_cases hn : n = nm
    · subst hn
      rw [hcs'nm, hcs]
      apply current_key_reopen
      have := TcpLayerTopRecoverable.subLog_take_length_le n L i
      omega
    · rw [hcs'ne n hn]
  have htsAt : ∀ i n, tsForNewAt cs' (L.take i) n = tsForNewAt cs (L.take i) n := by
    intro i n
    have read (cs₀ : Nat → List (Inc TcpLayerTopInv.Msg)) :
        tsForNewAt cs₀ (L.take i) n =
          (((current (cs₀ n) (subLog n (L.take i)).length).map TcpLayerTopRecoverable.key).map
            (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
      unfold tsForNewAt
      generalize current (cs₀ n) (subLog n (L.take i)).length = cur
      cases cur <;> rfl
    rw [read cs', read cs, hcurr i n]
  have htakeL : ∀ i, i ≤ L.length → (L ++ [HostEv.conn nm xTag]).take i = L.take i :=
    fun i hi => List.take_append_of_le_length hi
  have hgetL : ∀ i, i < L.length → (L ++ [HostEv.conn nm xTag])[i]? = L[i]? :=
    fun i hi => List.getElem?_append_left hi
  have hgetNew : ∀ i e, (L ++ [HostEv.conn nm xTag])[i]? = some e → ¬ i < L.length →
      i = L.length ∧ e = HostEv.conn nm xTag := by
    intro i e he hi
    rw [List.getElem?_append_right (by omega)] at he
    have : i - L.length < 1 := by
      have := (List.getElem?_eq_some_iff.1 he).1; simpa using this
    have hi' : i = L.length := by omega
    subst hi'; simp at he; exact ⟨rfl, he.symm⟩
  have hproto_c' : c'.proto = c.proto ++ [.received x] := by
    show proj (entries (c.carried ++ (c.own ++ [.entry (.received x m)]))) = _
    rw [← List.append_assoc, entries_append_local, proj_append_local]
    simp [entries, proj, Entry.event?]; rfl
  have hproto_new : cNew.proto = [.received y] := by
    change proj (entries (reopenCarried c.log y m ++ [])) = _
    rw [List.append_nil, reopenCarried_proj]
  have hend_c' : ended c'.proto = true := by
    rw [hproto_c']; unfold ended
    rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
    simp [hx_reop]
  have hend_new : ended cNew.proto = false := by
    rw [hproto_new]; unfold ended
    simp [withPrefix, withPrefixAux, hy_proc]
  refine ⟨?_, ?_⟩
  · -- `RecReads` for every record
    intro n hn
    rw [hnames, List.mem_append] at hn
    by_cases hnn : n = nm
    · rw [hnn, hsub, hcs'nm]
      simp only [↓reduceIte]
      refine ⟨?_, ?_, ?_, hre, ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨c0, rest, heq, hst, hca⟩ := hR1
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨c', [cNew], rfl, hst, hca⟩
        | cons a pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨a, pre' ++ [c', cNew], rfl, hst, hca⟩
      · rw [List.map_append] at hR2 ⊢
        simp only [List.map_cons, List.map_nil] at hR2 ⊢
        refine linked_append_reopen c.toConn c'.toConn cNew.toConn rfl rfl rfl (fun _ => ?_) none _ hR2
        refine ⟨hend_c', ?_, x, y, m, ?_, ?_⟩
        · unfold nextStart
          rw [show c'.toConn.proto = c'.proto from rfl, hproto_c']; simp [hx_reop, cNew]
        · show (c.carried ++ (c.own ++ [Ev.entry (.received x m)])).getLast? = _
          rw [← List.append_assoc]; simp
        · have oldLog : c'.log = c.log ++ [.entry (.received x m)] := by
            change c.carried ++ (c.own ++ [.entry (.received x m)]) =
              (c.carried ++ c.own) ++ [.entry (.received x m)]
            rw [List.append_assoc]
          refine ⟨hy_proc, ?_⟩
          change reopenCarried c.log y m = reopenCarried c'.log y m
          rw [oldLog]
          simp [reopenCarried, settingsCarried, Ev.setting, Entry.setting]
      · exact pairsLinked_append_reopen c c' cNew rfl rfl (by simp [c', TcpLayerTopRecoverable.extendLast]) rfl pre hR3
      · intro d hd hdend
        have hdl : d = cNew := by
          rw [show pre ++ [c', cNew] = (pre ++ [c']) ++ [cNew] by simp] at hd
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hd
          exact (Option.some.inj hd).symm
        subst hdl
        rw [hend_new] at hdend; cases hdend
      · rw [List.map_append, hR6, List.map_append, List.map_append, List.flatten_append,
          List.flatten_append]
        simp [c', cNew, TcpLayerTopRecoverable.extendLast, hxEv]
      · rw [List.map_append, List.pairwise_append]
        refine ⟨hR7, by simp, ?_⟩
        intro a ha b hb ta tb hta htb
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        obtain ⟨y0, hy0, rfl⟩ := List.mem_map.1 ha
        have hyL := TcpLayerTopRecoverable.mem_subLog hy0
        have htb' : tb = x.t := by rw [hxt] at htb; exact (Option.some.inj htb).symm
        subst htb'
        exact ht _ hyL ta hta
      · intro k y0 hk
        by_cases hkl : k < (subLog nm L).length
        · rw [List.getElem?_append_left hkl] at hk
          obtain ⟨d, hd, htag⟩ := hR8 k y0 hk
          have hmap := incAt_pair_reopen pre c cNew (.entry (.received x m)) k (by omega)
          rw [hd] at hmap
          rcases hd' : incAt (pre ++ [c', cNew]) k with _ | d'
          · rw [hd'] at hmap; cases hmap
          · rw [hd'] at hmap
            simp only [Option.map_some, Option.some.injEq] at hmap
            exact ⟨d', rfl, by rw [hmap]; exact htag⟩
        · rw [List.getElem?_append_right (by omega)] at hk
          have hk1 : k - (subLog nm L).length < 1 := by
            have := (List.getElem?_eq_some_iff.1 hk).1; simpa using this
          have hkk : k = (subLog nm L).length := by omega
          subst hkk; simp at hk; subst hk
          refine ⟨c', ?_, hpair⟩
          rw [hlen]
          exact incAt_new_reopen pre c cNew (.entry (.received x m))
      · intro d hd
        rw [List.mem_append] at hd
        rcases hd with hd | hd
        · exact hR9 d (List.mem_append_left _ hd)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl
          · exact hok_c'
          · exact hok_new
    · have hnL : n ∈ names L := by
        rcases hn with hn | hn
        · exact hn
        · simp at hn; exact absurd hn hnn
      rw [hsub, hcs'ne n hnn]
      have hne : ¬ nm = n := fun h => hnn h.symm
      simp only [hne, ↓reduceIte, List.append_nil]
      exact hrec n hnL
  · -- `HostRules`
    obtain ⟨hev, hopen, huniq, hact, hlistUniq, htoListen, htime⟩ := hrules
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i e he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega), TcpLayerTopRecoverable.evOk_congr (hrecAt i) (htsAt i) (hcurr i) e]
        exact hev i e he
      · obtain ⟨rfl, rfl⟩ := hgetNew i e he hi
        rw [htakeL L.length (Nat.le_refl _), List.take_length]
        have hrecL : ∀ n, recordAt cs' L n = recordAt cs L n := fun n => by
          simpa using hrecAt L.length n
        have htsL : ∀ n, tsForNewAt cs' L n = tsForNewAt cs L n := fun n => by
          simpa using htsAt L.length n
        have hcL : ∀ n, (current (cs' n) (subLog n L).length).map TcpLayerTopRecoverable.key =
            (current (cs n) (subLog n L).length).map TcpLayerTopRecoverable.key := fun n => by
          simpa using hcurr L.length n
        rw [TcpLayerTopRecoverable.evOk_congr hrecL htsL hcL]
        exact hevok
    · -- MUST-41
      intro i n y0 he hop j hj y'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [hgetL j (by omega)]
        exact hopen.1 i n y0 he hop j hj y'
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        obtain ⟨t0, la, hla⟩ := hop
        rw [hla] at hcall; simp [Ev.openCall] at hcall
    · -- MUST-42
      intro i t0 l la he
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega)]
        obtain ⟨n, hn, d, evs, hcur, hrest⟩ := hopen.2 i t0 l la he
        have hk := hcurr i n
        rw [hcur] at hk
        rcases hd' : current (cs' n) (subLog n (L.take i)).length with _ | ⟨d', evs'⟩
        · rw [hd'] at hk; cases hk
        · rw [hd'] at hk
          simp only [Option.map_some, TcpLayerTopRecoverable.key, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨ha, hp, hl⟩ := hk
          subst hl
          refine ⟨n, hn, d', evs', hd', ?_⟩
          rw [ha, hp]; exact hrest
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        cases he'
    · -- distinct records hold distinct TCBs
      intro i n₁ n₂ p hne hp₁
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi] at hp₁ ⊢
        rw [hrecAt] at hp₁ ⊢
        exact huniq i n₁ n₂ p hne hp₁
      · have htk : (L ++ [HostEv.conn nm xTag]).take i = L ++ [HostEv.conn nm xTag] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at hp₁ ⊢
        have hsub_nm : (recordAt cs' (L ++ [HostEv.conn nm xTag]) nm).tcbs ⊆ (recordAt cs L nm).tcbs := by
          intro q hq
          unfold recordAt at hq ⊢
          rw [hcs'nm, hsub, TcpLayerTopRecoverable.awaitsAt_snoc nm nm xTag L hnopen] at hq
          rw [hcs]
          simp only [↓reduceIte, List.length_append, List.length_singleton] at hq
          rw [hlen] at hq ⊢
          unfold stateOf at hq
          rw [current_after_reopen] at hq
          dsimp only at hq
          have hq_eq : q = c.pair := by
            by_cases h1 : ended (proj (entries cNew.carried)) = true
            · simp [h1] at hq
            · by_cases h2 : (phase cNew.agreed (proj (entries cNew.carried)) == Phase.start) = true
              · simp only [h1, h2, ↓reduceIte] at hq
                cases haw : awaitsAt nm L with
                | none =>
                  simp only [haw] at hq
                  split_ifs at hq <;> (simp [cNew] at hq; try exact hq)
                | some w =>
                  simp only [haw] at hq
                  split_ifs at hq <;> (simp [cNew] at hq; try exact hq)
              · simp only [h1, h2, ↓reduceIte] at hq
                change q ∈ [cNew.pair] at hq
                rw [List.mem_singleton] at hq; exact hq
          subst hq_eq; exact hc_tcb
        have hsame : ∀ n, n ≠ nm →
            recordAt cs' (L ++ [HostEv.conn nm xTag]) n = recordAt cs L n := by
          intro n hn
          unfold recordAt
          rw [hcs'ne n hn, hsub, TcpLayerTopRecoverable.awaitsAt_snoc n nm xTag L hnopen]
          have hne' : ¬ nm = n := fun h => hn h.symm
          simp [hne']
        have hold : ∀ n, ∀ q, q ∈ (recordAt cs' (L ++ [HostEv.conn nm xTag]) n).tcbs →
            q ∈ (recordAt cs L n).tcbs := by
          intro n q hq
          by_cases hn : n = nm
          · rw [hn] at hq ⊢; exact hsub_nm hq
          · rw [hsame n hn] at hq; exact hq
        have hu := huniq L.length n₁ n₂ p hne
        rw [List.take_length] at hu
        intro hp₂
        exact hu (hold n₁ p hp₁) (hold n₂ p hp₂)
    · -- active OPEN collision
      intro i n y0 t0 l b r p he hy0 hp nm' hnm'
      by_cases hi : i < L.length
      · rw [hgetL i hi] at he
        rw [htakeL i (by omega), hrecAt]
        refine hact i n y0 t0 l b r p he hy0 ?_ nm' hnm'
        rcases hp with h | ⟨d, hd, hdp⟩
        · exact Or.inl h
        · right
          have hpair_d : (incAt (cs n) (subLog n (L.take i)).length).map Inc.pair = some p := by
            by_cases hnn : n = nm
            · subst hnn
              rw [hcs'nm, htakeL i (by omega)] at hd
              have hlt_sub : (subLog n (L.take i)).length < TcpLayerTopRecoverable.total pre + c.own.length := by
                have hsplit : L = L.take i ++ HostEv.conn n y0 :: L.drop (i + 1) := by
                  have h1 := (List.take_append_drop i L).symm
                  have hget : L[i] = HostEv.conn n y0 :=
                    Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans he)
                  have h2 : L.drop i = HostEv.conn n y0 :: L.drop (i + 1) := by
                    rw [← hget]; exact List.drop_eq_getElem_cons hi
                  rw [← h2]; exact h1
                have hsub_len : (subLog n L).length =
                    (subLog n (L.take i)).length + 1 + (subLog n (L.drop (i + 1))).length := by
                  conv_lhs => rw [hsplit]
                  rw [TcpLayerTopRecoverable.subLog_append]
                  simp [subLog]; omega
                omega
              have hmap := incAt_pair_reopen pre c cNew (.entry (.received x m))
                (subLog n (L.take i)).length hlt_sub
              rw [hd, Option.map_some, hdp] at hmap
              rw [hcs]; exact hmap.symm
            · rw [hcs'ne n hnn, htakeL i (by omega)] at hd
              rw [hd, Option.map_some, hdp]
          rcases h0 : incAt (cs n) (subLog n (L.take i)).length with _ | d0
          · rw [h0] at hpair_d; cases hpair_d
          · rw [h0] at hpair_d; exact ⟨d0, rfl, Option.some.inj hpair_d⟩
      · obtain ⟨-, he'⟩ := hgetNew i _ he hi
        simp only [HostEv.conn.injEq] at he'
        obtain ⟨-, rfl⟩ := he'
        rw [hxEv] at hy0; cases hy0
    · -- listener uniqueness: the reopened record listens on nothing
      intro i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      by_cases hi : i ≤ L.length
      · rw [htakeL i hi, hrecAt i n₁] at haw₁
        rw [htakeL i hi, hrecAt i n₂] at haw₂
        exact hlistUniq i n₁ n₂ aw₁ aw₂ hne haw₁ haw₂
      · have htk : (L ++ [HostEv.conn nm xTag]).take i = L ++ [HostEv.conn nm xTag] :=
          List.take_of_length_le (by simp; omega)
        rw [htk] at haw₁ haw₂
        have hli : listens cNew.carried = false := listens_reopenCarried c.log y m
        have hlist_nm : (recordAt cs' (L ++ [HostEv.conn nm xTag]) nm).listening = [] := by
          unfold recordAt
          rw [hcs'nm, hsub, TcpLayerTopRecoverable.awaitsAt_snoc nm nm xTag L hnopen]
          simp only [↓reduceIte, List.length_append, List.length_singleton]
          rw [hlen]
          unfold stateOf
          rw [current_after_reopen]
          dsimp only
          simp only [hli, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> rfl
        have hold : ∀ n aw, aw ∈ (recordAt cs' (L ++ [HostEv.conn nm xTag]) n).listening →
            aw ∈ (recordAt cs L n).listening := by
          intro n aw haw
          by_cases hn : n = nm
          · rw [hn, hlist_nm] at haw; cases haw
          · have hsame : recordAt cs' (L ++ [HostEv.conn nm xTag]) n = recordAt cs L n := by
              unfold recordAt
              rw [hcs'ne n hn, hsub, TcpLayerTopRecoverable.awaitsAt_snoc n nm xTag L hnopen]
              have hne' : ¬ nm = n := fun h => hn h.symm
              simp [hne']
            rw [hsame] at haw; exact haw
        have hu := hlistUniq L.length n₁ n₂ aw₁ aw₂ hne
        rw [List.take_length] at hu
        exact hu (hold n₁ aw₁ haw₁) (hold n₂ aw₂ haw₂)
    · -- `ToListenOk`: the ended log `c'` reopens (`nextStart = .reopened`), the
      -- reopened log has not ended, and every earlier choice reads the same
      -- prefix of the host's events
      intro n hn idx d hget hend hns
      have hnL : n ∈ names L := by
        rw [hnames, List.mem_append, List.mem_singleton] at hn
        rcases hn with h | rfl
        · exact h
        · exact hnm
      have hrec_n := hrec n hnL
      have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n L).length →
          ((∃ aw, awaitsAt n (hostPrefixAt n (L ++ [HostEv.conn nm xTag]) k) = some aw ∧
            otherListenerAt cs' (hostPrefixAt n (L ++ [HostEv.conn nm xTag]) k) n aw) ↔
          (∃ aw, awaitsAt n (hostPrefixAt n L k) = some aw ∧
            otherListenerAt cs (hostPrefixAt n L k) n aw)) := by
        intro k hk1 hkle
        rw [hostPrefixAt_append_left n L [HostEv.conn nm xTag] k hk1 hkle]
        obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n L k
        rw [htk]
        constructor
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrecAt m nm'], hov⟩
        · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
          exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrecAt m nm'], hov⟩
      by_cases heqn : n = nm
      · subst heqn
        rw [hcs'nm] at hget ⊢
        by_cases hidx : idx < pre.length
        · have hget_old : (cs n)[idx]? = some d := by
            rw [hcs, List.getElem?_append_left hidx]
            rwa [List.getElem?_append_left hidx] at hget
          have htake_eq : (pre ++ [c', cNew]).take (idx + 1) = (cs n).take (idx + 1) := by
            rw [hcs, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
          have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
            foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
          have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤
              (subLog n L).length := by
            rw [foldl_own_length_eq, Nat.zero_add, hlen, hcs, List.take_append_of_le_length (by omega)]
            have : ((pre.take (idx + 1)).map fun y => y.own).flatten.length ≤
                (pre.map fun y => y.own).flatten.length := by
              conv_rhs => rw [← List.take_append_drop (idx + 1) pre]
              simp only [List.map_append, List.flatten_append, List.length_append]
              omega
            have htot : (pre.map fun y => y.own).flatten.length = TcpLayerTopRecoverable.total pre := by
              simp [TcpLayerTopRecoverable.total]
            omega
          have h0 := htoListen n hnL idx d hget_old hend hns
          have hbe := hblocked_eq _ hk1 hkle
          rw [htake_eq]
          by_cases hnext_lt : idx + 1 < pre.length
          · have h1 : (pre ++ [c', cNew])[idx + 1]? = (cs n)[idx + 1]? := by
              rw [hcs, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
            rw [h1]
            cases h2 : (cs n)[idx + 1]? with
            | none => rw [h2] at h0; exact hbe.mpr h0
            | some e0 => rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
          · have hidx_eq : idx + 1 = pre.length := by omega
            have h1 : (pre ++ [c', cNew])[idx + 1]? = some c' := by
              rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            have h2 : (cs n)[idx + 1]? = some c := by
              rw [hcs, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
            rw [h1]; rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_append, List.length_cons, List.length_nil] at hlt
          by_cases hidx' : idx = pre.length
          · subst hidx'
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            have hre : nextStart c'.toConn = .reopened := by
              unfold nextStart
              rw [show c'.toConn.proto = c'.proto from rfl, hproto_c']; simp [hx_reop]
            rw [hre] at hns; cases hns
          · have hidx_eq : idx = pre.length + 1 := by omega
            subst hidx_eq
            rw [List.getElem?_append_right (by omega)] at hget
            simp only [Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hget
            subst hget
            rw [hend_new] at hend; cases hend
      · rw [hcs'ne n heqn] at hget ⊢
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc y => acc + y.own.length) 0 ≤
            (subLog n L).length := by
          rw [foldl_own_length_eq, Nat.zero_add]
          have hm := congrArg List.length hrec_n.2.2.2.2.2.1
          simp only [List.length_map] at hm
          rw [hm]
          conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
          simp only [List.map_append, List.flatten_append, List.length_append]
          omega
        have h0 := htoListen n hnL idx d hget hend hns
        have hbe := hblocked_eq _ hk1 hkle
        cases h2 : (cs n)[idx + 1]? with
        | none => rw [h2] at h0; exact hbe.mpr h0
        | some e0 => rw [h2] at h0; exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
    · -- non-decreasing host timestamps
      rw [List.pairwise_append]
      refine ⟨htime, by simp, ?_⟩
      intro a ha b hb ta tb hta htb
      simp only [List.mem_singleton] at hb; subst hb
      have htb' : tb = x.t := by
        simp only [HostEv.time, hxt, Option.some.injEq] at htb; exact htb.symm
      subst htb'
      exact ht a ha ta hta

end ReopenHost

#print axioms TcpLayerTopCloseArriveRfc.hostReads_snoc_reopen

end TcpLayerTopCloseArriveRfc
