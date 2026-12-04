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
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveRfc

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

theorem withPrefixAux_snoc (acc xs : List Event) (e : Event) :
    withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons u v ih =>
    simp only [List.cons_append, withPrefixAux]
    rw [ih (acc ++ [u])]
    simp [List.append_assoc]

/-! ## `ourFinSeq`, `activeClose`, `peerFinSeq`, and `twAnchor` across `.received r` -/

theorem ourFinSeq_snoc_received (p : List Event) (r : Rx) :
    ourFinSeq (p ++ [.received r]) = ourFinSeq p := by
  unfold ourFinSeq txs
  rw [List.filterMap_append]
  simp [Event.tx?]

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

section ReopenHost

variable {Message : Type}

/-! ## `HostReads` & `IncReopens` across a `TIME-WAIT` RFC 6191 §2 reopen -/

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

theorem linked_append_reopen (c c' cNew : Conn Message)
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

theorem pairsLinked_append_reopen (c c' cNew : Inc Message)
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

theorem entries_append_local {M : Type} (xs ys : List (Ev M)) :
    entries (xs ++ ys) = entries xs ++ entries ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => cases x <;> simp [entries, ih]

theorem proj_append_local {M : Type} (xs ys : List (Entry M)) :
    proj (xs ++ ys) = proj xs ++ proj ys := by
  simp [proj, List.filterMap_append]

theorem proj_entries_dropLast_reopen_local {M : Type} (b : Inc M) (x : Rx) (m : RecvMore)
    (hlast : b.log.getLast? = some (.entry (.received x m))) :
    proj (entries b.log.dropLast) = b.proto.dropLast := by
  obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hlast
  have h1 : b.log.dropLast = pre := by rw [hpre]; simp
  have h2 : b.proto = proj (entries pre) ++ [.received x] := by
    show proj (entries b.log) = _
    rw [hpre, entries_append_local, proj_append_local]
    simp [entries, proj, Entry.event?]
  rw [h1, h2]; simp

theorem listens_reopenCarried {M : Type} (l : List (Ev M)) (y : Rx) (m : RecvMore) :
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

end ReopenHost
end TcpLayerTopCloseArriveRfc
