import TcpLayerTopDataArrivePrep
import TcpLayerTopDataReclaimCore
import TcpLayerTopDataRfcHostRx
import TcpLayerTopDataRfcReact
import TcpLayerTopDataRfcLossHost
import TcpProtoSpec.Progress

/-! # Phase 2 arrival RFC-to-row core (`TcpLayerTopDataArriveRfcCore`)

Provides the invariant-preserving RFC bridge for synchronized non-FIN arrivals:
* `ack_mitigation_ext`, `ack_acceptable_ext`, `ackAction_sync_ext`: extends
  `TcpLayerArrive.ackAction_sync` from `N ≤ U + 2^30` to `N ≤ U + 2^30 + 2`
  (matching `RowsInv.slot_wf`).
* Pure `TcpProtoSpec` state-invariance lemmas for non-`.process` arrivals
  (`IsNonProcessReply`: `.replyAck` or `.dropSilent`), including
  `receiveState_fin_contained`, `recvOctets_held_subset_queued`,
  `agreedOk_snoc_nonProcess`, `noPendingEndpointObligations_snoc_nonProcessReply`,
  and `validTraceUntimed_snoc_nonProcess_open`.
* `rowMatchesInc_snoc_nonProcess_open`: preserves all 28 fields of
  `RowMatchesInc` for any non-`.process` arrival on an open data row
  (PAWS/out-of-window, out-of-order RST challenge, SYN challenge, non-ACK drop,
  bad-ACK reply).
* `arrive_nonProcess_step_rel`: full `TcpTopRel` + `At` + `OnTime` step for all
  non-`.process` open-row arrivals.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataKept TcpLayerTopDataTake
open TcpLayerTopDataUserHelpers TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcHostRx TcpLayerTopDataRelOnTime TcpLayerTopDataAlign

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRfcCore

open TcpLayerAcceptable (lifted dist)
open TcpLayerArrive (ofNat32 ok_inj le32_nat lt32_nat)

/-! ## Local list/serial helpers -/

private theorem lt32_self_false (x : UInt32) : lt32 x x = false := by
  rw [lt32_nat]; simp

private theorem prefixes_snoc {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  unfold prefixes
  have h : ∀ (acc l : List α),
      prefixesAux acc (l ++ [e]) = prefixesAux acc l ++ [(acc ++ l, e)] := by
    intro acc l
    induction l generalizing acc with
    | nil => simp [prefixesAux]
    | cons a t ih =>
      simp only [List.cons_append, prefixesAux]
      rw [ih (acc ++ [a])]
      simp [List.append_assoc]
  simpa using h [] xs

private theorem lastCall_snoc_rx {Message α : Type} (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (f : UserCall → Option α) :
    lastCall (tr ++ [.received x m]) f = lastCall tr f := by
  unfold lastCall; simp

/-! ## Extended ACK check up to `1073741826` (`RowsInv.slot_wf`) -/

theorem ack_mitigation_ext (U N M w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741826) (hM : M < 1073741824) (hsum : (N - U) + M < 2147483648)
    (hw : w < 4294967296) :
    (U - M ≤ lifted U w ∧ lifted U w ≤ N) ↔
      (le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := by
  rw [le32_nat, le32_nat, UInt32.toNat_sub]
  simp only [ofNat32, decide_eq_true_eq, Nat.reducePow]
  have hMv : M % 4294967296 = M := Nat.mod_eq_of_lt (by omega)
  have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
  rw [hMv, hwv]
  unfold lifted TcpLayerAcceptable.dist
  split <;> omega

theorem ack_acceptable_ext (U N w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741826) (hw : w < 4294967296) :
    (U < lifted U w ∧ lifted U w ≤ N) ↔
      (lt32 (UInt32.ofNat U) (UInt32.ofNat w) = true ∧
        le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := by
  rw [lt32_nat, le32_nat]
  simp only [ofNat32, decide_eq_true_eq]
  have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
  rw [hwv]
  unfold lifted TcpLayerAcceptable.dist
  split <;> omega

theorem ackAction_sync_ext (U N M w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741826) (hM : M < 1073741824) (hsum : (N - U) + M < 2147483648)
    (hw : w < 4294967296) :
    ackAction true false (UInt32.ofNat U) (UInt32.ofNat N) M (UInt32.ofNat w) =
      if U - M ≤ lifted U w ∧ lifted U w ≤ N then .process else .replyAck := by
  have e := ack_mitigation_ext U N M w hU hN hN2 hM hsum hw
  unfold ackAction
  by_cases hr : U - M ≤ lifted U w ∧ lifted U w ≤ N
  · have hr' := e.mp hr
    simp only [hr, hr', and_self, not_true_eq_false, and_false, ↓reduceIte, Bool.false_eq_true]
    have : lt32 (UInt32.ofNat N) (UInt32.ofNat w) = false := by
      have h2 := hr'.2
      rw [le32_nat] at h2
      rw [lt32_nat]
      simp only [ofNat32, decide_eq_true_eq] at h2
      simp only [ofNat32, decide_eq_false_iff_not, not_and, not_lt]
      have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
      rw [hwv] at h2 ⊢
      intro h0; omega
    simp [this]
  · have hr' : ¬ (le32 (UInt32.ofNat U - UInt32.ofNat M) (UInt32.ofNat w) = true ∧
        le32 (UInt32.ofNat w) (UInt32.ofNat N) = true) := fun x => hr (e.mpr x)
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hr'⟩), ite_eq_right_of_eq_false _ _ (eq_false hr)]

/-! ## Pure `TcpProtoSpec` invariants for `receiveState` and `recvOctets` -/

theorem receiveState_fin_contained (a : Agreed) (p : List Event) :
    ∀ rs, receiveState a p = some rs →
      ∀ f, rs.fin = some f → rs.finDone = true ∨ rs.queued.contains f = true := by
  induction p using List.reverseRecOn with
  | nil =>
    intro rs hrs; simp [receiveState, withPrefix, withPrefixAux] at hrs
  | append_singleton xs e ih =>
    intro rs hrs f hf
    unfold receiveState at hrs
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
    change receiveStep a (receiveState a xs) (xs, e) = some rs at hrs
    cases e with
    | received r =>
      simp only [receiveStep, Option.map_eq_some_iff] at hrs
      obtain ⟨q, -, rfl⟩ := hrs
      simp only [Option.filter_eq_some_iff, Bool.or_eq_true] at hf
      exact hf.2
    | sent t =>
      simp only [receiveStep, Option.map_eq_some_iff] at hrs
      obtain ⟨q, hq, rfl⟩ := hrs
      rcases ih q hq f hf with hd | hcon
      · exact Or.inl hd
      · right
        simp only [List.contains_iff_mem, List.mem_filter, Bool.or_eq_true, beq_iff_eq] at hcon ⊢
        exact ⟨hcon, Or.inr hf⟩
    | closed _ _ => exact ih rs hrs f hf
    | cwndReduced _ => exact ih rs hrs f hf
    | pathMtuReduced _ _ => exact ih rs hrs f hf
    | pathMtuConfirmed _ _ => exact ih rs hrs f hf
    | pathProbeRequested _ _ _ => exact ih rs hrs f hf
    | closeRequested _ => exact ih rs hrs f hf

theorem recvOctets_held_subset_queued (a : Agreed) (p : List Event) :
    ∀ rs, receiveState a p = some rs →
      ∀ h ∈ (recvOctets a p).held, rs.queued.contains h.1 = true := by
  induction p using List.reverseRecOn with
  | nil =>
    intro rs hrs; simp [receiveState, withPrefix, withPrefixAux] at hrs
  | append_singleton xs e ih =>
    intro rs hrs h hh
    unfold recvOctets at hh
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hh
    change h ∈ (recvOctetStep a (recvOctets a xs) (xs, e)).held at hh
    cases e with
    | received r =>
      simp only [recvOctetStep, hrs] at hh
      exact (List.mem_filter.mp hh).2
    | sent t =>
      simp only [recvOctetStep, hrs] at hh
      exact (List.mem_filter.mp hh).2
    | closed _ _ =>
      have hrs' : receiveState a xs = some rs := by
        unfold receiveState at hrs
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
        exact hrs
      exact ih rs hrs' h hh
    | cwndReduced _ =>
      have hrs' : receiveState a xs = some rs := by
        unfold receiveState at hrs
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
        exact hrs
      exact ih rs hrs' h hh
    | pathMtuReduced _ _ =>
      have hrs' : receiveState a xs = some rs := by
        unfold receiveState at hrs
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
        exact hrs
      exact ih rs hrs' h hh
    | pathMtuConfirmed _ _ =>
      have hrs' : receiveState a xs = some rs := by
        unfold receiveState at hrs
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
        exact hrs
      exact ih rs hrs' h hh
    | pathProbeRequested _ _ _ =>
      have hrs' : receiveState a xs = some rs := by
        unfold receiveState at hrs
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
        exact hrs
      exact ih rs hrs' h hh
    | closeRequested _ =>
      have hrs' : receiveState a xs = some rs := by
        unfold receiveState at hrs
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
        exact hrs
      exact ih rs hrs' h hh

/-! ## Non-process arrival invariance (`IsNonProcessReply`) -/

/-- A non-ending, non-processing receive action: `.replyAck` or `.dropSilent`. -/
def IsNonProcessReply (act : RxAction) : Prop :=
  act = .replyAck ∨ act = .dropSilent

theorem isNonProcessReply_ne_process {act : RxAction} (h : IsNonProcessReply act) :
    act ≠ .process := by rcases h with rfl | rfl <;> decide

theorem rx_taken_false_of_ne_process {x : Rx} (h : x.d.action ≠ .process) :
    x.taken = false := by
  unfold Rx.taken
  have h1 : (x.d.action == .process) = false := beq_false_of_ne h
  simp [h1]

theorem sndStep_nonProcess (a : Agreed) (st : SndState) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    sndStep a st (p, .received x) = st := by
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [sndStep, h1]

theorem sndState_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    sndState a (p ++ [.received x]) = sndState a p := by
  unfold sndState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact sndStep_nonProcess a _ p x hne

theorem receiveState_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hne : x.d.action ≠ .process)
    (hrs : receiveState a p = some rs)
    (hq : x.d.queued = rs.queued) :
    receiveState a (p ++ [.received x]) = some rs := by
  unfold receiveState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change receiveStep a (receiveState a p) (p, .received x) = some rs
  rw [hrs]
  simp only [receiveStep, receiveArrival, rx_taken_false_of_ne_process hne, Bool.not_false, ↓reduceIte,
    Option.map_some, hq]
  congr 1
  cases rs with
  | mk next queued fin finDone =>
    simp only [ReceiveState.mk.injEq, true_and, and_true]
    cases fin with
    | none => rfl
    | some f =>
      have hcon := receiveState_fin_contained a p ⟨next, queued, some f, finDone⟩ hrs f rfl
      rcases hcon with hfd | hqc
      · dsimp only at hfd; simp only [Option.filter_some, hfd, Bool.true_or, ↓reduceIte]
      · dsimp only at hqc; simp only [Option.filter_some, hqc, Bool.or_true, ↓reduceIte]

theorem receiveState_snoc_nonProcess_none (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process)
    (hrs : receiveState a p = none) :
    receiveState a (p ++ [.received x]) = none := by
  unfold receiveState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change receiveStep a (receiveState a p) (p, .received x) = none
  rw [hrs]
  simp [receiveStep, receiveArrival, rx_taken_false_of_ne_process hne]

theorem peerFinSeq_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hne : x.d.action ≠ .process) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    peerFinSeq a (p ++ [.received x]) = peerFinSeq a p := by
  unfold peerFinSeq
  rw [receiveState_snoc_nonProcess a p x rs hne hrs hq, hrs]

theorem peerFinSeq_snoc_nonProcess_gen (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process)
    (hq : ∀ rs, receiveState a p = some rs → x.d.queued = rs.queued) :
    peerFinSeq a (p ++ [.received x]) = peerFinSeq a p := by
  unfold peerFinSeq
  cases hrs : receiveState a p with
  | none => rw [receiveState_snoc_nonProcess_none a p x hne hrs]
  | some rs => rw [receiveState_snoc_nonProcess a p x rs hne hrs (hq rs hrs)]

theorem tsState_isSome_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) (hs : (tsState a p).isSome = true) :
    (tsState a (p ++ [.received x])).isSome = true := by
  conv_lhs => unfold tsState
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (tsStep a (tsState a p) (p, .received x)).isSome = true
  cases hc : tsState a p with
  | none => rw [hc] at hs; cases hs
  | some tc =>
    unfold tsStep rxEffect
    have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
    by_cases hps : (peerSyn p).isNone = true
    · simp [hps, h1]
    · simp only [hps, Bool.false_eq_true, ↓reduceIte]
      by_cases ht : tsOkNow a p = true <;> simp [ht]

theorem sentAcks_snoc_rx (a : Agreed) (p : List Event) (x : Rx) :
    sentAcks a (p ++ [.received x]) =
      if (peerSyn p).isSome then (sentAcks a p).filterMap (remainingWindow x.d.rcvNxt)
      else sentAcks a p := by
  unfold sentAcks
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem bytesSent_snoc_rx (p : List Event) (x : Rx) (t : Nat) :
    bytesSent (p ++ [.received x]) t = bytesSent p t := by
  unfold bytesSent; rw [txs_snoc_received]

theorem rxs_process_ack_snoc_nonProcess (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    (rxs (p ++ [.received x])).filter (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      (rxs p).filter (fun r => r.d.action == .process && r.seg.header.flags.ack) := by
  rw [rxs_snoc_received, List.filter_append]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [h1]

theorem rxs_process_snoc_nonProcess (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    (rxs (p ++ [.received x])).filter (fun r => r.d.action == .process) =
      (rxs p).filter (fun r => r.d.action == .process) := by
  rw [rxs_snoc_received, List.filter_append]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [h1]

theorem rcvUpOffset_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    rcvUpOffset a (p ++ [.received x]) = rcvUpOffset a p := by
  unfold rcvUpOffset
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [h1]

theorem keepAlivesUnanswered_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    keepAlivesUnanswered a (p ++ [.received x]) = keepAlivesUnanswered a p := by
  unfold keepAlivesUnanswered
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [h1]

theorem lastKeepAliveTime_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    lastKeepAliveTime a (p ++ [.received x]) = lastKeepAliveTime a p := by
  unfold lastKeepAliveTime
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [h1]

theorem probesAnswered_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    probesAnswered a (p ++ [.received x]) = probesAnswered a p := by
  unfold probesAnswered
  have hzero : adoptedZero a (p ++ [.received x]) = adoptedZero a p := by
    unfold adoptedZero effectiveWindow; rw [sndState_snoc_nonProcess a p x hne]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  rw [hzero, withPrefix_snoc, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  cases hgl : ((withPrefix p).filter fun pe => match pe.2 with
      | .sent x => isEffProbe a pe.1 x.seg | _ => false).getLast? with
  | none => rfl
  | some last =>
    have hmem := List.mem_of_getLast? hgl
    have hmem_wp := (List.mem_filter.mp hmem).1
    have hlen_le : last.1.length + 1 ≤ (withPrefix p).length := by
      have hsub : ∀ acc l (pe : List Event × Event), pe ∈ withPrefixAux acc l →
          pe.1.length + 1 ≤ acc.length + l.length := by
        intro acc l
        induction l generalizing acc with
        | nil => intro pe h; simp [withPrefixAux] at h
        | cons hd tl ih =>
          intro pe h; simp only [withPrefixAux, List.mem_cons] at h
          rcases h with rfl | h
          · simp
          · have := ih (acc ++ [hd]) pe h; simp at this ⊢; omega
      have h1' := hsub [] p last hmem_wp
      have hlen_wp : (withPrefix p).length = p.length := by
        have hlen_aux : ∀ acc l, (withPrefixAux acc l).length = l.length := by
          intro acc l; induction l generalizing acc with
          | nil => rfl
          | cons hd tl ih => simp [withPrefixAux, ih]
        exact hlen_aux [] p
      rw [hlen_wp]; simpa using h1'
    dsimp only
    rw [List.drop_append_of_le_length hlen_le, List.any_append]
    simp [h1]

theorem urgentEndOffset_snoc_rx {Message : Type} (tr : List (Entry Message)) (x : Rx) (m : RecvMore) :
    urgentEndOffset (tr ++ [.received x m]) = urgentEndOffset tr := by
  unfold urgentEndOffset
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem rtoRecoveryPoint_snoc_nonProcess {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (hne : x.d.action ≠ .process) :
    rtoRecoveryPoint a (tr ++ [.received x m]) = rtoRecoveryPoint a tr := by
  conv_lhs => unfold rtoRecoveryPoint
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have han : acksNew a (proj tr) x = false := by
    unfold acksNew; rw [sndState_snoc_nonProcess a (proj tr) x hne]; exact lt32_self_false _
  change (match rtoRecoveryPoint a tr with
    | none => none
    | some rp => if (acksNew a (proj tr) x && le32 rp (sndState a (proj (tr ++ [.received x m]))).una) = true
        then none else rtoRecoveryPoint a tr) = rtoRecoveryPoint a tr
  cases h : rtoRecoveryPoint a tr <;> simp [han, h]

theorem ackedStreamOffset_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    ackedStreamOffset a (p ++ [.received x]) = ackedStreamOffset a p := by
  unfold ackedStreamOffset
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [sndStep_nonProcess a _ p x hne, lt32_self_false]

private theorem outstanding_una_true_rfc (st : SndState) (u m : Nat)
    (hiss : st.iss.isSome = true) (huna : st.una = UInt32.ofNat u) (hnxt : st.nxt = UInt32.ofNat m)
    (hlt : u < m) (hdiff : m - u ≤ 1073741826) :
    outstanding st (UInt32.ofNat u) = true := by
  unfold outstanding
  rw [hiss, Bool.true_and, ← TcpProtoSpec.SerialEquivalence.inRange32_eq, huna, hnxt]
  have hzero : (UInt32.ofNat u - UInt32.ofNat u).toNat = 0 := by
    change ((UInt32.ofNat u).toBitVec - (UInt32.ofNat u).toBitVec).toNat = 0; simp
  have hsub : (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u := by
    rw [UInt32.toNat_sub, ofNat32, ofNat32]
    have h1 : m % 4294967296 = (u + (m - u)) % 4294967296 := by congr 1; omega
    omega
  change decide ((UInt32.ofNat u - UInt32.ofNat u).toNat < (UInt32.ofNat m - UInt32.ofNat u).toNat) = true
  rw [hzero, hsub]; simp [hlt]

theorem retrans_rto_snoc_nonProcess {Message : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (x : Rx) (m : RecvMore) (hne : x.d.action ≠ .process) :
    (∀ y, outstanding (sndState a (proj tr)) y = true →
      stalledSince a (tr ++ [Entry.received x m]) y = stalledSince a tr y) ∧
    (∀ y, outstanding (sndState a (proj tr)) y = true →
      probeTransmissions a (tr ++ [Entry.received x m]) y = probeTransmissions a tr y) ∧
    (∀ y k, outstanding (sndState a (proj tr)) y = true →
      sameStall a tr y k tr.length → sameStall a (tr ++ [Entry.received x m]) y k (tr ++ [Entry.received x m]).length) ∧
    rtoAfter p a (tr ++ [Entry.received x m]) = rtoAfter p a tr ∧
    (∀ y, lastSend p a (tr ++ [Entry.received x m]) y = lastSend p a tr y) := by
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  have hsnd : sndState a (proj (tr ++ [Entry.received x m])) = sndState a (proj tr) := by
    rw [proj_snoc_received]; exact sndState_snoc_nonProcess a (proj tr) x hne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hout
    unfold stalledSince
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hsnd, hout, h1]; simp
  · intro y hout
    unfold probeTransmissions
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hsnd, hout, h1]; simp
  · intro y k hout ⟨hk, hmid, hrx⟩
    have hlen : (tr ++ [Entry.received x m]).length = tr.length + 1 := by simp
    refine ⟨by omega, fun l hl1 hl2 => ?_, fun l r m0 hl1 hl2 hl => ?_⟩
    · have htake_end : sndState a (proj ((tr ++ [Entry.received x m]).take (tr ++ [Entry.received x m]).length)) =
          sndState a (proj tr) := by
        rw [List.take_length]; exact hsnd
      rw [htake_end]
      rcases Nat.lt_or_eq_of_le (show l ≤ tr.length + 1 by omega) with hlt | heq
      · have hle : l ≤ tr.length := by omega
        rw [List.take_append_of_le_length hle]
        have := hmid l hl1 hle
        rw [List.take_length] at this; exact this
      · rw [heq, ← hlen, List.take_length, hsnd]; exact ⟨hout, rfl⟩
    · intro hack hproc
      have hlt : l < tr.length := by
        by_contra hge
        have heq : l = tr.length := by omega
        subst heq; simp at hl; obtain ⟨rfl, rfl⟩ := hl
        exact absurd hproc hne
      rw [List.getElem?_append_left hlt] at hl
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.take_append_of_le_length (by omega)]
      exact hrx l r m0 hl1 hlt hl hack hproc
  · unfold rtoAfter
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold rtoStep; dsimp only
    rw [proj_snoc_received]
    have hest : established a (proj tr ++ [Event.received x]) = established a (proj tr) := by
      unfold established
      rw [sndState_snoc_nonProcess a (proj tr) x hne]
      have hps : peerSyn (proj tr ++ [Event.received x]) = peerSyn (proj tr) := by
        unfold peerSyn; rw [rxs_snoc_received, List.find?_append]
        cases (rxs (proj tr)).find? (fun r => r.seg.isSyn && (r.d.action == .process)) <;> simp [h1]
      rw [hps]
    rw [hest]
    cases established a (proj tr) <;> simp
  · intro y
    have hest : established a (proj (tr ++ [Entry.received x m])) = established a (proj tr) := by
      rw [proj_snoc_received]
      unfold established
      rw [sndState_snoc_nonProcess a (proj tr) x hne]
      have hps : peerSyn (proj tr ++ [Event.received x]) = peerSyn (proj tr) := by
        unfold peerSyn; rw [rxs_snoc_received, List.find?_append]
        cases (rxs (proj tr)).find? (fun r => r.seg.isSyn && (r.d.action == .process)) <;> simp [h1]
      rw [hps]
    have hno : synRtoReinit p a tr (Entry.received x m) = false := by
      unfold synRtoReinit; rw [hest]; cases established a (proj tr) <;> simp
    unfold lastSend
    rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hno]
    all_goals rfl

theorem ended_snoc_nonProcessReply (p : List Event) (x : Rx) (h : IsNonProcessReply x.d.action) :
    ended (p ++ [.received x]) = ended p := by
  unfold ended
  rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
  rcases h with h | h <;> simp [h]

theorem awaitingRstClose_snoc_nonProcessReply (p : List Event) (x : Rx)
    (h : IsNonProcessReply x.d.action) :
    awaitingRstClose (p ++ [.received x]) = false := by
  unfold awaitingRstClose lastRxTx
  rw [List.filter_append]
  simp only [List.filter_cons, List.filter_nil, ↓reduceIte,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
  rcases h with h | h <;> simp [h]

theorem pendingAbort_snoc_rx (a : Agreed) (p : List Event) (x : Rx) :
    pendingAbort a (p ++ [.received x]) = false := by
  unfold pendingAbort
  simp

theorem owedReplies_snoc_dropSilent (a : Agreed) (p : List Event) (x : Rx)
    (h : x.d.action = .dropSilent) :
    owedReplies a (p ++ [.received x]) = owedReplies a p := by
  unfold owedReplies
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [TcpProtoSpec.owedStep, demandedReply, h, settleOwed_of_not_process]

theorem owedReplies_snoc_replyAck (a : Agreed) (p : List Event) (x : Rx)
    (h : x.d.action = .replyAck) :
    owedReplies a (p ++ [.received x]) = owedReplies a p ++ [.ack x.d.rcvNxt] := by
  unfold owedReplies
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [TcpProtoSpec.owedStep, demandedReply, h, settleOwed_of_not_process]

theorem no_owed_rst_snoc_nonProcessReply (a : Agreed) (p : List Event) (x : Rx)
    (h : IsNonProcessReply x.d.action)
    (hno : ∀ o, Reply.rst o ∉ owedReplies a p) :
    ∀ o, Reply.rst o ∉ owedReplies a (p ++ [.received x]) := by
  rcases h with h | h
  · rw [owedReplies_snoc_replyAck a p x h]
    intro o hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hno o h1
    · simp at h2
  · rw [owedReplies_snoc_dropSilent a p x h]
    exact hno

theorem peerSyn_snoc_nonProcess (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    peerSyn (p ++ [.received x]) = peerSyn p := by
  unfold peerSyn
  rw [rxs_snoc_received, List.find?_append]
  cases h : (rxs p).find? (fun r => r.seg.isSyn && (r.d.action == .process)) with
  | some _ => rfl
  | none =>
    have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
    simp [h1]

theorem passiveOpen_snoc_nonProcess (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    passiveOpen (p ++ [.received x]) = passiveOpen p := by
  unfold passiveOpen
  rw [peerSyn_snoc_nonProcess p x hne]

theorem peerSyns_snoc_nonProcess (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) (hnc : crossingSynAck p x = false) :
    peerSyns (p ++ [.received x]) = peerSyns p := by
  unfold peerSyns
  rw [rxs_snoc_received, withPrefix_snoc, List.find?_append, List.findSome?_append]
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp only [List.find?_cons, List.find?_nil, List.findSome?_cons, List.findSome?_nil,
    h1, hnc, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.or_none]

theorem crossingAckSeen_snoc_nonProcess (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    crossingAckSeen (p ++ [.received x]) = crossingAckSeen p :=
  TcpProtoSpec.Progress.crossingAckSeen_snoc_np p x hne

theorem crossingSyns_snoc_nonProcess (p : List Event) (x : Rx) (hne : x.d.action ≠ .process) :
    crossingSyns (p ++ [.received x]) = crossingSyns p := by
  unfold crossingSyns
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  rw [ourSyns_snoc_received, rxs_snoc_received, List.any_append]
  simp [h1]

theorem established_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    established a (p ++ [.received x]) = established a p := by
  unfold established
  rw [peerSyn_snoc_nonProcess p x hne, sndState_snoc_nonProcess a p x hne]

theorem ourFinSeq_snoc_rx (p : List Event) (x : Rx) :
    ourFinSeq (p ++ [.received x]) = ourFinSeq p := by
  unfold ourFinSeq; rw [txs_snoc_received]

theorem phase_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    phase a (p ++ [.received x]) = phase a p := by
  unfold phase
  rw [established_snoc_nonProcess a p x hne, peerSyn_snoc_nonProcess p x hne,
      ourFinSeq_snoc_rx p x, ourSyns_snoc_received p x]

theorem activeClose_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) :
    activeClose a (p ++ [.received x]) = activeClose a p := by
  unfold activeClose
  rw [withPrefix_snoc, List.find?_append]
  cases (withPrefix p).find? (fun pe => match pe.2 with
    | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst | _ => false) <;> simp

theorem state_flags_snoc_nonProcess_gen (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process)
    (hq : ∀ rs, receiveState a p = some rs → x.d.queued = rs.queued) :
    timeWait a (p ++ [.received x]) = timeWait a p ∧
    closing a (p ++ [.received x]) = closing a p ∧
    lastAck a (p ++ [.received x]) = lastAck a p ∧
    ourFinAcked a (p ++ [.received x]) = ourFinAcked a p := by
  have hsnd := sndState_snoc_nonProcess a p x hne
  have hfin := ourFinSeq_snoc_rx p x
  have hpfin := peerFinSeq_snoc_nonProcess_gen a p x hne hq
  have hac := activeClose_snoc_nonProcess a p x
  have hofa : ourFinAcked a (p ++ [.received x]) = ourFinAcked a p := by
    unfold ourFinAcked; rw [hfin, hsnd]
  refine ⟨?_, ?_, ?_, hofa⟩
  · unfold timeWait; rw [hac, hofa, hpfin]
  · unfold closing; rw [hac, hpfin, hofa]
  · unfold lastAck; rw [hac, hfin, hpfin]

theorem state_flags_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hne : x.d.action ≠ .process) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    timeWait a (p ++ [.received x]) = timeWait a p ∧
    closing a (p ++ [.received x]) = closing a p ∧
    lastAck a (p ++ [.received x]) = lastAck a p ∧
    ourFinAcked a (p ++ [.received x]) = ourFinAcked a p :=
  state_flags_snoc_nonProcess_gen a p x hne (fun rs' hrs' => by rw [hrs] at hrs'; obtain rfl := Option.some.inj hrs'; exact hq)

theorem agreedOk_snoc_nonProcess (v : IpVersion) (r : Nat) (p : List Event) (x : Rx) (a : Agreed)
    (hne : x.d.action ≠ .process) (hnc : crossingSynAck p x = false)
    (hag : AgreedOk v r p a) :
    AgreedOk v r (p ++ [.received x]) a := by
  have hps := peerSyn_snoc_nonProcess p x hne
  have hpss := peerSyns_snoc_nonProcess p x hne hnc
  have hos := ourSyns_snoc_received p x
  have hcas := crossingAckSeen_snoc_nonProcess p x hne
  have hhs : handshakeSeen (p ++ [.received x]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hcs := crossingSyns_snoc_nonProcess p x hne
  have hws : windowScaleSeen (p ++ [.received x]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hos, hpss]
  have hco : crossingOptionsSettled (p ++ [.received x]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hcas, hos, hpss]
  unfold AgreedOk at hag ⊢
  rw [hps, hhs, hpss, hos, hcs, hws, hco]
  exact hag

theorem ecn_observers_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) (hnc : crossingSynAck p x = false) :
    ectEver (p ++ [.received x]) = ectEver p ∧
    ecnMayMark (p ++ [.received x]) = ecnMayMark p ∧
    ecnRequired (p ++ [.received x]) = ecnRequired p ∧
    cwrPending a (p ++ [.received x]) = cwrPending a p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ectEver; rw [txs_snoc_received]
  · unfold ecnMayMark; rw [txs_snoc_received, peerSyns_snoc_nonProcess p x hne hnc]
  · unfold ecnRequired; rw [txs_snoc_received, peerSyns_snoc_nonProcess p x hne hnc]
  · unfold cwrPending; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem sentBefore_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (y : UInt32)
    (hne : x.d.action ≠ .process) :
    sentBefore a (p ++ [.received x]) y = sentBefore a p y := by
  unfold sentBefore sentOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [sndState_snoc_nonProcess a p x hne, lt32_self_false, Bool.false_eq_true, ↓reduceIte]

theorem rcvdData_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hne : x.d.action ≠ .process) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    rcvdData a (p ++ [.received x]) = rcvdData a p := by
  unfold rcvdData
  rw [withPrefix_snoc, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hrs, receiveState_snoc_nonProcess a p x rs hne hrs hq]
  have hsub : (rs.next - rs.next).toNat = 0 := by
    change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0; simp
  simp [hsub]

theorem acceptedBytes_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    acceptedBytes a (p ++ [.received x]) = acceptedBytes a p := by
  unfold acceptedBytes
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [rx_taken_false_of_ne_process hne, Bool.not_false, ↓reduceIte, List.append_nil]

theorem recvOctets_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hne : x.d.action ≠ .process) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    recvOctets a (p ++ [.received x]) = recvOctets a p := by
  unfold recvOctets
  rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change recvOctetStep a (recvOctets a p) (p, .received x) = recvOctets a p
  simp only [recvOctetStep, receiveState_snoc_nonProcess a p x rs hne hrs hq, hrs,
    Option.getD_some, rx_taken_false_of_ne_process hne, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, List.append_nil]
  have hsub : (rs.next - rs.next).toNat = 0 := by
    change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0; simp
  rw [hsub]
  simp only [List.range_zero, List.filterMap_nil, List.append_nil]
  cases ho : recvOctets a p with
  | mk held stream =>
    simp only [RecvOctets.mk.injEq, and_true]
    apply List.filter_eq_self.mpr
    intro h hh
    exact recvOctets_held_subset_queued a p rs hrs h (by rw [ho]; exact hh)

theorem peerOctets_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (hne : x.d.action ≠ .process) (hrs : receiveState a p = some rs) (hq : x.d.queued = rs.queued) :
    peerOctets a (p ++ [.received x]) = peerOctets a p := by
  unfold peerOctets
  rw [recvOctets_snoc_nonProcess a p x rs hne hrs hq]

/-! ## Endpoint-level observers (`Entry.received x m`) -/

theorem stream_calls_snoc_rx {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) :
    sendStream (tr ++ [.received x m]) = sendStream tr ∧
    written (tr ++ [.received x m]) = written tr ∧
    sentNew a (tr ++ [.received x m]) = sentNew a tr ∧
    receivedStream (tr ++ [.received x m]) = receivedStream tr := by
  have hss : sendStream (tr ++ [.received x m]) = sendStream tr := by
    unfold sendStream; simp [List.filterMap_append]
  refine ⟨hss, ?_, ?_, ?_⟩
  · unfold written; rw [hss]
  · unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  · unfold receivedStream; simp [List.filterMap_append]

theorem acksNew_false_of_ne_process (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    acksNew a p x = false := by
  unfold acksNew
  rw [sndState_snoc_nonProcess a p x hne]
  exact lt32_self_false _

theorem isDuplicateAck_false_of_ne_process (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    isDuplicateAck a p x = false := by
  unfold isDuplicateAck
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  simp [h1]

theorem cong_observers_snoc_nonProcess {Message : Type} (a : Agreed) (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (hne : x.d.action ≠ .process) :
    congestionNow (tr ++ [.received x m]) = congestionNow tr ∧
    dupAcks a (tr ++ [.received x m]) = dupAcks a tr ∧
    inRecovery a (tr ++ [.received x m]) = inRecovery a tr ∧
    lossEpisode a (tr ++ [.received x m]) = lossEpisode a tr ∧
    repairs a tr x = false ∧
    reducedThisWindow a (tr ++ [.received x m]) = reducedThisWindow a tr := by
  have han := acksNew_false_of_ne_process a (proj tr) x hne
  have hdup := isDuplicateAck_false_of_ne_process a (proj tr) x hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold congestionNow; simp
  · unfold dupAcks; rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [han, hdup]
  · unfold inRecovery; rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [han]
  · unfold lossEpisode; rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [han, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases (List.foldl _ (none, none) (prefixes tr)) with
    | mk o1 o2 =>
      cases o1 <;> cases o2 <;> simp [han]
  · unfold repairs; cases (lossEpisode a tr).1 <;> simp [han]
  · unfold reducedThisWindow
    have hlo : lastReductionOffset a (tr ++ [.received x m]) = lastReductionOffset a tr := by
      unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl
    have hao : ackedStreamOffset a (proj (tr ++ [.received x m])) = ackedStreamOffset a (proj tr) := by
      rw [proj_snoc_received]
      unfold ackedStreamOffset
      rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [sndStep_nonProcess a _ (proj tr) x hne, lt32_self_false, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte]
    rw [hlo, hao, (stream_calls_snoc_rx a tr x m).2.2.1]

theorem settings_observers_snoc_rx {Message : Type} (cfg : EndpointConfig)
    (tr : List (Entry Message)) (x : Rx) (m : RecvMore) (hact : IsNonProcessReply x.d.action) :
    nagleOn cfg (tr ++ [.received x m]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [.received x m]) = cubicOn tr ∧
    r2Now cfg (tr ++ [.received x m]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [.received x m]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [.received x m]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [.received x m]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [.received x m]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [.received x m]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [.received x m]) = openedPassively tr ∧
    listening (tr ++ [.received x m]) = listening tr ∧
    (tr ++ [Entry.received x m]).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ [Entry.received x m]).any Entry.abortCall = tr.any Entry.abortCall := by
  have settingsRead (defaults : Settings) :
      Settings.read defaults (tr ++ [.received x m]) = Settings.read defaults tr := by
    rw [Settings.read_append]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nagleOn settingsNow; rw [settingsRead]
  · unfold cubicOn; rw [settingsRead]
  · unfold r2Now settingsNow; rw [settingsRead]
  · unfold userTimeoutNow; rw [settingsRead]
  · unfold keepAliveNow settingsNow; rw [settingsRead]
  · unfold reportsOn settingsNow; rw [settingsRead]
  · unfold diffservNow settingsNow; rw [settingsRead]
  · unfold ttlNow settingsNow; rw [settingsRead]
  · unfold openedPassively; rw [lastCall_snoc_rx]
  · unfold listening
    rw [lastCall_snoc_rx, proj_snoc_received, ended_snoc_nonProcessReply _ _ hact,
        peerSyn_snoc_nonProcess _ _ (isNonProcessReply_ne_process hact), ourSyns_snoc_received]
  · rw [List.any_append]; simp [Entry.closeCall]
  · rw [List.any_append]; simp [Entry.abortCall]

theorem listens_snoc_rx {Message : Type} (l : List (Ev Message)) (x : Rx) (m : RecvMore) :
    listens (l ++ [.entry (.received x m)]) = listens l := by
  unfold listens; rw [entries_snoc_entry, lastCall_snoc_rx]

theorem connectionLive_snoc_nonProcessReply {Message : Type} (a : Agreed)
    (tr : List (Entry Message)) (reopened : Bool) (x : Rx) (m : RecvMore)
    (h : IsNonProcessReply x.d.action) :
    connectionLive a (tr ++ [.received x m]) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [proj_snoc_received, ended_snoc_nonProcessReply _ _ h,
      phase_snoc_nonProcess _ _ _ (isNonProcessReply_ne_process h), List.any_append]
  simp [Entry.openCall]

private theorem outstanding_lt32_una_false (st : SndState) (y : UInt32)
    (hflt : st.iss.isSome = true → (st.nxt - st.una).toNat ≤ 2147483648)
    (hout : outstanding st y = true) (hlt : lt32 y st.una = true) : False := by
  unfold outstanding inRange32 at hout
  simp only [Bool.and_eq_true, Option.any_eq_true] at hout
  have hf := hflt hout.1
  obtain ⟨d, hd, hdlt⟩ := hout.2
  have hy : y.toNat < 4294967296 := y.toBitVec.isLt
  have hu : st.una.toNat < 4294967296 := st.una.toBitVec.isLt
  simp only [SerialArithmetic.distance, SerialArithmetic.Valid, SerialArithmetic.modulus,
    SerialArithmetic.tcpBits, Nat.reducePow, hu, hy, show (0 : Nat) < 32 from by decide,
    and_self, ↓reduceIte, Option.some.injEq] at hd
  rw [lt32_nat] at hlt
  simp only [decide_eq_true_eq] at hdlt hlt
  omega

private theorem sndState_iss_none_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : (sndState a p).iss = none := by
  have htxs_s : ∀ (ys : List Event) (t : Tx), txs (ys ++ [.sent t]) = txs ys ++ [t] := fun ys t => by
    simp [txs, Event.tx?]
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    have hxs : ourSyns xs = [] := by
      unfold ourSyns at h ⊢
      cases e with
      | sent t =>
        rw [htxs_s, List.map_append, List.filter_append] at h
        exact (List.append_eq_nil_iff.mp h).1
      | received _ => rwa [txs_snoc_received] at h
      | closed t0 c0 =>
        have : txs (xs ++ [.closed t0 c0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | cwndReduced t0 =>
        have : txs (xs ++ [.cwndReduced t0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | pathMtuReduced t0 m0 =>
        have : txs (xs ++ [.pathMtuReduced t0 m0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | pathMtuConfirmed t0 m0 =>
        have : txs (xs ++ [.pathMtuConfirmed t0 m0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | pathProbeRequested t0 s0 m0 =>
        have : txs (xs ++ [.pathProbeRequested t0 s0 m0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
      | closeRequested t0 =>
        have : txs (xs ++ [.closeRequested t0]) = txs xs := by simp [txs, Event.tx?]
        rwa [this] at h
    unfold sndState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (sndStep a (sndState a xs) (xs, e)).iss = none
    have hi := ih hxs
    cases e with
    | sent t =>
      have hns : t.seg.isSyn = false := by
        unfold ourSyns at h
        rw [htxs_s, List.map_append, List.filter_append] at h
        have h2 := (List.append_eq_nil_iff.mp h).2
        cases hsyn : t.seg.isSyn
        · rfl
        · simp [hsyn] at h2
      unfold sndStep
      by_cases hr : t.seg.header.flags.rst = true
      · simp [hr, hi]
      · simp [hr, hi, hns]
    | received r =>
      unfold sndStep
      simp only [hi, Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closeRequested _ =>
      exact hi

theorem noPendingEndpointObligations_snoc_nonProcessReply {Message : Type}
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (x : Rx) (m : RecvMore) (h : IsNonProcessReply x.d.action)
    (hflt : (sndState a (proj tr)).iss.isSome = true →
      ((sndState a (proj tr)).nxt - (sndState a (proj tr)).una).toNat ≤ 2147483648)
    (hnp : NoPendingEndpointObligations cfg a tr reopened) :
    NoPendingEndpointObligations cfg a (tr ++ [.received x m]) reopened := by
  have hne := isNonProcessReply_ne_process h
  have hne_rst : x.d.action ≠ .reset := by rcases h with h | h <;> simp [h]
  have hnr : (Entry.received x m : Entry Message).isReaction = false := rfl
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x' m' hi hact
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hle : i ≤ tr.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · rw [getElem?_snoc_lt hlt] at hi
      have := h1 i x' m' hi hact; simp; omega
    · subst heq; simp at hi; obtain ⟨rfl, rfl⟩ := hi; exact absurd hact hne_rst
  · intro i t c hi hc
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    have := h2 i t c hi hc; simp; omega
  · intro i x' m' hi hact
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hle : i ≤ tr.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · rw [getElem?_snoc_lt hlt] at hi
      dsimp only
      rw [take_snoc_of_le (Nat.le_of_lt hlt)]
      intro hest hfin uOff hu hlt_u hup
      obtain ⟨k, t, n, hik, hkr, hk, hn⟩ := h3 i x' m' hi hact hest hfin uOff hu hlt_u hup
      have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
      exact ⟨k, t, n, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt hnr]; exact hkr,
        by rw [getElem?_snoc_lt hkl]; exact hk, hn⟩
    · subst heq; simp at hi; obtain ⟨rfl, rfl⟩ := hi; exact absurd hact hne
  · intro i t e hi hs hinf hrep
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hinf hrep
    have := h4 i t e hi hs hinf hrep; simp; omega
  · intro i t hi hlive hph
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t hi hlive hph
    exact ⟨by simp; omega, fun hq => by have := hb hq; simp; omega⟩
  · intro i t hi y heo r2 hr2 hreach hpa
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at heo hr2 hreach hpa
    have := h6 i t hi y heo r2 hr2 hreach hpa; simp; omega
  · intro i t y hi hnone
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hnone ⊢
    obtain ⟨k, t', c, hik, hkr, hk, hss⟩ := h7 i t y hi hnone
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
    exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt hnr]; exact hkr,
      by rw [getElem?_snoc_lt hkl]; exact hk, hss⟩
  · intro i x' m' hi hrep
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hle : i ≤ tr.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · rw [getElem?_snoc_lt hlt] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hrep
      obtain ⟨k, t, c, hik, hkr, hk, hcw⟩ := h8 i x' m' hi hrep
      have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
      exact ⟨k, t, c, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt hnr]; exact hkr,
        by rw [getElem?_snoc_lt hkl]; exact hk, hcw⟩
    · subst heq; simp at hi; obtain ⟨rfl, rfl⟩ := hi
      rw [take_snoc_of_le (Nat.le_refl _), List.take_length] at hrep
      rw [(cong_observers_snoc_nonProcess a tr x m hne).2.2.2.2.1] at hrep; cases hrep
  · intro i t y hi
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    dsimp only
    intro hcond
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hcond ⊢
    obtain ⟨k, t', c, pc, hik, hkr, hk, hpc, h1', h2', h3', h4'⟩ := h9 i t y hi hcond
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
    exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt hnr]; exact hkr,
      by rw [getElem?_snoc_lt hkl]; exact hk, hpc, h1', h2', h3', h4'⟩
  · intro i j s n x' m' hij hi hj hss hso hout hsample
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hj
    have hlej : j ≤ tr.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hlej with hltj | heqj
    · rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hltj] at hj
      rw [take_snoc_of_le (by omega)] at hss
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso hout
      rw [take_snoc_of_le (by omega)] at hout
      have sampled := (rttSamplingPossible_append a tr [_] i j hltj).mp hsample
      obtain ⟨k, hik, hkr, t, r, hk⟩ := h10 i j s n x' m' hij hi hj hss hso hout sampled
      have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr j hltj)
      exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr _ j hltj hnr]; exact hkr,
        t, r, by rw [getElem?_snoc_lt hkl]; exact hk⟩
    · subst heqj; simp at hj; obtain ⟨rfl, rfl⟩ := hj
      rw [take_snoc_of_le (Nat.le_refl _), List.take_length] at hout
      have htake_full : (tr ++ [Entry.received x m]).take (tr.length + 1) = tr ++ [Entry.received x m] :=
        List.take_of_length_le (by simp)
      rw [htake_full, proj_snoc_received, sndState_snoc_nonProcess a (proj tr) x hne] at hout
      obtain ⟨y, _, hout_y, hlt_y⟩ := hout
      exact False.elim (outstanding_lt32_una_false _ y hflt hout_y hlt_y)
  · intro i t hi hut
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hut
    have := h11 i t hi hut; simp; omega
  · intro i t hi hut
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hut
    obtain ⟨k, t', hk, hresp⟩ := h12 i t hi hut
    have hkl : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    refine ⟨k, t', by rw [getElem?_snoc_lt hkl]; exact hk, ?_⟩
    rcases hresp with h1' | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_snoc_of_le tr _ i k (Nat.le_of_lt hkl)]; exact h1')
    · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [inResponse_snoc_of_le tr _ j i (Nat.le_of_lt hlt)]; exact hr1,
        by rw [inResponse_snoc_of_le tr _ j k (Nat.le_of_lt hkl)]; exact hr2⟩

/-! ## `ValidTraceUntimed` and `EndpointTraceUntimed` for non-process open arrival -/

theorem validTraceUntimed_snoc_nonProcess_open {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = false)
    (hnar : awaitingRstClose p = false)
    (hnpa : pendingAbort a p = false)
    (hnla : lastAck a p = true → ourFinAcked a p = false)
    (hntw : timeWait a p = false)
    (hports : ConnectionPortsOk (p ++ [.received x]))
    (hcap_none : (cfgOf secret).maxSndWndCap = none)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ x.t)
    (hne : x.d.action ≠ .process)
    (hnc : crossingSynAck p x = false)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  have hag0 : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed hvalid
  have hev : EventOk net (cfgOf secret) a (p, .received x) :=
    ⟨agreedOk_snoc_nonProcess net.version (cfgOf secret).rcvShiftWanted p x a hne hnc hag0,
     hend,
     (fun h => by rw [hnar] at h; cases h),
     (fun h => by rw [hnpa] at h; cases h),
     (fun hla hofa => absurd hofa (by rw [hnla hla]; decide)),
     (fun h => by rw [hntw] at h; cases h),
     hrecv⟩
  exact validTraceUntimed_snoc_received hvalid hports
    (fun cap hc => by rw [hcap_none] at hc; cases hc) htime hev

theorem endpointTraceUntimed_snoc_nonProcess {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {x : Rx} {m : RecvMore}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hend : ended (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x)
    (htime : ∀ y ∈ tr, y.time ≤ x.t)
    (hValid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.received x]))
    (hlocal : m.localAddress = net.localAddress)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hno_abort : tr.any Entry.abortCall = false)
    (hne : x.d.action ≠ .process)
    (htsStart : phase a (proj tr) = .start → x.seg.isInitialSyn = true →
      x.d.action = .replyRst → x.d.timestampOffer = tsOfferSetting a tr reopened)
    (hflt : (sndState a (proj tr)).iss.isSome = true →
      ((sndState a (proj tr)).nxt - (sndState a (proj tr)).una).toNat ≤ 2147483648) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened := by
  have hno_adv : ∀ y, outstanding (sndState a (proj tr)) y = true →
      lt32 y (sndState a (proj tr ++ [.received x])).una = true → False := by
    intro y hout hlt
    rw [sndState_snoc_nonProcess a (proj tr) x hne] at hlt
    exact outstanding_lt32_una_false _ y hflt hout hlt
  exact endpointTraceUntimed_snoc_received htr hnp
    (fun
      | .inl ht => by rw [hntw] at ht; cases ht
      | .inr ⟨hp, hs, hr⟩ => htsStart hp hs hr)
    hchallenge hend htime hValid' hlocal hretRoute hno_abort
    (fun _ hp => absurd hp hne)
    (fun _ _ hp => absurd hp hne)
    (fun _ _ _ _ _ _ ⟨y, _, ho, hl⟩ => False.elim (hno_adv y ho hl))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨y, _, ho, hl⟩ => False.elim (hno_adv y ho hl))

theorem endpointTraceUntimed_snoc_nonProcess_open {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {x : Rx} {m : RecvMore}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hnp : NoPendingEndpointObligations cfg a tr reopened)
    (hend : ended (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x)
    (hph : phase a (proj tr) ≠ .start)
    (htime : ∀ y ∈ tr, y.time ≤ x.t)
    (hValid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.received x]))
    (hlocal : m.localAddress = net.localAddress)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hno_abort : tr.any Entry.abortCall = false)
    (hne : x.d.action ≠ .process)
    (hflt : (sndState a (proj tr)).iss.isSome = true →
      ((sndState a (proj tr)).nxt - (sndState a (proj tr)).una).toNat ≤ 2147483648) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened := by
  exact endpointTraceUntimed_snoc_nonProcess htr hnp hend hntw hchallenge htime hValid'
    hlocal hretRoute hno_abort hne (fun hp _ _ => absurd hp hph) hflt

/-! ## `RowMatchesInc` preservation for non-process open-row arrivals -/

theorem rowMatchesInc_snoc_nonProcess_open {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hft : HasFourTuple row.state)
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hact : IsNonProcessReply x.d.action)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648)
    (hflt_row : row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826)
    (hrwin : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hrn : row.state ≠ .SynSent → ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.rcvNxt = rs.next)
    (hack_mono : row.ack_owed = true → row'.ack_owed = true)
    (hreply_ack : x.d.action = .replyAck → row'.ack_owed = true ∧ row.state ≠ .SynSent)
    -- Unchanged row fields:
    (hstate : row'.state = row.state)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hsend : row'.send = row.send)
    (hrecv : row'.recv = row.recv)
    (hsendBuf : row'.send_buffer = row.send_buffer)
    (hrecvBuf : row'.recv_buffer = row.recv_buffer)
    (hearly : row'.early = row.early)
    (hsettings : row'.settings = row.settings)
    (hrcold : row'.recv_cold = row.recv_cold)
    (hscold : row'.send_cold = row.send_cold)
    (hagreed : row'.agreed = row.agreed)
    (hnagle : row'.nagle = row.nagle)
    (hretrans : row'.retrans = row.retrans)
    (hut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (htos : row'.tos = row.tos)
    (hhop : row'.hop_limit = row.hop_limit)
    (hopened : row'.opened = row.opened)
    (hreopen : row'.reopen = row.reopen)
    (hcong : row'.congestion = row.congestion)
    (hcc : row'.cc = row.cc)
    (hkarn : row'.karn = row.karn)
    (htimers : row'.timers = row.timers)
    (hrtt : row'.rtt = row.rtt)
    (hidle : row'.idle = row.idle)
    (hprobes : row'.probes_unanswered = row.probes_unanswered)
    (hprobe_ans : row'.probe_answered = row.probe_answered)
    (hlast_heard : row'.last_heard = row.last_heard)
    (hka_from : row'.keep_alive_from = row.keep_alive_from)
    (hka_owed : row'.keep_alive_owed = row.keep_alive_owed)
    (hout_since : row'.outstanding_since = row.outstanding_since)
    (hoffer_ts : row'.offer_timestamps = row.offer_timestamps)
    (hecn_en : row'.ecn.enabled = row.ecn.enabled)
    (hhas_rxw : row'.has_rx_ack_window = row.has_rx_ack_window)
    (hlast_rxw : row'.last_rx_ack_window = row.last_rx_ack_window)
    (hnow_ge : row.now.val ≤ row'.now.val)
    (hecn_cwr : row'.ecn.cwr_owed = row.ecn.cwr_owed)
    (hecn_red : row'.ecn.reduced_until = row.ecn.reduced_until)
    (hecn_hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hts_sync' : row'.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row'.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row'.last_ack_sent.val ∧
        tc.lastRecordMs = row'.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < row'.now.val - row'.recv_cold.ts_recent_at.val) ∧
        row'.last_ack_sent.val ≤ row'.recv.next.val ∧
        row'.recv.edge.val - row'.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : eceOn (inc.proto ++ [.received x]) = true ↔ row'.ecn.ece_owed = true) :
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
    RowMatchesInc lwB lwE (l ++ [ev]) nm row' inc' := by
  intro ev inc'
  have hne := isNonProcessReply_ne_process hact
  have hnot_lis : row.state ≠ .Listen := fun h => by rw [h] at hft; exact False.elim hft
  have hlog_eq : inc'.log = inc.log ++ [.entry (.received x m)] := by
    show inc.carried ++ (inc.own ++ [.entry (.received x m)]) = (inc.carried ++ inc.own) ++ [.entry (.received x m)]
    rw [List.append_assoc]
  have hent_eq : entries inc'.log = entries inc.log ++ [.received x m] := by
    rw [hlog_eq, entries_snoc_entry]
  have hproto_eq : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hent_eq, proj_snoc_received]
  have hobs := settings_observers_snoc_rx tcpEndpointConfig (entries inc.log) x m hact
  have hcong_obs := cong_observers_snoc_nonProcess inc.agreed (entries inc.log) x m hne
  have hstr_obs := stream_calls_snoc_rx inc.agreed (entries inc.log) x m
  have hst_flags := state_flags_snoc_nonProcess_gen inc.agreed inc.proto x hne hq
  have hecn_obs := ecn_observers_snoc_nonProcess inc.agreed inc.proto x hne hnc
  have hrr := retrans_rto_snoc_nonProcess tcpEndpointConfig.rto inc.agreed (entries inc.log) x m hne
  -- The arrival is a `.received` entry on `nm`, never an OPEN: no record's awaited bound changes.
  have hawait : awaitsAt nm (toHostLog (l ++ [ev])) = awaitsAt nm (toHostLog l) := by
    simp only [toHostLog_append, ev, toHostLog]
    exact awaitsAt_snoc_nonOpen nm nm (toHostLog l) _ rfl
  refine
    { in_names := by
        rw [toHostLog_append, names_append]
        exact List.mem_append_left _ hm.in_names
      not_ended := by rw [hproto_eq, ended_snoc_nonProcessReply _ _ hact]; exact hm.not_ended
      not_awaiting_rst := by rw [hproto_eq]; exact awaitingRstClose_snoc_nonProcessReply _ _ hact
      not_pending_abort := by rw [hproto_eq]; exact pendingAbort_snoc_rx _ _ _
      no_abort_call := by rw [hent_eq, hobs.2.2.2.2.2.2.2.2.2.2.2]; exact hm.no_abort_call
      no_owed_rst := by rw [hproto_eq]; exact no_owed_rst_snoc_nonProcessReply _ _ _ hact hm.no_owed_rst
      no_pending_obl := by rw [hent_eq]; exact noPendingEndpointObligations_snoc_nonProcessReply _ _ _ _ _ _ hact hflt hm.no_pending_obl
      sent_le_now := fun t0 ht0 => by
        rw [hproto_eq, bytesSent_snoc_rx, bytesSent_snoc_rx]
        exact (hm.sent_le_now t0 (Nat.le_trans hnow_ge ht0)).trans
          (hm.sent_le_now row'.now.val hnow_ge).symm
      pair_eq := fun _ => by rw [hends]; exact hm.pair_eq hft
      phase_eq := by
        rw [hproto_eq, phase_snoc_nonProcess _ _ _ hne]
        show phase inc.agreed inc.proto = rowPhase row'
        rw [hm.phase_eq]; unfold rowPhase; rw [hstate, hsend]
      listening_eq := by rw [hent_eq, hobs.2.2.2.2.2.2.2.2.2.1, hstate]; exact hm.listening_eq
      listen_sync := fun hs => absurd (hstate ▸ hs) hnot_lis
      syn_sent_syns := fun hss => by
        unfold TcpLayerUser.connSynTimestampOffer
        rw [hproto_eq, ourSyns_snoc_received, hagreed, hscold, hoffer_ts, hecn_en, hrecvBuf]
        exact hm.syn_sent_syns (hstate ▸ hss)
      syn_recv_passive := fun hsr => by
        rw [hproto_eq, passiveOpen_snoc_nonProcess _ _ hne, hopened, hreopen]
        exact hm.syn_recv_passive (hstate ▸ hsr)
      syn_recv_reopened := fun hsr hre => by
        rw [hreopen]; exact hm.syn_recv_reopened (hstate ▸ hsr) hre
      syn_recv_listen_carried := fun hsr hop hftw => by
        have hsr0 : row.state = .SynReceived := hstate ▸ hsr
        have hph_snoc : phase inc.agreed (proj (entries (inc.log ++ [.entry (.received x m)]))) ≠ .start := by
          rw [entries_snoc_entry, proj_snoc_received, phase_snoc_nonProcess _ _ _ hne]
          show phase inc.agreed inc.proto ≠ .start
          rw [hm.phase_eq]; unfold rowPhase; rw [hsr0]; dsimp only; decide
        have hlc : listenCarried inc.agreed inc'.log = listenCarried inc.agreed inc.log := by
          rw [hlog_eq]
          exact listenCarried_snoc_nonSetting hph_snoc (fun _ _ h => by cases h)
        rw [show inc'.agreed = inc.agreed from rfl, hlc, hbound, hends, hawait]
        exact hm.syn_recv_listen_carried hsr0 (hopened ▸ hop) (hreopen ▸ hftw)
      syn_recv_not_resumed := fun hsr => hm.syn_recv_not_resumed (hstate ▸ hsr)
      syn_recv_crossing_offer := TcpLayerTopInv.synRecvCrossingOffer_of_same hm.syn_recv_crossing_offer hstate
        (by rw [hscold])
        (by unfold TcpLayerUser.connSynTimestampOffer; rw [hscold, hoffer_ts])
        (by rw [hproto_eq, ourSyns_snoc_received])
      path_room := fun e he t n hpm => by
        rw [hproto_eq, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hm.path_room e he t n hpm
        · rcases hpm with h | h <;> cases h
      syn_unacked_no_text := fun hft' huna hfw => by
        rw [hsendBuf]
        exact hm.syn_unacked_no_text (hstate ▸ hft') (hsend ▸ huna) (hstate ▸ hfw)
      agreed_scaling_sync := fun _ hne_ss => by
        rw [hproto_eq, peerSyns_snoc_nonProcess _ _ hne hnc, hagreed]
        exact hm.agreed_scaling_sync hft (hstate ▸ hne_ss)
      agreed_sack_sync := fun _ hne_ss htw => by
        rw [hproto_eq, TcpLayerTopInv.peerSyn_snoc_rx_keep _ _ (Or.inr hne), ourSyns_snoc_received, hagreed]
        exact hm.agreed_sack_sync hft (hstate ▸ hne_ss) (hstate ▸ htw)
      repair_sack_sync := fun _ => by rw [hcong, hagreed]; exact hm.repair_sack_sync hft
      live_sync := fun _ => by
        obtain ⟨hl1, hl2⟩ := hm.live_sync hft
        exact ⟨by rw [hent_eq, connectionLive_snoc_nonProcessReply _ _ _ _ _ hact]; exact hl1,
               fun hss => by rw [hlog_eq, listens_snoc_rx]; exact hl2 (hstate ▸ hss)⟩
      state_sync := fun _ => by
        rw [hproto_eq, hst_flags.1, hst_flags.2.1, hst_flags.2.2.1, hst_flags.2.2.2, hstate]
        exact hm.state_sync hft
      fin_called_iff := fun _ => by rw [hsend, hent_eq, hobs.2.2.2.2.2.2.2.2.2.2.1]; exact hm.fin_called_iff hft
      fin_in_closing := fun hc => by rw [hsend]; exact hm.fin_in_closing (hstate ▸ hc)
      fin_sent_iff := fun _ => by rw [hsend, hproto_eq, ourFinSeq_snoc_rx]; exact hm.fin_sent_iff hft
      snd_sync := fun _ hiss => by
        rw [hproto_eq, sndState_snoc_nonProcess _ _ _ hne, hsend, hstate, hrecv,
          TcpLayerTopInv.peerSyn_snoc_rx_keep _ _ (Or.inr hne)]
        exact hm.snd_sync hft (hsend ▸ hiss)
      unsent_syn_no_syns := fun _ hmax => by
        rw [hproto_eq, ourSyns_snoc_received, hsend, hrecv,
          TcpLayerTopInv.peerSyn_snoc_rx_keep _ _ (Or.inr hne)]
        exact hm.unsent_syn_no_syns hft (hsend ▸ hmax)
      rcv_sync := fun _ hne_ss => by
        have hne_ss0 : row.state ≠ .SynSent := hstate ▸ hne_ss
        obtain ⟨rs, hrs, hnext, hfinD, hfinN, hpf, hsa1, hsa2, hqu⟩ := hm.rcv_sync hft hne_ss0
        have hfinRead (fresh : row.recv.fin = false) : rs.fin = keptPeerFin row' := by
          simpa only [keptPeerFin, hrecv, hrcold] using hfinN fresh
        rw [hproto_eq, receiveState_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs),
            peerFinSeq_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs), sentAcks_snoc_rx, hrecv, hearly]
        refine ⟨rs, rfl, hnext, hfinD, hfinRead, hpf, ?_, ?_, hqu⟩
        · intro w hw y hle hin
          by_cases hps : (peerSyn inc.proto).isSome = true
          · simp only [hps, ↓reduceIte, List.mem_filterMap] at hw
            obtain ⟨sa, hsa, hrw⟩ := hw
            rw [hrn hne_ss0 rs hrs, hnext] at hrw
            obtain ⟨hw1, hw2⟩ := hsa2 sa hsa w hrw
            rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hin ⊢
            change decide ((y - w.1).toNat < w.2) = true at hin
            change decide ((y - UInt32.ofNat row.recv.next.val).toNat < row.recv.edge.val - row.recv.next.val) = true
            rw [hw1] at hin
            simp only [decide_eq_true_eq] at hin ⊢
            omega
          · simp only [hps, Bool.false_eq_true, ↓reduceIte] at hw
            exact hsa1 w hw y hle hin
        · intro sa hsa w hrw
          by_cases hps : (peerSyn inc.proto).isSome = true
          · simp only [hps, ↓reduceIte, List.mem_filterMap] at hsa
            obtain ⟨sa0, hsa0, hrw0⟩ := hsa
            rw [hrn hne_ss0 rs hrs, hnext] at hrw0
            obtain ⟨hsa1', hsa2'⟩ := hsa2 sa0 hsa0 sa hrw0
            unfold remainingWindow at hrw
            rw [hsa1'] at hrw
            have hle_self : le32 (UInt32.ofNat row.recv.next.val) (UInt32.ofNat row.recv.next.val) = true := by
              simp [le32]
            have hsub_self : (UInt32.ofNat row.recv.next.val - UInt32.ofNat row.recv.next.val).toNat = 0 := by
              change ((UInt32.ofNat row.recv.next.val).toBitVec - (UInt32.ofNat row.recv.next.val).toBitVec).toNat = 0
              simp
            simp only [hle_self, ↓reduceIte, hsub_self, Nat.sub_zero] at hrw
            by_cases hpos : 0 < sa.2
            · simp only [hpos, ↓reduceIte] at hrw
              injection hrw with hw_eq
              subst hw_eq
              exact ⟨rfl, hsa2'⟩
            · simp only [hpos, ↓reduceIte] at hrw
              cases hrw
          · simp only [hps, Bool.false_eq_true, ↓reduceIte] at hsa
            exact hsa2 sa hsa w hrw
      rx_ack_window_sync := fun _ => by
        rw [hproto_eq, rxs_process_ack_snoc_nonProcess _ _ hne, hhas_rxw, hlast_rxw]
        exact hm.rx_ack_window_sync hft
      rx_urgent_sync := fun _ hne_ss hnf => by
        rw [hproto_eq, hent_eq, rcvUpOffset_snoc_nonProcess _ _ _ hne, hstr_obs.2.2.2, hrecv, hrcold]
        exact hm.rx_urgent_sync hft (hstate ▸ hne_ss) (hrecv ▸ hnf)
      early_above_next := fun _ => by
        rw [hrecv, hearly]; exact hm.early_above_next hft
      kept_fin_backed := fun _ => by
        simpa only [keptPeerFin, hrecv, hrcold, hearly] using hm.kept_fin_backed hft
      rx_urgent_floor := fun _ hne_ss hnf => by
        rw [hproto_eq, hent_eq, rcvUpOffset_snoc_nonProcess _ _ _ hne, hstr_obs.2.2.2, hrecv, hrcold]
        exact hm.rx_urgent_floor hft (hstate ▸ hne_ss) (hrecv ▸ hnf)
      agreed_sync := fun _ hne_ss => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.agreed_sync hft (hstate ▸ hne_ss)
        rw [hagreed, hends, hproto_eq, established_snoc_nonProcess _ _ _ hne,
            crossingSyns_snoc_nonProcess _ _ hne]
        refine ⟨a1, a2, a3, a4, a5, fun hest hcr => ?_⟩
        unfold crossingOptionsSettled
        rw [crossingAckSeen_snoc_nonProcess _ _ hne, ourSyns_snoc_received,
            peerSyns_snoc_nonProcess _ _ hne hnc]
        exact a6 hest hcr
      our_syns_ws := fun hcr => by
        have hcr0 : crossingSyns inc.proto = false := by
          rw [hproto_eq, crossingSyns_snoc_nonProcess _ _ hne] at hcr; exact hcr
        rw [hproto_eq, ourSyns_snoc_received]; exact hm.our_syns_ws hcr0
      ts_sync := fun _ hs => by
        obtain ⟨p1, p2, p3, p4, p5, p6, _⟩ := hm.ts_sync hft (hagreed ▸ hs)
        rw [hproto_eq, hscold]
        refine ⟨fun hne_ss => tsState_isSome_snoc_nonProcess _ _ _ hne (p1 (hstate ▸ hne_ss)),
          p2, Nat.le_trans p3 hnow_ge,
          fun t0 => by simp only [bytesSent_snoc_rx]; exact p4 t0,
          by simp only [bytesSent_snoc_rx]; exact p5,
          fun t0 ht0 => by simp only [bytesSent_snoc_rx]; exact p6 t0 ht0,
          hts_sync' hs⟩
      settings_sync := by
        obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := hm.settings_sync
        rw [hent_eq]
        exact ⟨by rw [hobs.1, hnagle]; exact s1,
          by rw [hobs.2.1, hsettings]; exact s2,
          by rw [hobs.2.2.1, hsettings]; exact s3,
          by rw [hobs.2.2.2.1, hut_ms]; exact s4,
          by rw [hobs.2.2.2.2.1, hka_ms]; exact s5,
          fun hka => by rw [hobs.2.2.2.2.1, hka_ms]; exact s6 (by rw [← hka_ms]; exact hka),
          by rw [hobs.2.2.2.2.2.1, hsettings]; exact s7,
          by rw [hobs.2.2.2.2.2.2.1, htos]; exact s8,
          by rw [hobs.2.2.2.2.2.2.2.1, hhop]; exact s9,
          by rw [hobs.2.2.2.2.2.2.2.2.1, hopened]; exact s10⟩
      cubic_sync := fun _ notTimeWait active => by
        have noAdvance : acksNew inc.agreed inc.proto x = false := by
          unfold acksNew
          rw [sndState_snoc_nonProcess _ _ _ hne, TcpProtoSpec.SendStream.lt32_self]
        rw [hcc] at active
        rw [show inc'.agreed = inc.agreed from rfl, hproto_eq,
          established_snoc_nonProcess _ _ _ hne, hent_eq,
          cubicCaBounds_snoc_no_new_ack _ _ _ _ noAdvance, hsettings, hcong, hsend, hcc]
        exact hm.cubic_sync hft (hstate ▸ notTimeWait) active
      cong_sync := fun _ hest => by
        have hest0 : established inc.agreed inc.proto = true := by
          rw [hproto_eq, established_snoc_nonProcess _ _ _ hne] at hest; exact hest
        have previous := hm.cong_sync hft hest0
        unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at previous ⊢
        obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14⟩ := previous
        have hrep : rowRepairHistory row' inc' :=
          rowRepairHistory_append [.received x m] hc14 hent_eq rfl
            (le_of_eq (by rw [hcong])) (le_of_eq (by rw [hcong])) (Or.inl (by rw [hcong]))
            (by rw [hsend]) (by rw [hsend])
            (by rw [hstate]; exact id)
            (fun j x' m' hj => by
              match j with
              | 0 =>
                simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hj
                obtain ⟨rfl, rfl⟩ := hj
                rw [Nat.add_zero, List.take_left' rfl]
                unfold repairs acksNew
                rw [sndState_snoc_nonProcess _ _ _ hne, TcpProtoSpec.SendStream.lt32_self]
                split <;> simp
              | _ + 1 => simp at hj)
            (fun j t' cv' pc' hj => by
              match j with
              | 0 => simp at hj
              | _ + 1 => simp at hj)
        rw [hent_eq, hproto_eq, hcong_obs.1, hcong_obs.2.1, hcong_obs.2.2.1, hcong_obs.2.2.2.1,
            rtoRecoveryPoint_snoc_nonProcess _ _ _ _ hne, rxs_process_ack_snoc_nonProcess _ _ hne,
            hcong, hagreed, hends, hsend, hscold, hhas_rxw, hlast_rxw]
        refine ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, hc9, hc10, hc11, hc12,
          fun i s n hilt hi hss y hy1 hy2 hocc => ?_, hrep⟩
        · intro ep hep
          dsimp only [inc']
          obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hc8 ep hep
          exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [Entry.received x m])
            (fun e he s n => by rw [List.mem_singleton.mp he]; intro h; cases h)
            e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
        · have hlt_tr : i < (entries inc.log).length :=
            (lt_length_of_getElem?_snoc_ne hi (fun heq => by cases heq)).1
          rw [getElem?_snoc_lt hlt_tr] at hi
          rw [take_snoc_of_le (Nat.le_of_lt hlt_tr)] at hss
          set tr : List (Entry Msg) := entries inc.log
          set e_rx : Entry Msg := Entry.received x m
          have hsum_gen : ∀ (f g : Nat → Nat),
              f tr.length = 0 →
              (∀ k < tr.length, f k = g k) →
              (((List.range (tr ++ [e_rx]).length).filter
                  (fun k => decide (i < k ∧ k ≤ (tr ++ [e_rx]).length - 1))).map f).sum =
              (((List.range tr.length).filter
                  (fun k => decide (i < k ∧ k ≤ tr.length - 1))).map g).sum := by
            intro f g hf_end hfg
            have hlen_eq : (tr ++ [e_rx]).length = tr.length + 1 := by simp
            rw [hlen_eq, List.range_succ, List.filter_append, List.map_append, List.sum_append]
            have htail : (([tr.length].filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1))).map f).sum = 0 := by
              simp only [List.filter_cons, List.filter_nil]
              split <;> simp [hf_end]
            rw [htail, Nat.add_zero]
            have hfilt : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
                (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
              apply List.filter_congr
              intro k hk; simp only [List.mem_range] at hk
              simp only [decide_eq_decide]; omega
            rw [hfilt]
            congr 1
            apply List.map_congr_left
            intro k hk
            exact hfg k (List.mem_range.mp (List.mem_filter.mp hk).1)
          have hmax_eq : maxSmssInRange (tr ++ [e_rx]) i ((tr ++ [e_rx]).length - 1) =
              maxSmssInRange tr i (tr.length - 1) := by
            unfold maxSmssInRange
            have hlen_eq : (tr ++ [e_rx]).length = tr.length + 1 := by simp
            rw [hlen_eq, List.range_succ, List.filter_append, List.filterMap_append]
            have htr_at : (tr ++ [e_rx])[tr.length]? = some e_rx := by simp
            have htail_len : (List.filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) [tr.length]) =
                if decide (i < tr.length ∧ tr.length ≤ tr.length + 1 - 1) then [tr.length] else [] := by
              simp only [List.filter_cons, List.filter_nil]
            rw [htail_len]
            split
            · simp only [List.filterMap_cons, List.filterMap_nil, htr_at, e_rx, List.append_nil]
              have hf_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
                  (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
                apply List.filter_congr; intro k hk; simp only [List.mem_range] at hk
                simp only [decide_eq_decide]; omega
              rw [hf_eq]
              congr 1
              apply List.filterMap_congr
              intro k hk
              rw [getElem?_snoc_lt (List.mem_range.mp (List.mem_filter.mp hk).1)]
            · simp only [List.filterMap_nil, List.append_nil]
              have hf_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
                  (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
                apply List.filter_congr; intro k hk; simp only [List.mem_range] at hk
                simp only [decide_eq_decide]; omega
              rw [hf_eq]
              congr 1
              apply List.filterMap_congr
              intro k hk
              rw [getElem?_snoc_lt (List.mem_range.mp (List.mem_filter.mp hk).1)]
          obtain ⟨hca1, hca2⟩ := hc13 i s n hlt_tr hi hss y hy1 hy2 hocc
          dsimp only [inc'] at hca1 hca2 ⊢
          refine ⟨fun h1 => ?_, fun h2 => ?_⟩
          · exact Eq.trans (hsum_gen _ _ (by simp [e_rx])
              (fun k hk => by rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)])) (hca1 h1)
          · rw [hmax_eq]
            exact Nat.le_trans (Nat.le_of_eq (hsum_gen _ _ (by simp [e_rx])
              (fun k hk => by rw [getElem?_snoc_lt hk, take_snoc_of_le (Nat.le_of_lt hk)]))) (hca2 h2)
      ecn_sync := fun _ => by
        obtain ⟨he1, he2, he3, -, he5, he6, he7, he9, he10⟩ := hm.ecn_sync hft
        rw [hproto_eq, hent_eq, hecn_obs.1, hecn_obs.2.1, hecn_obs.2.2.1, hecn_obs.2.2.2,
            hcong_obs.2.2.2.2.2, hagreed, hecn_cwr, hecn_red, hecn_hold, hsend, htimers, hstate,
            peerSyn_snoc_nonProcess _ _ hne]
        refine ⟨he1, he2, he3, hece_sync', he5, he6, he7, ?_,
          TcpLayerTopInv.reductionWindow_keep he10
            (by unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl)
            (stream_calls_snoc_rx inc.agreed (entries inc.log) x m).2.2.1
            (ackedStreamOffset_snoc_nonProcess _ _ _ hne) rfl rfl rfl rfl id rfl⟩
        intro hntw
        dsimp only
        intro i x0 m0 hi hpr hece hmay hred c hc hcw hnote
        have hlti : i < (entries inc.log).length := by
          by_contra hge
          have hlen : i < (entries inc.log ++ [Entry.received x m]).length := by
            by_contra hge'
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge')] at hi; cases hi
          have heq : i = (entries inc.log).length := by simp at hlen; omega
          subst heq
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq] at hi
          injection hi with hx_eq _
          subst hx_eq; exact hne hpr
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hmay hred hc
        rw [rtoAtReaction_snoc_nonReact _ _ _ _ i hlti rfl]
        exact he9 hntw i x0 m0 hi hpr hece hmay hred c hc hcw
          (fun j hij hjlt e' hj => hnote j hij (by simp; omega) e' (by rw [getElem?_snoc_lt hjlt]; exact hj))
      owed_sync := fun _ r hr => by
        rw [hproto_eq] at hr
        rcases hact with hrep | hdrop
        · rw [owedReplies_snoc_replyAck _ _ _ hrep, List.mem_append, List.mem_singleton] at hr
          rcases hr with hr0 | rfl
          · rcases hm.owed_sync hft r hr0 with ⟨n, rfl, ha, hle⟩ | ⟨rfl, ha⟩ | ⟨rfl, hn⟩
            · exact Or.inl ⟨n, rfl, hack_mono ha, by rw [hrecv]; exact hle⟩
            · exact Or.inr (Or.inl ⟨rfl, hack_mono ha⟩)
            · exact Or.inr (Or.inr ⟨rfl, by rw [hsend]; exact hn⟩)
          · obtain ⟨ha', hne_ss0⟩ := hreply_ack hrep
            obtain ⟨rs, hrs, hnext, -⟩ := hm.rcv_sync hft hne_ss0
            have hrn_eq := hrn hne_ss0 rs hrs
            exact Or.inl ⟨x.d.rcvNxt, rfl, ha', by rw [hrn_eq, hnext, hrecv]; simp [le32],
              by rw [hrn_eq, hnext, hrecv]; exact TcpLayerTopInv.owedWindow_self _ _ hrwin⟩
        · rw [owedReplies_snoc_dropSilent _ _ _ hdrop] at hr
          rcases hm.owed_sync hft r hr with ⟨n, rfl, ha, hle⟩ | ⟨rfl, ha⟩ | ⟨rfl, hn⟩
          · exact Or.inl ⟨n, rfl, hack_mono ha, by rw [hrecv]; exact hle⟩
          · exact Or.inr (Or.inl ⟨rfl, hack_mono ha⟩)
          · exact Or.inr (Or.inr ⟨rfl, by rw [hsend]; exact hn⟩)
      receive_mss_ok := fun hft' => by rw [hagreed]; exact hm.receive_mss_ok (hstate ▸ hft')
      syn_ack_peer_sync := fun _ hst huna => by
        rw [hproto_eq, peerSyn_snoc_nonProcess _ _ hne, hrecv]
        exact hm.syn_ack_peer_sync hft (hstate ▸ hst) (hsend ▸ huna)
      ecn_setup_syn_ack := fun _ hecn huna => by
        rw [hproto_eq, peerSyns_snoc_nonProcess _ _ hne hnc]
        exact hm.ecn_setup_syn_ack hft (hagreed ▸ hecn) (hsend ▸ huna)
      urgent_sync := fun _ => by
        rw [hent_eq, hproto_eq, urgentEndOffset_snoc_rx, ackedStreamOffset_snoc_nonProcess _ _ _ hne, hscold, hsend]
        exact hm.urgent_sync hft
      alive_sync := fun _ => by
        rw [hproto_eq, keepAlivesUnanswered_snoc_nonProcess _ _ _ hne,
            rxs_process_snoc_nonProcess _ _ hne,
            lastKeepAliveTime_snoc_nonProcess _ _ _ hne,
            probesAnswered_snoc_nonProcess _ _ _ hne,
            hprobes, hidle, hlast_heard, hka_from, hsend, hprobe_ans, hstate]
        exact hm.alive_sync hft
      ack_allowance_sync := fun _ hne_ss => by
        have hne_ss0 : row.state ≠ .SynSent := hstate ▸ hne_ss
        have halw : ackAllowance inc.agreed (inc.proto ++ [.received x]) =
            if (ackAllowance inc.agreed inc.proto).2 then (1, false)
            else ((ackAllowance inc.agreed inc.proto).1 + 1, false) := by
          unfold ackAllowance
          rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hproto_eq, halw, hrecv]
        have hle0 := (hm.ack_allowance_sync hft hne_ss0).1
        split_ifs with hb
        · have hz := (hm.ack_allowance_sync hft hne_ss0).2.1 hb
          rw [hz]; exact ⟨by decide, (fun h => by cases h), fun _ => Or.inl (by decide)⟩
        · exact ⟨by omega, (fun h => by cases h), fun _ => Or.inl (by omega)⟩
      ack_timer_unacked := fun _ hne_ss hack => by
        rw [hrecv]
        exact hm.ack_timer_unacked hft (hstate ▸ hne_ss) (by rwa [htimers] at hack)
      syn_probe_unanswered := fun _ hsyn => by
        rw [hprobe_ans]
        rw [hsend] at hsyn
        exact hm.syn_probe_unanswered hft hsyn
      tw_una_max := fun htw => by
        rw [hsend]
        exact hm.tw_una_max (by rw [← hstate]; exact htw)
      tw_probe_clear := fun htw => hka_owed.trans (hm.tw_probe_clear (hstate ▸ htw))
      tw_retransmit_clear := fun htw => by
        rw [htimers]; exact hm.tw_retransmit_clear (hstate ▸ htw)
      settings_reads := by
        obtain ⟨o1, o2, o3⟩ := hm.settings_reads
        obtain ⟨e1, e2, e3⟩ := settingsReads_append_noSettings inc.agreed inc.agreed
          inc.start.isReopened inc.start.isReopened (entries inc.log) [.received x m]
          (by simp [Entry.setting])
        rw [hent_eq, e1, e2, e3, hsettings]
        exact ⟨o1, o2, o3⟩
      crossing_offers := by
        have hset : crossingOptionsSettled (inc.proto ++ [.received x]) =
            crossingOptionsSettled inc.proto := by
          unfold crossingOptionsSettled
          rw [crossingAckSeen_snoc_nonProcess _ _ hne, ourSyns_snoc_received,
            peerSyns_snoc_nonProcess _ _ hne hnc]
        rw [hproto_eq]
        exact crossingOffers_of_same hm.crossing_offers hstate (by rw [hagreed])
          (established_snoc_nonProcess _ _ _ hne) (crossingSyns_snoc_nonProcess _ _ hne) hset
          (ourSyns_snoc_received _ _) (peerSyns_snoc_nonProcess _ _ hne hnc)
      retrans_sync := fun _ hlt => by
        have hlt0 : row.send.una.val < row.send.max.val := by rw [hsend] at hlt; exact hlt
        have hss := hm.snd_sync hft (by omega)
        have hout : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = true :=
          outstanding_una_true_rfc _ _ _ (by rw [hss.1]; rfl) hss.2.1 hss.2.2.1 hlt0 hflt_row.2.2
        obtain ⟨r1, r2, r3, r4⟩ := hm.retrans_sync hft hlt0
        have hsndrx : sndState inc.agreed (proj (entries inc.log ++ [Entry.received x m])) =
            sndState inc.agreed (proj (entries inc.log)) := by
          rw [proj_snoc_received]; exact sndState_snoc_nonProcess _ _ _ hne
        rw [hent_eq, hsend, hretrans, hidle, hout_since, hrr.1 _ hout,
          TcpLayerTopInv.rtoProbeSince_snoc_received_np _ _ x m _ hne hsndrx (hrr.2.1 _ hout)]
        refine ⟨r1, r2, r3, fun hrad hrep => ?_⟩
        rw [hobs.2.2.2.2.2.1] at hrep
        obtain ⟨k, tk, hsame, hreach, hk⟩ := r4 hrad hrep
        have hkl : k < (entries inc.log).length := hsame.1
        refine ⟨k, tk, hrr.2.2.1 _ k hout hsame, ?_, by rw [getElem?_snoc_lt hkl]; exact hk⟩
        rw [take_snoc_of_le (Nat.le_of_lt hkl)]; exact hreach
      rto_sync := fun _ => by
        rw [hent_eq, hrtt, hrr.2.2.2.1]; exact hm.rto_sync hft
      retrans_timer_ge_lastSend := fun _ hne_rt hlt t0 r0 hls => by
        rw [hent_eq, hsend, hrr.2.2.2.2] at hls
        rw [htimers] at hne_rt ⊢
        exact hm.retrans_timer_ge_lastSend hft hne_rt (by rw [hsend] at hlt; exact hlt) t0 r0 hls
      last_send_rto := fun _ he y t0 r0 hout hls => by
        rw [hent_eq, hrr.2.2.2.2] at hls
        rw [hproto_eq, established_snoc_nonProcess _ _ _ hne] at he
        rw [hproto_eq, sndState_snoc_nonProcess _ _ _ hne] at hout
        rw [hent_eq, hrr.2.2.2.1]
        exact hm.last_send_rto hft he y t0 r0 hout hls
      karn_sync := fun _ => by
        obtain ⟨hk1, hk2⟩ := hm.karn_sync hft
        rw [hkarn, hsend, hagreed, hent_eq]
        refine ⟨fun hact_k => ?_, fun hoff hfa i s n hilt hi hss hso y hy1 hy2 hocc => ?_⟩
        · obtain ⟨h1, h2, i, s, n, hilt, hi, ht, hss, hso, hocc⟩ := hk1 hact_k
          refine ⟨h1, h2, i, s, n, by simp; omega, by rw [getElem?_snoc_lt hilt]; exact hi, ht,
            by rw [take_snoc_of_le (Nat.le_of_lt hilt)]; exact hss, ?_, hocc⟩
          unfold sentOnce at hso ⊢
          intro j hjlt hji z mz hj hss' y hy hall
          have hjlt' : j < (entries inc.log).length :=
            (lt_length_of_getElem?_snoc_ne hj (fun heq => by cases heq)).1
          rw [getElem?_snoc_lt hjlt'] at hj
          rw [take_snoc_of_le (Nat.le_of_lt hjlt')] at hss'
          exact hso j hjlt' hji z mz hj hss' y hy (fun l hl1 hl2 => by
            have := hall l hl1 hl2
            rwa [take_snoc_of_le (by omega)] at this)
        · have hlt_i : i < (entries inc.log).length :=
            (lt_length_of_getElem?_snoc_ne hi (fun heq => by cases heq)).1
          rw [getElem?_snoc_lt hlt_i] at hi
          rw [take_snoc_of_le (Nat.le_of_lt hlt_i)] at hss
          have hso0 : sentOnce inc.agreed (entries inc.log) i s := by
            intro j hjlt hji z mz hj hss' y0 hy0 hall
            exact hso j (by simp; omega) hji z mz (by rw [getElem?_snoc_lt hjlt]; exact hj)
              (by rw [take_snoc_of_le (Nat.le_of_lt hjlt)]; exact hss') y0 hy0 (fun l hl1 hl2 => by
                rw [take_snoc_of_le (by omega)]; exact hall l hl1 hl2)
          rcases hk2 hoff hfa i s n hlt_i hi hss hso0 y hy1 hy2 hocc with
            ⟨k, t, r, hik, hkl, hk⟩ | ⟨k, e0, hik, hkl, hk, hmatch_e⟩
          · exact Or.inl ⟨k, t, r, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk⟩
          · refine Or.inr ⟨k, e0, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk, ?_⟩
            cases e0 with
            | sent z mz =>
              rw [take_snoc_of_le (Nat.le_of_lt hkl)]; exact hmatch_e
            | _ => exact hmatch_e
      sent_before := fun _ y hy1 hy2 => by
        unfold textStart at hy1 hy2
        rw [hsend] at hy1 hy2 ⊢
        rw [hsendBuf] at hy2
        rw [hproto_eq, sentBefore_snoc_nonProcess _ _ _ _ hne]
        exact hm.sent_before hft y hy1 hy2
      written_eq := fun _ => by
        unfold textStart; rw [hsend, hsendBuf, hent_eq, hstr_obs.2.1, hstr_obs.2.2.1]
        exact hm.written_eq hft
      send_buf_bytes := fun _ => by
        unfold textStart; rw [hsend, hsendBuf, hent_eq, hstr_obs.1]
        exact hm.send_buf_bytes hft
      recv_buf_bytes := fun _ hne_ss => by
        obtain ⟨rs, hrs, -⟩ := hm.rcv_sync hft (hstate ▸ hne_ss)
        rw [hrecv, hrecvBuf, hrcold, hent_eq, hproto_eq, hstr_obs.2.2.2,
            rcvdData_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs),
            peerOctets_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs),
            acceptedBytes_snoc_nonProcess _ _ _ hne]
        exact hm.recv_buf_bytes hft (hstate ▸ hne_ss)
      recv_early_bytes := fun _ hne_ss => by
        obtain ⟨rs, hrs, -⟩ := hm.rcv_sync hft (hstate ▸ hne_ss)
        rw [hrecv, hrecvBuf, hearly, hproto_eq,
            recvOctets_snoc_nonProcess _ _ _ rs hne hrs (hq rs hrs),
            acceptedBytes_snoc_nonProcess _ _ _ hne]
        exact hm.recv_early_bytes hft (hstate ▸ hne_ss) }

/-! ## Master `TcpTopRel` + `At` + `OnTime` step for non-process open-row arrivals -/

theorem incReopens_snoc_last_nonProcess {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc Msg)} {last : Inc Msg} {x : Rx} {m : RecvMore}
    (hreop : IncReopens cfgOf secret tolPpm (init ++ [last]))
    (hlk : Linked none ((init ++ [last]).map Inc.toConn))
    (hpl : PairsLinked (init ++ [last]))
    (hact : IsNonProcessReply x.d.action)
    (hvalid' : ∀ net, network last.pair = some net →
      ValidTraceUntimed cfgOf secret net tolPpm last.agreed (last.proto ++ [.received x]))
    (htime_prev : ∀ prev ∈ init, ∀ e0, prev.proto.getLast? = some e0 → e0.time ≤ x.t) :
    IncReopens cfgOf secret tolPpm (init ++ [{ last with own := last.own ++ [.entry (.received x m)] }]) := by
  have hne := isNonProcessReply_ne_process hact
  have hne_tl : x.d.action ≠ .toListen := by rcases hact with h | h <;> simp [h]
  let last' : Inc Msg := { last with own := last.own ++ [.entry (.received x m)] }
  have hproto_eq : last'.proto = last.proto ++ [.received x] := by
    show proj (entries (last.carried ++ (last.own ++ [.entry (.received x m)]))) =
      proj (entries (last.carried ++ last.own)) ++ [.received x]
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
  have hown_eq : proj (entries last'.own) = proj (entries last.own) ++ [.received x] := by
    show proj (entries (last.own ++ [.entry (.received x m)])) = _
    rw [entries_snoc_entry, proj_snoc_received]
  -- Walk `init` cleanly down to length 0, 1, 2:
  have hwalk : ∀ (before : Option (Conn Msg)) (xs : List (Inc Msg)),
      IncReopens cfgOf secret tolPpm (xs ++ [last]) →
      Linked before ((xs ++ [last]).map Inc.toConn) →
      PairsLinked (xs ++ [last]) →
      (∀ prev ∈ xs, ∀ e0, prev.proto.getLast? = some e0 → e0.time ≤ x.t) →
      IncReopens cfgOf secret tolPpm (xs ++ [last']) := by
    intro before xs
    induction xs generalizing before with
    | nil => intro _ _ _ _; trivial
    | cons a t ih =>
      intro hr hl hp ht
      cases t with
      | nil =>
        simp only [List.cons_append, List.nil_append] at hr hl hp ⊢
        refine ⟨fun hs net hnet => ?_, trivial⟩
        have hpair_eq : last.pair = a.pair := by
          rcases hp.1 with h1 | ⟨h1 | h1, _⟩
          · exact h1
          · rw [hs] at h1; cases h1
          · rw [hs] at h1; cases h1
        obtain ⟨hv1, _, ⟨xr, yr, tail, hgl_a, hlast_p, ht_y, hbs_y, har_y⟩, hisn, _, hTie⟩ := hr.1 hs net hnet
        refine ⟨hv1, ?_, ⟨xr, yr, tail ++ [.received x], hgl_a, hlast_p, ?_, hbs_y, har_y⟩, ?_, ?_, hTie⟩
        · rw [hproto_eq]; exact hvalid' net (by rw [hpair_eq]; exact hnet)
        · rw [hproto_eq, ht_y]; simp
        · intro iss hiss
          rw [hproto_eq, sndState_snoc_nonProcess _ _ _ hne] at hiss
          exact hisn iss hiss
        · rintro (⟨z, hz, hztl⟩ | ⟨t0, hcl⟩)
          · rw [hproto_eq] at hz; simp at hz; subst hz
            exact absurd hztl hne_tl
          · rw [hproto_eq] at hcl; simp at hcl
      | cons b t' =>
        cases t' with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hr hl hp ⊢
          refine ⟨fun hs net hnet => ?_, ?_⟩
          · obtain ⟨hv1, hv2, hhead, hisn, htl, hTie⟩ := hr.1 hs net hnet
            by_cases hres : last.start.isResumed = true
            · obtain ⟨r_flag, hr_eq⟩ : ∃ r, last.start = .resumed r := by
                cases hs0 : last.start <;> simp [Start.isResumed, hs0] at hres ⊢
              have hpair_ab : b.pair = a.pair := by
                rcases hp.1 with h1 | ⟨h1 | h1, _⟩
                · exact h1
                · rw [hs] at h1; cases h1
                · rw [hs] at h1; cases h1
              have hpair_bl : last.pair = b.pair := by
                rcases hp.2.1 with h1 | ⟨h1 | h1, _⟩
                · exact h1
                · rw [hr_eq] at h1; cases h1
                · rw [hr_eq] at h1; cases h1
              have hfol_l : Follows (some a.toConn) b.toConn last.toConn := hl.2.1
              have hcar_l : last.carried = resumeCarried a.log b.own ∧ last.agreed = a.agreed := by
                obtain ⟨_, _, hmatch⟩ := hfol_l
                rw [show last.toConn.start = .resumed r_flag from hr_eq] at hmatch
                obtain ⟨b0, hb0, hcar, hag, -⟩ := hmatch
                obtain rfl := Option.some.inj hb0
                exact ⟨hcar, hag⟩
              have hfol_b : Follows before a.toConn b.toConn := hl.1
              have ha_drop : proj (entries a.log.dropLast) = a.proto.dropLast := by
                obtain ⟨_, _, hmb⟩ := hfol_b
                rw [show b.toConn.start = .reopened from hs] at hmb
                obtain ⟨xr, _, mr, hgl_a, _⟩ := hmb
                have hne_a : a.log ≠ [] := by intro h0; rw [h0] at hgl_a; simp at hgl_a
                have hsp : a.log = a.log.dropLast ++ [.entry (.received xr mr)] := by
                  have h1 := List.dropLast_append_getLast hne_a
                  have h2 := List.getLast?_eq_some_getLast hne_a
                  rw [hgl_a] at h2
                  have hlast_eq := Option.some.inj h2
                  rw [hlast_eq]; exact h1.symm
                have hp_sp : a.proto = proj (entries a.log.dropLast) ++ [.received xr] := by
                  show proj (entries a.log) = _
                  conv_lhs => rw [hsp, entries_snoc_entry, proj_snoc_received]
                rw [hp_sp, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp
              have hres_eq : proj (entries (resumedOwn [last'.toConn])) = proj (entries last.own) ++ [.received x] := by
                simp only [resumedOwn, show last'.toConn.start.isResumed = true from hres, ↓reduceIte]
                exact hown_eq
              simp only [List.map_cons, List.map_nil]
              rw [hres_eq]
              refine ⟨hv1, hv2, hhead, hisn, fun hzb => ⟨?_, ?_⟩, hTie⟩
              · have htot : a.proto.dropLast ++ (proj (entries last.own) ++ [.received x]) = last.proto ++ [.received x] := by
                  have carriedProjection : proj (entries last.carried) = a.proto.dropLast := by
                    rw [hcar_l.1, resumeCarried_proj, ha_drop]
                  rw [← List.append_assoc, ← carriedProjection]
                  show proj (entries last.carried) ++ proj (entries last.own) ++ [.received x] =
                    proj (entries (last.carried ++ last.own)) ++ [.received x]
                  rw [entries_append, proj_append]
                rw [htot, ← hcar_l.2]
                exact hvalid' net (by rw [hpair_bl, hpair_ab]; exact hnet)
              · intro last_b hglb e he
                rcases List.mem_append.mp he with he | he
                · have hres0 : proj (entries (resumedOwn [last.toConn])) = proj (entries last.own) := by
                    simp only [resumedOwn, show last.toConn.start.isResumed = true from hres, ↓reduceIte]
                  exact (htl hzb).2 last_b hglb e (by simp only [List.map_cons, List.map_nil, hres0]; exact he)
                · simp only [List.mem_singleton] at he; subst he
                  exact ht b (by simp) last_b hglb
            · have hres_eq : resumedOwn [last'.toConn] = resumedOwn [last.toConn] := by
                simp [resumedOwn, show last'.toConn.start.isResumed = false from Bool.eq_false_iff.mpr hres,
                  show last.toConn.start.isResumed = false from Bool.eq_false_iff.mpr hres]
              simp only [List.map_cons, List.map_nil]
              rw [hres_eq]; exact hr.1 hs net hnet
          · exact ih (some a.toConn) hr.2 hl.2 hp.2 (fun prev hprev => ht prev (List.mem_cons_of_mem _ hprev))
        | cons c t'' =>
          simp only [List.cons_append] at hr hl hp ⊢
          refine ⟨hr.1, ih (some a.toConn) hr.2 hl.2 hp.2 (fun prev hprev => ht prev (List.mem_cons_of_mem _ hprev))⟩
  exact hwalk none init hreop hlk hpl htime_prev

set_option maxHeartbeats 600000 in
/-- Master `TcpTopRel` + `At` + `OnTime` preservation for any non-`.process`,
non-ending arrival (`IsNonProcessReply`: `.replyAck` or `.dropSilent`) on an
open data row `at_`, updating only `s.clock` and slot `at_` to `row'`. -/
theorem arrive_nonProcess_step_rel_of_tcb {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ .TimeWait)
    (hopen : phase inc.agreed inc.proto ≠ .start ∨
      listens inc.log = false ∧ activeOpen inc.log = true)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : IsNonProcessReply x.d.action)
    (hnc : crossingSynAck inc.proto x = false)
    (hq : ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.queued = rs.queued)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x)
    -- Host-state update on `s'`:
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row'))
    -- Row-field preservation on `row'`:
    (hstate : row'.state = row.state)
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hbound : row'.bound = row.bound)
    (hsend : row'.send = row.send)
    (hrecv_f : row'.recv = row.recv)
    (hsendBuf : row'.send_buffer = row.send_buffer)
    (hrecvBuf : row'.recv_buffer = row.recv_buffer)
    (hearly : row'.early = row.early)
    (hsettings : row'.settings = row.settings)
    (hrcold : row'.recv_cold = row.recv_cold)
    (hscold : row'.send_cold = row.send_cold)
    (hsacked : row'.sacked = row.sacked)
    (hagreed : row'.agreed = row.agreed)
    (hnagle : row'.nagle = row.nagle)
    (hcc : row'.cc = row.cc)
    (hretrans : row'.retrans = row.retrans)
    (hut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (hut_at : row'.user_timeout_at = row.user_timeout_at)
    (hka_at : row'.keep_alive_at = row.keep_alive_at)
    (hka_owed : row'.keep_alive_owed = row.keep_alive_owed)
    (hidle : row'.idle = row.idle)
    (hprobes : row'.probes_unanswered = row.probes_unanswered)
    (hprobe_ans : row'.probe_answered = row.probe_answered)
    (hreports : row'.reports = row.reports)
    (htos : row'.tos = row.tos)
    (hhop : row'.hop_limit = row.hop_limit)
    (hopened : row'.opened = row.opened)
    (hcong : row'.congestion = row.congestion)
    (hkarn : row'.karn = row.karn)
    (htimers : row'.timers = row.timers)
    (hreset : row'.reset = row.reset)
    (htw_at_far : row'.tw_at_far = row.tw_at_far)
    (hreopen : row'.reopen = row.reopen)
    (hrtt : row'.rtt = row.rtt)
    (hrtt_cfg : row'.rtt_config = row.rtt_config)
    (hack_delay : row'.ack_delay_ms = row.ack_delay_ms)
    (htx_base : row'.tx_base_sum = row.tx_base_sum)
    (htx_max : row'.tx_max_len = row.tx_max_len)
    (hka_from : row'.keep_alive_from = row.keep_alive_from)
    (hout_since : row'.outstanding_since = row.outstanding_since)
    (hlast_heard : row'.last_heard = row.last_heard)
    (hoffer_ts : row'.offer_timestamps = row.offer_timestamps)
    (hecn_en : row'.ecn.enabled = row.ecn.enabled)
    (hhas_rxw : row'.has_rx_ack_window = row.has_rx_ack_window)
    (hlast_rxw : row'.last_rx_ack_window = row.last_rx_ack_window)
    (hecn_cwr : row'.ecn.cwr_owed = row.ecn.cwr_owed)
    (hecn_red : row'.ecn.reduced_until = row.ecn.reduced_until)
    (hecn_hold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hchal : row'.challenge.count.val ≤ row'.settings.challenge_limit.val)
    (hnow' : row'.now.val ≤ s'.clock.val)
    (hnow_ge : row.now.val ≤ row'.now.val)
    (hdef' : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hcold' : ColdMaskSound row')
    (howes_mono : row.owes = true → row'.owes = true)
    (hack_mono : row.ack_owed = true → row'.ack_owed = true)
    (hreply_owes : x.d.action = .replyAck → RowReadyOrDeferred row')
    (hreply_ack : x.d.action = .replyAck → row'.ack_owed = true)
    (hts_sync' : row'.agreed.stamps = conn.Stamps.On →
      ∀ tc, tsState inc.agreed (inc.proto ++ [.received x]) = some tc →
        tc.st.tsRecent = UInt32.ofNat row'.ts_recent.val ∧
        tc.st.lastAckSent = UInt32.ofNat row'.last_ack_sent.val ∧
        tc.lastRecordMs = row'.recv_cold.ts_recent_at.val ∧
        (tc.st.tsRecentValid = false →
          TcpProtoSpec.tsIdleLimitMs < row'.now.val - row'.recv_cold.ts_recent_at.val) ∧
        row'.last_ack_sent.val ≤ row'.recv.next.val ∧
        row'.recv.edge.val - row'.last_ack_sent.val ≤ 1073741824)
    (hece_sync' : eceOn (inc.proto ++ [.received x]) = true ↔ row'.ecn.ece_owed = true)
    (hisn : row'.isn = row.isn := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let nm := slotRecordId at_ row
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩)
    TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ [.below b]) ∧
    r.At t [ev] ∧
    OnTime r l [ev] t t := by
  intro r t nm ev
  have hne := isNonProcessReply_ne_process hact
  have hne_cl : row.state ≠ .Closed := fun h => by rw [h] at hft; exact False.elim hft
  have hnot_lis : row.state ≠ .Listen := fun h => by rw [h] at hft; exact False.elim hft
  have hclk := hrel.clock_inv
  have hq_inv := hrel.host_queue
  have ht_val : t = max now.val s.clock.val := by
    show (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val := hclk.clock_eq.symm
    change max now.val ((tcpHostForm config.receive_bytes key).latest l) = max now.val s.clock.val
    rw [hlat]
  have hle_l : r.latest l ≤ t := latest_le_clock l now
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hslot_at' : SlotSome mem s' at_ row' := by
    obtain ⟨n, hn, hlt, _⟩ := hslot; exact ⟨n, by rw [hs'_cnt]; exact hn, hlt, hs'_at⟩
  have hslot_rel : ∀ i r0, SlotSome mem s' i r0 → (i = at_ ∧ r0 = row') ∨ (i ≠ at_ ∧ SlotSome mem s i r0) := by
    intro i r0 ⟨n, hn, hlt, hr⟩
    by_cases hi : i = at_
    · subst hi; rw [hs'_at] at hr; exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
    · rw [hs'_other i hi] at hr; exact Or.inr ⟨hi, n, by rw [← hs'_cnt]; exact hn, hlt, hr⟩
  have hslot_fwd : ∀ i r0, SlotSome mem s i r0 → (i = at_ ∧ r0 = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r0) := by
    intro i r0 ⟨n, hn, hlt, hr⟩
    by_cases hi : i = at_
    · subst hi; obtain ⟨_, _, _, hr0⟩ := hslot; rw [hr0] at hr
      exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
    · exact Or.inr ⟨hi, n, by rw [hs'_cnt]; exact hn, hlt, by rw [hs'_other i hi]; exact hr⟩
  have hrec_id' : slotRecordId at_ row' = nm := by
    simp only [nm, slotRecordId, hgen]
  have hother_id_ne : ∀ i (r0 : conn.Conn Bf Rn), i ≠ at_ → slotRecordId i r0 ≠ nm := by
    intro i r0 hi heq
    have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) =
        { row := at_, generation := row.generation } := tcpNameId_inj heq
    exact hi (congrArg fictionet_interface_streams.tcp.TcpName.row h1)
  have hflt_at : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    have hwf0 := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    have hiss_le : row.send.iss.val ≤ row.send.una.val := hwf0.2.1
    have huna_le : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf0.2.2.1 hwf0.2.2.2.1
    have hmax_le : row.send.max.val - row.send.una.val ≤ 1073741826 := hwf0.2.2.2.2.2.1
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hmatch0.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1]
      rw [UInt32.toNat_sub]
      simp only [ofNat32, Nat.reducePow]
      omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnil := hmatch0.unsent_syn_no_syns hft heq_im
      have hnone := sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil.1
      rw [hnone] at hiss_some; cases hiss_some
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.received x m)] }
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc'] else cs n
  have hproto_inc' : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)]))) =
      proj (entries (inc.carried ++ inc.own)) ++ [.received x]
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
  have hent_inc' : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, entries_snoc_entry]
  -- 1. `inc'.Ok`:
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hmatch0.in_names
  have hinc_ok0 : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
  have hinc'_ok : inc'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    obtain ⟨net, hnet, hown_ok, htr0⟩ := hinc_ok0
    refine ⟨net, hnet, ?_, ?_⟩
    · intro e0 he0
      simp only [inc', List.mem_append, List.mem_singleton] at he0
      rcases he0 with he0 | rfl
      · exact hown_ok e0 he0
      · trivial
    · have hvalid0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed inc.proto :=
        htr0.2.2.2.2.1
      have htime_tr : ∀ y ∈ entries inc.log, y.time ≤ x.t := by
        intro y hy
        have h1' := inc_entries_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem y hy
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t
      have htime_p : ∀ last0, inc.proto.getLast? = some last0 → last0.time ≤ x.t := by
        intro last0 hl0
        have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem last0
          (List.mem_of_getLast? hl0)
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t
      have hports' : ConnectionPortsOk (inc.proto ++ [.received x]) := by
        have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hmatch0.in_names inc hinc_mem
        unfold ConnectionPortsOk; dsimp only
        have hall : ∀ q ∈ (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
            | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
            | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
            | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
          intro q hq
          obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
          rcases List.mem_append.mp he with he | he
          · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
            cases en with
            | sent s n =>
              simp [Entry.event?] at hev; subst hev
              simp only [Option.some.injEq] at hfe
              have h1 := hp_mem.1 s n hen; rw [← hfe, h1.1, h1.2.1]
            | received r m0 =>
              simp [Entry.event?] at hev; subst hev
              simp only [Option.some.injEq] at hfe
              have h1 := hp_mem.2 r m0 hen; rw [← hfe, h1.1, h1.2.1]
            | wire w =>
              simp [Entry.event?] at hev; subst hev
              have hsh := htr0.1 (.wire w) hen
              cases w <;> simp at hsh hfe
            | user _ uc =>
              cases uc <;> simp [Entry.event?] at hev
              subst hev; simp at hfe
            | _ => simp [Entry.event?] at hev
          · simp only [List.mem_singleton] at he; subst he
            simp only [Option.some.injEq] at hfe
            rw [← hfe, hfits.1, hfits.2.1]
        intro a ha b hb; rw [hall a ha, hall b hb]
      have hss := hmatch0.state_sync hft
      have hntw_p : timeWait inc.agreed inc.proto = false := by
        rw [hss.1]; cases hs : row.state <;> first | exact absurd hs hnot_tw | rfl
      have hnla_p : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
        rw [hss.2.2.1, hss.2.2.2]; cases hs : row.state <;> simp
      have hvalid' := validTraceUntimed_snoc_nonProcess_open hvalid0 hmatch0.not_ended
        hmatch0.not_awaiting_rst hmatch0.not_pending_abort hnla_p hntw_p
        hports' rfl htime_p hne hnc (hrecv net hnet)
      have hloc_net : m.localAddress = net.localAddress := by
        rw [hfits.2.2]
        unfold network at hnet
        cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
          simp [hla, hra] at hnet
        · subst hnet; rfl
        · subst hnet; rfl
      rw [show entries inc'.toConn.log = entries inc.log ++ [.received x m] from hent_inc']
      exact endpointTraceUntimed_snoc_nonProcess htr0 hmatch0.no_pending_obl
        hmatch0.not_ended hntw_p hchallenge htime_tr hvalid' hloc_net hretRoute hmatch0.no_abort_call hne
        (fun _ _ hr => by rcases hact with h | h <;> rw [h] at hr <;> cases hr) hflt_at
  -- 2. `HostReads` on `toHostLog (l ++ [ev])`:
  have hreop_nm' : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc']) :=
    incReopens_snoc_last_nonProcess
      (by rw [← hcs_nm]; exact hrec_nm.2.2.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.1)
      (by rw [← hcs_nm]; exact hrec_nm.2.2.1)
      hact
      (fun net hnet => by
        obtain ⟨net0, hnet0, _, htr'⟩ := hinc'_ok
        rw [show inc'.pair = inc.pair from rfl, hnet] at hnet0
        obtain rfl := Option.some.inj hnet0
        have h := htr'.2.2.2.2.1
        rw [show proj (entries inc'.log) = inc.proto ++ [.received x] from hproto_inc'] at h
        exact h)
      (fun prev hprev e0 he0 => by
        have hmem_p : prev ∈ cs nm := by rw [hcs_nm]; exact List.mem_append_left _ hprev
        have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names prev hmem_p e0
          (List.mem_of_getLast? he0)
        rw [hxt]; exact Nat.le_trans h1' hnow_le_t)
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [toHostLog_append]
    exact hostReads_snoc_conn_received_of_tcb hR hmatch0.in_names hcs_nm hmatch0.not_ended hopen
      (fun ev0 hev0 te hte => Nat.le_trans (hclk.host_time_le ev0 hev0 te hte) (by rw [hxt]; exact hnow_le_t))
      hinc'_ok hfits ⟨by rcases hact with h | h <;> simp [h], by rcases hact with h | h <;> simp [h]⟩
      hreop_nm' hdispatch
  -- 3. `ClockInv`:
  have hev_time : ev.time = some t := by
    simp only [ev, CallsEv.time, HostEv.time, Ev.time, Entry.time, hxt]; rfl
  have hlat' : r.latest (l ++ [ev]) = t := latest_snoc_at hle_l hev_time
  have hnd' : NonDecreasing (l ++ [ev]) := by
    refine nonDecreasing_snoc (t := t) hclk.non_decreasing
      (fun e0 he0 te hte => time_le_clock_of_mem (receiveBytes := config.receive_bytes) (key := key) now he0 hte) ?_
    intro te hte
    simp only [ev, CallsEv.time, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hte
    exact hte.symm.trans hxt
  have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) :=
    { key_eq := by rw [hs'_key]; exact hclk.key_eq
      non_decreasing := hnd'
      clock_eq := by rw [hs'_clk, hlat', ht_val]
      host_time_le := fun e0 he0 ta hta => by
        rw [toHostLog_append, List.mem_append] at he0
        rcases he0 with he0 | he0
        · exact Nat.le_trans (hclk.host_time_le e0 he0 ta hta) (by rw [hs'_clk]; omega)
        · simp only [ev, toHostLog, List.mem_singleton] at he0; subst he0
          simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
          rw [← hta, hxt]
          change t ≤ s'.clock.val
          rw [ht_val, hs'_clk]
      owed_cap_pos := by rw [hs'_owed]; exact hclk.owed_cap_pos
      owed_cap_ok := by rw [hs'_owed]; exact hclk.owed_cap_ok
      owed_len_le := by rw [hs'_owed, hs'_len]; exact hclk.owed_len_le
      owed_start_lt := by rw [hs'_owed, hs'_start]; exact hclk.owed_start_lt
      turn_bound := fun n hn hpos => by rw [hs'_turn]; exact hclk.turn_bound n (by rw [← hs'_cnt]; exact hn) hpos
      deferred_clock := fun hdm => by
        rw [hs'_da, hs'_clk]; exact Nat.le_trans (hclk.deferred_clock (by rw [← hs'_dm]; exact hdm)) (by omega)
      row_now_le := fun i r0 hs' => by
        rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst hi_eq; subst hr_eq; exact hnow'
        · exact Nat.le_trans (hclk.row_now_le i r0 hs) (by rw [hs'_clk]; omega)
      row_ecn_hold_clock := fun i r0 hs' => by
        rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst hi_eq; subst hr_eq
          exact (hclk.row_ecn_hold_clock i row hslot).of_frame hstate
            (fun h => hecn_hold.symm.trans h) (congrArg conn.Timers.retransmit htimers)
            (by rw [hs'_clk]; omega)
        · exact (hclk.row_ecn_hold_clock i r0 hs).clock_mono (by rw [hs'_clk]; omega) }
  -- 4. `HostQueueInv`:
  have howed_l' : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    obtain ⟨ost, host, -⟩ := hq_inv.owed_match
    rw [show owedFrom OwedState.empty l = some ost from host]
    simp [owedFrom, HostCalls.owedStep, ev, noDeferredReply]
  have hprs_l' : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    obtain ⟨prs, hprs, -⟩ := hq_inv.pending_reports_match
    rw [show pendingReportsFrom [] l = some prs from hprs]
    simp [pendingReportsFrom, reportsStep, ev]
  have hq' : HostQueueInv mem laws s' (l ++ [ev]) := by
    obtain ⟨ost, host, hlen_ost, hrep_ost, hnodup_ab, hab_fwd, hab_bwd⟩ := hq_inv.owed_match
    obtain ⟨prs, hprs, hnodup_prs, hpend_iff, hprs_iff⟩ := hq_inv.pending_reports_match
    refine ⟨⟨ost, by rw [howed_l']; exact host, by rw [hs'_len]; exact hlen_ost,
        fun k hk => by rw [hs'_owed, hs'_start]; exact hrep_ost k (by rw [← hs'_len]; exact hk),
        hnodup_ab, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nm0 entry hmem
      obtain ⟨i, r0, ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hsi, hrid, hrst, hom⟩ := hab_fwd nm0 entry hmem
      rcases hslot_fwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
      · subst i; subst r0
        exact ⟨at_, row', ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hslot_at', by rw [hrec_id']; exact hrid, by rw [hreset]; exact hrst, hom⟩
      · exact ⟨i, r0, ends0, seq0, tos0, hop0, tsp0, tsv0, tse0, hsi', hrid, hrst, hom⟩
    · intro i r0 ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hsi hrst
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hrec_id']; exact hab_bwd at_ row ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hslot (by rw [← hreset]; exact hrst)
      · exact hab_bwd i r0 ends0 seq0 tos0 hop0 tsp0 tsv0 tse0 hsi0 hrst
    · rintro ⟨i, r0, hsi, hne0, hdef0⟩
      rw [hs'_dm]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        exact hq_inv.deferred_rows_sync ⟨at_, row, hslot, by rw [← hstate]; exact hne0, by rw [← hdef']; exact hdef0⟩
      · exact hq_inv.deferred_rows_sync ⟨i, r0, hsi0, hne0, hdef0⟩
    · intro i r0 hsi hne0 hdef0
      rw [hs'_da]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hrec_id']
        exact List.mem_append_left _ (hq_inv.deferred_row_logged at_ row hslot
          (by rw [← hstate]; exact hne0) (by rw [← hdef']; exact hdef0))
      · exact List.mem_append_left _ (hq_inv.deferred_row_logged i r0 hsi0 hne0 hdef0)
    · intro hdo; rw [hs'_len]; exact hq_inv.deferred_owed_imp (by rw [← hs'_dm]; exact hdo)
    · rw [hs'_dm]; exact hq_inv.deferred_mask_bits
    · intro hdm0; rw [hs'_da]; exact hq_inv.deferred_at_far (by rw [← hs'_dm]; exact hdm0)
    · intro hro i r0 hsi
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hreports]; exact hq_inv.reports_owed_sound (by rw [← hs'_rep]; exact hro) at_ row hslot
      · exact hq_inv.reports_owed_sound (by rw [← hs'_rep]; exact hro) i r0 hsi0
    · intro hadv i r0 hsi
      have hadv0 : s.advice_owed = false := by rw [← hs'_adv]; exact hadv
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hretrans]; exact hq_inv.advice_owed_sound hadv0 at_ row hslot
      · exact hq_inv.advice_owed_sound hadv0 i r0 hsi0
    · refine ⟨prs, by rw [hprs_l']; exact hprs, hnodup_prs, fun i r0 hsi => ?_, fun nm0 rp => ?_⟩
      · rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
        · subst i; subst r0
          unfold rowPendingReports; rw [hreports]; exact hpend_iff at_ row hslot
        · exact hpend_iff i r0 hsi0
      · rw [hprs_iff nm0 rp]
        constructor
        · rintro ⟨i, r0, hsi, hrid, hrp⟩
          rcases hslot_fwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
          · subst i; subst r0
            exact ⟨at_, row', hslot_at', by rw [hrec_id']; exact hrid, by unfold rowPendingReports; rw [hreports]; exact hrp⟩
          · exact ⟨i, r0, hsi', hrid, hrp⟩
        · rintro ⟨i, r0, hsi, hrid, hrp⟩
          rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
          · subst i; subst r0
            exact ⟨at_, row, hslot, by rw [hrec_id'] at hrid; exact hrid, by unfold rowPendingReports at hrp; rw [hreports] at hrp; exact hrp⟩
          · exact ⟨i, r0, hsi0, hrid, hrp⟩
  -- 5. `RowMatchesInc` for `row'` and unchanged other rows:
  have hflt_row : row.send.iss.val ≤ row.send.una.val ∧ row.send.una.val ≤ row.send.max.val ∧
      row.send.max.val - row.send.una.val ≤ 1073741826 := by
    have hwf0 := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    exact ⟨hwf0.2.1, Nat.le_trans hwf0.2.2.1 hwf0.2.2.2.1, hwf0.2.2.2.2.2.1⟩
  have hrwin : row.recv.edge.val - row.recv.next.val ≤ 1073741824 :=
    ((hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrn : row.state ≠ .SynSent → ∀ rs, receiveState inc.agreed inc.proto = some rs → x.d.rcvNxt = rs.next := by
    intro hne_ss rs hrs
    obtain ⟨net0, hnet0, _, _⟩ := (hR.1 nm hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
    have hsy : synced inc.agreed inc.proto = true := by
      unfold synced; rw [hmatch0.phase_eq]; unfold rowPhase
      cases hst : row.state <;> simp [hst, HasFourTuple] at hft hne_ss ⊢
    have hro := ((hrecv net0 hnet0).2.2.2.2.2.2.2.2.2.2 hsy).2.1
    unfold RcvNxtOk at hro; rw [hrs] at hro; exact hro
  have hreply_ne_ss : x.d.action = .replyAck → row.state ≠ .SynSent := by
    intro hrep hss
    obtain ⟨net0, hnet0, -, -⟩ := hrec_nm.2.2.2.2.2.2.2.2 inc hinc_mem
    have haok := (hrecv net0 hnet0).2.2.2.2.2.2.2.1
    have hph_ss : phase inc.agreed inc.proto =
        if row.send.iss.val < row.send.max.val then .synSent else .start := by
      have hp := hmatch0.phase_eq
      unfold rowPhase at hp
      rwa [hss] at hp
    unfold ActionOk at haok
    rw [hph_ss, hrep] at haok
    by_cases sent : row.send.iss.val < row.send.max.val
    · simp only [ite_eq_left sent] at haok
      split_ifs at haok; simp at haok
    · simp only [ite_eq_right sent] at haok
      split_ifs at haok; simp at haok
  have hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc' :=
    rowMatchesInc_snoc_nonProcess_open (bufLaw laws) (runsLaw laws) hft hmatch0 hact hnc hq hflt_at
      hflt_row hrwin hrn hack_mono (fun hrep => ⟨hreply_ack hrep, hreply_ne_ss hrep⟩)
      hstate hends hbound hsend hrecv_f hsendBuf hrecvBuf hearly hsettings hrcold hscold hagreed hnagle hretrans hut_ms hka_ms htos hhop
      hopened hreopen hcong hcc hkarn htimers hrtt hidle hprobes hprobe_ans hlast_heard hka_from hka_owed hout_since
      hoffer_ts hecn_en hhas_rxw hlast_rxw hnow_ge hecn_cwr hecn_red hecn_hold hts_sync' hece_sync'
  have hnames_eq : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [toHostLog_append, names_append, List.mem_append]
    simp only [ev, toHostLog, names, List.mem_singleton]
    exact ⟨fun h0 => h0.elim id (fun heq => heq ▸ hmatch0.in_names), Or.inl⟩
  have hmatch_other : ∀ i r0 inc0, i ≠ at_ →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId i r0) r0 inc0 := by
    intro i r0 inc0 hne_i hm0
    have hsub_eq : subLog (slotRecordId i r0) (toHostLog (l ++ [ev])) =
        subLog (slotRecordId i r0) (toHostLog l) := by
      rw [toHostLog_append, subLog_append]
      have hne_id : nm ≠ slotRecordId i r0 := (hother_id_ne i r0 hne_i).symm
      simp [ev, toHostLog, subLog, hne_id]
    exact { hm0 with
      in_names := (hnames_eq _).mpr hm0.in_names
      listen_sync := fun hlis => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm0.listen_sync hlis
        refine ⟨h1, h2, h3, ?_, h5, by rw [hsub_eq]; exact h6⟩
        simp only [toHostLog_append, ev, toHostLog]
        rw [awaitsAt_snoc_nonOpen (slotRecordId i r0) nm (toHostLog l) _ rfl]; exact h4
      syn_recv_listen_carried := fun h1 h2 h3 => by
        obtain ⟨hstart, hlistens, hlisten, hproj, hbound, hentries, htrace⟩ :=
          hm0.syn_recv_listen_carried h1 h2 h3
        refine ⟨hstart, hlistens, hlisten, hproj, ?_, hentries, htrace⟩
        simp only [toHostLog_append, ev, toHostLog]
        rw [awaitsAt_snoc_nonOpen (slotRecordId i r0) nm (toHostLog l) _ rfl]
        exact hbound }
  -- 6. `RowsInv`:
  have hreop_clean' : ∀ nm0 ∈ names (toHostLog (l ++ [ev])), ∀ inc0 ∈ cs' nm0,
      ∀ y m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y m0))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro nm0 hnm0 inc0 hinc0 y m0 hcar
    have hnm_l := (hnames_eq nm0).mp hnm0
    by_cases heq : nm0 = nm
    · subst heq
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hp | rfl
      · exact hRows.reopen_no_syn_data _ hnm_l inc0 (by rw [hcs_nm]; exact List.mem_append_left _ hp) y m0 hcar
      · exact hRows.reopen_no_syn_data _ hnm_l inc hinc_mem y m0 hcar
    · simp only [cs', heq, ↓reduceIte] at hinc0
      exact hRows.reopen_no_syn_data _ hnm_l inc0 hinc0 y m0 hcar
  -- `inc'` ends in a `.replyAck` / `.dropSilent` arrival, so it does not return to LISTEN.
  have hns_inc' : nextStart inc'.toConn = .fresh := by
    unfold nextStart
    rw [show inc'.toConn.proto = inc.proto ++ [.received x] from hproto_inc',
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    rcases hact with h | h <;> simp [h]
  have hls' : ∀ nm0 ∈ names (toHostLog (l ++ [ev])), ∀ inc0 ∈ cs' nm0,
      nextStart inc0.toConn = .listen →
        proj (entries (startPrefix inc0.agreed inc0.log)) = [] := by
    intro nm0 hnm0 inc0 hinc0 hns
    have hnm_l := (hnames_eq nm0).mp hnm0
    by_cases heq : nm0 = nm
    · subst heq
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hp | rfl
      · exact hRows.listen_start_clean _ hnm_l inc0 (by rw [hcs_nm]; exact List.mem_append_left _ hp) hns
      · rw [hns_inc'] at hns; cases hns
    · simp only [cs', heq, ↓reduceIte] at hinc0
      exact hRows.listen_start_clean _ hnm_l inc0 hinc0 hns
  have hRows' : RowsInv mem laws config key s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreop_clean', hls', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨n, hc, hle⟩ := hRows.count_ok; exact ⟨n, by rw [hs'_cnt]; exact hc, hle⟩
    · intro i r0 g hs' hnm
      have hnm_l := (hnames_eq _).mp hnm
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hgen]; exact hRows.gen_mono at_ row g hslot hnm_l
      · exact hRows.gen_mono i r0 g hs hnm_l
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hcold'
      · exact hRows.cold_mask_sound i r0 hs
    · intro i r0 hs' hne0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hreset]; exact hRows.live_no_reset at_ row hslot (hstate ▸ hne0)
      · exact hRows.live_no_reset i r0 hs hne0
    · intro i r0 hs' hne0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hreports]; exact hRows.live_no_close_report at_ row hslot (hstate ▸ hne0)
      · exact hRows.live_no_close_report i r0 hs hne0
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate, hsend]; exact hRows.est_fin_none at_ row hslot
      · exact hRows.est_fin_none i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate, hrecv_f]; exact hRows.est_recv_fin at_ row hslot
      · exact hRows.est_recv_fin i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hrecvBuf]; exact hRows.rx_shift_eq at_ row hslot
      · exact hRows.rx_shift_eq i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hretrans]; exact hRows.retrans_limits_wf at_ row hslot
      · exact hRows.retrans_limits_wf i r0 hs
    · intro i r0 hs' hft0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate, hsend]; exact hRows.syn_una_iss_sync at_ row hslot hft
      · exact hRows.syn_una_iss_sync i r0 hs hft0
    · intro i r0 hs' hft0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hends, hscold]; exact hRows.ts_offset_sync at_ row hslot hft
      · exact hRows.ts_offset_sync i r0 hs hft0
    · intro i r0 hs' hft0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate, hagreed]; exact hRows.receive_shift_sync at_ row hslot hft
      · exact hRows.receive_shift_sync i r0 hs hft0
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hstate, hsend, hrecv_f, hrecvBuf, hearly, hagreed]; exact hRows.pre_sync_clean at_ row hslot
      · exact hRows.pre_sync_clean i r0 hs
    · intro i r0 hs' hft0
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; unfold textStart; rw [hsend, hsendBuf]; exact hRows.send_max_le_buf at_ row hslot hft
      · exact hRows.send_max_le_buf i r0 hs hft0
    · intro nm0 hnm0 inc0 hinc0 hcr
      have hnm_l := (hnames_eq nm0).mp hnm0
      by_cases heq : nm0 = nm
      · subst heq
        simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
        rcases hinc0 with hp | rfl
        · exact hRows.all_syns_ws _ hnm_l inc0 (by rw [hcs_nm]; exact List.mem_append_left _ hp) hcr
        · rw [hproto_inc'] at hcr ⊢
          have hcr0 : crossingSyns inc.proto = false := by
            rw [crossingSyns_snoc_nonProcess _ _ hne] at hcr; exact hcr
          rw [ourSyns_snoc_received, peerSyns_snoc_nonProcess _ _ hne hnc]
          exact hRows.all_syns_ws _ hnm_l inc hinc_mem hcr0
      · simp only [cs', heq, ↓reduceIte] at hinc0
        exact hRows.all_syns_ws _ hnm_l inc0 hinc0 hcr
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
      · subst i; subst r0
        have hwf0 := hRows.slot_wf at_ row hslot
        have hgl_at : (cs' (slotRecordId at_ row')).getLast? = some inc' := by
          rw [hrec_id']; simp [cs', inc']
        refine ⟨by rw [hrecvBuf]; exact hwf0.1, by rw [hsendBuf]; exact hwf0.2.1,
          by rw [hrecvBuf]; exact hwf0.2.2.1, by rw [hsendBuf]; exact hwf0.2.2.2.1,
          by rw [hearly]; exact hwf0.2.2.2.2.1, by rw [hsacked]; exact hwf0.2.2.2.2.2.1,
          by
            change TcpLayerSackInv.RunsInv (runsLaw laws) row'.sacked row'.send.una.val row'.send.max.val
            rw [hsacked, hsend]
            exact hwf0.2.2.2.2.2.2.1,
          by rw [hrecv_f, hearly, hrecvBuf]; exact hwf0.2.2.2.2.2.2.2.1,
          by rw [hack_delay]; exact hwf0.2.2.2.2.2.2.2.2.1,
          hchal,
          by rw [hka_ms]; exact hwf0.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hut_ms]; exact hwf0.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hidle, hka_ms, hut_ms]; exact hwf0.2.2.2.2.2.2.2.2.2.2.2.2.1,
          fun hcl => absurd (hstate ▸ hcl) hne_cl,
          fun hlis => absurd (hstate ▸ hlis) hnot_lis,
          fun _ => ?_⟩
        have hfw := hwf0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        obtain ⟨_, _, _, hgen_pos⟩ := hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨by rw [hsend]; exact hfw.1, by rw [hsend]; exact hfw.2.1,
          by rw [hsend]; exact hfw.2.2.1, by rw [hsend]; exact hfw.2.2.2.1,
          by rw [hsend]; exact hfw.2.2.2.2.1, by rw [hsend]; exact hfw.2.2.2.2.2.1,
          by rw [hsend]; exact hfw.2.2.2.2.2.2.1, by rw [hsend]; exact hfw.2.2.2.2.2.2.2.1,
          by rw [hagreed]; exact hfw.2.2.2.2.2.2.2.2.1, by rw [hagreed]; exact hfw.2.2.2.2.2.2.2.2.2.1,
          by rw [hrecv_f]; exact hfw.2.2.2.2.2.2.2.2.2.2.1, by rw [hrecv_f]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrecv_f]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.1, by rw [hrecv_f]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrecv_f, hagreed]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrecv_f]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrtt_cfg]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrtt]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrtt]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrtt]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hka_from]; exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_ge,
          by rw [hretrans]; exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_ge,
          by rw [hout_since]; exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_ge,
          by rw [hlast_heard]; exact Nat.le_trans hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnow_ge,
          by unfold TxChecksumAndMtuOk; rw [hends, htx_base, htx_max]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hcong, hcc]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by unfold textStart; rw [hsend, hsendBuf]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hrecv_f, hrecvBuf]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          by rw [hretrans]; exact hfw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.imp id (fun h => Nat.le_trans h hnow_ge),
          inc', hgl_at, by rw [hrec_id']; exact hmatch', by rw [hgen]; exact hgen_pos⟩
      · have hwf := hRows.slot_wf i r0 hs
        have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
          simp [cs', hother_id_ne i r0 hne_i]
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
        · intro hst
          obtain ⟨hwk, inc0, hgl, hm0, hg⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
          exact ⟨hwk, inc0, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc0 hne_i hm0, hg⟩
        · intro hft0
          have hft_wf := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft0
          obtain ⟨inc0, hgl, hm0, hg⟩ := hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          exact ⟨hft_wf.1, hft_wf.2.1, hft_wf.2.2.1, hft_wf.2.2.2.1, hft_wf.2.2.2.2.1,
            hft_wf.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            inc0, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc0 hne_i hm0, hg⟩
    · intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (hnames_eq nm0).mp hnm0
      have hinc_l : inc0 ∈ cs nm0 := by
        by_cases heq : nm0 = nm
        · subst heq
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exact absurd ⟨at_, row', hslot_at', by rw [hstate]; exact hne_cl, hrec_id', hmatch'⟩ hno
        · simpa [cs', heq] using hinc0
      have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, hs, hne0, hnm_i, hm0⟩
        by_cases hi : i = at_
        · subst i
          obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := hslot
          rw [hr0] at hr1; have hr_eq := Option.some.inj (ok_inj hr1); subst r0
          have hnm_eq : nm0 = nm := hnm_i.symm
          subst nm0
          simp only [cs', show slotRecordId at_ row = nm from rfl, ↓reduceIte,
            List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · have hlk := hrec_nm.2.1; rw [hcs_nm] at hlk
            have hend_t := TcpLayerTopDataRelOnTime.linked_init_ended hlk inc0 hp
            rw [hm0.not_ended] at hend_t; cases hend_t
          · exact hno ⟨at_, row', hslot_at', by rw [hstate]; exact hne_cl, hrec_id', hmatch'⟩
        · exact hno ⟨i, r0, (hslot_fwd i r0 hs).resolve_left (fun h0 => hi h0.1) |>.2,
            hne0, hnm_i, by rw [← hnm_i]; exact hmatch_other i r0 inc0 hi (hnm_i ▸ hm0)⟩
      obtain ⟨hend, hunt, _⟩ := hRows.closed_inc_ended nm0 hnm_l inc0 hinc_l hno_l
      exact ⟨hend, hunt, closed_inc_ended_timed_of_rowsInv hclk' hR' hreop_clean' hls' hnm0 hinc0 hend⟩
    · intro i j r1 r2 hne_ij hs1 hs2 hf1 hf2
      rcases hslot_rel i r1 hs1 with ⟨hi_eq, hr1_eq⟩ | ⟨_, h1⟩
      · subst i; subst r1
        rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; exact absurd rfl hne_ij
        · rw [hends]; exact hRows.unique_tcb at_ j row r2 hne_ij hslot h2 (hstate ▸ hf1) hf2
      · rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; subst r2; rw [hends]; exact hRows.unique_tcb i at_ r1 row hne_ij h1 hslot hf1 (hstate ▸ hf2)
        · exact hRows.unique_tcb i j r1 r2 hne_ij h1 h2 hf1 hf2
    · intro i j r1 r2 hne_ij hs1 hs2 hl1 hl2
      rcases hslot_rel i r1 hs1 with ⟨hi_eq, hr1_eq⟩ | ⟨_, h1⟩
      · subst i; subst r1
        rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; exact absurd rfl hne_ij
        · rw [hends, hbound]; exact hRows.unique_listen at_ j row r2 hne_ij hslot h2 (hstate ▸ hl1) hl2
      · rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; subst r2; rw [hends, hbound]; exact hRows.unique_listen i at_ r1 row hne_ij h1 hslot hl1 (hstate ▸ hl2)
        · exact hRows.unique_listen i j r1 r2 hne_ij h1 h2 hl1 hl2
    · intro i r0 inc0 hact_i hftw
      rcases hslot_rel i r0 hact_i.1 with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
      · subst i; subst r0
        have hinc_eq : inc0 = inc' := by
          have hgl := hact_i.2.2.1
          rw [hrec_id'] at hgl; simp [cs', inc'] at hgl; exact hgl.symm
        subst hinc_eq
        have hact0 : ActiveRowInc mem laws s cs l at_ row inc :=
          ⟨hslot, hne_cl, by rw [hcs_nm]; simp, hmatch0⟩
        obtain ⟨h1, h2, saved, pre, prev, savedRead, records, body, bodySeat⟩ :=
          hRows.reopen_saved_sync at_ row inc hact0 (by rw [← hreopen]; exact hftw)
        refine ⟨by rw [hstate]; exact h1, h2, saved, pre, prev, by rw [hreopen]; exact savedRead, ?_, ?_, TcpLayerTopInv.ReopenSeatIss.of_eqs bodySeat hsend hreopen hisn⟩
        · rw [hrec_id']; simp only [cs', ↓reduceIte]
          have hinit_eq : init = pre ++ [prev] := by
            have h1' : init ++ [inc] = (pre ++ [prev]) ++ [inc] := by
              simpa [List.append_assoc] using hcs_nm.symm.trans records
            exact List.append_inj_left' h1' rfl
          rw [hinit_eq]; simp [List.append_assoc, inc']
        · have retimed := TcpLayerTopTimersTickSlot.reopenBody_now_mono body hnow_ge
          have settingsRead := settings_observers_snoc_rx tcpEndpointConfig (entries inc.log) x m hact
          unfold TcpLayerTopTimersTickSlot.ReopenBody at retimed ⊢
          dsimp only
          rw [hsettings, hreopen, hends, hrecvBuf, hent_inc',
            settingsRead.1, settingsRead.2.1, settingsRead.2.2.1, settingsRead.2.2.2.1,
            settingsRead.2.2.2.2.1, settingsRead.2.2.2.2.2.1, settingsRead.2.2.2.2.2.2.1,
            settingsRead.2.2.2.2.2.2.2.1]
          exact retimed
      · have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
          simp [cs', hother_id_ne i r0 hne_i]
        have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by
          rw [← hcs_eq]; exact hact_i.2.2.1
        have hwf_i := hRows.slot_wf i r0 hs
        have hm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 := by
          cases hst : r0.state with
          | Closed => exact absurd hst hact_i.2.1
          | Listen =>
            obtain ⟨_, inc1, hgl1, hm1, _⟩ := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
            rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
          | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
            have hft_i : HasFourTuple r0.state := by rw [hst]; trivial
            obtain ⟨inc1, hgl1, hm1, _⟩ := (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft_i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
        have hact0 : ActiveRowInc mem laws s cs l i r0 inc0 := ⟨hs, hact_i.2.1, hgl, hm0⟩
        obtain ⟨h1, h2, saved, pre, prev, savedRead, records, body, bodySeat⟩ :=
          hRows.reopen_saved_sync i r0 inc0 hact0 hftw
        exact ⟨h1, h2, saved, pre, prev, savedRead, by rw [hcs_eq]; exact records, body, bodySeat⟩
  -- Helper: active row in `(s', cs', l ++ [ev])` came from `(s, cs, l)`:
  have hact_to_old : ∀ i r0 inc0, ActiveRowInc mem laws s' cs' (l ++ [ev]) i r0 inc0 →
      (i = at_ ∧ r0 = row' ∧ inc0 = inc') ∨ (i ≠ at_ ∧ ActiveRowInc mem laws s cs l i r0 inc0) := by
    intro i r0 inc0 hact_i
    rcases hslot_rel i r0 hact_i.1 with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
    · subst i; subst r0; left
      have hgl := hact_i.2.2.1; rw [hrec_id'] at hgl; simp [cs', inc'] at hgl
      exact ⟨rfl, rfl, hgl.symm⟩
    · right
      have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
        simp [cs', hother_id_ne i r0 hne_i]
      have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by rw [← hcs_eq]; exact hact_i.2.2.1
      have hwf_i := hRows.slot_wf i r0 hs
      have hm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 := by
        cases hst : r0.state with
        | Closed => exact absurd hst hact_i.2.1
        | Listen =>
          obtain ⟨_, inc1, hgl1, hm1, _⟩ := hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
          rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
        | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          have hft_i : HasFourTuple r0.state := by rw [hst]; trivial
          obtain ⟨inc1, hgl1, hm1, _⟩ := (hwf_i.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft_i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          rw [hgl1] at hgl; obtain rfl := Option.some.inj hgl; exact hm1
      exact ⟨hne_i, hs, hact_i.2.1, hgl, hm0⟩
  have hact0_at : ActiveRowInc mem laws s cs l at_ row inc :=
    ⟨hslot, hne_cl, by rw [hcs_nm]; simp, hmatch0⟩
  -- 7. `NotBeforeInv`:
  have hNB' : NotBeforeInv mem laws s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc0 hact_i hrt_ne
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        rw [htimers] at hrt_ne ⊢; rw [hrtt]
        obtain ⟨ta, hta1, hta2⟩ := hNB.rto_floor at_ row inc hact0_at hrt_ne
        exact ⟨ta, Nat.le_trans hta1 hnow_ge, hta2⟩
      · exact hNB.rto_floor i r0 inc0 hact0 hrt_ne
    · intro i r0 inc0 hact_i hper_ne
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        rw [htimers] at hper_ne ⊢
        obtain ⟨ta, hta1, hta2⟩ := hNB.persist_floor at_ row inc hact0_at hper_ne
        exact ⟨ta, Nat.le_trans hta1 hnow_ge, hta2⟩
      · exact hNB.persist_floor i r0 inc0 hact0 hper_ne
    · intro i r0 inc0 hact_i
      have clock : s.clock.val ≤ s'.clock.val := by rw [hs'_clk]; exact Nat.le_max_right _ _
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        unfold PersistWake
        rw [htimers, hsend, hagreed]
        exact (hNB.persist_at_una at_ row inc hact0_at).clock_mono clock
      · exact (hNB.persist_at_una i r0 inc0 hact0).clock_mono clock
    · intro i r0 inc0 hact_i htw
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact absurd (hstate ▸ htw) hnot_tw
      · exact hNB.time_wait_exact i r0 inc0 hact0 htw
    · intro i r0 hs' hne_tw
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [htimers, htw_at_far]; exact hNB.time_wait_only at_ row hslot hnot_tw
      · exact hNB.time_wait_only i r0 hs hne_tw
    · intro i r0 hs' hut_ne
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        rw [hut_ms, hstate, hsend, hka_ms, hprobes]
        exact hNB.user_timeout_valid at_ row hslot (by rw [← hut_at]; exact hut_ne)
      · exact hNB.user_timeout_valid i r0 hs hut_ne
    · intro i r0 hs' hid_ne
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        rw [htimers] at hid_ne ⊢
        obtain ⟨hel, ta, hta1, hta2⟩ := hNB.idle_positive_and_eligible at_ row hslot hid_ne
        refine ⟨?_, ta, Nat.le_trans hta1 hnow_ge, hta2⟩
        unfold IdleEligibleOrUserTimeoutActive at hel ⊢
        rw [hidle, hka_at, hka_ms, hka_owed, hstate, hsend, hut_at, hut_ms, hprobe_ans, hprobes]
        exact hel
      · exact hNB.idle_positive_and_eligible i r0 hs hid_ne
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        obtain ⟨h1, h1b, h2, h3⟩ := hNB.idle_deadlines_exact at_ row hslot
        refine ⟨by rw [htimers, hka_at, hut_at]; exact h1,
          fun hka => by rw [hka_owed]; exact h1b (hka_ms ▸ hka),
          fun hoff => by rw [hka_at, hut_at, hka_owed]; exact h2 (hidle ▸ hoff),
          fun hon => ?_⟩
        obtain ⟨hka_eq, hut_eq⟩ := h3 (hidle ▸ hon)
        refine ⟨?_, ?_⟩
        · unfold keepAliveDeadline at hka_eq ⊢
          rw [hka_at, hstate, hka_owed, hka_ms, hsend, hka_from, hprobes, hrtt]; exact hka_eq
        · unfold userTimeoutDeadline at hut_eq ⊢
          rw [hut_at, hstate, hprobe_ans, hut_ms, hsend, hout_since, hka_ms, hprobes, hlast_heard, hka_from, hrtt]; exact hut_eq
      · exact hNB.idle_deadlines_exact i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [hrtt_cfg]; exact hNB.rtt_min_floor at_ row hslot
      · exact hNB.rtt_min_floor i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; rw [htimers]; exact hNB.timers_wake_eq at_ row hslot
      · exact hNB.timers_wake_eq i r0 hs
  -- 8. `DueInv`:
  have hrow_rd_mono : RowReadyOrDeferred row → RowReadyOrDeferred row' := by
    intro h0; rcases h0 with ho | hd
    · exact Or.inl (howes_mono ho)
    · exact Or.inr (by rw [hdef']; exact hd)
  have hDue' : DueInv mem laws s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc0 hact_i how_ne
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        rcases hact with hr | hd
        · exact hreply_owes hr
        · rw [hproto_inc', owedReplies_snoc_dropSilent _ _ _ hd] at how_ne
          exact hrow_rd_mono (hDue.owed_conn_replies at_ row inc hact0_at how_ne)
      · exact hDue.owed_conn_replies i r0 inc0 hact0 how_ne
    · intro i r0 inc0 hact_i hss_i
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        intro hmax_eq
        rcases hDue.active_open_syn_due at_ row inc hact0_at (hstate ▸ hss_i) (hsend ▸ hmax_eq) with
          hrd | ⟨hlt, hrt | hsat⟩
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr ⟨by rw [hsend]; exact hlt, Or.inl (by rw [htimers]; exact hrt)⟩
        · exact Or.inr ⟨by rw [hsend]; exact hlt, Or.inr (by rw [hrtt, hs'_clk]; omega)⟩
      · exact fun hnx => (hDue.active_open_syn_due i r0 inc0 hact0 hss_i hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hs'_clk]; omega)⟩)
    · intro i r0 inc0 idx rx hact_i hidx hneeds hno_ack
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        rw [hproto_inc'] at hidx
        have hle_idx : idx ≤ inc.proto.length := by
          have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
        rcases Nat.lt_or_eq_of_le hle_idx with hlt | heq
        · rw [getElem?_snoc_lt hlt] at hidx
          rw [hproto_inc', take_snoc_of_le (Nat.le_of_lt hlt)] at hneeds
          have hno_ack0 : ∀ k tx, idx < k → inc.proto[k]? = some (.sent tx) →
              acksRx inc.agreed (inc.proto.take idx) rx tx = false := by
            intro k tx hik hk
            have hklt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
            have := hno_ack k tx hik (by rw [hproto_inc', getElem?_snoc_lt hklt]; exact hk)
            rwa [hproto_inc', take_snoc_of_le (Nat.le_of_lt hlt)] at this
          obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed at_ row inc idx rx hact0_at hidx hneeds hno_ack0
          refine ⟨by rw [hstate]; exact h1, by rw [hstate]; exact h2, by rw [hstate]; exact h3, ?_⟩
          rcases hdisj with ⟨ha, ho⟩ | ⟨ha, hdef, hsub⟩ | ⟨ht_ne, ht_lt⟩
          · exact Or.inl ⟨hack_mono ha, howes_mono ho⟩
          · refine Or.inr (Or.inl ⟨hack_mono ha, by rw [hdef']; exact hdef, ?_⟩)
            rcases hsub with hdb | hle_c
            · exact Or.inl (by rw [hrec_id']; exact ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0) hdb)
            · exact Or.inr (Nat.le_trans hle_c (by rw [hs'_clk]; omega))
          · exact Or.inr (Or.inr ⟨by rw [htimers]; exact ht_ne, by rw [htimers]; exact ht_lt⟩)
        · subst heq; simp at hidx; subst hidx
          unfold needsAck at hneeds
          rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
      · obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed i r0 inc0 idx rx hact0 hidx hneeds hno_ack
        refine ⟨h1, h2, h3, ?_⟩
        rcases hdisj with h1' | ⟨ha, hdef, hsub⟩ | h3'
        · exact Or.inl h1'
        · refine Or.inr (Or.inl ⟨ha, hdef, ?_⟩)
          rcases hsub with hdb | hle_c
          · exact Or.inl (ackDeferredBelow_mono (fun _ h0 => List.mem_append_left _ h0) hdb)
          · exact Or.inr (Nat.le_trans hle_c (by rw [hs'_clk]; omega))
        · exact Or.inr (Or.inr h3')
    · intro i r0 inc0 t0 hact_i heo
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        have heo0 : earliestOutstanding inc.agreed inc.proto = some t0 := by
          unfold earliestOutstanding at heo ⊢
          rw [hproto_inc', sndState_snoc_nonProcess _ _ _ hne] at heo; exact heo
        obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed at_ row inc t0 hact0_at heo0
        refine ⟨by rw [hsend]; exact hlt, ?_⟩
        rcases hdisj with hrd | hrt | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl (by rw [htimers]; exact hrt))
        · exact Or.inr (Or.inr (hsat.of_frame
            (Nat.le_of_eq (congrArg (fun r => r.rto.val) hrtt.symm))
            (fun h => hecn_hold.trans h) (by rw [hs'_clk]; omega)))
      · obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed i r0 inc0 t0 hact0 heo
        refine ⟨hlt, ?_⟩
        rcases hdisj with hrd | hrt | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hrt)
        · exact Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i hlt
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        have hlt0 : row.send.una.val < row.send.max.val := by rw [← hsend]; exact hlt
        rcases hDue.unacked_retransmit_armed at_ row inc hact0_at hlt0 with hrt | hsat | ⟨hf, hrd⟩ | hl
        · exact Or.inl (by rw [htimers]; exact hrt)
        · exact Or.inr (Or.inl (hsat.of_frame
            (Nat.le_of_eq (congrArg (fun r => r.rto.val) hrtt.symm))
            (fun h => hecn_hold.trans h) (by rw [hs'_clk]; omega)))
        · exact Or.inr (Or.inr (Or.inl ⟨by rw [hsend]; exact hf, hrow_rd_mono hrd⟩))
        · exact Or.inr (Or.inr (Or.inr (by rw [hstate]; exact hl)))
      · exact (hDue.unacked_retransmit_armed i r0 inc0 hact0 hlt).imp_right
          (fun h => h.imp_left (fun hsat => hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 b0 hact_i hpw hbuf
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        have hpw0 : peerAckWindow inc.agreed inc.proto = some (b0, 0) := by
          unfold peerAckWindow at hpw ⊢
          rw [hproto_inc', sndState_snoc_nonProcess _ _ _ hne] at hpw; exact hpw
        obtain ⟨hz1, hz2⟩ := hDue.zwp_armed at_ row inc b0 hact0_at hpw0 (by rw [← hsendBuf]; exact hbuf)
        rw [hsend, htimers]
        refine ⟨fun heq => ?_, fun hlt => ?_⟩
        · rcases hz1 heq with hrd | hp | hrt_zwp | hsat
          · exact Or.inl (hrow_rd_mono hrd)
          · exact Or.inr (Or.inl hp)
          · exact Or.inr (Or.inr (Or.inl hrt_zwp))
          · exact Or.inr (Or.inr (Or.inr (hsat.of_frame
              (Nat.le_of_eq (congrArg (fun r => r.rto.val) hrtt.symm))
              (fun h => hecn_hold.trans h) (by rw [hs'_clk]; omega))))
        · rcases hz2 hlt with hrd | hrt | hsat
          · exact Or.inl (hrow_rd_mono hrd)
          · exact Or.inr (Or.inl hrt)
          · exact Or.inr (Or.inr (hsat.of_frame
              (Nat.le_of_eq (congrArg (fun r => r.rto.val) hrtt.symm))
              (fun h => hecn_hold.trans h) (by rw [hs'_clk]; omega)))
      · obtain ⟨hz1, hz2⟩ := hDue.zwp_armed i r0 inc0 b0 hact0 hpw hbuf
        refine ⟨fun heq => ?_, fun hlt => ?_⟩
        · rcases hz1 heq with hrd | hp | hrt_zwp | hsat
          · exact Or.inl hrd
          · exact Or.inr (Or.inl hp)
          · exact Or.inr (Or.inr (Or.inl hrt_zwp))
          · exact Or.inr (Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega))))
        · rcases hz2 hlt with hrd | hrt | hsat
          · exact Or.inl hrd
          · exact Or.inr (Or.inl hrt)
          · exact Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i hfin
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        rcases hDue.fin_queued_progress at_ row inc hact0_at (by rw [← hsend]; exact hfin) with hrd | hbuf | hp | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl (by rw [hsend]; exact hbuf))
        · exact Or.inr (Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp (by rw [htimers]) hecn_hold)))
        · exact Or.inr (Or.inr (Or.inr (by rw [hrtt, hs'_clk]; omega)))
      · rcases hDue.fin_queued_progress i r0 inc0 hact0 hfin with a | b | c | d
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (Or.inl c))
        · exact Or.inr (Or.inr (Or.inr (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i hfin huna hlen hfree
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        exact hrow_rd_mono (hDue.fin_queued_ready at_ row inc hact0_at
          (hsend ▸ hfin) (hsend ▸ huna) (hsendBuf ▸ hlen) (hecn_hold ▸ hfree))
      · exact hDue.fin_queued_ready i r0 inc0 hact0 hfin huna hlen hfree
    · intro i r0 inc0 hact_i hft_i hne_ss hpos heq
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        rcases hDue.unsent_progress at_ row inc hact0_at hft (hstate ▸ hne_ss) (hsendBuf ▸ hpos) (hsend ▸ heq) with hrd | hp | hsat
        · exact Or.inl (hrow_rd_mono hrd)
        · exact Or.inr (Or.inl (TcpLayerTopInv.QueuedTimerArmed.of_eqs hp (by rw [htimers]) hecn_hold))
        · exact Or.inr (Or.inr (by rw [hrtt, hs'_clk]; omega))
      · rcases hDue.unsent_progress i r0 inc0 hact0 hft_i hne_ss hpos heq with a | b | c
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
    · intro i r0 hs' hrst_ne
      rcases hslot_rel i r0 hs' with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0
        exact howes_mono (hDue.pending_reset_tracked at_ row hslot (by rw [← hreset]; exact hrst_ne))
      · exact hDue.pending_reset_tracked i r0 hs hrst_ne
    · intro i r0 inc0 hact_i hnot_np
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact absurd hmatch'.no_pending_obl hnot_np
      · obtain ⟨h1, h2⟩ := hDue.pending_report_pullable i r0 inc0 hact0 hnot_np
        exact ⟨h1, by rw [hs'_rep]; exact h2⟩
  -- 9. `Allowed` & `Kept`:
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (l ++ [ev]) := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro e member
    rw [List.mem_singleton] at member
    subst e
    intro ti prot equal
    change CallsEv.host _ = CallsEv.unmatchedIcmp ti prot at equal
    cases equal
  have hall_exact : r.Allowed (l ++ [ev]) := by
    obtain ⟨ost, host, -⟩ := hq'.owed_match
    obtain ⟨prs, hprs, -⟩ := hq'.pending_reports_match
    exact ⟨⟨cs', hR'⟩, ⟨ost, host⟩, ⟨prs, hprs⟩, hnd', unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩
  have hkept' : Kept r tcpReading (l ++ [ev]) (h ++ [.below b]) :=
    kept_snoc_arrive_burst hrel.kept b nm inc.pair x m hb rfl rfl rfl rfl hall_exact
  -- 10. `At` & `OnTime`:
  have hat' : r.At t [ev] := by
    intro e0 he0 te hte
    simp only [List.mem_singleton] at he0; subst he0
    simp only [r, tcpHostForm, HostCalls.form, CallsEv.time, HostEv.time, Ev.time, Entry.time, ev,
      Option.some.injEq] at hte
    exact hte.symm.trans hxt
  have hot' : OnTime r l [ev] t t := by
    intro hrec
    have hsub : ∀ z ∈ l, z ∈ l ++ [ev] := fun _ hz => List.mem_append_left _ hz
    refine recoverable_of_tcpTopInv_step hrec hclk hR hRows hclk' hq' hR' hRows'
      hsub hle_l (by rw [hlat']) ?_ ?_ unmatched
    · intro i r0 inc0 hact_i
      by_cases hnm_eq : slotRecordId i r0 = nm
      · right
        have hinc_eq : inc0 = inc' := by
          have hgl := hact_i.2.2.1
          simp only [cs', hnm_eq, ↓reduceIte,
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
            Option.some.injEq] at hgl
          exact hgl.symm
        subst hinc_eq
        have hproto_le_l : ∀ ev0 ∈ inc.proto, ev0.time ≤ t := by
          intro ev0 hev0
          have h1' := inc_proto_time_le_of_host_le hR hclk.host_time_le hmatch0.in_names inc hinc_mem ev0 hev0
          rw [hclk.clock_eq] at h1'; exact Nat.le_trans h1' hle_l
        obtain ⟨hd0, hfr0⟩ := ackDeadlines_and_fresh_of_recoverable hrec hR hmatch0.in_names
          hcs_nm hmatch0.not_ended (hRows.reopen_no_syn_data nm hmatch0.in_names)
          (hRows.listen_start_clean nm hmatch0.in_names) hproto_le_l
        rw [hnm_eq, hproto_inc']
        refine ⟨?_, ?_⟩
        · intro idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩
          have hlt_idx : idx < inc.proto.length := by
            have hle_i : idx ≤ inc.proto.length := by
              have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
            rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
            · exact hlt
            · subst heq; simp at hidx; subst hidx
              unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
          rw [getElem?_snoc_lt hlt_idx] at hidx
          rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
          have hle_j : j ≤ inc.proto.length := by
            have := (List.getElem?_eq_some_iff.mp hej).1; simp at this; omega
          rcases Nat.lt_or_eq_of_le hle_j with hltj | heqj
          · rw [getElem?_snoc_lt hltj] at hej
            rcases hd0 idx j rx hij hidx hneeds ⟨ej, hej, hle_ej⟩ with ⟨k, tx, hik, hkj, hk, htk, hacks⟩ | hdb
            · left
              exact ⟨k, tx, hik, hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk, htk,
                by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
            · exact Or.inr (ackDeferredBelow_mono hsub hdb)
          · subst heqj; simp at hej; subst hej
            have hxt_le : rx.t + ackDelayMs ≤ t := by simpa [Event.time, hxt] using hle_ej
            rcases hfr0 idx rx hidx hneeds hxt_le with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
            · left
              exact ⟨k, tx, hik, hkl, by rw [getElem?_snoc_lt hkl]; exact hk, htk,
                by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
            · exact Or.inr (ackDeferredBelow_mono hsub hdb)
        · intro idx rx hidx hneeds hle_t
          have hlt_idx : idx < inc.proto.length := by
            have hle_i : idx ≤ inc.proto.length := by
              have := (List.getElem?_eq_some_iff.mp hidx).1; simp at this; omega
            rcases Nat.lt_or_eq_of_le hle_i with hlt | heq
            · exact hlt
            · subst heq; simp at hidx; subst hidx
              unfold needsAck at hneeds; rw [rx_taken_false_of_ne_process hne] at hneeds; cases hneeds
          rw [getElem?_snoc_lt hlt_idx] at hidx
          rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)] at hneeds
          rcases hfr0 idx rx hidx hneeds hle_t with ⟨k, tx, hik, hkl, hk, htk, hacks⟩ | hdb
          · left
            exact ⟨k, tx, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk, htk,
              by rw [take_snoc_of_le (Nat.le_of_lt hlt_idx)]; exact hacks⟩
          · exact Or.inr (ackDeferredBelow_mono hsub hdb)
      · left
        exact ⟨by simp [cs', hnm_eq], (hnames_eq _).mp hact_i.2.2.2.in_names⟩
    · intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (hnames_eq nm0).mp hnm0
      have hinc_l : inc0 ∈ cs nm0 := by
        by_cases heq : nm0 = nm
        · subst heq
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exact absurd ⟨at_, row', hslot_at', by rw [hstate]; exact hne_cl, hrec_id', hmatch'⟩ hno
        · simpa [cs', heq] using hinc0
      have hno_l : ¬ ActiveRowOwns mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, _, _, _, hm0⟩
        have hend_t := (hRows'.closed_inc_ended nm0 hnm0 inc0 hinc0 hno).1
        rw [hm0.not_ended] at hend_t; cases hend_t
      exact Or.inl ⟨hnm_l, hinc_l, hno_l⟩
  have noWireClose : NoWireClose (toHostLog [ev]) :=
    NoWireClose.conn (by intro _ equal; cases equal)
  have noActiveOpen : NoActiveOpen (toHostLog [ev]) :=
    NoActiveOpen.conn (by intro _ _ _ _ equal; cases equal)
  exact ⟨⟨hkept', hclk', hq', ⟨cs', hR', hRows', hNB', hDue'⟩,
    hrel.no_wire_close.appendCalls noWireClose,
    hrel.open_first.appendCalls noActiveOpen⟩, hat', hot'⟩

abbrev arrive_nonProcess_step_rel {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hnot_tw : row.state ≠ .TimeWait)
    (hph_ne : phase inc.agreed inc.proto ≠ .start) :=
  @arrive_nonProcess_step_rel_of_tcb M Bf Rn Rw Ow mem laws config key s s' cs l h now b
    at_ row row' init inc x m hrel hR hRows hNB hDue hslot hft hnot_tw (.inl hph_ne)

#print axioms ack_mitigation_ext
#print axioms ack_acceptable_ext
#print axioms ackAction_sync_ext
#print axioms receiveState_fin_contained
#print axioms recvOctets_held_subset_queued
#print axioms rowMatchesInc_snoc_nonProcess_open
#print axioms arrive_nonProcess_step_rel

end TcpLayerTopDataArriveRfcCore
