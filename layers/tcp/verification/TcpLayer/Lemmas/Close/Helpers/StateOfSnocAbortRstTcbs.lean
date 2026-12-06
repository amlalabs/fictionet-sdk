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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopCloseUserRfc
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseHelpers

/-! # Phase 3 (close): shared helpers for `call_close` and `call_abort`

Holds the reusable helper lemmas shared across `TcpLayerTopCloseCall` (`call_close`)
and `TcpLayerTopCloseAbort` (`call_abort`):
* `ClosedAckHyp` & `OnTimeHyp` (clean recoverability parameters wired by
  `TcpLayerTopCloseAck` and `TcpLayerTopRecoverable`).
* Bitwise (`coldMask_clear_deferred`, `tos_mask_div4`), ring (`ringWf_clear`),
  runs (`runsInv_clear`), `sndState_init_of_ourSyns_nil`, `network_of_endsToPair`.
* `RowMatchesInc` / `SlotWf` preservation on untouched slots (`awaitsAt_append_ne`,
  `rmi_other_slot`, `slotWf_other_slot`).
* `hostReads_snoc` wrappers (`tagOk_none`, `tagOk_some_nonopen`,
  `ended_false_snoc_user`, `nextStart_of_closed`, `stateOf_end_tcbs_empty`,
  `stateOf_same_proto_tcbs`, `stateOf_snoc_abortRst_tcbs`,
  `entries_extendLast_entry`, `entries_time_le_of_host`, `ended_pre_of_linked`).
* `queued_zero_of_listen`, `upsertReport_closing`, and `arm_idle_finWait1_notBefore`.
-/

/-! ## `RfcFormTcpUniq` & `TcpLayerTopRecoverable` dischargers for `closed_inc_ended` & `OnTime` -/

private theorem withPrefixAux_mem_of_getElem? (acc xs : List Event) (k : Nat) (x : Event)
    (hk : xs[k]? = some x) :
    (acc ++ xs.take k, x) ∈ withPrefixAux acc xs := by
  induction xs generalizing acc k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp [withPrefixAux]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      simp only [withPrefixAux, List.mem_cons, List.take_succ_cons]
      right
      have h := ih (acc ++ [a]) k' hk
      simpa [List.append_assoc] using h

private theorem mem_withPrefix_of_getElem? {xs : List Event} {k : Nat} {x : Event}
    (hk : xs[k]? = some x) : (xs.take k, x) ∈ withPrefix xs :=
  withPrefixAux_mem_of_getElem? [] xs k x hk

private theorem withPrefixAux_append (acc xs ys : List Event) :
    withPrefixAux acc (xs ++ ys) =
      withPrefixAux acc xs ++ withPrefixAux (acc ++ xs) ys := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons a rest ih =>
    simp only [List.cons_append, withPrefixAux, List.cons_append]
    rw [ih (acc ++ [a]), List.append_assoc]
    rfl

theorem withPrefix_append_local (xs ys : List Event) :
    withPrefix (xs ++ ys) = withPrefix xs ++ withPrefixAux xs ys :=
  withPrefixAux_append [] xs ys

/-- On any ended valid trace, `AckDeadlinesOkCalls` implies `FinishedAckOkCalls`. -/
theorem finishedAckOkCalls_of_ended {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {l : List (CallsEv Msg)} {nm : Nat} {a : Agreed} {tr : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a tr)
    (hend : ended tr = true)
    (hack : AckDeadlinesOkCalls l nm a tr) :
    FinishedAckOkCalls l nm a tr := by
  intro i r hri hna
  have hi_lt : i < tr.length := (List.getElem?_eq_some_iff.mp hri).1
  have htaken : r.taken = true := by
    unfold needsAck at hna; exact (Bool.and_eq_true _ _ |>.mp hna).1
  have hact_proc : r.d.action = .process := by
    unfold Rx.taken at htaken
    exact beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp htaken).2
  -- `ended (tr.take i) = false` by `EventOk` at index `i`, and `r` is `.process` so not ending!
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hevOk⟩ := hv
  have hne_i : ended (tr.take i) = false :=
    (hevOk _ (mem_withPrefix_of_getElem? hri)).2.1
  have hne_succ : ended (tr.take (i + 1)) = false := by
    rw [List.take_add_one, hri, Option.toList_some]
    unfold ended
    rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
    have h0 : (withPrefix (tr.take i)).any _ = false := hne_i
    simp [h0, hact_proc]
  have hi_succ_lt : i + 1 < tr.length := by
    by_contra hge
    have htake_eq : tr.take (i + 1) = tr := List.take_of_length_le (by omega)
    rw [htake_eq, hend] at hne_succ; cases hne_succ
  set k := tr.length - 1
  have hik : i < k := by omega
  have hk_lt : k < tr.length := by omega
  obtain ⟨e, hek⟩ : ∃ e, tr[k]? = some e := ⟨tr[k]'hk_lt, List.getElem?_eq_getElem hk_lt⟩
  have htake_k : tr.take (k + 1) = tr := List.take_of_length_le (by omega)
  by_cases hlt : e.time < r.t + ackDelayMs
  · exact Or.inr ⟨k, e, hik, hek, Or.inl hlt, by rw [htake_k]; exact hend⟩
  · rcases hack i k r hik hri hna ⟨e, hek, by omega⟩ with
      ⟨m, tx, him, _, hm, hmt, hacks⟩ | hdef
    · exact Or.inl ⟨m, tx, him, hm, Or.inl hmt, hacks⟩
    · exact Or.inr ⟨k, e, hik, hek, Or.inr hdef, by rw [htake_k]; exact hend⟩

/-- Discharges `closed_inc_ended`'s `Recoverable → AckDeadlinesOkCalls ∧ FinishedAckOkCalls`
directly from `RfcFormTcpUniq.ackDeadlinesOkCalls_of_recoverable` + `finishedAckOkCalls_of_ended`. -/
theorem closed_inc_ack_of_recoverable {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l' : List (CallsEv Msg)} {cs' : Nat → List (Inc Msg)} {nm : Nat} {c : Inc Msg}
    (hR' : HostReads (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig (toHostLog l') cs')
    (hreop' : Uniq.AllReopenClean (cs' nm))
    (hls' : Uniq.AllListenStartClean (cs' nm))
    (hws' : TcpProtoSpec.crossingSyns c.proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns c.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty))
    (ht' : ∀ e ∈ toHostLog l', ∀ ta, e.time = some ta →
      ta ≤ (tcpHostForm receiveBytes key).latest l')
    (hrec' : (tcpHostForm receiveBytes key).Recoverable l' ((tcpHostForm receiveBytes key).latest l'))
    (hnm : nm ∈ names (toHostLog l')) (hc : c ∈ cs' nm) (hend : ended c.proto = true) :
    AckDeadlinesOkCalls l' nm c.agreed c.proto ∧ FinishedAckOkCalls l' nm c.agreed c.proto := by
  have hack : AckDeadlinesOkCalls l' nm c.agreed c.proto :=
    Uniq.ackDeadlinesOkCalls_of_recoverable hR' ht' hrec' hnm
      hreop' hls' hc hws'
  obtain ⟨net, -, -, htr⟩ := (hR'.1 nm hnm).2.2.2.2.2.2.2.2 c hc
  exact ⟨hack, finishedAckOkCalls_of_ended htr.2.2.2.2.1 hend hack⟩

/-- `AckDeadlinesOkCalls` for a protocol trace `p ++ ext` where `ext` contains no
`.received` events and every event in `ext` is at time `t` (works for both live
and closing extensions, including `ext = []` or `[.closeRequested t]`). -/
theorem ackDeadlines_snoc_nonrx_at_t
    {l es : List (CallsEv Msg)} {nm : Nat} {a : Agreed} {p ext : List Event} {t : Nat}
    (hack0 : AckDeadlinesOkCalls l nm a p)
    (hlive0 : ∀ idx r, p[idx]? = some (.received r) → needsAck a (p.take idx) r = true →
      (∃ k tx, idx < k ∧ p[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r) ∧
        acksRx a (p.take idx) r tx = true) ∨
      t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r)
    (hno_rx : ∀ e ∈ ext, ∀ r, e ≠ Event.received r)
    (hext_t : ∀ e ∈ ext, e.time = t) :
    AckDeadlinesOkCalls (l ++ es) nm a (p ++ ext) := by
  have htake_lt : ∀ i, i < p.length → (p ++ ext).take i = p.take i := fun i hi => by
    rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
  have hrx_in_p : ∀ i r, (p ++ ext)[i]? = some (.received r) →
      i < p.length ∧ p[i]? = some (.received r) := by
    intro i r hi
    by_cases hlt : i < p.length
    · rw [List.getElem?_append_left hlt] at hi; exact ⟨hlt, hi⟩
    · rw [List.getElem?_append_right (by omega)] at hi
      exact absurd rfl (hno_rx _ (List.mem_of_getElem? hi) r)
  intro i j r hij hri hna ⟨ej, hej, hge⟩
  obtain ⟨hi_lt, hri0⟩ := hrx_in_p i r hri
  rw [htake_lt i hi_lt] at hna ⊢
  by_cases hj_lt : j < p.length
  · rw [List.getElem?_append_left hj_lt] at hej
    rcases hack0 i j r hij hri0 hna ⟨ej, hej, hge⟩ with ⟨k, tx, hik, hkj, hkp, hkt, hacks⟩ | hdef
    · exact Or.inl ⟨k, tx, hik, hkj, by rw [List.getElem?_append_left (by omega)]; exact hkp, hkt, hacks⟩
    · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
  · rw [List.getElem?_append_right (by omega)] at hej
    have hej_t : ej.time = t := hext_t ej (List.mem_of_getElem? hej)
    rw [hej_t] at hge
    rcases hlive0 i r hri0 hna with ⟨k, tx, hik, hkp, htime, hacks⟩ | hlt_t | hdef
    · have hk_lt : k < p.length := (List.getElem?_eq_some_iff.mp hkp).1
      rcases htime with hkt | hdef
      · exact Or.inl ⟨k, tx, hik, by omega, by rw [List.getElem?_append_left hk_lt]; exact hkp, hkt, hacks⟩
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
    · omega
    · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)

/-- `AckDeadlinesOkCalls` + `FinishedAckOkCalls` for a protocol trace `p ++ ext`
that closes an incarnation at time `t` (with `ext` containing no `.received` events
and every event in `ext` at time `t`, e.g. `[.closed t cause]` or
`[.sent tx, .closed t .abort]`). -/
theorem ack_and_fin_snoc_close_at_t
    {l es : List (CallsEv Msg)} {nm : Nat} {a : Agreed} {p ext : List Event} {t : Nat}
    (hack0 : AckDeadlinesOkCalls l nm a p)
    (hlive0 : ∀ idx r, p[idx]? = some (.received r) → needsAck a (p.take idx) r = true →
      (∃ k tx, idx < k ∧ p[k]? = some (.sent tx) ∧
        (tx.t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r) ∧
        acksRx a (p.take idx) r tx = true) ∨
      t < r.t + ackDelayMs ∨ AckDeferredBelow l nm r)
    (hno_rx : ∀ e ∈ ext, ∀ r, e ≠ Event.received r)
    (hext_t : ∀ e ∈ ext, e.time = t)
    (hext_ne : ext ≠ [])
    (hend : ended (p ++ ext) = true) :
    AckDeadlinesOkCalls (l ++ es) nm a (p ++ ext) ∧
    FinishedAckOkCalls (l ++ es) nm a (p ++ ext) := by
  have htake_lt : ∀ i, i < p.length → (p ++ ext).take i = p.take i := fun i hi => by
    rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
  have hrx_in_p : ∀ i r, (p ++ ext)[i]? = some (.received r) →
      i < p.length ∧ p[i]? = some (.received r) := by
    intro i r hi
    by_cases hlt : i < p.length
    · rw [List.getElem?_append_left hlt] at hi; exact ⟨hlt, hi⟩
    · rw [List.getElem?_append_right (by omega)] at hi
      exact absurd rfl (hno_rx _ (List.mem_of_getElem? hi) r)
  have hack' : AckDeadlinesOkCalls (l ++ es) nm a (p ++ ext) :=
    ackDeadlines_snoc_nonrx_at_t hack0 hlive0 hno_rx hext_t
  have hfin' : FinishedAckOkCalls (l ++ es) nm a (p ++ ext) := by
    intro i r hri hna
    obtain ⟨hi_lt, hri0⟩ := hrx_in_p i r hri
    rw [htake_lt i hi_lt] at hna ⊢
    set k := (p ++ ext).length - 1
    have hk_ge : p.length ≤ k := by
      have : 0 < ext.length := List.length_pos_iff.mpr hext_ne
      simp [k]; omega
    have hk_lt : k < (p ++ ext).length := by
      have : 0 < ext.length := List.length_pos_iff.mpr hext_ne
      simp [k]; omega
    obtain ⟨e_last, hkl⟩ : ∃ e_last, (p ++ ext)[k]? = some e_last :=
      ⟨(p ++ ext)[k]'hk_lt, List.getElem?_eq_getElem hk_lt⟩
    have hel_t : e_last.time = t := by
      rw [List.getElem?_append_right hk_ge] at hkl
      exact hext_t e_last (List.mem_of_getElem? hkl)
    have htake_all : (p ++ ext).take (k + 1) = p ++ ext := List.take_of_length_le (by omega)
    rcases hlive0 i r hri0 hna with ⟨m, tx, him, hmp, htime, hacks⟩ | hlt_t | hdef
    · have hm_lt : m < p.length := (List.getElem?_eq_some_iff.mp hmp).1
      exact Or.inl ⟨m, tx, him, by rw [List.getElem?_append_left hm_lt]; exact hmp,
        htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
    · exact Or.inr ⟨k, e_last, by omega, hkl, Or.inl (by omega), by rw [htake_all]; exact hend⟩
    · exact Or.inr ⟨k, e_last, by omega, hkl,
        Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef), by rw [htake_all]; exact hend⟩
  exact ⟨hack', hfin'⟩

/-- As `coldMask_clear_deferred` for the mask `close_row` leaves, with
`COLD_IW` cleared too. -/
theorem coldMask_clear_deferred_iw (m : U8) :
    (((m &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_DEFERRED.val) = 0) ∧
    ((m.val &&& conn.COLD_TX.val) ≠ 0 →
      ((m &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) ≠ 0) ∧
    ((m.val &&& conn.COLD_RX.val) ≠ 0 →
      ((m &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) ≠ 0) := by
  have h1 : conn.COLD_TX = 1#u8 := by rewrite [conn.COLD_TX_eq]; rfl
  have h2 : conn.COLD_RX = 2#u8 := by rewrite [conn.COLD_RX_eq]; rfl
  have h4 : conn.COLD_DEFERRED = 4#u8 := by rewrite [conn.COLD_DEFERRED_eq]; rfl
  have h8 : conn.COLD_IW = 8#u8 := by rewrite [conn.COLD_IW_eq]; rfl
  rw [h1, h2, h4, h8]
  have h1v : (1#u8).val = 1 := rfl
  have h2v : (2#u8).val = 2 := rfl
  have h4v : (4#u8).val = 4 := rfl
  have hbv : (m &&& ~~~(4#u8 ||| 8#u8)).val = m.val &&& 243 := by
    have : (~~~(4#u8 ||| 8#u8) : U8) = 243#u8 := by decide
    rw [this]; exact UScalar.val_and m 243#u8
  rw [hbv, h1v, h2v, h4v]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.and_assoc]; have : (243 &&& 4) = 0 := by decide
    rw [this, Nat.and_zero]
  · intro hne
    rw [Nat.and_assoc]; have : (243 &&& 1) = 1 := by decide
    rw [this]; exact hne
  · intro hne
    rw [Nat.and_assoc]; have : (243 &&& 2) = 2 := by decide
    rw [this]; exact hne

theorem ringWf_clear {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lw : PoolProofs.Lawful bR bM} {r : ring.Ring B} (h : RingWf lw r) :
    RingWf lw { r with start := 0#usize, len := 0#usize } := by
  obtain ⟨hcap, _, _, _⟩ := h
  refine ⟨hcap, Nat.zero_le _, fun hpos => hpos, fun _ => ⟨rfl, rfl⟩⟩

theorem sndState_init_of_ourSyns_nil (a : Agreed) (p : List Event)
    (h : ourSyns p = []) : sndState a p = SndState.init := by
  have hno_syn : ∀ pe ∈ withPrefix p, ∀ t, pe.2 = Event.sent t → t.seg.isSyn = false := by
    intro pe hpe t hsent
    have hmem_p : pe.2 ∈ p := by
      suffices ∀ acc xs, ∀ q ∈ withPrefixAux acc xs, q.2 ∈ xs from this [] p pe hpe
      intro acc xs
      induction xs generalizing acc with
      | nil => intro _ h0; cases h0
      | cons z zs ih =>
        intro q hq
        simp only [withPrefixAux, List.mem_cons] at hq
        rcases hq with rfl | hr
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih (acc ++ [z]) q hr)
    rw [hsent] at hmem_p
    cases hsyn : t.seg.isSyn with
    | false => rfl
    | true =>
      have htx : t ∈ txs p := List.mem_filterMap.mpr ⟨.sent t, hmem_p, rfl⟩
      have hsyn' : t.seg.header.flags.syn = true := hsyn
      have hmem_syn : t.seg ∈ ourSyns p :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t, htx, rfl⟩, hsyn'⟩
      rw [h] at hmem_syn; cases hmem_syn
  unfold sndState
  suffices ∀ qs : List (List Event × Event),
      (∀ pe ∈ qs, ∀ t, pe.2 = Event.sent t → t.seg.isSyn = false) →
      qs.foldl (sndStep a) SndState.init = SndState.init from this (withPrefix p) hno_syn
  intro qs hqs
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.foldl_cons]
    have hstep : sndStep a SndState.init q = SndState.init := by
      unfold sndStep
      cases hq2 : q.2 with
      | sent t =>
        have hns := hqs q (List.mem_cons_self ..) t hq2
        by_cases hguard : (t.seg.header.flags.rst || keepAliveForm SndState.init t.seg) = true
        · simp [hguard]
        · simp [hguard, SndState.init, hns]
      | received r => simp [SndState.init]
      | _ => rfl
    rw [hstep]
    exact ih (fun pe hpe => hqs pe (List.mem_cons_of_mem _ hpe))

section other_slots

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## `RowMatchesInc` and `SlotWf` preservation on untouched slots -/

theorem awaitsAt_append_ne (n nm : Nat) (L : List (HostEv Msg)) (xs : List (Tagged Msg))
    (hne : n ≠ nm) :
    awaitsAt n (L ++ xs.map (HostEv.conn nm)) = awaitsAt n L := by
  induction xs generalizing L with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons]
    rw [show L ++ HostEv.conn nm x :: rest.map (HostEv.conn nm) =
      (L ++ [HostEv.conn nm x]) ++ rest.map (HostEv.conn nm) by simp]
    rw [ih]
    unfold awaitsAt
    rw [TcpLayerTopRecoverable.subLog_append, TcpLayerTopRecoverable.subLog_conn]
    have hne' : nm ≠ n := hne.symm
    simp [hne']

theorem subLog_append_ne (n nm : Nat) (L : List (HostEv Msg)) (xs : List (Tagged Msg))
    (hne : n ≠ nm) :
    subLog n (L ++ xs.map (HostEv.conn nm)) = subLog n L := by
  induction xs generalizing L with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons]
    rw [show L ++ HostEv.conn nm x :: rest.map (HostEv.conn nm) =
      (L ++ [HostEv.conn nm x]) ++ rest.map (HostEv.conn nm) by simp]
    rw [ih, TcpLayerTopRecoverable.subLog_append, TcpLayerTopRecoverable.subLog_conn]
    have hne' : nm ≠ n := hne.symm
    simp [hne']

end other_slots

/-! ## `hostReads_snoc` wrappers -/

theorem tagOk_none {M : Type} (p : Lookup.Pair AddressesRoutes.Address) (en : Entry M)
    (haddr : (Ev.entry en).addressed = false) (hends : (Ev.entry en).ends = none)
    (hopen : (Ev.entry en).openCall = none) :
    TagOk p { pair := none, opens := none, ev := .entry en } := by
  unfold TagOk Fits
  refine ⟨fun q h => (by cases h), fun h => (by rw [haddr] at h; cases h),
    fun lp rp la h => (by rw [hends] at h; cases h), ?_⟩
  simp [hopen, OpensOk]

theorem tagOk_some_nonopen {M : Type} (p : Lookup.Pair AddressesRoutes.Address) (en : Entry M)
    (hends : ∀ lp rp la, (Ev.entry en).ends = some (lp, rp, la) →
      lp = p.localSocket.port ∧ rp = p.remoteSocket.port ∧ la = p.localSocket.address)
    (hopen : (Ev.entry en).openCall = none) :
    TagOk p { pair := some p, opens := none, ev := .entry en } := by
  unfold TagOk Fits
  refine ⟨fun q h => (Option.some.inj h).symm, fun _ => rfl, hends, ?_⟩
  simp [hopen, OpensOk]

theorem entries_extendLast_entry {M : Type} (c : Inc M) (en : Entry M) :
    entries (TcpLayerTopRecoverable.extendLast c (.entry en)).log = entries c.log ++ [en] := by
  show entries (c.carried ++ (c.own ++ [.entry en])) = entries (c.carried ++ c.own) ++ [en]
  rw [← List.append_assoc]
  have : ∀ xs : List (Ev M), entries (xs ++ [.entry en]) = entries xs ++ [en] := by
    intro xs; induction xs with
    | nil => rfl
    | cons x rest ih => cases x <;> simp [entries, ih]
  exact this (c.carried ++ c.own)

theorem nextStart_of_closed {M : Type} (c : Inc M) (t : Nat) (cause : CloseCause)
    (hntlt : cause ≠ .toListenTimeout ∧ cause ≠ .hardIcmp true) :
    nextStart (TcpLayerTopRecoverable.extendLast c (.entry (.wire (.closed t cause)))).toConn = Start.fresh := by
  have hp : (TcpLayerTopRecoverable.extendLast c (.entry (.wire (.closed t cause)))).toConn.proto =
      c.proto ++ [.closed t cause] := by
    show proj (entries (TcpLayerTopRecoverable.extendLast c (.entry (.wire (.closed t cause)))).log) = _
    rw [entries_extendLast_entry]
    simp [proj, List.filterMap_append, Entry.event?]
    rfl
  unfold nextStart
  rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  cases cause <;> simp_all

theorem stateOf_end_tcbs_empty {M : Type} (pre : List (Inc M)) (c : Inc M)
    (e : Ev M) (aw : Option (Lookup.Awaits AddressesRoutes.Address))
    (hend : ended (TcpLayerTopRecoverable.extendLast c e).proto = true) :
    (stateOf (pre ++ [TcpLayerTopRecoverable.extendLast c e])
      (TcpLayerTopRecoverable.total pre + c.own.length + 1) aw).tcbs = [] := by
  have hcur : current (pre ++ [TcpLayerTopRecoverable.extendLast c e])
      (TcpLayerTopRecoverable.total pre + c.own.length + 1) =
      some (TcpLayerTopRecoverable.extendLast c e,
        (TcpLayerTopRecoverable.extendLast c e).log) := by
    have h1 := TcpLayerTopRecoverable.current_last (TcpLayerTopRecoverable.extendLast c e) pre
    have hlen : (TcpLayerTopRecoverable.extendLast c e).own.length = c.own.length + 1 := by
      simp [TcpLayerTopRecoverable.extendLast]
    have h2 : TcpLayerTopRecoverable.total pre + c.own.length + 1 =
        TcpLayerTopRecoverable.total pre + (TcpLayerTopRecoverable.extendLast c e).own.length := by
      omega
    rw [h2]; exact h1
  unfold stateOf
  rw [hcur]
  simp only [show proj (entries (TcpLayerTopRecoverable.extendLast c e).log) =
    (TcpLayerTopRecoverable.extendLast c e).proto from rfl, hend, ↓reduceIte]

private theorem listens_extendLast_nonOpen {M : Type} (c : Inc M) (e : Ev M)
    (hno : ∀ t l b r, e ≠ .entry (.user t (.openActive l b r)))
    (hnp : ∀ t l, e ≠ .entry (.user t (.openPassive l))) :
    listens (TcpLayerTopRecoverable.extendLast c e).log = listens c.log ∧
    activeOpen (TcpLayerTopRecoverable.extendLast c e).log = activeOpen c.log := by
  have hlog : (TcpLayerTopRecoverable.extendLast c e).log = c.log ++ [e] := by
    show c.carried ++ (c.own ++ [e]) = (c.carried ++ c.own) ++ [e]; rw [List.append_assoc]
  have hent : entries (c.log ++ [e]) = entries c.log ++ entries [e] := by
    have : ∀ xs ys : List (Ev M), entries (xs ++ ys) = entries xs ++ entries ys := by
      intro xs ys; induction xs with
      | nil => rfl
      | cons x rest ih => cases x <;> simp [entries, ih]
    exact this c.log [e]
  have hlc : ∀ (f : UserCall → Option Bool),
      (∀ u, (∀ l b r, u ≠ .openActive l b r) → (∀ l, u ≠ .openPassive l) → f u = none) →
      lastCall (entries (c.log ++ [e])) f = lastCall (entries c.log) f := by
    intro f hf
    rw [hent]
    cases e with
    | entry en =>
      have h1 : entries [Ev.entry en] = [en] := rfl
      rw [h1]
      unfold lastCall
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
      cases en with
      | user t u =>
        have hfu : f u = none := hf u (fun l b r h => hno t l b r (by rw [h]))
          (fun l h => hnp t l (by rw [h]))
        simp [hfu]
      | _ => rfl
    | dropped _ _ _ => simp [entries]
    | reset _ _ _ => unfold lastCall; simp [entries]
  rw [hlog]
  refine ⟨?_, ?_⟩
  · unfold listens; rw [hlc]
    intro u h1 h2
    cases u with
    | openActive l b r => exact absurd rfl (h1 l b r)
    | openPassive l => exact absurd rfl (h2 l)
    | _ => rfl
  · unfold activeOpen; rw [hlc]
    intro u h1 h2
    cases u with
    | openActive l b r => exact absurd rfl (h1 l b r)
    | openPassive l => exact absurd rfl (h2 l)
    | _ => rfl

theorem stateOf_same_phase_tcbs {M : Type} (pre : List (Inc M)) (c : Inc M)
    (e : Ev M) (aw : Option (Lookup.Awaits AddressesRoutes.Address))
    (hph_eq : phase c.agreed (TcpLayerTopRecoverable.extendLast c e).proto = phase c.agreed c.proto)
    (hne' : ended (TcpLayerTopRecoverable.extendLast c e).proto = false)
    (hne : ended c.proto = false)
    (hno : ∀ t l b r, e ≠ .entry (.user t (.openActive l b r)))
    (hnp : ∀ t l, e ≠ .entry (.user t (.openPassive l))) :
    ∀ p, p ∈ (stateOf (pre ++ [TcpLayerTopRecoverable.extendLast c e])
      (TcpLayerTopRecoverable.total pre + c.own.length + 1) aw).tcbs →
    p ∈ (stateOf (pre ++ [c]) (TcpLayerTopRecoverable.total pre + c.own.length) aw).tcbs := by
  have hcur1 : current (pre ++ [TcpLayerTopRecoverable.extendLast c e])
      (TcpLayerTopRecoverable.total pre + c.own.length + 1) =
      some (TcpLayerTopRecoverable.extendLast c e,
        (TcpLayerTopRecoverable.extendLast c e).log) := by
    have h1 := TcpLayerTopRecoverable.current_last (TcpLayerTopRecoverable.extendLast c e) pre
    have hlen : (TcpLayerTopRecoverable.extendLast c e).own.length = c.own.length + 1 := by
      simp [TcpLayerTopRecoverable.extendLast]
    have h2 : TcpLayerTopRecoverable.total pre + c.own.length + 1 =
        TcpLayerTopRecoverable.total pre + (TcpLayerTopRecoverable.extendLast c e).own.length := by
      omega
    rw [h2]; exact h1
  have hcur0 : current (pre ++ [c]) (TcpLayerTopRecoverable.total pre + c.own.length) =
      some (c, c.log) :=
    TcpLayerTopRecoverable.current_last c pre
  obtain ⟨hl_eq, ha_eq⟩ := listens_extendLast_nonOpen c e hno hnp
  intro p hp
  unfold stateOf at hp ⊢
  rw [hcur1] at hp; rw [hcur0]
  dsimp only at hp ⊢
  simp only [show proj (entries (TcpLayerTopRecoverable.extendLast c e).log) =
      (TcpLayerTopRecoverable.extendLast c e).proto from rfl,
    show proj (entries c.log) = c.proto from rfl,
    show (TcpLayerTopRecoverable.extendLast c e).agreed = c.agreed from rfl,
    show (TcpLayerTopRecoverable.extendLast c e).pair = c.pair from rfl] at hp ⊢
  rw [hne', hph_eq, hl_eq, ha_eq] at hp
  rw [hne]
  exact hp

theorem stateOf_same_proto_tcbs {M : Type} (pre : List (Inc M)) (c : Inc M)
    (e : Ev M) (aw : Option (Lookup.Awaits AddressesRoutes.Address))
    (hproto : (TcpLayerTopRecoverable.extendLast c e).proto = c.proto)
    (hne : ended c.proto = false)
    (hno : ∀ t l b r, e ≠ .entry (.user t (.openActive l b r)))
    (hnp : ∀ t l, e ≠ .entry (.user t (.openPassive l))) :
    ∀ p, p ∈ (stateOf (pre ++ [TcpLayerTopRecoverable.extendLast c e])
      (TcpLayerTopRecoverable.total pre + c.own.length + 1) aw).tcbs →
    p ∈ (stateOf (pre ++ [c]) (TcpLayerTopRecoverable.total pre + c.own.length) aw).tcbs :=
  stateOf_same_phase_tcbs pre c e aw (by rw [hproto]) (by rw [hproto]; exact hne) hne hno hnp

theorem stateOf_snoc_abortRst_tcbs {M : Type} (pre : List (Inc M)) (c : Inc M)
    (tx : Tx) (more : SendMore) (aw : Option (Lookup.Awaits AddressesRoutes.Address))
    (hsyn : tx.seg.header.flags.syn = false)
    (hrst : tx.seg.header.flags.rst = true)
    (hne : ended c.proto = false)
    (hnrst : awaitingRstClose c.proto = false) :
    ∀ p, p ∈ (stateOf (pre ++ [TcpLayerTopRecoverable.extendLast c (.entry (.sent tx more))])
      (TcpLayerTopRecoverable.total pre + c.own.length + 1) aw).tcbs →
    p ∈ (stateOf (pre ++ [c]) (TcpLayerTopRecoverable.total pre + c.own.length) aw).tcbs := by
  have hp_eq : (TcpLayerTopRecoverable.extendLast c (.entry (.sent tx more))).proto =
      c.proto ++ [.sent tx] := by
    show proj (entries (TcpLayerTopRecoverable.extendLast c (.entry (.sent tx more))).log) = _
    rw [entries_extendLast_entry, TcpLayerTopCloseUserRfc.proj_snoc_sent]
    rfl
  have hph_eq : phase c.agreed (c.proto ++ [.sent tx]) = phase c.agreed c.proto := by
    have hrxs : rxs (c.proto ++ [.sent tx]) = rxs c.proto := by
      simp [rxs, List.filterMap_append, Event.rx?]
    have hps : peerSyn (c.proto ++ [.sent tx]) = peerSyn c.proto := by
      unfold peerSyn; rw [hrxs]
    have hos : ourSyns (c.proto ++ [.sent tx]) = ourSyns c.proto := by
      unfold ourSyns
      rw [show txs (c.proto ++ [.sent tx]) = txs c.proto ++ [tx] by simp [txs, List.filterMap_append, Event.tx?]]
      have hisSyn : tx.seg.isSyn = false := by unfold Segment.isSyn; simp [hsyn]
      simp [List.map_append, List.filter_append, hisSyn]
    have hsnd : sndState c.agreed (c.proto ++ [.sent tx]) = sndState c.agreed c.proto := by
      unfold sndState
      rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [sndStep]
      simp [hrst]
    have hest : established c.agreed (c.proto ++ [.sent tx]) = established c.agreed c.proto := by
      unfold established; rw [hps, hsnd]
    have hofs : ourFinSeq (c.proto ++ [.sent tx]) = ourFinSeq c.proto := by
      unfold ourFinSeq
      rw [show txs (c.proto ++ [.sent tx]) = txs c.proto ++ [tx] by simp [txs, List.filterMap_append, Event.tx?]]
      rw [List.find?_append]
      cases List.find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) (txs c.proto) with
      | some _ => rfl
      | none => simp [hrst]
    unfold phase; rw [hest, hps, hos, hofs]
  have hne' : ended (c.proto ++ [.sent tx]) = false := by
    unfold ended
    rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
    have h1 : (withPrefix c.proto).any _ = false := hne
    simp [h1, hnrst]
  exact stateOf_same_phase_tcbs pre c (.entry (.sent tx more)) aw
    (by rw [hp_eq]; exact hph_eq) (by rw [hp_eq]; exact hne') hne
    (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)

theorem ended_pre_of_linked {M : Type} (bf : Option (Conn M)) (xs : List (Inc M)) (inc : Inc M)
    (hl : Linked bf ((xs ++ [inc]).map Inc.toConn)) :
    ∀ d ∈ xs, ended d.proto = true := by
  induction xs generalizing bf with
  | nil => intro _ hd; cases hd
  | cons a rest ihx =>
    intro d hd
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.map_cons, Linked] at hl
      simp only [List.mem_singleton] at hd; subst hd; exact hl.1.1
    | cons b bs =>
      simp only [List.cons_append, List.map_cons, Linked] at hl
      rw [List.mem_cons] at hd
      rcases hd with rfl | hr
      · exact hl.1.1
      · exact ihx (some a.toConn) hl.2 d hr

theorem upsertReport_closing (prs : List (Nat × Report)) (nm : Nat) :
    upsertReport prs nm .closing = prs ++ [(nm, .closing)] := by
  unfold upsertReport
  have hgo : ∀ xs : List (Nat × Report), upsertReport.go nm .closing xs = (false, xs) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rcases x with ⟨n, r'⟩
      have hsame : sameReportSlot r' .closing = false := by cases r' <;> rfl
      simp [upsertReport.go, hsame, ih]
  rw [hgo]; rfl

theorem upsertReport_closedNormally (prs : List (Nat × Report)) (nm : Nat) :
    upsertReport prs nm .closedNormally = prs ++ [(nm, .closedNormally)] := by
  unfold upsertReport
  have hgo : ∀ xs : List (Nat × Report), upsertReport.go nm .closedNormally xs = (false, xs) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rcases x with ⟨n, r'⟩
      have hsame : sameReportSlot r' .closedNormally = false := by cases r' <;> rfl
      simp [upsertReport.go, hsame, ih]
  rw [hgo]; rfl

theorem closed_idle_deadlines_exact {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (hst : row.state = conn.State.Closed)
    (htim : row.timers = conn.Timers.NONE)
    (hka : row.keep_alive_at = seq.FAR)
    (hut : row.user_timeout_at = seq.FAR)
    (how : row.keep_alive_owed = conn.KeepAlive.No) :
    row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
    (row.keep_alive_ms = seq.FAR → row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.Off →
      row.keep_alive_at = seq.FAR ∧
      row.user_timeout_at = seq.FAR ∧
      row.keep_alive_owed = conn.KeepAlive.No) ∧
    (row.idle = conn.Idle.On →
      row.keep_alive_at.val = keepAliveDeadline row ∧
      row.user_timeout_at.val = userTimeoutDeadline row) ∧
    KaOwedDue row := by
  refine ⟨by rw [htim, hka, hut]; simp [conn.Timers.NONE],
    fun _ => how,
    fun _ => ⟨hka, hut, how⟩,
    fun _ => ⟨by unfold keepAliveDeadline; simp [hst, hka],
      by unfold userTimeoutDeadline; simp [hst, hut]⟩, KaOwedDue.of_no how⟩

theorem connRtoU64_val_eq {Bf Rn : Type} (c : conn.Conn Bf Rn) :
    (TcpLayerTopCloseSpec.connRtoU64 c).val = min c.rtt.rto.val seq.FAR.val := by
  unfold TcpLayerTopCloseSpec.connRtoU64
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have hcast_far : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits, hfar]
  by_cases hgt : c.rtt.rto > UScalar.cast .U128 seq.FAR
  · have hgtv : seq.FAR.val < c.rtt.rto.val := by
      have : (UScalar.cast .U128 seq.FAR).val < c.rtt.rto.val := hgt
      omega
    simp only [hgt, ↓reduceIte]; omega
  · have hlev : c.rtt.rto.val ≤ seq.FAR.val := by
      have : ¬ ((UScalar.cast .U128 seq.FAR).val < c.rtt.rto.val) := hgt
      omega
    simp only [hgt, ↓reduceIte]
    rw [UScalar.cast_val_eq]
    have h64 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := by simp [UScalarTy.numBits]
    rw [h64, Nat.mod_eq_of_lt (by omega)]
    omega

end TcpLayerTopCloseHelpers
