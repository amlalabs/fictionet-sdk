import TcpLayerTopCloseStale
import TcpLayerTopCloseUserRfc2
import TcpLayerTopCloseReopen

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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseUserRfc2 TcpLayerTopCloseReopen
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseHelpers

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

private theorem withPrefix_append_local (xs ys : List Event) :
    withPrefix (xs ++ ys) = withPrefix xs ++ withPrefixAux xs ys :=
  withPrefixAux_append [] xs ys

private theorem prefixesAux_mem_of_getElem? {α : Type} (acc xs : List α) (k : Nat) (x : α)
    (hk : xs[k]? = some x) :
    (acc ++ xs.take k, x) ∈ prefixesAux acc xs := by
  induction xs generalizing acc k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simp [prefixesAux]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hk
      simp only [prefixesAux, List.mem_cons, List.take_succ_cons]
      right
      have h := ih (acc ++ [a]) k' hk
      simpa [List.append_assoc] using h

private theorem mem_prefixes_of_getElem? {α : Type} {xs : List α} {k : Nat} {x : α}
    (hk : xs[k]? = some x) : (xs.take k, x) ∈ prefixes xs :=
  prefixesAux_mem_of_getElem? [] xs k x hk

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

/-- Master `OnTime` discharger for `call_close` and `call_abort`: works both when
slot `nm.row` stays live (`inc'.proto = inc.proto ++ ext` with non-received events
at time `t`, including `ext = []` or `[.closeRequested t]`) and when slot `nm.row`
closes (`inc'.proto = inc.proto ++ ext` with all events in `ext` non-received at
time `t` and `ended inc'.proto = true`). -/
theorem onTime_of_close_abort_step
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {cs cs' : Nat → List (Inc Msg)} {t : Nat}
    {nmRow : Usize} {r : conn.Conn Bf Rn} {pre : List (Inc Msg)} {inc inc' : Inc Msg}
    (hClk : ClockInv mem laws config.receive_bytes key s l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hClk' : ClockInv mem laws config.receive_bytes key s' (l ++ es))
    (hQ' : HostQueueInv mem laws s' (l ++ es))
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ es)) cs')
    (hRows' : RowsInv mem laws config key s' cs' (l ++ es))
    (ht : s.clock.val ≤ t) (ht' : s'.clock.val ≤ t)
    (hact0 : ActiveRowInc mem laws s cs l nmRow r inc)
    (hcs_eq : cs (slotRecordId nmRow r) = pre ++ [inc])
    (hcs'_nm : cs' (slotRecordId nmRow r) = pre ++ [inc'])
    (hcs'_ne : ∀ n, n ≠ slotRecordId nmRow r → cs' n = cs n)
    (hnames_sub : ∀ n, n ∈ names (toHostLog (l ++ es)) → n ∈ names (toHostLog l))
    (hagree_eq : inc'.agreed = inc.agreed)
    (hactBack : ∀ j r' c, ActiveRowInc mem laws s' cs' (l ++ es) j r' c →
      (j = nmRow ∧ c = inc' ∧
        (∃ ext, inc'.proto = inc.proto ++ ext ∧ (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx)) ∧
        slotRecordId j r' = slotRecordId nmRow r) ∨
      (j ≠ nmRow ∧ slotRecordId j r' ≠ slotRecordId nmRow r ∧ ActiveRowInc mem laws s cs l j r' c))
    (hself_proto :
      ((∃ ext, inc'.proto = inc.proto ++ ext ∧
          (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx) ∧
          (∀ e ∈ ext, e.time = t)) ∧
        ActiveRowOwns mem laws s' (l ++ es) (slotRecordId nmRow r) inc') ∨
      (∃ ext, inc'.proto = inc.proto ++ ext ∧
        (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx) ∧
        (∀ e ∈ ext, e.time = t) ∧ ext ≠ [] ∧ ended inc'.proto = true))
    (noUnmatched : ∀ e ∈ es, ∀ t err, e ≠ .unmatchedIcmp t err) :
    OnTime (tcpHostForm config.receive_bytes key) l es t t := by
  intro hrec
  set nmId := slotRecordId nmRow r
  obtain ⟨hack_l, hfin_l, hlive_l⟩ :=
    TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable hClk hR hRows ht hrec
  have hinc_mem : inc ∈ cs nmId := by rw [hcs_eq]; simp
  have hself_ack_fin : AckDeadlinesOkCalls (l ++ es) nmId inc'.agreed inc'.proto ∧
      (¬ ActiveRowOwns mem laws s' (l ++ es) nmId inc' →
        FinishedAckOkCalls (l ++ es) nmId inc'.agreed inc'.proto) := by
    rw [hagree_eq]
    rcases hself_proto with ⟨⟨ext, hp_eq, hno_rx, hext_t⟩, hown'⟩ | ⟨ext, hp_eq, hno_rx, hext_t, hext_ne, hend'⟩
    · rw [hp_eq]
      exact ⟨ackDeadlines_snoc_nonrx_at_t (es := es)
          (hack_l nmId hact0.2.2.2.in_names inc hinc_mem)
          (hlive_l nmRow r inc hact0) hno_rx hext_t,
        fun hnot => absurd hown' hnot⟩
    · rw [hp_eq] at hend' ⊢
      have hpair := ack_and_fin_snoc_close_at_t (es := es)
        (hack_l nmId hact0.2.2.2.in_names inc hinc_mem)
        (hlive_l nmRow r inc hact0) hno_rx hext_t hext_ne hend'
      exact ⟨hpair.1, fun _ => hpair.2⟩
  have hmem_other : ∀ n c, n ∈ names (toHostLog (l ++ es)) → c ∈ cs' n →
      ¬ (n = nmId ∧ c = inc') → c ∈ cs n := by
    intro n c _ hc' hne
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · rw [hcs_eq]; exact List.mem_append_left _ hpre
      · exact absurd ⟨rfl, rfl⟩ hne
    · rwa [hcs'_ne n hnn] at hc'
  refine TcpLayerTopRecoverable.recoverable_of_rel_at hClk' hQ' hR' hRows' ht' ?_ ?_ ?_
    (unmatchedIcmpOk_append (TcpLayerTopRecoverable.unmatchedIcmpOk_of_recoverable hrec) noUnmatched)
  · intro n hn c hc'
    by_cases hself : n = nmId ∧ c = inc'
    · obtain ⟨rfl, rfl⟩ := hself; exact hself_ack_fin.1
    · exact TcpLayerTopRecoverable.ackDeadlinesOkCalls_append_right
        (hack_l n (hnames_sub n hn) c (hmem_other n c hn hc' hself))
  · intro n hn c hc' hna'
    by_cases hself : n = nmId ∧ c = inc'
    · obtain ⟨rfl, rfl⟩ := hself; exact hself_ack_fin.2 hna'
    · have hc0 := hmem_other n c hn hc' hself
      have hend_c : ended c.proto = true := (hRows'.closed_inc_ended n hn c hc' hna').1
      have hna0 : ¬ ActiveRowOwns mem laws s l n c := by
        rintro ⟨_, _, _, _, _, hrmi⟩; rw [hrmi.not_ended] at hend_c; cases hend_c
      exact TcpLayerTopRecoverable.finishedAckOkCalls_append_right
        (hfin_l n (hnames_sub n hn) c hc0 hna0)
  · intro j r' c hact' idx rx hri hna
    rcases hactBack j r' c hact' with ⟨_, hc_eq, ⟨ext, hp_eq, hno_rx⟩, hid_eq⟩ | ⟨_, _, hact0'⟩
    · rw [hc_eq] at hri hna ⊢
      rw [hp_eq] at hri hna ⊢
      rw [hagree_eq] at hna ⊢
      rw [hid_eq]
      have hidx_lt : idx < inc.proto.length := by
        by_contra hge
        rw [List.getElem?_append_right (by omega)] at hri
        exact hno_rx _ (List.mem_of_getElem? hri) rx rfl
      rw [List.getElem?_append_left hidx_lt] at hri
      rw [List.take_append_of_le_length (Nat.le_of_lt hidx_lt)] at hna ⊢
      rcases hlive_l nmRow r inc hact0 idx rx hri hna with
        ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
      · have hk_lt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
        exact Or.inl ⟨k, tx, hik, by rw [List.getElem?_append_left hk_lt]; exact hk,
          htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt_t)
      · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))
    · rcases hlive_l j r' c hact0' idx rx hri hna with
        ⟨k, tx, hik, hk, htime, hacks⟩ | hlt_t | hdef
      · exact Or.inl ⟨k, tx, hik, hk, htime.imp id TcpLayerTopRecoverable.ackDeferredBelow_append_right, hacks⟩
      · exact Or.inr (Or.inl hlt_t)
      · exact Or.inr (Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef))

/-! ## Bitwise, ring, runs, `endsToPair`, and `sndState` helpers -/

theorem coldMask_clear_deferred (m : U8) :
    (((m &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) = 0) ∧
    ((m.val &&& conn.COLD_TX.val) ≠ 0 →
      ((m &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0) ∧
    ((m.val &&& conn.COLD_RX.val) ≠ 0 →
      ((m &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0) := by
  have h1 : conn.COLD_TX = 1#u8 := by unfold conn.COLD_TX; rfl
  have h2 : conn.COLD_RX = 2#u8 := by unfold conn.COLD_RX; rfl
  have h4 : conn.COLD_DEFERRED = 4#u8 := by unfold conn.COLD_DEFERRED; rfl
  rw [h1, h2, h4]
  have h1v : (1#u8).val = 1 := rfl
  have h2v : (2#u8).val = 2 := rfl
  have h4v : (4#u8).val = 4 := rfl
  have hbv : (m &&& ~~~4#u8).val = m.val &&& 251 := by
    have : (~~~4#u8 : U8) = 251#u8 := by decide
    rw [this]; exact UScalar.val_and m 251#u8
  rw [hbv, h1v, h2v, h4v]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.and_assoc]; have : (251 &&& 4) = 0 := by decide
    rw [this, Nat.and_zero]
  · intro hne
    rw [Nat.and_assoc]; have : (251 &&& 1) = 1 := by decide
    rw [this]; exact hne
  · intro hne
    rw [Nat.and_assoc]; have : (251 &&& 2) = 2 := by decide
    rw [this]; exact hne

/-- As `coldMask_clear_deferred` for the mask `close_row` leaves, with
`COLD_IW` cleared too. -/
theorem coldMask_clear_deferred_iw (m : U8) :
    (((m &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_DEFERRED.val) = 0) ∧
    ((m.val &&& conn.COLD_TX.val) ≠ 0 →
      ((m &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_TX.val) ≠ 0) ∧
    ((m.val &&& conn.COLD_RX.val) ≠ 0 →
      ((m &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)).val &&& conn.COLD_RX.val) ≠ 0) := by
  have h1 : conn.COLD_TX = 1#u8 := by unfold conn.COLD_TX; rfl
  have h2 : conn.COLD_RX = 2#u8 := by unfold conn.COLD_RX; rfl
  have h4 : conn.COLD_DEFERRED = 4#u8 := by unfold conn.COLD_DEFERRED; rfl
  have h8 : conn.COLD_IW = 8#u8 := by unfold conn.COLD_IW; rfl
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

theorem tos_mask_div4 (tos : U8) :
    (tos &&& 252#u8).val / 4 = tos.val / 4 := by
  rw [UScalar.val_and]
  have h252v : (252#u8).val = 252 := rfl
  rw [h252v]
  have hlt : tos.val < 256 := tos.hBounds
  apply Nat.eq_of_testBit_eq
  intro k
  change ((tos.val &&& 252) / 2 ^ 2).testBit k = (tos.val / 2 ^ 2).testBit k
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
  by_cases hk : k < 6
  · have h252 : (252 : Nat).testBit (k + 2) = true := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h252, Bool.and_true]
  · have hpow : 256 ≤ 2 ^ (k + 2) := by
      have h8 : 2 ^ 8 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hz : tos.val.testBit (k + 2) = false := Nat.testBit_lt_two_pow (by omega)
    rw [hz, Bool.false_and]

theorem ringWf_clear {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lw : PoolProofs.Lawful bR bM} {r : ring.Ring B} (h : RingWf lw r) :
    RingWf lw { r with start := 0#usize, len := 0#usize } := by
  obtain ⟨hcap, _, _, _⟩ := h
  refine ⟨hcap, Nat.zero_le _, fun hpos => hpos, fun _ => ⟨rfl, rfl⟩⟩

theorem runsInv_clear {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat) :
    TcpLayerSackInv.RunsInv lw { r with len := 0#usize } lo hi := by
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
  · intro x hx; simp [TcpLayerSackInv.boardOf] at hx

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

theorem network_of_endsToPair {e : conn.Ends} {p : Lookup.Pair AddressesRoutes.Address}
    (h : endsToPair e = p) :
    let net := match e.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
    network p = some net ∧
    p.localSocket.address = (match e.network with | .V4 l _ => .v4 l.bv | .V6 l _ => .v6 l.bv) ∧
    p.remoteSocket.address = (match e.network with | .V4 _ r => .v4 r.bv | .V6 _ r => .v6 r.bv) ∧
    p.localSocket.port = UInt16.ofNat e.local_port.val ∧
    p.remoteSocket.port = UInt16.ofNat e.remote_port.val ∧
    net.localAddress = p.localSocket.address := by
  subst h
  cases hn : e.network with
  | V4 l r => simp [endsToPair, hn, network, TcpProtoSpec.Network.localAddress]
  | V6 l r => simp [endsToPair, hn, network, TcpProtoSpec.Network.localAddress]

/-! ## `RowMatchesInc` and `SlotWf` preservation on untouched slots -/

section other_slots

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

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

theorem rmi_other_slot {l l' : List (CallsEv Msg)} {nm n : Nat}
    {r : conn.Conn Bf Rn} {inc : Inc Msg} {xs : List (Tagged Msg)}
    (hne : n ≠ nm) (hhost : toHostLog l' = toHostLog l ++ xs.map (HostEv.conn nm))
    (h : RowMatchesInc (bufLaw laws) (runsLaw laws) l n r inc) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l' n r inc where
  in_names := by
    rw [hhost, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ h.in_names
  not_ended := h.not_ended
  not_awaiting_rst := h.not_awaiting_rst
  not_pending_abort := h.not_pending_abort
  no_owed_rst := h.no_owed_rst
  no_abort_call := h.no_abort_call
  no_pending_obl := h.no_pending_obl
  sent_le_now := h.sent_le_now
  pair_eq := h.pair_eq
  phase_eq := h.phase_eq
  listening_eq := h.listening_eq
  listen_sync := fun hst => by
    obtain ⟨h1, h2, h3⟩ := h.listen_sync hst
    refine ⟨h1, h2, ?_⟩
    rw [hhost, awaitsAt_append_ne n nm (toHostLog l) xs hne,
      subLog_append_ne n nm (toHostLog l) xs hne]
    exact h3
  live_sync := h.live_sync
  state_sync := h.state_sync
  fin_called_iff := h.fin_called_iff
  fin_in_closing := h.fin_in_closing
  fin_sent_iff := h.fin_sent_iff
  snd_sync := h.snd_sync
  unsent_syn_no_syns := h.unsent_syn_no_syns
  syn_sent_syns := h.syn_sent_syns
  syn_recv_passive := h.syn_recv_passive
  syn_recv_reopened := h.syn_recv_reopened
  syn_recv_not_resumed := h.syn_recv_not_resumed
  syn_recv_listen_carried := by
    rw [hhost, awaitsAt_append_ne n nm (toHostLog l) xs hne]; exact h.syn_recv_listen_carried
  rcv_sync := h.rcv_sync
  agreed_sync := h.agreed_sync
  agreed_scaling_sync := h.agreed_scaling_sync
  our_syns_ws := h.our_syns_ws
  rx_ack_window_sync := h.rx_ack_window_sync
  rx_urgent_sync := h.rx_urgent_sync
  early_above_next := h.early_above_next
  rx_urgent_floor := h.rx_urgent_floor
  urgent_sync := h.urgent_sync
  alive_sync := h.alive_sync
  ack_allowance_sync := h.ack_allowance_sync
  ack_timer_unacked := h.ack_timer_unacked
  syn_probe_unanswered := h.syn_probe_unanswered
  tw_una_max := h.tw_una_max
  retrans_sync := h.retrans_sync
  rto_sync := h.rto_sync
  retrans_timer_ge_lastSend := h.retrans_timer_ge_lastSend
  last_send_rto := h.last_send_rto
  ts_sync := h.ts_sync
  settings_sync := h.settings_sync
  cong_sync := h.cong_sync
  ecn_sync := h.ecn_sync
  owed_sync := h.owed_sync
  receive_mss_ok := h.receive_mss_ok
  syn_ack_peer_sync := h.syn_ack_peer_sync
  ecn_setup_syn_ack := h.ecn_setup_syn_ack
  path_room := h.path_room
  syn_unacked_no_text := h.syn_unacked_no_text
  karn_sync := h.karn_sync
  sent_before := h.sent_before
  written_eq := h.written_eq
  send_buf_bytes := h.send_buf_bytes
  recv_buf_bytes := h.recv_buf_bytes
  recv_early_bytes := h.recv_early_bytes

theorem rmi_other_slot_back {l l' : List (CallsEv Msg)} {nm n : Nat}
    {r : conn.Conn Bf Rn} {inc : Inc Msg} {xs : List (Tagged Msg)}
    (hne : n ≠ nm) (hhost : toHostLog l' = toHostLog l ++ xs.map (HostEv.conn nm))
    (h : RowMatchesInc (bufLaw laws) (runsLaw laws) l' n r inc) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l n r inc where
  in_names := by
    have h0 := h.in_names
    rw [hhost, TcpLayerTopRecoverable.names_append] at h0
    rcases List.mem_append.mp h0 with h1 | h1
    · exact h1
    · exfalso
      have hmem : ∀ ys : List (Tagged Msg), n ∈ names (ys.map (HostEv.conn nm)) → n = nm := by
        intro ys
        induction ys with
        | nil => intro hm; simp [names] at hm
        | cons y rest ih =>
          intro hm
          simp only [List.map_cons, names, List.filterMap_cons, List.mem_cons] at hm
          rcases hm with rfl | hr
          · rfl
          · exact ih hr
      exact hne (hmem xs h1)
  not_ended := h.not_ended
  not_awaiting_rst := h.not_awaiting_rst
  not_pending_abort := h.not_pending_abort
  no_owed_rst := h.no_owed_rst
  no_abort_call := h.no_abort_call
  no_pending_obl := h.no_pending_obl
  sent_le_now := h.sent_le_now
  pair_eq := h.pair_eq
  phase_eq := h.phase_eq
  listening_eq := h.listening_eq
  listen_sync := fun hst => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.listen_sync hst
    rw [hhost, awaitsAt_append_ne n nm (toHostLog l) xs hne] at h4
    rw [hhost, subLog_append_ne n nm (toHostLog l) xs hne] at h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  live_sync := h.live_sync
  state_sync := h.state_sync
  fin_called_iff := h.fin_called_iff
  fin_in_closing := h.fin_in_closing
  fin_sent_iff := h.fin_sent_iff
  snd_sync := h.snd_sync
  unsent_syn_no_syns := h.unsent_syn_no_syns
  syn_sent_syns := h.syn_sent_syns
  syn_recv_passive := h.syn_recv_passive
  syn_recv_reopened := h.syn_recv_reopened
  syn_recv_not_resumed := h.syn_recv_not_resumed
  syn_recv_listen_carried := by
    have h0 := h.syn_recv_listen_carried
    rw [hhost, awaitsAt_append_ne n nm (toHostLog l) xs hne] at h0; exact h0
  rcv_sync := h.rcv_sync
  agreed_sync := h.agreed_sync
  agreed_scaling_sync := h.agreed_scaling_sync
  our_syns_ws := h.our_syns_ws
  rx_ack_window_sync := h.rx_ack_window_sync
  rx_urgent_sync := h.rx_urgent_sync
  early_above_next := h.early_above_next
  rx_urgent_floor := h.rx_urgent_floor
  urgent_sync := h.urgent_sync
  alive_sync := h.alive_sync
  ack_allowance_sync := h.ack_allowance_sync
  ack_timer_unacked := h.ack_timer_unacked
  syn_probe_unanswered := h.syn_probe_unanswered
  tw_una_max := h.tw_una_max
  retrans_sync := h.retrans_sync
  rto_sync := h.rto_sync
  retrans_timer_ge_lastSend := h.retrans_timer_ge_lastSend
  last_send_rto := h.last_send_rto
  ts_sync := h.ts_sync
  settings_sync := h.settings_sync
  cong_sync := h.cong_sync
  ecn_sync := h.ecn_sync
  owed_sync := h.owed_sync
  receive_mss_ok := h.receive_mss_ok
  syn_ack_peer_sync := h.syn_ack_peer_sync
  ecn_setup_syn_ack := h.ecn_setup_syn_ack
  path_room := h.path_room
  syn_unacked_no_text := h.syn_unacked_no_text
  karn_sync := h.karn_sync
  sent_before := h.sent_before
  written_eq := h.written_eq
  send_buf_bytes := h.send_buf_bytes
  recv_buf_bytes := h.recv_buf_bytes
  recv_early_bytes := h.recv_early_bytes

theorem slotWf_other_slot {cs cs' : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {i j : Usize} {r : conn.Conn Bf Rn}
    {nm : Nat} {xs : List (Tagged Msg)}
    (hji : j ≠ i) (hnm_eq : ∀ g, tcpNameId { row := i, generation := g } = nm → slotRecordId j r ≠ nm)
    (hcs_ne : ∀ n, n ≠ nm → cs' n = cs n)
    (hhost : toHostLog l' = toHostLog l ++ xs.map (HostEv.conn nm))
    (hn_ne : slotRecordId j r ≠ nm)
    (h : SlotWf laws config cs l j r) :
    SlotWf laws config cs' l' j r := by
  have _ := hji; have _ := hnm_eq
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, ?_, ?_⟩
  · intro hst
    obtain ⟨w, inc, hlast, hrmi, hgen⟩ := a15 hst
    exact ⟨w, inc, by rw [hcs_ne _ hn_ne]; exact hlast, rmi_other_slot hn_ne hhost hrmi, hgen⟩
  · intro hft
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, b20, b20b, b21, b22, b23, b24, b25, b26, b27, b28, inc, hlast, hrmi, hgen⟩ := a16 hft
    exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, b20, b20b, b21, b22, b23, b24, b25, b26, b27, b28, inc,
      by rw [hcs_ne _ hn_ne]; exact hlast, rmi_other_slot hn_ne hhost hrmi, hgen⟩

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

theorem ended_false_snoc_user {M : Type} (c : Inc M) (t : Nat) (u : UserCall)
    (hne : ended c.proto = false) :
    ended (TcpLayerTopRecoverable.extendLast c (.entry (.user t u))).proto = false := by
  by_cases hcl : u = .close
  · subst hcl
    have hp : (TcpLayerTopRecoverable.extendLast c (.entry (.user t .close))).proto =
        c.proto ++ [.closeRequested t] := by
      show proj (entries (TcpLayerTopRecoverable.extendLast c (.entry (.user t .close))).log) = _
      rw [entries_extendLast_entry, TcpLayerTopCloseUserRfc.proj_snoc_close_user]
      rfl
    rw [hp]
    unfold ended at hne ⊢
    rw [withPrefix_snoc, List.any_append]
    simp [hne]
  · have hp : (TcpLayerTopRecoverable.extendLast c (.entry (.user t u))).proto = c.proto := by
      show proj (entries (TcpLayerTopRecoverable.extendLast c (.entry (.user t u))).log) = c.proto
      rw [entries_extendLast_entry, TcpLayerTopCloseUserRfc.proj_snoc_user _ _ _ hcl]
      rfl
    rw [hp]; exact hne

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

theorem entries_time_le_of_host {Secret M : Type} {L : List (HostEv M)}
    {cs : Nat → List (Inc M)} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig}
    (hR : HostReads cfgOf secret tolPpm cfg L cs) {nm : Nat} (hnm : nm ∈ names L)
    {c : Inc M} (hc : c ∈ cs nm) {t : Nat}
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t) :
    ∀ x ∈ entries c.log, x.time ≤ t := by
  have hrec := hR.1 nm hnm
  obtain ⟨hfirst, hlink, -, hreop, -, hflat, -, -, hok0⟩ := hrec
  have hall_own : ∀ b ∈ cs nm, ∀ ev ∈ b.own, ∀ ta, ev.time = some ta → ta ≤ t := by
    intro b hb ev hev ta hta
    have hmem_flat : ev ∈ ((cs nm).map fun d => d.own).flatten :=
      List.mem_flatten.mpr ⟨b.own, List.mem_map.mpr ⟨b, hb, rfl⟩, hev⟩
    rw [← hflat] at hmem_flat
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem_flat
    exact ht (.conn nm x) (TcpLayerTopRecoverable.mem_subLog hx) ta (by simpa [HostEv.time, hxe] using hta)
  have hwalk : ∀ (before : Option (Conn M)) (xs : List (Inc M)) (j : Nat) (x y : Inc M),
      Linked before (xs.map Inc.toConn) → xs[j]? = some x → xs[j + 1]? = some y →
      ∃ bf, Follows bf x.toConn y.toConn ∧ (j = 0 → bf = before) ∧
        (∀ k, j = k + 1 → ∃ z, xs[k]? = some z ∧ bf = some z.toConn) := by
    intro before xs
    induction xs generalizing before with
    | nil => intro j _ _ _ h; simp at h
    | cons a rest ihx =>
      intro j x y hl hx hy
      cases rest with
      | nil => cases j <;> simp at hy
      | cons d ds =>
        simp only [List.map_cons, Linked] at hl
        cases j with
        | zero => simp at hx hy; subst hx hy; exact ⟨before, hl.1, (fun _ => rfl), (fun _ h => by cases h)⟩
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hx hy
          obtain ⟨bf, h1, h2, h3⟩ := ihx (some a.toConn) j' x y hl.2 hx hy
          refine ⟨bf, h1, (fun h => by cases h), fun k hk => ?_⟩
          cases hk; cases j' with
          | zero => exact ⟨a, rfl, h2 rfl⟩
          | succ k' => exact h3 k' rfl
  have hwalkR : ∀ (xs : List (Inc M)) (j : Nat) (x y : Inc M),
      IncReopens cfgOf secret tolPpm xs → xs[j]? = some x → xs[j + 1]? = some y →
      y.start = .reopened → ∀ net, network x.pair = some net →
        ReopenOkUntimed cfgOf secret net tolPpm x.agreed x.proto y.agreed y.proto
          (proj (entries (resumedOwn ((xs.drop (j + 2)).map Inc.toConn)))) := by
    intro xs
    induction xs with
    | nil => intro j _ _ _ h; simp at h
    | cons a rest ihr =>
      intro j x y hr hx hy
      cases rest with
      | nil => cases j <;> simp at hy
      | cons d ds =>
        simp only [IncReopens] at hr
        cases j with
        | zero => simp at hx hy; subst hx hy; exact hr.1
        | succ j' => exact ihr j' x y hr.2 hx hy
  have hall_log : ∀ (idx : Nat) (b : Inc M), (cs nm)[idx]? = some b →
      ∀ ev ∈ b.log, ∀ ta, ev.time = some ta → ta ≤ t := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | h idx ih =>
      intro b hbi ev hev ta hta
      have hb_mem : b ∈ cs nm := List.mem_of_getElem? hbi
      rw [show b.log = b.carried ++ b.own from rfl, List.mem_append] at hev
      rcases hev with hcar | hown
      · cases idx with
        | zero =>
          obtain ⟨c0, rest0, hcs0, -, hc0_car⟩ := hfirst
          rw [hcs0] at hbi; cases hbi; rw [hc0_car] at hcar; cases hcar
        | succ m =>
          have hm_lt : m < (cs nm).length := by have := (List.getElem?_eq_some_iff.mp hbi).1; omega
          obtain ⟨p, hpm⟩ : ∃ p, (cs nm)[m]? = some p := ⟨(cs nm)[m]'hm_lt, List.getElem?_eq_getElem hm_lt⟩
          obtain ⟨bf, ⟨_, _, hcm⟩, hz, hs⟩ := hwalk none (cs nm) m p b hlink hpm hbi
          cases hst : b.start with
          | fresh => simp only [hst] at hcm; rw [hcm] at hcar; cases hcar
          | listen =>
            simp only [hst] at hcm; rw [hcm] at hcar
            have hsub : ev ∈ p.log := by
              unfold listenCarried at hcar
              rw [List.mem_append] at hcar
              rcases hcar with h1 | h2
              · unfold startPrefix at h1; exact List.mem_of_mem_take h1
              · exact List.mem_of_mem_drop (List.mem_filter.mp h2).1
            exact ih m (by omega) p hpm ev hsub ta hta
          | reopened =>
            simp only [hst] at hcm
            obtain ⟨x, y, m0, hplast, hby⟩ := hcm
            rw [hby, reopenCarried, List.mem_append, List.mem_singleton] at hcar
            rcases hcar with setting | rfl
            · exact ih m (by omega) p hpm ev (List.mem_filter.mp setting).1 ta hta
            · obtain ⟨net_p, hnet_p, -, -⟩ := hok0 p (List.mem_of_getElem? hpm)
              have hro := hwalkR (cs nm) m p b hreop hpm hbi hst net_p hnet_p
              obtain ⟨x', y', _, hx'last, _, hopen_eq, hyt, -, -⟩ := hro.2.2.1
              have hy_eq : y = y' := by
                have hbp : b.proto = .received y :: proj (entries b.own) := by
                  show proj (entries (b.carried ++ b.own)) = _
                  rw [hby, HostCalls.Uniq.entries_append, HostCalls.Uniq.proj_append, reopenCarried_proj]
                  rfl
                rw [hbp] at hopen_eq
                exact Event.received.inj (List.cons.inj hopen_eq).1
              have hx_eq : x = x' := by
                have hpp : p.proto.getLast? = some (.received x) := by
                  obtain ⟨prep, hp_eq⟩ := List.getLast?_eq_some_iff.mp hplast
                  show (proj (entries p.log)).getLast? = _
                  have heapp : ∀ xs ys : List (Ev M), entries (xs ++ ys) = entries xs ++ entries ys := by
                    intro xs ys; induction xs with | nil => rfl | cons a r ih => cases a <;> simp [entries, ih]
                  rw [hp_eq, heapp, show ∀ xs ys : List (Entry M), proj (xs ++ ys) = proj xs ++ proj ys from
                    fun _ _ => by simp [proj, List.filterMap_append]]
                  simp [entries, proj, Entry.event?]
                rw [hpp] at hx'last
                exact Event.received.inj (Option.some.inj hx'last)
              have hta_eq : ta = y.t := by simpa [Ev.time, Entry.time] using hta.symm
              rw [hta_eq, hy_eq, hyt, ← hx_eq]
              exact ih m (by omega) p hpm (.entry (.received x m0)) (List.mem_of_getLast? hplast) x.t rfl
          | resumed _ =>
            simp only [hst] at hcm
            obtain ⟨bf0, hbf_eq, hcar_eq, -⟩ := hcm
            rw [hcar_eq, resumeCarried, List.mem_append] at hcar
            rcases hcar with prior | setting
            swap
            · have member : ev ∈ p.log := List.mem_append_right _ (List.mem_filter.mp setting).1
              exact ih m (by omega) p hpm ev member ta hta
            cases m with
            | zero => rw [hz rfl] at hbf_eq; cases hbf_eq
            | succ k =>
              obtain ⟨z, hz_at, hzb⟩ := hs k rfl
              rw [hzb] at hbf_eq; cases hbf_eq
              have hdl_sub : ev ∈ z.log := by
                cases hl : z.log with
                | nil => rw [hl] at prior; cases prior
                | cons a0 xs0 =>
                  rw [hl] at prior
                  have hne : (a0 :: xs0) ≠ [] := List.cons_ne_nil a0 xs0
                  rw [← List.dropLast_append_getLast hne]; exact List.mem_append_left _ prior
              exact ih k (by omega) z hz_at ev hdl_sub ta hta
      · exact hall_own b hb_mem ev hown ta hta
  obtain ⟨idx, hci⟩ := List.mem_iff_getElem?.mp hc
  intro x hx
  suffices ∀ ys : List (Ev M), (∀ ev ∈ ys, ∀ ta, ev.time = some ta → ta ≤ t) →
      x ∈ entries ys → x.time ≤ t from this c.log (hall_log idx c hci) hx
  intro ys hys hmem
  induction ys with
  | nil => cases hmem
  | cons y rest ih =>
    cases y with
    | entry en =>
      simp only [entries, List.mem_cons] at hmem
      rcases hmem with rfl | hr
      · exact hys (.entry x) (List.mem_cons_self ..) x.time rfl
      · exact ih (fun ev hev => hys ev (List.mem_cons_of_mem _ hev)) hr
    | dropped _ _ _ => exact ih (fun ev hev => hys ev (List.mem_cons_of_mem _ hev)) hmem
    | reset t0 s0 er0 =>
      simp only [entries, List.mem_cons] at hmem
      rcases hmem with rfl | hr
      · exact hys (.reset t0 s0 er0) (List.mem_cons_self ..) t0 rfl
      · exact ih (fun ev hev => hys ev (List.mem_cons_of_mem _ hev)) hr

/-! ## `call_close` helpers: `queued = 0` in `Listen`, `upsertReport` for `.closing`, and `arm_idle` on `FinWait1` -/

/-- On any trace satisfying `UserCallsStateOk` that is currently in `LISTEN`
(`listening tr = true`), no `SEND` call could have been accepted, so
`sendStream tr = []` and `queued a tr = 0`. -/
theorem queued_zero_of_listen {M : Type} (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (hucs : UserCallsStateOk a tr reopened)
    (hlis : listening tr = true) :
    queued a tr = 0 := by
  have hstream : sendStream tr = [] := by
    unfold sendStream
    suffices hno : ∀ e ∈ tr, ∀ t d u p, e ≠ Entry.user t (.send d u p) by
      have hfm_nil : ∀ xs : List (Entry M),
          (∀ e ∈ xs, ∀ t d u p, e ≠ Entry.user t (.send d u p)) →
          xs.filterMap (fun e => match e with | .user _ (.send d _ _) => some d | _ => none) = [] := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons e rest ih =>
          intro hno'
          cases e with
          | user t u =>
            cases u with
            | send d ug ps => exact absurd rfl (hno' _ (List.mem_cons_self ..) t d ug ps)
            | _ => simp only [List.filterMap_cons]; exact ih (fun x hx => hno' x (List.mem_cons_of_mem _ hx))
          | _ => simp only [List.filterMap_cons]; exact ih (fun x hx => hno' x (List.mem_cons_of_mem _ hx))
      have hfm : (tr.filterMap fun e => match e with
          | .user _ (.send d _ _) => some d
          | _ => none) = [] := hfm_nil tr hno
      show (tr.filterMap fun e => match e with
          | .user _ (.send d _ _) => some d
          | _ => none).flatten = []
      rw [hfm]; rfl
    intro e he t d u p hsend
    subst hsend
    obtain ⟨i, hi_at⟩ := List.mem_iff_getElem?.mp he
    have hpre_i : (tr.take i, Entry.user t (.send d u p)) ∈ prefixes tr :=
      mem_prefixes_of_getElem? hi_at
    obtain ⟨hlive_i, _, hnlis_i⟩ := hucs _ hpre_i
    -- Unpack `listening tr = true`
    have hlis' := hlis
    unfold listening at hlis'
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hlis'
    obtain ⟨⟨⟨hlc_tr, hne_tr⟩, hps_tr⟩, hos_tr⟩ := hlis'
    -- Prefix `tr.take k` inherits `ended = false`, `peerSyn = none`, `ourSyns = []`
    have hproj_sub : ∀ k, ∃ suf, proj tr = proj (tr.take k) ++ suf := fun k => by
      have hsplit : tr = tr.take k ++ tr.drop k := (List.take_append_drop k tr).symm
      have happ : proj (tr.take k ++ tr.drop k) = proj (tr.take k) ++ proj (tr.drop k) :=
        List.filterMap_append
      exact ⟨proj (tr.drop k), by rw [← happ, ← hsplit]⟩
    have hpre_facts : ∀ k, ended (proj (tr.take k)) = false ∧
        (peerSyn (proj (tr.take k))).isNone = true ∧
        (ourSyns (proj (tr.take k))).isEmpty = true := by
      intro k
      obtain ⟨suf, hsuf⟩ := hproj_sub k
      refine ⟨?_, ?_, ?_⟩
      · cases h0 : ended (proj (tr.take k)) with
        | false => rfl
        | true =>
          have : ended (proj tr) = true := by
            rw [hsuf]; unfold ended
            rw [withPrefix_append_local, List.any_append]
            have h0' : (withPrefix (proj (tr.take k))).any _ = true := h0
            rw [h0']; rfl
          rw [this] at hne_tr; cases hne_tr
      · cases h0 : (peerSyn (proj (tr.take k))).isNone with
        | true => rfl
        | false =>
          have hps_some : (peerSyn (proj (tr.take k))).isSome = true := by
            cases h1 : peerSyn (proj (tr.take k)) <;> simp [h1] at h0 ⊢
          obtain ⟨ps, hps_eq⟩ := Option.isSome_iff_exists.mp hps_some
          have hps_eq' : (rxs (proj (tr.take k))).find? (fun r => r.seg.isSyn && (r.d.action == .process)) = some ps := hps_eq
          have hmem : ps ∈ rxs (proj (tr.take k)) := List.mem_of_find?_eq_some hps_eq'
          have hpred : (ps.seg.isSyn && (ps.d.action == .process)) = true :=
            List.find?_some (p := fun r : Rx => r.seg.isSyn && (r.d.action == .process)) hps_eq'
          have hmem' : ps ∈ rxs (proj tr) := by
            rw [hsuf]; simp only [rxs, List.filterMap_append, List.mem_append]; exact Or.inl hmem
          have hne_none : (peerSyn (proj tr)).isNone = false := by
            unfold peerSyn
            cases hf : (rxs (proj tr)).find? (fun r => r.seg.isSyn && (r.d.action == .process)) with
            | some _ => rfl
            | none => exact absurd hpred (by have := List.find?_eq_none.mp hf ps hmem'; simp [this])
          rw [hne_none] at hps_tr; cases hps_tr
      · cases h0 : (ourSyns (proj (tr.take k))).isEmpty with
        | true => rfl
        | false =>
          obtain ⟨s0, hs0⟩ : ∃ s0, s0 ∈ ourSyns (proj (tr.take k)) := by
            cases h1 : ourSyns (proj (tr.take k)) with
            | nil => simp [h1] at h0
            | cons a rest => exact ⟨a, List.mem_cons_self ..⟩
          have hmem' : s0 ∈ ourSyns (proj tr) := by
            rw [hsuf]; unfold ourSyns
            simp only [txs, List.filterMap_append, List.map_append, List.filter_append, List.mem_append]
            exact Or.inl hs0
          have : (ourSyns (proj tr)).isEmpty = false := by
            cases h1 : ourSyns (proj tr) with
            | nil => rw [h1] at hmem'; cases hmem'
            | cons _ _ => rfl
          rw [this] at hos_tr; cases hos_tr
    -- At `i`, `phase = .start`, so `connectionLive` implies `(tr.take i).any openCall = true`
    obtain ⟨hne_i, hps_i, hos_i⟩ := hpre_facts i
    have hph_i : phase a (proj (tr.take i)) = .start := by
      unfold phase established
      have hps_s : (peerSyn (proj (tr.take i))).isSome = false := by
        cases h1 : peerSyn (proj (tr.take i)) <;> simp [h1] at hps_i ⊢
      simp [hps_s, hos_i]
    have hopen_i : (tr.take i).any Entry.openCall = true := by
      unfold connectionLive at hlive_i
      rw [hph_i, hne_i] at hlive_i
      exact List.any_eq_true.mpr (by simpa using hlive_i)
    -- Since `listening (tr.take i) = false`, `lastCall (tr.take i) openFn ≠ some true`
    set openFn : UserCall → Option Bool := fun c => match c with
      | .openPassive _ => some true | .openActive .. => some false | _ => none
    have hnlc_i : lastCall (tr.take i) openFn ≠ some true := by
      intro hlc_i
      have : listening (tr.take i) = true := by
        change (lastCall (tr.take i) openFn == some true &&
          !ended (proj (tr.take i)) && (peerSyn (proj (tr.take i))).isNone &&
          (ourSyns (proj (tr.take i))).isEmpty) = true
        rw [hlc_i, hne_i, hps_i, hos_i]; rfl
      rw [this] at hnlis_i; cases hnlis_i
    -- Since `lastCall tr openFn = some true` while `lastCall (tr.take i) openFn ≠ some true`,
    -- there must be some `.user t2 (.openPassive la)` in `tr.drop i`!
    have hex_op : ∃ j t2 la, i ≤ j ∧ tr[j]? = some (Entry.user t2 (.openPassive la)) := by
      by_contra hno_op
      have hdrop_no : ∀ e ∈ tr.drop i, match e with
          | .user _ (.openPassive _) => False | _ => True := by
        intro x hx
        obtain ⟨k, hk_at⟩ := List.mem_iff_getElem?.mp hx
        have htr_at : tr[i + k]? = some x := by rwa [List.getElem?_drop] at hk_at
        cases x with
        | user t2 u2 =>
          cases u2 with
          | openPassive la => exact hno_op ⟨i + k, t2, la, Nat.le_add_right i k, htr_at⟩
          | _ => trivial
        | _ => trivial
      have htr_eq : tr = tr.take i ++ tr.drop i := (List.take_append_drop i tr).symm
      have hlc_tr' : lastCall (tr.take i ++ tr.drop i) openFn = some true := by
        rw [← htr_eq]; exact hlc_tr
      unfold lastCall at hlc_tr'
      rw [List.reverse_append, List.filterMap_append] at hlc_tr'
      generalize hfm : List.filterMap (fun e => match e with | Entry.user _ c => openFn c | _ => none) (tr.drop i).reverse = l_drop at hlc_tr'
      cases l_drop with
      | nil =>
        rw [List.nil_append] at hlc_tr'
        exact hnlc_i hlc_tr'
      | cons b bs =>
        rw [List.cons_append, List.head?_cons] at hlc_tr'
        have hb : b = true := Option.some.inj hlc_tr'
        subst hb
        have hmem_t : true ∈ List.filterMap (fun e => match e with | Entry.user _ c => openFn c | _ => none) (tr.drop i).reverse := by
          rw [hfm]; exact List.mem_cons_self ..
        obtain ⟨x, hx_rev, hx_fn⟩ := List.mem_filterMap.mp hmem_t
        have hbad := hdrop_no x (List.mem_reverse.mp hx_rev)
        cases x with
        | user t2 u2 =>
          cases u2 <;> simp [openFn] at hx_fn hbad
        | _ => simp at hx_fn
    obtain ⟨j, t2, la, hij, hj_at⟩ := hex_op
    have hpre_j : (tr.take j, Entry.user t2 (.openPassive la)) ∈ prefixes tr :=
      mem_prefixes_of_getElem? hj_at
    have hnlive_j : ¬ connectionLive a (tr.take j) reopened = true := hucs _ hpre_j
    -- Contradiction: `tr.take i` is a prefix of `tr.take j`, so `connectionLive` is true at `j`!
    obtain ⟨hne_j, -, -⟩ := hpre_facts j
    have hopen_j : (tr.take j).any Entry.openCall = true := by
      have hti : tr.take i = (tr.take j).take i := by rw [List.take_take, Nat.min_eq_left hij]
      have hsplit : tr.take j = tr.take i ++ (tr.take j).drop i := by
        conv_lhs => rw [← List.take_append_drop i (tr.take j), ← hti]
      rw [hsplit, List.any_append, hopen_i]; rfl
    exact hnlive_j (by unfold connectionLive; rw [hopen_j, hne_j]; rfl)
  unfold queued written; rw [hstream]; simp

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

theorem arm_idle_finWait1_notBefore {Bf Rn : Type} {c : conn.Conn Bf Rn} {now1 : U64}
    (hidle : c.idle = conn.Idle.On)
    (hut_wf : c.user_timeout_ms = seq.FAR ∨
      (1 ≤ c.user_timeout_ms.val ∧ c.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hout_le : c.outstanding_since.val ≤ now1.val)
    (hlh_le : c.last_heard.val ≤ now1.val)
    (hiss_le : c.send.iss.val ≤ c.send.una.val)
    (hfut_ne : TcpLayerTopCloseSpec.finWait1UserTimeout c ≠ seq.FAR) :
    let c' : conn.Conn Bf Rn :=
      { c with
        now := now1,
        owes := true,
        changed := true,
        incarnation.state := conn.State.FinWait1,
        incarnation.send := { c.incarnation.send with fin := conn.Fin.Queued },
        incarnation.keep_alive_at := seq.FAR,
        incarnation.user_timeout_at := TcpLayerTopCloseSpec.finWait1UserTimeout c }
    IdleEligibleOrUserTimeoutActive c' ∧
    ∃ t_arm, t_arm ≤ now1.val ∧ t_arm < (TcpLayerTopCloseSpec.finWait1UserTimeout c).val := by
  intro c'
  have hfut_orig : c'.user_timeout_at ≠ seq.FAR := hfut_ne
  unfold TcpLayerTopCloseSpec.finWait1UserTimeout at hfut_ne ⊢
  by_cases hms : c.user_timeout_ms = seq.FAR
  · simp [hms] at hfut_ne
  · simp only [hms, ↓reduceIte] at hfut_ne ⊢
    have hms_pos : 1 ≤ c.user_timeout_ms.val := by
      rcases hut_wf with h | h
      · exact absurd h hms
      · exact h.1
    have hrest :
        ¬ (c.send.window = 0#u64 ∧ c.probe_answered = conn.Answered.Yes ∧
            c.send.una ≠ c.send.iss) →
        ((if c.send.max > c.send.una then core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms
          else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
            TcpLayerTopCloseSpec.max64Val (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
              (core.num.U64.saturating_add c.keep_alive_from (TcpLayerTopCloseSpec.connRtoU64 c))
          else seq.FAR) ≠ seq.FAR) →
        IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ now1.val ∧
          t_arm < (if c.send.max > c.send.una then core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms
            else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
              TcpLayerTopCloseSpec.max64Val (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
                (core.num.U64.saturating_add c.keep_alive_from (TcpLayerTopCloseSpec.connRtoU64 c))
            else seq.FAR).val := by
      intro hnot_zw hne2
      by_cases hgt : c.send.max > c.send.una
      · simp only [hgt, ↓reduceIte] at hne2 ⊢
        have hgt' : c.send.una.val < c.send.max.val := hgt
        have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
          rw [UScalar.max_def]; simp [UScalarTy.numBits]
        have hsat : (core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms).val =
            min 18446744073709551615 (c.outstanding_since.val + c.user_timeout_ms.val) := by
          rw [core.num.U64.saturating_add_val_eq, hmax]
        have hfar : seq.FAR.val = 18446744073709551615 := by
          simp [seq.FAR, core.num.U64.MAX, U64.rMax]
        have hlt_max : (core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms).val < 18446744073709551615 := by
          have hne_val : (core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms).val ≠ seq.FAR.val :=
            fun heq => hne2 (UScalar.eq_of_val_eq heq)
          omega
        refine ⟨⟨hidle, Or.inr ⟨hfut_orig, hms, trivial, hnot_zw, Or.inl hgt'⟩⟩,
          c.outstanding_since.val, hout_le, by omega⟩
      · simp only [hgt, ↓reduceIte] at hne2 ⊢
        by_cases hka : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)) = true
        · simp only [hka, ↓reduceIte] at hne2 ⊢
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hka
          have hka1 : c.keep_alive_ms ≠ seq.FAR := hka.1
          have hka2 : 2 ≤ c.probes_unanswered.val := hka.2
          have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
            rw [UScalar.max_def]; simp [UScalarTy.numBits]
          have hsat : (core.num.U64.saturating_add c.last_heard c.user_timeout_ms).val =
              min 18446744073709551615 (c.last_heard.val + c.user_timeout_ms.val) := by
            rw [core.num.U64.saturating_add_val_eq, hmax]
          have hfar : seq.FAR.val = 18446744073709551615 := by
            simp [seq.FAR, core.num.U64.MAX, U64.rMax]
          have hge_left : (core.num.U64.saturating_add c.last_heard c.user_timeout_ms).val ≤
              (TcpLayerTopCloseSpec.max64Val (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
                (core.num.U64.saturating_add c.keep_alive_from (TcpLayerTopCloseSpec.connRtoU64 c))).val := by
            unfold TcpLayerTopCloseSpec.max64Val
            split_ifs with hcmp
            · have : (core.num.U64.saturating_add c.last_heard c.user_timeout_ms).val <
                (core.num.U64.saturating_add c.keep_alive_from (TcpLayerTopCloseSpec.connRtoU64 c)).val := hcmp
              omega
            · exact Nat.le_refl _
          have hlt_max : (TcpLayerTopCloseSpec.max64Val (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
              (core.num.U64.saturating_add c.keep_alive_from (TcpLayerTopCloseSpec.connRtoU64 c))).val < 18446744073709551615 := by
            have hne_val : (TcpLayerTopCloseSpec.max64Val (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
                (core.num.U64.saturating_add c.keep_alive_from (TcpLayerTopCloseSpec.connRtoU64 c))).val ≠ seq.FAR.val :=
              fun heq => hne2 (UScalar.eq_of_val_eq heq)
            have hbd := (TcpLayerTopCloseSpec.max64Val (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
                (core.num.U64.saturating_add c.keep_alive_from (TcpLayerTopCloseSpec.connRtoU64 c))).hBounds
            change _ < 2 ^ 64 at hbd
            omega
          refine ⟨⟨hidle, Or.inr ⟨hfut_orig, hms, trivial, hnot_zw, Or.inr ⟨hka1, hka2⟩⟩⟩,
            c.last_heard.val, hlh_le, by omega⟩
        · simp only [hka, Bool.false_eq_true, ↓reduceIte] at hne2
          exact absurd rfl hne2
    cases hp : c.probe_answered with
    | No =>
      simp only [hp, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hfut_ne ⊢
      exact hrest (by rintro ⟨-, h2, -⟩; rw [hp] at h2; cases h2) hfut_ne
    | Yes =>
      by_cases hw0 : c.send.window = 0#u64
      · by_cases hgt_iss : c.send.una > c.send.iss
        · simp only [hp, hw0, hgt_iss, decide_true, Bool.and_true, ↓reduceIte] at hfut_ne
          exact absurd rfl hfut_ne
        · have heq_iss : c.send.una = c.send.iss := by
            apply UScalar.eq_of_val_eq
            have : ¬ (c.send.iss.val < c.send.una.val) := hgt_iss
            omega
          simp only [hp, hw0, hgt_iss, decide_true, decide_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte] at hfut_ne ⊢
          exact hrest (by rintro ⟨-, -, h3⟩; exact h3 heq_iss) hfut_ne
      · simp only [hp, hw0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hfut_ne ⊢
        exact hrest (by rintro ⟨h1, -, -⟩; exact hw0 h1) hfut_ne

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
      row.user_timeout_at.val = userTimeoutDeadline row) := by
  refine ⟨by rw [htim, hka, hut]; simp [conn.Timers.NONE],
    fun _ => how,
    fun _ => ⟨hka, hut, how⟩,
    fun _ => ⟨by unfold keepAliveDeadline; simp [hst, hka],
      by unfold userTimeoutDeadline; simp [hst, hut]⟩⟩

theorem connRtoU64_val_eq {Bf Rn : Type} (c : conn.Conn Bf Rn) :
    (TcpLayerTopCloseSpec.connRtoU64 c).val = min c.rtt.rto.val seq.FAR.val := by
  unfold TcpLayerTopCloseSpec.connRtoU64
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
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

theorem finWait1UserTimeout_val_eq_userTimeoutDeadline {Bf Rn : Type}
    (c r' : conn.Conn Bf Rn)
    (hst : r'.state = conn.State.FinWait1)
    (h1 : r'.user_timeout_ms = c.user_timeout_ms)
    (h2 : r'.send.window = c.send.window)
    (h3 : r'.probe_answered = c.probe_answered)
    (h4 : r'.send.max = c.send.max)
    (h5 : r'.send.una = c.send.una)
    (h6 : r'.outstanding_since = c.outstanding_since)
    (h7 : r'.keep_alive_ms = c.keep_alive_ms)
    (h8 : r'.probes_unanswered = c.probes_unanswered)
    (h9 : r'.last_heard = c.last_heard)
    (h10 : r'.keep_alive_from = c.keep_alive_from)
    (h11 : r'.rtt.rto = c.rtt.rto)
    (h12 : r'.send.iss = c.send.iss)
    (hiss_le : c.send.iss.val ≤ c.send.una.val) :
    (TcpLayerTopCloseSpec.finWait1UserTimeout c).val = userTimeoutDeadline r' := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hsat : ∀ a b : U64, (core.num.U64.saturating_add a b).val = min (a.val + b.val) seq.FAR.val := fun a b => by
    rw [core.num.U64.saturating_add_val_eq, hmax, hfar]; omega
  have hmax64 : ∀ a b : U64, (TcpLayerTopCloseSpec.max64Val a b).val = max a.val b.val := fun a b => by
    unfold TcpLayerTopCloseSpec.max64Val
    by_cases h : a < b
    · have hv : a.val < b.val := h; simp only [h, ↓reduceIte]; omega
    · have hv : ¬ (a.val < b.val) := h; simp only [h, ↓reduceIte]; omega
  unfold TcpLayerTopCloseSpec.finWait1UserTimeout userTimeoutDeadline
  rw [hst, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  by_cases hms : c.user_timeout_ms = seq.FAR
  · simp [hms]
  · simp only [hms, ↓reduceIte, Bool.false_eq_true, or_false]
    have hbranch :
        (if c.send.max > c.send.una then core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms
         else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
           TcpLayerTopCloseSpec.max64Val (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
             (core.num.U64.saturating_add c.keep_alive_from (TcpLayerTopCloseSpec.connRtoU64 c))
         else seq.FAR).val =
        if c.send.una.val < c.send.max.val then
          min (c.outstanding_since.val + c.user_timeout_ms.val) seq.FAR.val
        else if c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val then
          max (min (c.last_heard.val + c.user_timeout_ms.val) seq.FAR.val)
            (min (c.keep_alive_from.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val)
        else seq.FAR.val := by
      by_cases hgt : c.send.max > c.send.una
      · have hgtv : c.send.una.val < c.send.max.val := hgt
        simp only [hgt, hgtv, ↓reduceIte, hsat]
      · have hngtv : ¬ (c.send.una.val < c.send.max.val) := hgt
        simp only [hgt, hngtv, ↓reduceIte]
        by_cases hka : c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val
        · have hkab : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
            exact ⟨hka.1, hka.2⟩
          simp only [hkab, ↓reduceIte]
          split_ifs
          rw [hmax64, hsat, hsat, connRtoU64_val_eq]
        · have hkab : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)) = false := by
            cases hb : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8))
            · rfl
            · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hb
              exact absurd ⟨hb.1, hb.2⟩ hka
          simp only [hkab, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          rfl
    cases hp : c.probe_answered with
    | Yes =>
      by_cases hw : c.send.window = 0#u64
      · by_cases hgt_iss : c.send.una > c.send.iss
        · have hne_iss : c.send.una.val ≠ c.send.iss.val := by
            have : c.send.iss.val < c.send.una.val := hgt_iss; omega
          simp [hw, hgt_iss, hne_iss]
        · have heq_iss : c.send.una.val = c.send.iss.val := by
            have : ¬ (c.send.iss.val < c.send.una.val) := hgt_iss; omega
          have heq_u : c.send.una = c.send.iss := UScalar.eq_of_val_eq heq_iss
          simp only [hw, hgt_iss, decide_true, decide_false, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte]
          rw [show (c.send.una == c.send.iss) = true by rw [heq_u]; exact beq_self_eq_true _]
          simp only [Bool.true_eq_false, and_false, ↓reduceIte]
          exact hbranch
      · simp only [hw, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, false_and]
        exact hbranch
    | No =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, and_false, false_and]
      exact hbranch

end TcpLayerTopCloseHelpers
