import RfcFormTcpCalls.LastRules
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # Relational `TcpTopInv` -> `OnTime` / `Recoverable` bridge (`TcpLayerTopDataRelOnTime`)

Connects `TcpLayerTopInv` (`ClockInv`, `HostQueueInv`, `RowsInv`, `RowMatchesInc`)
to the recoverability proof and the receive trace alignment lemmas:
* `recoverable_of_ge`: antitonicity of `Rfc.Recoverable` in the start time `t`.
* `inc_entries_time_le_of_host_le`: entry-time bound `≤ t` for every `c ∈ cs nm`.
* `inc_ports_loc_of_hostReads`: port & `localAddress` consistency across
  `c.carried ++ c.own` for every `c ∈ cs nm`.
* `closed_inc_ended_timed_of_rowsInv`: discharges the timed `Recoverable →
  AckDeadlinesOkCalls ∧ FinishedAckOkCalls` clause of `RowsInv.closed_inc_ended`
  in one line for any post-step state `(s', cs', l')`.
* `recoverable_of_tcpTopInv_step`: master `OnTime` theorem finishing all live
  records and draining all owed resets & pending reports at time `t`.
* `onTime_snoc_dataUser_step`: one-line `OnTime` specialization for
  `IsDataUserEntry` (`call_send` and `call_receive`), where `c'.proto = c.proto`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept
open TcpLayerTopDataAlign TcpLayerTopDataRfc TcpLayerTopDataAgreedIndep

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRelOnTime

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Antitonicity & entry-time bounds across `RecReads` -/

theorem recoverable_of_ge {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {t₁ t₂ : Nat}
    (hrec : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t₂) (hle : t₁ ≤ t₂) :
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t₁ := by
  obtain ⟨ext, hown, hfrom, hfin⟩ := hrec
  exact ⟨ext, hown, fun e he te ht => Nat.le_trans hle (hfrom e he te ht), hfin⟩

private theorem proj_time_le_of_entries_le {tr : List (Entry Msg)} {t : Nat}
    (h : ∀ y ∈ tr, y.time ≤ t) :
    ∀ e ∈ proj tr, e.time ≤ t := by
  intro e he
  obtain ⟨y, hy, hev⟩ := List.mem_filterMap.mp he
  have hyt := h y hy
  cases y with
  | sent x m => simp [Entry.event?] at hev; subst hev; exact hyt
  | received x m => simp [Entry.event?] at hev; subst hev; exact hyt
  | wire w => simp [Entry.event?] at hev; subst hev; exact hyt
  | user _ uc =>
    cases uc <;> simp [Entry.event?] at hev
    subst hev; exact hyt
  | _ => simp [Entry.event?] at hev

theorem inc_entries_time_le_of_host_le {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm t : Nat}
    (hreads : HostReads cfgOf secret tolPpm cfg l cs cookies)
    (hhost_le : ∀ e ∈ l, ∀ ta, e.time = some ta → ta ≤ t)
    (hnm : nm ∈ names l) :
    ∀ c ∈ cs nm, ∀ y ∈ entries c.log, y.time ≤ t := by
  exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hreads hhost_le hnm

theorem inc_proto_time_le_of_host_le {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm t : Nat}
    (hreads : HostReads cfgOf secret tolPpm cfg l cs cookies)
    (hhost_le : ∀ e ∈ l, ∀ ta, e.time = some ta → ta ≤ t)
    (hnm : nm ∈ names l) :
    ∀ c ∈ cs nm, ∀ e ∈ c.proto, e.time ≤ t :=
  fun c hc => proj_time_le_of_entries_le (inc_entries_time_le_of_host_le hreads hhost_le hnm c hc)

/-! ## One-line timed `closed_inc_ended` helper -/

variable {M Bf Rn Rw Ow : Type}

theorem closed_inc_ended_timed_of_rowsInv {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hclock : ClockInv mem laws config key cookieKey deviceMtu s l)
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hreop_clean : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
      ∀ y m, (inc.start = .reopened ∧
        inc.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false)
    (hlisten_clean : ∀ nm ∈ names (toHostLog l), Uniq.AllListenStartClean (cs nm))
    {nm : Nat} (hnm : nm ∈ names (toHostLog l)) {inc : Inc Msg} (hinc : inc ∈ cs nm)
    (hend : ended inc.proto = true) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) →
      AckDeadlinesOkCalls l nm inc.agreed inc.proto ∧
      FinishedAckOkCalls l nm inc.agreed inc.proto := by
  intro hrec
  have hle : ∀ e ∈ inc.proto, e.time ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l := by
    rw [← hclock.clock_eq]
    exact inc_proto_time_le_of_host_le hreads hclock.host_time_le hnm inc hinc
  exact closed_inc_ackDeadlines_and_finished_of_recoverable hrec hreads hnm hinc hend
    (hreop_clean nm hnm) (hlisten_clean nm hnm) hle

/-! ## Master `recoverable_of_tcpTopInv_step` & `onTime_snoc_dataUser_step` -/

theorem linked_init_ended :
    ∀ {b : Option (Conn Msg)} {pre : List (Inc Msg)} {c : Inc Msg},
      Linked b ((pre ++ [c]).map Inc.toConn) → ∀ d ∈ pre, ended d.proto = true
  | _, [], _, _, _, hd => by cases hd
  | b, a :: rest, c, hlk, d, hd => by
    simp only [List.cons_append, List.map_cons] at hlk
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hd; subst hd
      exact hlk.1.1
    | cons a' rest' =>
      rcases List.mem_cons.mp hd with rfl | hr
      · exact hlk.1.1
      · exact linked_init_ended hlk.2 d hr

/-- Master `OnTime` / `Recoverable` theorem for any step `(s, cs, l) -> (s', cs', l')`:
finishes every live record in `l'` (reusing `hrec` on unchanged live records and
`hmod_live` on modified live records) and drains all owed resets and pending reports
at time `t`. -/
theorem recoverable_of_tcpTopInv_step {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {t : Nat}
    (hrec : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t)
    (hclock : ClockInv mem laws config key cookieKey deviceMtu s l)
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hclock' : ClockInv mem laws config key cookieKey deviceMtu s' l')
    (hqueue' : HostQueueInv mem laws s' l')
    (hreads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey))
    (hrows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' l')
    (hsub : ∀ e ∈ l, e ∈ l')
    (hle_l : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t)
    (hle' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l' ≤ t)
    (hmod_live : ∀ i row' inc', ActiveRowInc deviceMtu mem laws s' cs' l' i row' inc' →
      (cs' (slotRecordId i row') = cs (slotRecordId i row') ∧ slotRecordId i row' ∈ names (toHostLog l)) ∨
      (AckDeadlinesOkCalls l' (slotRecordId i row') inc'.agreed inc'.proto ∧
       ∀ idx r, inc'.proto[idx]? = some (.received r) →
         needsAck inc'.agreed (inc'.proto.take idx) r = true → r.t + ackDelayMs ≤ t →
         (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
           tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
         AckDeferredBelow l' (slotRecordId i row') r))
    (hmod_closed : ∀ nm ∈ names (toHostLog l'), ∀ inc ∈ cs' nm,
      ¬ ActiveRowOwns deviceMtu mem laws s' l' nm inc →
      (nm ∈ names (toHostLog l) ∧ inc ∈ cs nm ∧ ¬ ActiveRowOwns deviceMtu mem laws s l nm inc) ∨
      (AckDeadlinesOkCalls l' nm inc.agreed inc.proto ∧ FinishedAckOkCalls l' nm inc.agreed inc.proto))
    (hicmp' : UnmatchedIcmpOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l' (tcpCookieTags cookieKey))
    (hpath' : LastRulesOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l' (tcpCookieTags cookieKey)) :
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l' t := by
  classical
  have hrec_latest : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) :=
    recoverable_of_ge hrec hle_l
  have ht' : s'.clock.val ≤ t := by rw [hclock'.clock_eq]; exact hle'
  have hlive_last : ∀ nm ∈ names (toHostLog l'), ∀ c ∈ cs' nm,
      ended c.proto = false → (cs' nm).getLast? = some c := by
    intro nm hnm c hc hend_f
    have hrec_nm := hreads'.1 nm hnm
    have hne_cs : cs' nm ≠ [] := fun h => by rw [h] at hc; cases hc
    obtain ⟨pre, last, hsplit⟩ := (List.eq_nil_or_concat (cs' nm)).resolve_left hne_cs
    rw [List.concat_eq_append] at hsplit
    rw [hsplit, List.mem_append, List.mem_singleton] at hc
    rcases hc with hpre | rfl
    · have hlk := hrec_nm.2.1; rw [hsplit] at hlk
      have := linked_init_ended hlk c hpre
      rw [hend_f] at this; cases this
    · rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  have hlive_helper : ∀ i row' inc', ActiveRowInc deviceMtu mem laws s' cs' l' i row' inc' →
      AckDeadlinesOkCalls l' (slotRecordId i row') inc'.agreed inc'.proto ∧
      ∀ idx r, inc'.proto[idx]? = some (.received r) →
        needsAck inc'.agreed (inc'.proto.take idx) r = true → r.t + ackDelayMs ≤ t →
        (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
        AckDeferredBelow l' (slotRecordId i row') r := by
    intro i row' inc' hact
    rcases hmod_live i row' inc' hact with ⟨hcs_eq, hnm_l⟩ | ⟨hd, hfr⟩
    · have hgl := hact.2.2.1
      have hne_cs : cs' (slotRecordId i row') ≠ [] := fun h => by rw [h] at hgl; cases hgl
      obtain ⟨pre, last, hsplit⟩ := (List.eq_nil_or_concat (cs' (slotRecordId i row'))).resolve_left hne_cs
      rw [List.concat_eq_append] at hsplit
      have hlast_eq : last = inc' := by
        rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hgl
        exact Option.some.inj hgl
      rw [hlast_eq] at hsplit
      have hproto_le_l : ∀ e ∈ inc'.proto, e.time ≤ t := by
        have h1 := inc_proto_time_le_of_host_le hreads hclock.host_time_le hnm_l inc' (by rw [← hcs_eq, hsplit]; simp)
        intro e he
        have h2 := h1 e he
        rw [hclock.clock_eq] at h2; omega
      obtain ⟨hd0, hfr0⟩ := ackDeadlines_and_fresh_of_recoverable hrec hreads hnm_l
        (hcs_eq.symm.trans hsplit) hact.2.2.2.not_ended (hrows.reopen_no_syn_data _ hnm_l) (hrows.listen_start_clean _ hnm_l) hproto_le_l
      refine ⟨ackDeadlinesOkCalls_mono hsub hd0, fun idx r hi hn hle => ?_⟩
      rcases hfr0 idx r hi hn hle with h1 | hdef
      · exact Or.inl h1
      · exact Or.inr (ackDeferredBelow_mono hsub hdef)
    · exact ⟨hd, hfr⟩
  refine TcpLayerTopRecoverable.recoverable_of_rel_at hclock' hqueue' hreads' hrows' ht' ?_ ?_ ?_ hicmp' hpath'
  · intro nm hnm c hc
    by_cases howns : ActiveRowOwns deviceMtu mem laws s' l' nm c
    · obtain ⟨i, row', hslot', hne_cl', hnm_eq, hm'⟩ := howns
      subst hnm_eq
      have hgl := hlive_last _ hnm c hc hm'.not_ended
      exact (hlive_helper i row' c ⟨hslot', hne_cl', hgl, hm'⟩).1
    · rcases hmod_closed nm hnm c hc howns with ⟨hnm_l, hinc_l, hno_l⟩ | ⟨hd, _⟩
      · exact ackDeadlinesOkCalls_mono hsub ((hrows.closed_inc_ended nm hnm_l c hinc_l hno_l).2.2 hrec_latest).1
      · exact hd
  · intro nm hnm c hc hno
    rcases hmod_closed nm hnm c hc hno with ⟨hnm_l, hinc_l, hno_l⟩ | ⟨_, hf⟩
    · exact finishedAckOkCalls_mono hsub ((hrows.closed_inc_ended nm hnm_l c hinc_l hno_l).2.2 hrec_latest).2
    · exact hf
  · intro i row' inc' hact idx r hi hna
    by_cases hle_r : r.t + ackDelayMs ≤ t
    · rcases (hlive_helper i row' inc' hact).2 idx r hi hna hle_r with
        ⟨k, tx, hik, _, hk, htk, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, hk, Or.inl htk, hacks⟩
      · exact Or.inr (Or.inr hdef)
    · exact Or.inr (Or.inl (by omega))

/-- A SEND or RECEIVE, taken or refused by the record, breaks none of the last three rules. -/
theorem lastRulesOk_snoc_dataUser {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {settled : Nat → Nat → Prop}
    {l : List (CallsEv Msg)} {nm : Nat} {e : Entry Msg}
    (old : LastRulesOk cfgOf secret tolPpm cfg l cookies settled) (he : IsDataUserEntry e) :
    LastRulesOk cfgOf secret tolPpm cfg (l ++ [.host (.conn nm ⟨none, none, .entry e⟩)]) cookies settled :=
  lastRulesOk_append old (by simp [CallsEv.sizeQuiet]) fun x member => by
    rw [List.mem_singleton.mp member]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

/-- A recorded user entry that preserves the selected incarnation's protocol
history carries the existing recovery obligations across its actual host write. -/
theorem onTime_snoc_entry_step {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {now : U64}
    {nm0 : Nat} {init : List (Inc Msg)} {last : Inc Msg} {e : Entry Msg}
    {ev : CallsEv Msg}
    (hproto_last' : ({ last with own := last.own ++ [.entry e] } : Inc Msg).proto = last.proto)
    (ht_e : e.time = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hnm0 : nm0 ∈ names (toHostLog l))
    (hcs_nm0 : cs nm0 = init ++ [last])
    (hclock : ClockInv mem laws config key cookieKey deviceMtu s l)
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hlast_live : ended last.proto = false)
    (hclock' : ClockInv mem laws config key cookieKey deviceMtu s'
      (l ++ [ev]))
    (hqueue' : HostQueueInv mem laws s'
      (l ++ [ev]))
    (hreads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev]))
      (fun n => if n = nm0 then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n) (tcpCookieTags cookieKey))
    (hrows' : RowsInv mem laws config key cookieKey deviceMtu s'
      (fun n => if n = nm0 then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n)
      (l ++ [ev]))
    (hostLog : toHostLog [ev] = [.conn nm0 ⟨none, none, .entry e⟩])
    (eventTime : ev.time = some e.time)
    (rules : LastRulesOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig l
        (tcpCookieTags cookieKey) →
      LastRulesOk (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ [ev])
        (tcpCookieTags cookieKey))
    (notIcmp : ∀ t error, ev ≠ .unmatchedIcmp t error := by intro _ _ eq; cases eq) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    OnTime r l [ev] t t := by
  intro r t hrec
  let cs' : Nat → List (Inc Msg) := fun n =>
    if n = nm0 then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n
  have hsub : ∀ x ∈ l, x ∈ l ++ [ev] := fun x hx => List.mem_append_left _ hx
  have hle_l : r.latest l ≤ t := latest_le_clock l now
  have hev_time : ev.time = some t := eventTime.trans (congrArg some ht_e)
  have hle' : r.latest (l ++ [ev]) ≤ t := by
    rw [latest_snoc_at hle_l hev_time]
  have hicmp' := unmatchedIcmpOk_append (TcpLayerTopRecoverable.unmatchedIcmpOk_of_recoverable hrec)
    (d := [ev]) (by
      intro e' he' t' ic
      rw [List.mem_singleton] at he'
      subst e'
      exact notIcmp t' ic)
  refine recoverable_of_tcpTopInv_step hrec hclock hreads hrows hclock' hqueue' hreads' hrows'
    hsub hle_l hle' ?_ ?_ hicmp'
    (rules (TcpLayerTopRecoverable.lastRulesOk_of_recoverable hrec))
  · intro i row' inc' hact
    by_cases hnm_eq : slotRecordId i row' = nm0
    · right
      have hinc_eq : inc' = { last with own := last.own ++ [.entry e] } := by
        have hgl := hact.2.2.1
        simp only [cs', hnm_eq, ↓reduceIte,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          Option.some.injEq] at hgl
        exact hgl.symm
      subst hinc_eq
      have hproto_le_l : ∀ ev0 ∈ last.proto, ev0.time ≤ t := by
        have h1 := inc_proto_time_le_of_host_le hreads hclock.host_time_le hnm0 last (by rw [hcs_nm0]; simp)
        intro ev0 hev0
        have h2 := h1 ev0 hev0
        rw [hclock.clock_eq] at h2
        exact Nat.le_trans h2 hle_l
      obtain ⟨hd0, hfr0⟩ := ackDeadlines_and_fresh_of_recoverable hrec hreads hnm0
        hcs_nm0 hlast_live (hrows.reopen_no_syn_data nm0 hnm0) (hrows.listen_start_clean nm0 hnm0) hproto_le_l
      rw [hnm_eq, hproto_last']
      refine ⟨ackDeadlinesOkCalls_mono hsub hd0, fun idx rx hi hn hle => ?_⟩
      rcases hfr0 idx rx hi hn hle with h1 | hdef
      · exact Or.inl h1
      · exact Or.inr (ackDeferredBelow_mono hsub hdef)
    · left
      refine ⟨by simp [cs', hnm_eq], ?_⟩
      have hnm' := hact.2.2.2.in_names
      rw [toHostLog_append, names_append, hostLog] at hnm'
      simp only [names, List.mem_append, List.mem_singleton] at hnm'
      rcases hnm' with hl | heq
      · exact hl
      · exact absurd heq hnm_eq
  · intro nm hnm inc hinc hno
    have hnm_l : nm ∈ names (toHostLog l) := by
      rw [toHostLog_append, names_append, hostLog] at hnm
      simp only [names, List.mem_append, List.mem_singleton] at hnm
      rcases hnm with hl | rfl
      · exact hl
      · exact hnm0
    have hinc_l : inc ∈ cs nm := by
      by_cases heq : nm = nm0
      · subst heq
        simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
        rcases hinc with hp | rfl
        · rw [hcs_nm0]; exact List.mem_append_left _ hp
        · exfalso
          have hend_t := (hrows'.closed_inc_ended nm hnm _ (by simp [cs']) hno).1
          rw [hproto_last', hlast_live] at hend_t; cases hend_t
      · simpa [cs', heq] using hinc
    have hno_l : ¬ ActiveRowOwns deviceMtu mem laws s l nm inc := by
      rintro ⟨i, row, _, _, _, hm⟩
      have hend_t := (hrows'.closed_inc_ended nm hnm inc hinc hno).1
      rw [hm.not_ended] at hend_t; cases hend_t
    exact Or.inl ⟨hnm_l, hinc_l, hno_l⟩

/-- A stream user entry has no protocol event, so the selected incarnation's
protocol history is identical after the write. -/
theorem onTime_snoc_dataUser_step {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {now : U64}
    {nm0 : Nat} {init : List (Inc Msg)} {last : Inc Msg} {e : Entry Msg}
    (he : IsDataUserEntry e)
    (ht_e : e.time = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hnm0 : nm0 ∈ names (toHostLog l))
    (hcs_nm0 : cs nm0 = init ++ [last])
    (hclock : ClockInv mem laws config key cookieKey deviceMtu s l)
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hlast_live : ended last.proto = false)
    (hclock' : ClockInv mem laws config key cookieKey deviceMtu s'
      (l ++ [.host (.conn nm0 ⟨none, none, .entry e⟩)]))
    (hqueue' : HostQueueInv mem laws s'
      (l ++ [.host (.conn nm0 ⟨none, none, .entry e⟩)]))
    (hreads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host (.conn nm0 ⟨none, none, .entry e⟩)]))
      (fun n => if n = nm0 then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n) (tcpCookieTags cookieKey))
    (hrows' : RowsInv mem laws config key cookieKey deviceMtu s'
      (fun n => if n = nm0 then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n)
      (l ++ [.host (.conn nm0 ⟨none, none, .entry e⟩)])) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    OnTime r l [.host (.conn nm0 ⟨none, none, .entry e⟩)] t t := by
  have hproto_last' : ({ last with own := last.own ++ [.entry e] } : Inc Msg).proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      exact proj_snoc_none _ _ rfl
  exact onTime_snoc_entry_step hproto_last' ht_e hnm0 hcs_nm0 hclock hreads hrows
    hlast_live hclock' hqueue' hreads' hrows' rfl rfl fun old => lastRulesOk_snoc_dataUser old he

#print axioms recoverable_of_ge
#print axioms inc_entries_time_le_of_host_le
#print axioms inc_proto_time_le_of_host_le
#print axioms closed_inc_ended_timed_of_rowsInv
#print axioms recoverable_of_tcpTopInv_step
#print axioms onTime_snoc_entry_step
#print axioms onTime_snoc_dataUser_step

end TcpLayerTopDataRelOnTime
