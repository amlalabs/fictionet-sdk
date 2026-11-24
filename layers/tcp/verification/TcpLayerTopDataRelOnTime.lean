import TcpLayerTopInv
import TcpLayerTopDataOnTime

/-! # Relational `TcpTopInv` -> `OnTime` / `Recoverable` bridge (`TcpLayerTopDataRelOnTime`)

Connects `TcpLayerTopInv` (`ClockInv`, `HostQueueInv`, `RowsInv`, `RowMatchesInc`)
to `TcpLayerTopDataOnTime.host_finish_live_records` and `TcpLayerTopDataAlign`:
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
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopDataEndpointFinish
open TcpLayerTopDataAlign TcpLayerTopDataOnTime TcpLayerTopDataRfc TcpLayerTopDataAgreedIndep

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRelOnTime

/-! ## Antitonicity & entry-time bounds across `RecReads` -/

theorem recoverable_of_ge {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {t₁ t₂ : Nat}
    (hrec : (tcpHostForm receiveBytes key).Recoverable l t₂) (hle : t₁ ≤ t₂) :
    (tcpHostForm receiveBytes key).Recoverable l t₁ := by
  obtain ⟨ext, hown, hfrom, hfin⟩ := hrec
  exact ⟨ext, hown, fun e he te ht => Nat.le_trans hle (hfrom e he te ht), hfin⟩

private theorem entries_mem_mono {xs ys : List (Ev Msg)} (hxy : ∀ e ∈ xs, e ∈ ys) :
    ∀ z ∈ entries xs, z ∈ entries ys := by
  have hin : ∀ (u : Ev Msg) (l : List (Ev Msg)), u ∈ l → ∀ w ∈ entries [u], w ∈ entries l := by
    intro u l hul w hw
    induction l with
    | nil => cases hul
    | cons v vs ihl =>
      rcases List.mem_cons.mp hul with rfl | hvs
      · cases u <;> simp [entries] at hw ⊢ <;> exact Or.inl hw
      · have := ihl hvs
        cases v <;> simp [entries] at this ⊢
        · exact Or.inr this
        · exact this
        · exact Or.inr this
  intro z hz
  induction xs with
  | nil => cases hz
  | cons a tl ihx =>
    have ha := hxy a List.mem_cons_self
    have htl := ihx (fun u hu => hxy u (List.mem_cons_of_mem _ hu))
    cases a with
    | entry en =>
      simp only [entries, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hin _ ys ha _ List.mem_cons_self
      · exact htl hz'
    | dropped _ _ _ => exact htl hz
    | reset t0 s err =>
      simp only [entries, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hin _ ys ha _ List.mem_cons_self
      · exact htl hz'

private theorem entry_time_le_of_ev_list {evs : List (Ev Msg)} {t : Nat}
    (h : ∀ e ∈ evs, ∀ te, e.time = some te → te ≤ t) :
    ∀ y ∈ entries evs, y.time ≤ t := by
  induction evs with
  | nil => intro _ hy; cases hy
  | cons e rest ih =>
    intro y hy
    have hrest := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    cases e with
    | entry en =>
      simp only [entries, List.mem_cons] at hy
      rcases hy with rfl | hr
      · exact h _ List.mem_cons_self y.time rfl
      · exact hrest y hr
    | dropped _ _ _ => exact hrest y hy
    | reset t0 s err =>
      simp only [entries, List.mem_cons] at hy
      rcases hy with rfl | hr
      · exact h _ List.mem_cons_self t0 rfl
      · exact hrest y hr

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
  | _ => simp [Entry.event?] at hev

private theorem ev_time_le_of_recReads {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Msg)} {cs : List (Inc Msg)} {t : Nat}
    (hrec : RecReads cfgOf secret tolPpm cfg tl cs)
    (htl : ∀ x ∈ tl, ∀ te, x.ev.time = some te → te ≤ t) :
    ∀ c ∈ cs, ∀ e ∈ c.own, ∀ te, e.time = some te → te ≤ t := by
  intro c hc e he te hte
  have hmem : e ∈ (cs.map (·.own)).flatten :=
    List.mem_flatten.mpr ⟨c.own, List.mem_map.mpr ⟨c, hc, rfl⟩, he⟩
  rw [← hrec.2.2.2.2.2.1] at hmem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
  exact htl x hx te hte

private theorem linked_entries_time_le {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {t : Nat} :
    ∀ (cs : List (Inc Msg)) (b : Option (Inc Msg)),
      Linked (b.map Inc.toConn) (cs.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm cs →
      (∀ c ∈ cs, c.Ok cfgOf secret tolPpm cfg) →
      (∀ c ∈ cs, ∀ y ∈ entries c.own, y.time ≤ t) →
      (∀ pb, b = some pb → ∀ y ∈ entries pb.log, y.time ≤ t) →
      (∀ c0 r, cs = c0 :: r → ∀ y ∈ entries c0.carried, y.time ≤ t) →
      ∀ c ∈ cs, ∀ y ∈ entries c.log, y.time ≤ t := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _ _ _ _ _ hc; cases hc
  | cons c rest ih =>
    intro b hlink hreop hok hown hb hcar
    have hc_log : ∀ y ∈ entries c.log, y.time ≤ t := by
      intro y hy
      unfold Conn.log at hy
      rw [entries_append, List.mem_append] at hy
      rcases hy with h1 | h2
      · exact hcar c rest rfl y h1
      · exact hown c List.mem_cons_self y h2
    intro targ htarg
    rcases List.mem_cons.mp htarg with rfl | hr
    · exact hc_log
    · cases rest with
      | nil => cases hr
      | cons d rest' =>
        refine ih (some c) hlink.2 hreop.2
          (fun x hx => hok x (List.mem_cons_of_mem _ hx))
          (fun x hx => hown x (List.mem_cons_of_mem _ hx))
          (fun pb hpb => by cases hpb; exact hc_log) ?_ targ hr
        intro c0 r0 heq y hy
        cases heq
        have hfol := hlink.1.2.2
        cases hds : d.start with
        | fresh => rw [hds] at hfol; rw [hfol] at hy; cases hy
        | listen =>
          rw [hds] at hfol; rw [hfol] at hy
          exact hc_log y (entries_mem_mono (fun e he => List.mem_of_mem_take he) y hy)
        | reopened =>
          rw [hds] at hfol
          obtain ⟨x0, y0, m0, hgl, hcar_d⟩ := hfol
          rw [hcar_d] at hy
          simp only [entries, List.mem_singleton] at hy
          subst hy
          obtain ⟨net, hnet, -, -⟩ := hok c List.mem_cons_self
          have hro := hreop.1 hds net hnet
          obtain ⟨x1, y1, tail1, hglp, _, hop, ht_eq, _, _⟩ := hro.2.2.1
          have hy1 : y0 = y1 := by
            have hp : d.proto = .received y0 :: proj (entries d.own) := by
              unfold Conn.proto Conn.log; rw [hcar_d]; rfl
            rw [hp] at hop; cases hop; rfl
          subst hy1
          have hx_mem : Event.received x1 ∈ c.proto := List.mem_of_getLast? hglp
          have hxt : x1.t ≤ t := proj_time_le_of_entries_le hc_log (.received x1) hx_mem
          change y0.t ≤ t; omega
        | resumed =>
          rw [hds] at hfol
          obtain ⟨pb, hpb, hcar_d, _⟩ := hfol
          cases b with
          | none => simp at hpb
          | some p0 =>
            simp only [Option.map_some, Option.some.injEq] at hpb
            subst hpb
            rw [hcar_d] at hy
            have hsub : ∀ e ∈ p0.log.dropLast, e ∈ p0.log := fun e he => by
              cases hpl : p0.log with
              | nil => rw [hpl] at he; cases he
              | cons _ _ =>
                have hne : p0.log ≠ [] := by rw [hpl]; exact List.cons_ne_nil _ _
                rw [← hpl, ← List.dropLast_append_getLast hne]; exact List.mem_append_left _ he
            exact hb p0 rfl y (entries_mem_mono hsub y hy)

theorem inc_entries_time_le_of_host_le {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm t : Nat}
    (hreads : HostReads cfgOf secret tolPpm cfg l cs)
    (hhost_le : ∀ e ∈ l, ∀ ta, e.time = some ta → ta ≤ t)
    (hnm : nm ∈ names l) :
    ∀ c ∈ cs nm, ∀ y ∈ entries c.log, y.time ≤ t := by
  have hrec := hreads.1 nm hnm
  have hrec0 := hrec
  obtain ⟨⟨c0, rest, hne, _, hcar0⟩, hlink, _, hreop, _, _, _, _, hok⟩ := hrec0
  have hev_le := ev_time_le_of_recReads hrec
    (fun x hx te hte => hhost_le (.conn nm x) (TcpLayerTopRecoverable.mem_subLog hx) te hte)
  exact linked_entries_time_le (cs nm) none hlink hreop hok
    (fun c hc => entry_time_le_of_ev_list (hev_le c hc))
    (fun _ h => by cases h)
    (fun c' r' heq => by rw [hne] at heq; cases heq; rw [hcar0]; intro _ h; cases h)

theorem inc_proto_time_le_of_host_le {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm t : Nat}
    (hreads : HostReads cfgOf secret tolPpm cfg l cs)
    (hhost_le : ∀ e ∈ l, ∀ ta, e.time = some ta → ta ≤ t)
    (hnm : nm ∈ names l) :
    ∀ c ∈ cs nm, ∀ e ∈ c.proto, e.time ≤ t :=
  fun c hc => proj_time_le_of_entries_le (inc_entries_time_le_of_host_le hreads hhost_le hnm c hc)

/-! ## Port & `localAddress` consistency across `HostReads` -/

private def IncPortsLoc (c : Inc Msg) : Prop :=
  (∀ ep ∈ (proj (entries c.log)).filterMap (fun e => match e with
      | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none),
    ep = (c.pair.localSocket.port, c.pair.remoteSocket.port)) ∧
  (∀ y ∈ entries c.log,
    (∀ s m, y = Entry.sent s m → m.localAddress = c.pair.localSocket.address) ∧
    (∀ x m, y = Entry.received x m → m.localAddress = c.pair.localSocket.address))

private def NoTxRxEv (evs : List (Ev Msg)) : Prop :=
  ∀ y ∈ entries evs, (∀ x m, y ≠ Entry.sent x m) ∧ (∀ r m, y ≠ Entry.received r m)

private theorem subLog_index_of_getElem? (nm : Nat) :
    ∀ (l : List (HostEv Msg)) (k : Nat) (x : Tagged Msg),
      (subLog nm l)[k]? = some x →
      ∃ idx < l.length, l[idx]? = some (.conn nm x) ∧ (subLog nm (l.take idx)).length = k := by
  intro l
  induction l with
  | nil => intro _ _ h; simp [subLog] at h
  | cons e rest ih =>
    intro k x hk
    cases e with
    | conn n y =>
      by_cases hn : n = nm
      · subst hn
        simp only [subLog, ↓reduceIte] at hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          exact ⟨0, by simp, rfl, by simp [subLog]⟩
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hk
          obtain ⟨idx, hlt, hget, hlen⟩ := ih k' x hk
          refine ⟨idx + 1, by simp; omega, by simpa using hget, ?_⟩
          simp [subLog, hlen]
      · simp only [subLog, hn, ↓reduceIte] at hk
        obtain ⟨idx, hlt, hget, hlen⟩ := ih k x hk
        refine ⟨idx + 1, by simp; omega, by simpa using hget, ?_⟩
        simp [subLog, hn, hlen]
    | _ =>
      simp only [subLog] at hk
      obtain ⟨idx, hlt, hget, hlen⟩ := ih k x hk
      refine ⟨idx + 1, by simp; omega, by simpa using hget, ?_⟩
      simp [subLog, hlen]

private theorem current_at_split (pre rest : List (Inc Msg)) (c : Inc Msg) (j : Nat)
    (hj : j < c.own.length) :
    current (pre ++ c :: rest) (TcpLayerTopRecoverable.total pre + j) =
      some (c, c.carried ++ c.own.take j) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, TcpLayerTopRecoverable.total_nil, Nat.zero_add]
    cases rest with
    | nil => rfl
    | cons d r => simp [current, hj]
  | cons a tl ih =>
    rw [List.cons_append, TcpLayerTopRecoverable.total_cons]
    have hne : tl ++ c :: rest ≠ [] := by simp
    rw [TcpLayerTopRecoverable.current_cons_ne hne]
    have hge : ¬ (a.own.length + TcpLayerTopRecoverable.total tl + j < a.own.length) := by omega
    simp only [hge, ↓reduceIte]
    have hsub : a.own.length + TcpLayerTopRecoverable.total tl + j - a.own.length =
        TcpLayerTopRecoverable.total tl + j := by omega
    rw [hsub]; exact ih

private theorem incAt_at_split (pre rest : List (Inc Msg)) (c : Inc Msg) (j : Nat)
    (hj : j < c.own.length) :
    incAt (pre ++ c :: rest) (TcpLayerTopRecoverable.total pre + j) = some c := by
  rw [TcpLayerTopRecoverable.incAt_append]
  have hnb : ¬ (TcpLayerTopRecoverable.total pre + j < TcpLayerTopRecoverable.total pre) := by omega
  simp only [hnb, ↓reduceIte, Nat.add_sub_cancel_left]
  simp [incAt, hj]

private theorem withPrefixAux_append_local (acc xs ys : List Event) :
    withPrefixAux acc (xs ++ ys) = withPrefixAux acc xs ++ withPrefixAux (acc ++ xs) ys := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons a t ih =>
    simp only [List.cons_append, withPrefixAux, ih, List.append_assoc, List.nil_append]

private theorem withPrefix_append_local (xs ys : List Event) :
    withPrefix (xs ++ ys) = withPrefix xs ++ withPrefixAux xs ys := by
  simpa [withPrefix] using withPrefixAux_append_local [] xs ys

private theorem noTxRx_of_phase_start_own {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    {pre rest : List (Inc Msg)} {c : Inc Msg}
    (hreads : HostReads cfgOf secret tolPpm cfg l cs)
    (hnm : nm ∈ names l)
    (hcs : cs nm = pre ++ c :: rest)
    (hcar_no : NoTxRxEv c.carried) :
    ∀ k ≤ c.own.length,
      phase c.agreed (proj (entries (c.carried ++ c.own.take k))) = .start →
      NoTxRxEv (c.own.take k) := by
  have hrec := hreads.1 nm hnm
  have hevok := hreads.2.1
  have hmap := hrec.2.2.2.2.2.1
  have htags := hrec.2.2.2.2.2.2.2.1
  obtain ⟨net, hnet, _, htr⟩ := hrec.2.2.2.2.2.2.2.2 c (by rw [hcs]; simp)
  have hShape := htr.1
  have hEvs : ∀ pe ∈ withPrefix c.proto, EventOk net (cfgOf secret) c.agreed pe :=
    htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  intro k
  induction k with
  | zero => intro _ _ y hy; simp [entries] at hy
  | succ k ih =>
    intro hk hph
    have hlt : k < c.own.length := by omega
    have hget_own : c.own[k]? = some (c.own[k]'hlt) := List.getElem?_eq_getElem hlt
    set ev := c.own[k]'hlt
    have htk_eq : c.own.take (k + 1) = c.own.take k ++ [ev] := by
      rw [List.take_add_one, hget_own]; rfl
    have hproj_split : proj (entries (c.carried ++ c.own.take (k + 1))) =
        proj (entries (c.carried ++ c.own.take k)) ++ proj (entries [ev]) := by
      rw [htk_eq, ← List.append_assoc, entries_append, proj_append]
    set p_all := proj (entries (c.carried ++ c.own.take (k + 1)))
    set p_pre := proj (entries (c.carried ++ c.own.take k))
    have hps_all : peerSyn p_all = none := by
      unfold phase at hph
      cases h : (peerSyn p_all).isSome with
      | true =>
        simp only [h, Bool.true_and, ↓reduceIte] at hph
        cases hest : established c.agreed p_all <;> cases hfin : (ourFinSeq p_all).isSome <;>
          simp [hest, hfin] at hph
      | false =>
        cases hp : peerSyn p_all with
        | none => rfl
        | some _ => rw [hp] at h; cases h
    have hos_all : ourSyns p_all = [] := by
      unfold phase at hph
      have hps_f : (peerSyn p_all).isSome = false := by rw [hps_all]; rfl
      have hest_f : established c.agreed p_all = false := by unfold established; rw [hps_f]; rfl
      simp only [hest_f, hps_f, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hph
      cases h : (ourSyns p_all).isEmpty with
      | true => exact List.isEmpty_iff.mp h
      | false => simp [h] at hph
    have hph_pre : phase c.agreed p_pre = .start := by
      have hps_pre : peerSyn p_pre = none := by
        cases h : peerSyn p_pre with
        | none => rfl
        | some r =>
          exfalso
          unfold peerSyn at h
          have hm := List.mem_of_find?_eq_some h
          have hp := List.find?_some h
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          have hrxs_sub : r ∈ rxs p_all := by
            have h1 : p_all = p_pre ++ proj (entries [ev]) := hproj_split
            rw [h1]; unfold rxs; rw [List.filterMap_append]; exact List.mem_append_left _ hm
          have hne : (peerSyn p_all).isSome = true := by
            unfold peerSyn; rw [List.find?_isSome]; exact ⟨r, hrxs_sub, by simp [hp.1, hp.2]⟩
          rw [hps_all] at hne; cases hne
      have hos_pre : ourSyns p_pre = [] := by
        cases h : ourSyns p_pre with
        | nil => rfl
        | cons x xs =>
          exfalso
          have hx : x ∈ ourSyns p_pre := by rw [h]; exact List.mem_cons_self
          unfold ourSyns at hx
          obtain ⟨hx_m, hx_s⟩ := List.mem_filter.mp hx
          obtain ⟨tx, htx, rfl⟩ := List.mem_map.mp hx_m
          have htx_all : tx ∈ txs p_all := by
            have h1 : p_all = p_pre ++ proj (entries [ev]) := hproj_split
            rw [h1]; unfold txs; rw [List.filterMap_append]; exact List.mem_append_left _ htx
          have hx_in : tx.seg ∈ ourSyns p_all :=
            List.mem_filter.mpr ⟨List.mem_map.mpr ⟨tx, htx_all, rfl⟩, hx_s⟩
          rw [hos_all] at hx_in; cases hx_in
      unfold phase established; simp [hps_pre, hos_pre]
    have hpre_no : NoTxRxEv (c.own.take k) := ih (by omega) hph_pre
    have hlog_pre_no : NoTxRxEv (c.carried ++ c.own.take k) := by
      intro y hy
      rw [entries_append, List.mem_append] at hy
      rcases hy with h1 | h2
      · exact hcar_no y h1
      · exact hpre_no y h2
    have hpre_proto_no : (∀ t, Event.sent t ∉ p_pre) ∧ (∀ r, Event.received r ∉ p_pre) := by
      have hmem_log : ∀ y ∈ entries (c.carried ++ c.own.take k), y ∈ entries c.log := fun y hy => by
        unfold Conn.log; rw [entries_append, List.mem_append] at hy ⊢
        rcases hy with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (entries_mem_mono (fun e he => List.mem_of_mem_take he) y h2)
      refine ⟨fun t ht => ?_, fun r hr => ?_⟩
      · obtain ⟨y, hy, hev⟩ := List.mem_filterMap.mp ht
        cases y with
        | sent x m => exact (hlog_pre_no _ hy).1 x m rfl
        | wire w =>
          simp [Entry.event?] at hev; subst hev
          exact hShape _ (hmem_log _ hy)
        | _ => simp [Entry.event?] at hev
      · obtain ⟨y, hy, hev⟩ := List.mem_filterMap.mp hr
        cases y with
        | received x m => exact (hlog_pre_no _ hy).2 x m rfl
        | wire w =>
          simp [Entry.event?] at hev; subst hev
          exact hShape _ (hmem_log _ hy)
        | _ => simp [Entry.event?] at hev
    have hev_no : NoTxRxEv [ev] := by
      intro y hy
      have hmem_c : ∀ e0 : Event, proj (entries [ev]) = [e0] → (p_pre, e0) ∈ withPrefix c.proto := by
        intro e0 he0
        have hsp : c.proto = p_pre ++ e0 :: proj (entries (c.own.drop (k + 1))) := by
          have hc_sp : c.log = (c.carried ++ c.own.take k) ++ [ev] ++ c.own.drop (k + 1) := by
            unfold Conn.log
            rw [List.append_assoc c.carried, List.append_assoc c.carried, ← htk_eq, List.take_append_drop]
          unfold Conn.proto
          rw [hc_sp, entries_append, entries_append, proj_append, proj_append, he0]
          simp [p_pre]
        rw [hsp, withPrefix_append_local]
        exact List.mem_append_right _ (by simp [withPrefixAux])
      refine ⟨fun x m hy_eq => ?_, fun r m hy_eq => ?_⟩
      · subst hy_eq
        have hev_eq : ev = .entry (.sent x m) := by
          cases h : ev with
          | entry en => simp [h, entries] at hy; subst hy; rfl
          | dropped _ _ _ => simp [h, entries] at hy
          | reset _ _ _ => simp [h, entries] at hy
        have hev_e : EventOk net (cfgOf secret) c.agreed (p_pre, .sent x) :=
          hEvs _ (hmem_c (.sent x) (by rw [hev_eq]; rfl))
        have hsr : SendRules (cfgOf secret) c.agreed p_pre x := hev_e.2.2.2.2.2.2.2.1
        have how_nil : owedReplies c.agreed p_pre = [] := by
          have hfold : ∀ (l0 : List (List Event × Event)),
              (∀ pe ∈ l0, (∀ t, pe.2 ≠ .sent t) ∧ (∀ r, pe.2 ≠ .received r)) →
              l0.foldl (owedStep c.agreed) [] = [] := by
            intro l0
            induction l0 with
            | nil => intro _; rfl
            | cons hd tl ihf =>
              intro hall
              have hhd := hall hd List.mem_cons_self
              have hst : owedStep c.agreed [] hd = [] := by
                cases h2 : hd.2 with
                | sent t => exact absurd h2 (hhd.1 t)
                | received r => exact absurd h2 (hhd.2 r)
                | _ => simp [TcpProtoSpec.owedStep, h2]
              simp only [List.foldl_cons, hst]
              exact ihf (fun pe hpe => hall pe (List.mem_cons_of_mem _ hpe))
          unfold owedReplies
          apply hfold
          intro pe hpe
          have hmem : pe.2 ∈ p_pre := by
            have haux : ∀ acc xs, pe ∈ withPrefixAux acc xs → pe.2 ∈ xs := by
              intro acc xs
              induction xs generalizing acc with
              | nil => intro h; cases h
              | cons a tl iha =>
                intro h; simp only [withPrefixAux, List.mem_cons] at h
                rcases h with rfl | hr
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (iha _ hr)
            exact haux [] p_pre hpe
          exact ⟨fun t h => hpre_proto_no.1 t (h ▸ hmem), fun r h => hpre_proto_no.2 r (h ▸ hmem)⟩
        have hsyn : x.seg.isSyn = true := by
          by_cases hrst : x.seg.header.flags.rst = true
          · have hab := hsr.2.2.1; rw [how_nil] at hab
            have hab_t := (hab hrst).1
            unfold abortMayRst synced at hab_t; rw [hph_pre] at hab_t; simp at hab_t
          · have hrst_f : x.seg.header.flags.rst = false := Bool.eq_false_iff.mpr hrst
            by_cases hsy : x.seg.header.flags.syn = true
            · exact hsy
            · have hsy_f : x.seg.header.flags.syn = false := Bool.eq_false_iff.mpr hsy
              have hsync := (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).1
              unfold synced at hsync; rw [hph_pre] at hsync; simp at hsync
        have hx_in : x.seg ∈ ourSyns p_all := by
          unfold ourSyns
          refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x, ?_, rfl⟩, hsyn⟩
          have h1 : p_all = p_pre ++ proj (entries [ev]) := hproj_split
          rw [h1, hev_eq]; unfold txs; rw [List.filterMap_append]; simp [entries, proj, Entry.event?, Event.tx?]
        rw [hos_all] at hx_in; cases hx_in
      · subst hy_eq
        have hev_eq : ev = .entry (.received r m) := by
          cases h : ev with
          | entry en => simp [h, entries] at hy; subst hy; rfl
          | dropped _ _ _ => simp [h, entries] at hy
          | reset _ _ _ => simp [h, entries] at hy
        have hev_e : EventOk net (cfgOf secret) c.agreed (p_pre, .received r) :=
          hEvs _ (hmem_c (.received r) (by rw [hev_eq]; rfl))
        have hro : RecvOk net (cfgOf secret) c.agreed p_pre r := hev_e.2.2.2.2.2.2
        -- Locate `ev` in `subLog nm l` and `l` to invoke `EvOk`!
        let pos := TcpLayerTopRecoverable.total pre + k
        have hpos_lt : pos < (subLog nm l).length := by
          have hlen := congrArg List.length hmap
          rw [hcs] at hlen
          simp only [List.length_map, List.map_append, List.map_cons, List.flatten_append,
            List.flatten_cons, List.length_append] at hlen
          dsimp only [pos]; unfold TcpLayerTopRecoverable.total at *; omega
        have hsub_get : (subLog nm l)[pos]? = some ((subLog nm l)[pos]'hpos_lt) :=
          List.getElem?_eq_getElem hpos_lt
        set xtag := (subLog nm l)[pos]'hpos_lt
        have hx_ev : xtag.ev = .entry (.received r m) := by
          have h1 : ((subLog nm l).map Tagged.ev)[pos]? = some xtag.ev := by
            rw [List.getElem?_map, hsub_get]; rfl
          rw [hmap, hcs] at h1
          simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at h1
          have hpos_ge : (pre.map (·.own)).flatten.length ≤ pos := by
            dsimp only [pos]; unfold TcpLayerTopRecoverable.total; omega
          have hpos_sub : pos - (pre.map (·.own)).flatten.length = k := by
            dsimp only [pos]; unfold TcpLayerTopRecoverable.total; omega
          rw [List.getElem?_append_right hpos_ge, hpos_sub, List.getElem?_append_left hlt, hget_own] at h1
          exact (Option.some.inj h1).symm.trans hev_eq
        obtain ⟨c', hc', htok⟩ := htags pos xtag hsub_get
        have hc'_eq : c' = c := by
          rw [hcs, incAt_at_split pre rest c k hlt] at hc'
          exact (Option.some.inj hc').symm
        rw [hc'_eq] at htok
        have hx_pair : xtag.pair = some c.pair := htok.2.1 (by rw [hx_ev]; rfl)
        obtain ⟨idx, hidx_lt, hidx_get, hsub_idx⟩ := subLog_index_of_getElem? nm l pos xtag hsub_get
        have hev_idx := hevok idx (.conn nm xtag) hidx_get
        simp only [EvOk, hx_ev, hx_pair] at hev_idx
        obtain ⟨w, _, hholds, hlis⟩ := hev_idx
        have hcur_idx : current (cs nm) (subLog nm (l.take idx)).length =
            some (c, c.carried ++ c.own.take k) := by
          rw [hsub_idx, hcs]; exact current_at_split pre rest c k hlt
        have htcbs_nil : (recordAt cs (l.take idx) nm).tcbs = [] := by
          unfold recordAt stateOf
          rw [hcur_idx]
          change (if ended p_pre then (⟨[], []⟩ : Records Address)
            else if phase c.agreed p_pre == Phase.start then
              match awaitsAt nm (l.take idx) with
              | some w => if listens (c.carried ++ c.own.take k) then ⟨[], [w]⟩ else ⟨[], []⟩
              | none => ⟨[], []⟩
            else ⟨[c.pair], []⟩).tcbs = []
          by_cases hend : ended p_pre = true
          · simp [hend]
          · simp only [hend, Bool.false_eq_true, ↓reduceIte, hph_pre, beq_self_eq_true]
            cases awaitsAt nm (l.take idx) with
            | none => rfl
            | some w0 => by_cases hl0 : listens (c.carried ++ c.own.take k) = true <;> simp [hl0]
        have hact_proc : r.d.action = .process := by
          cases w with
          | ignored => cases hholds
          | closed _ => cases hholds
          | tcb p =>
            unfold Holds at hholds
            rw [htcbs_nil] at hholds; cases hholds
          | listen li =>
            exact (hlis li rfl).1
        have hact_ok := hro.2.2.2.2.2.2.2.1
        by_cases hdisc : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = true
        · simp only [hdisc, ↓reduceIte] at hact_ok
          rw [hact_proc] at hact_ok; cases hact_ok
        · simp only [hdisc, Bool.false_eq_true, ↓reduceIte] at hact_ok
          unfold ActionOk at hact_ok
          simp only [hph_pre, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hact_ok
          have his : r.seg.isInitialSyn = true := hact_ok.1
          have hsyn : r.seg.isSyn = true := by
            unfold Segment.isInitialSyn at his; unfold Segment.isSyn
            exact (Bool.and_eq_true _ _ |>.mp his).1
          have hr_in : r ∈ rxs p_all := by
            have h1 : p_all = p_pre ++ proj (entries [ev]) := hproj_split
            rw [h1, hev_eq]; unfold rxs; rw [List.filterMap_append]
            simp [entries, proj, Entry.event?, Event.rx?]
          have hps_some : (peerSyn p_all).isSome = true := by
            unfold peerSyn; rw [List.find?_isSome]; exact ⟨r, hr_in, by simp [hsyn, hact_proc]⟩
          rw [hps_all] at hps_some; cases hps_some
    intro y hy
    rw [htk_eq, entries_append, List.mem_append] at hy
    rcases hy with h1 | h2
    · exact hpre_no y h1
    · exact hev_no y h2

private theorem startPrefix_phase_start (a : Agreed) (l : List (Ev Msg)) :
    phase a (proj (entries (startPrefix a l))) = .start := by
  unfold startPrefix
  set xs := (List.range (l.length + 1)).filter fun n => phase a (proj (entries (l.take n))) == .start
  cases hgl : xs.getLast? with
  | none => simp [Option.getD, entries, proj, phase, established, peerSyn, rxs, ourSyns, txs]
  | some n =>
    have hmem : n ∈ xs := List.mem_of_getLast? hgl
    have hpred := (List.mem_filter.mp hmem).2
    simpa [Option.getD] using (beq_iff_eq.mp hpred)

private theorem fits_of_mem_own {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Msg)} {cs : List (Inc Msg)}
    (hrec : RecReads cfgOf secret tolPpm cfg tl cs) :
    ∀ c ∈ cs, ∀ e ∈ c.own,
      ∀ lp rp la, e.ends = some (lp, rp, la) →
        lp = c.pair.localSocket.port ∧ rp = c.pair.remoteSocket.port ∧ la = c.pair.localSocket.address := by
  have hmap := hrec.2.2.2.2.2.1
  have htags := hrec.2.2.2.2.2.2.2.1
  intro c hc e he lp rp la hends
  obtain ⟨pre, rest, hcs⟩ := List.append_of_mem hc
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
  have hjlt : j < c.own.length := (List.getElem?_eq_some_iff.mp hj).1
  let pos := TcpLayerTopRecoverable.total pre + j
  have hk_lt : pos < tl.length := by
    have hlen := congrArg List.length hmap
    rw [hcs] at hlen
    simp only [List.length_map, List.map_append, List.map_cons, List.flatten_append,
      List.flatten_cons, List.length_append] at hlen
    unfold pos TcpLayerTopRecoverable.total; omega
  have htl_k : tl[pos]? = some (tl[pos]'hk_lt) := List.getElem?_eq_getElem hk_lt
  set x := tl[pos]'hk_lt
  have hx_ev : x.ev = e := by
    have h1 : (tl.map Tagged.ev)[pos]? = some x.ev := by rw [List.getElem?_map, htl_k]; rfl
    rw [hmap, hcs] at h1
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at h1
    have hge : (pre.map (·.own)).flatten.length ≤ pos := by unfold pos TcpLayerTopRecoverable.total; omega
    have hsub : pos - (pre.map (·.own)).flatten.length = j := by unfold pos TcpLayerTopRecoverable.total; omega
    rw [List.getElem?_append_right hge, hsub, List.getElem?_append_left hjlt, hj] at h1
    exact (Option.some.inj h1).symm
  obtain ⟨c', hc', htok⟩ := htags pos x htl_k
  have hc'_eq : c' = c := by
    rw [hcs, incAt_at_split pre rest c j hjlt] at hc'
    exact (Option.some.inj hc').symm
  rw [hc'_eq] at htok
  exact htok.2.2.1 lp rp la (by rw [hx_ev]; exact hends)

private theorem incPortsLoc_of_parts (c : Inc Msg)
    (hShape : ShapeOk (entries c.log))
    (hcar : ∀ y ∈ entries c.carried,
      (∀ s m, y = .sent s m →
        s.seg.header.srcPort = c.pair.localSocket.port ∧
        s.seg.header.dstPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address) ∧
      (∀ r m, y = .received r m →
        r.seg.header.dstPort = c.pair.localSocket.port ∧
        r.seg.header.srcPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address))
    (hown : ∀ e ∈ c.own, ∀ lp rp la, e.ends = some (lp, rp, la) →
      lp = c.pair.localSocket.port ∧ rp = c.pair.remoteSocket.port ∧ la = c.pair.localSocket.address) :
    IncPortsLoc c := by
  have hall : ∀ y ∈ entries c.log,
      (∀ s m, y = .sent s m →
        s.seg.header.srcPort = c.pair.localSocket.port ∧
        s.seg.header.dstPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address) ∧
      (∀ r m, y = .received r m →
        r.seg.header.dstPort = c.pair.localSocket.port ∧
        r.seg.header.srcPort = c.pair.remoteSocket.port ∧
        m.localAddress = c.pair.localSocket.address) := by
    intro y hy
    unfold Conn.log at hy
    rw [entries_append, List.mem_append] at hy
    rcases hy with h1 | h2
    · exact hcar y h1
    · have hmem_own : ∀ evs : List (Ev Msg),
          (∀ e ∈ evs, ∀ lp rp la, e.ends = some (lp, rp, la) →
            lp = c.pair.localSocket.port ∧ rp = c.pair.remoteSocket.port ∧ la = c.pair.localSocket.address) →
          ∀ y ∈ entries evs,
            (∀ s m, y = .sent s m →
              s.seg.header.srcPort = c.pair.localSocket.port ∧
              s.seg.header.dstPort = c.pair.remoteSocket.port ∧
              m.localAddress = c.pair.localSocket.address) ∧
            (∀ r m, y = .received r m →
              r.seg.header.dstPort = c.pair.localSocket.port ∧
              r.seg.header.srcPort = c.pair.remoteSocket.port ∧
              m.localAddress = c.pair.localSocket.address) := by
        intro evs hevs
        induction evs with
        | nil => intro _ h; cases h
        | cons e rest ih =>
          intro z hz
          cases e with
          | entry en =>
            simp only [entries, List.mem_cons] at hz
            rcases hz with rfl | hr
            · refine ⟨fun s m h => ?_, fun r m h => ?_⟩
              · subst h; exact hevs _ List.mem_cons_self _ _ _ rfl
              · subst h; exact hevs _ List.mem_cons_self _ _ _ rfl
            · exact ih (fun a ha => hevs a (List.mem_cons_of_mem _ ha)) z hr
          | dropped _ _ _ => exact ih (fun a ha => hevs a (List.mem_cons_of_mem _ ha)) z hz
          | reset _ _ _ =>
            simp only [entries, List.mem_cons] at hz
            rcases hz with rfl | hr
            · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
            · exact ih (fun a ha => hevs a (List.mem_cons_of_mem _ ha)) z hr
      exact hmem_own c.own hown y h2
  refine ⟨fun ep hep => ?_, fun y hy => ⟨fun s m h => ((hall y hy).1 s m h).2.2, fun r m h => ((hall y hy).2 r m h).2.2⟩⟩
  obtain ⟨ev, hev, hpair⟩ := List.mem_filterMap.mp hep
  obtain ⟨y, hy, hyev⟩ := List.mem_filterMap.mp hev
  cases y with
  | sent s m =>
    simp [Entry.event?] at hyev; subst hyev
    simp only [Option.some.injEq] at hpair; subst hpair
    obtain ⟨h1, h2, _⟩ := (hall _ hy).1 s m rfl
    rw [h1, h2]
  | received r m =>
    simp [Entry.event?] at hyev; subst hyev
    simp only [Option.some.injEq] at hpair; subst hpair
    obtain ⟨h1, h2, _⟩ := (hall _ hy).2 r m rfl
    rw [h1, h2]
  | wire w =>
    simp [Entry.event?] at hyev; subst hyev
    cases w with
    | sent _ => exact False.elim (hShape _ hy)
    | received _ => exact False.elim (hShape _ hy)
    | _ => simp at hpair
  | _ => simp [Entry.event?] at hyev

private theorem linked_ports_loc_and_startPrefix {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {l : List (HostEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat}
    (hreads : HostReads cfgOf secret tolPpm cfg l cs)
    (hnm : nm ∈ names l) :
    ∀ c ∈ cs nm, IncPortsLoc c := by
  have hrec := hreads.1 nm hnm
  have hrec0 := hrec
  obtain ⟨⟨c0, rest0, hne0, _, hcar0⟩, hlink, hpairs, hreop, _, _, _, _, hok⟩ := hrec0
  have hfits := fits_of_mem_own hrec
  have hmain : ∀ (pfx suf : List (Inc Msg)) (b : Option (Inc Msg)),
      cs nm = pfx ++ suf →
      Linked (b.map Inc.toConn) (suf.map Inc.toConn) →
      PairsLinked suf →
      IncReopens cfgOf secret tolPpm suf →
      (∀ pb, b = some pb →
        (∀ c0 r0, suf = c0 :: r0 → c0.start = .reopened → c0.pair = pb.pair) ∧
        (∀ y ∈ entries pb.log,
          (∀ s m, y = .sent s m →
            s.seg.header.srcPort = pb.pair.localSocket.port ∧
            s.seg.header.dstPort = pb.pair.remoteSocket.port ∧
            m.localAddress = pb.pair.localSocket.address) ∧
          (∀ r m, y = .received r m →
            r.seg.header.dstPort = pb.pair.localSocket.port ∧
            r.seg.header.srcPort = pb.pair.remoteSocket.port ∧
            m.localAddress = pb.pair.localSocket.address)) ∧
        (∀ n ≤ pb.log.length, phase pb.agreed (proj (entries (pb.log.take n))) = .start →
          NoTxRxEv (pb.log.take n))) →
      (∀ c r, suf = c :: r →
        (∀ y ∈ entries c.carried,
          (∀ s m, y = .sent s m →
            s.seg.header.srcPort = c.pair.localSocket.port ∧
            s.seg.header.dstPort = c.pair.remoteSocket.port ∧
            m.localAddress = c.pair.localSocket.address) ∧
          (∀ r0 m, y = .received r0 m →
            r0.seg.header.dstPort = c.pair.localSocket.port ∧
            r0.seg.header.srcPort = c.pair.remoteSocket.port ∧
            m.localAddress = c.pair.localSocket.address)) ∧
        (∀ n ≤ c.carried.length, phase c.agreed (proj (entries (c.carried.take n))) = .start →
          NoTxRxEv (c.carried.take n))) →
      ∀ c ∈ suf, IncPortsLoc c := by
    intro pfx suf
    induction suf generalizing pfx with
    | nil => intro _ _ _ _ _ _ _ _ hc; cases hc
    | cons c r ih =>
      intro b hsplit hlk hpl hro hb hhead targ htarg
      obtain ⟨hcar_pl, hcar_st⟩ := hhead c r rfl
      have hc_mem : c ∈ cs nm := by rw [hsplit]; simp
      obtain ⟨net, hnet, _, htr_c⟩ := hok c hc_mem
      have hc_pl : IncPortsLoc c :=
        incPortsLoc_of_parts c htr_c.1 hcar_pl (hfits c hc_mem)
      rcases List.mem_cons.mp htarg with rfl | htarg_r
      · exact hc_pl
      · cases r with
        | nil => cases htarg_r
        | cons d r' =>
          have hc_st : ∀ n ≤ c.log.length, phase c.agreed (proj (entries (c.log.take n))) = .start →
              NoTxRxEv (c.log.take n) := by
            intro n hn hph
            unfold Conn.log at hn hph ⊢
            by_cases hle : n ≤ c.carried.length
            · rw [List.take_append_of_le_length hle] at hph ⊢
              exact hcar_st n hle hph
            · have htk : (c.carried ++ c.own).take n = c.carried ++ c.own.take (n - c.carried.length) := by
                rw [List.take_append]; congr 1; exact List.take_of_length_le (by omega)
              rw [htk] at hph ⊢
              have hcar_ph : phase c.agreed (proj (entries c.carried)) = .start := by
                have hps_all : peerSyn (proj (entries (c.carried ++ c.own.take (n - c.carried.length)))) = none := by
                  set p := proj (entries (c.carried ++ c.own.take (n - c.carried.length)))
                  unfold phase at hph
                  cases h : (peerSyn p).isSome with
                  | true =>
                    cases hest : established c.agreed p <;> cases hfin : (ourFinSeq p).isSome <;>
                      simp [h, hest, hfin] at hph
                  | false =>
                    cases hp : peerSyn p with
                    | none => rfl
                    | some _ => rw [hp] at h; cases h
                have hos_all : ourSyns (proj (entries (c.carried ++ c.own.take (n - c.carried.length)))) = [] := by
                  set p := proj (entries (c.carried ++ c.own.take (n - c.carried.length)))
                  unfold phase at hph
                  have hps_f : (peerSyn p).isSome = false := by rw [hps_all]; rfl
                  have hest_f : established c.agreed p = false := by unfold established; rw [hps_f]; rfl
                  simp only [hest_f, hps_f, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hph
                  cases h : (ourSyns p).isEmpty with
                  | true => exact List.isEmpty_iff.mp h
                  | false => simp [h] at hph
                have hps_c : peerSyn (proj (entries c.carried)) = none := by
                  cases h : peerSyn (proj (entries c.carried)) with
                  | none => rfl
                  | some rx =>
                    exfalso
                    unfold peerSyn at h
                    have hm := List.mem_of_find?_eq_some h
                    have hp := List.find?_some h
                    simp only [Bool.and_eq_true, beq_iff_eq] at hp
                    have hrxs_sub : rx ∈ rxs (proj (entries (c.carried ++ c.own.take (n - c.carried.length)))) := by
                      rw [entries_append, proj_append]; unfold rxs; rw [List.filterMap_append]
                      exact List.mem_append_left _ hm
                    have hne : (peerSyn (proj (entries (c.carried ++ c.own.take (n - c.carried.length))))).isSome = true := by
                      unfold peerSyn; rw [List.find?_isSome]; exact ⟨rx, hrxs_sub, by simp [hp.1, hp.2]⟩
                    rw [hps_all] at hne; cases hne
                have hos_c : ourSyns (proj (entries c.carried)) = [] := by
                  cases h : ourSyns (proj (entries c.carried)) with
                  | nil => rfl
                  | cons tx rest =>
                    exfalso
                    have hx : tx ∈ ourSyns (proj (entries c.carried)) := by rw [h]; exact List.mem_cons_self
                    unfold ourSyns at hx
                    have hx' := List.mem_filter.mp hx
                    obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp hx'.1
                    have htx : t0 ∈ TcpProtoSpec.txs (proj (entries (c.carried ++ c.own.take (n - c.carried.length)))) := by
                      rw [entries_append, proj_append]; unfold TcpProtoSpec.txs; rw [List.filterMap_append]
                      exact List.mem_append_left _ ht0
                    have hx_in : t0.seg ∈ ourSyns (proj (entries (c.carried ++ c.own.take (n - c.carried.length)))) :=
                      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨t0, htx, rfl⟩, hx'.2⟩
                    rw [hos_all] at hx_in; cases hx_in
                unfold phase established; simp [hps_c, hos_c]
              have hcar_no : NoTxRxEv c.carried := by
                have h := hcar_st c.carried.length (Nat.le_refl _) (by simpa using hcar_ph)
                simpa using h
              have hown_no : NoTxRxEv (c.own.take (n - c.carried.length)) :=
                noTxRx_of_phase_start_own hreads hnm hsplit hcar_no (n - c.carried.length)
                  (by simp [List.length_append] at hn; omega) hph
              intro y hy
              rw [entries_append, List.mem_append] at hy
              rcases hy with h1 | h2
              · exact hcar_no y h1
              · exact hown_no y h2
          have hc_all_pl : ∀ y ∈ entries c.log,
              (∀ s m, y = .sent s m →
                s.seg.header.srcPort = c.pair.localSocket.port ∧
                s.seg.header.dstPort = c.pair.remoteSocket.port ∧
                m.localAddress = c.pair.localSocket.address) ∧
              (∀ r0 m, y = .received r0 m →
                r0.seg.header.dstPort = c.pair.localSocket.port ∧
                r0.seg.header.srcPort = c.pair.remoteSocket.port ∧
                m.localAddress = c.pair.localSocket.address) := by
            intro y hy
            refine ⟨fun s m h => ?_, fun r0 m h => ?_⟩
            · subst h
              have hep : (s.seg.header.srcPort, s.seg.header.dstPort) ∈
                  (proj (entries c.log)).filterMap (fun e => match e with
                    | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
                    | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
                    | _ => none) :=
                List.mem_filterMap.mpr ⟨.sent s, List.mem_filterMap.mpr ⟨.sent s m, hy, rfl⟩, rfl⟩
              have hp := hc_pl.1 _ hep
              exact ⟨(Prod.mk.inj hp).1, (Prod.mk.inj hp).2, (hc_pl.2 _ hy).1 s m rfl⟩
            · subst h
              have hep : (r0.seg.header.dstPort, r0.seg.header.srcPort) ∈
                  (proj (entries c.log)).filterMap (fun e => match e with
                    | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
                    | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
                    | _ => none) :=
                List.mem_filterMap.mpr ⟨.received r0, List.mem_filterMap.mpr ⟨.received r0 m, hy, rfl⟩, rfl⟩
              have hp := hc_pl.1 _ hep
              exact ⟨(Prod.mk.inj hp).1, (Prod.mk.inj hp).2, (hc_pl.2 _ hy).2 r0 m rfl⟩
          refine ih (pfx ++ [c]) (some c) (by simpa [List.append_assoc] using hsplit)
            hlk.2 hpl.2 hro.2 (fun pb hpb => by
              cases hpb
              refine ⟨fun d0 r0 heq hd_reop => ?_, hc_all_pl, hc_st⟩
              cases heq
              rcases hpl.1 with h | ⟨h, _⟩
              · exact h
              · rcases h with h | h <;> rw [hd_reop] at h <;> cases h) ?_ targ htarg_r
          intro d0 r0 heq
          cases heq
          have hfol := hlk.1.2.2
          cases hds : d.start with
          | fresh =>
            rw [hds] at hfol; rw [hfol]
            exact ⟨(fun _ h => by cases h), (fun n _ _ y hy => by simp [entries] at hy)⟩
          | listen =>
            rw [hds] at hfol; rw [hfol]
            have hsp_no : NoTxRxEv (startPrefix c.agreed c.log) := by
              have hph_sp := startPrefix_phase_start c.agreed c.log
              unfold startPrefix at hph_sp ⊢
              set idx := ((List.range (c.log.length + 1)).filter fun n =>
                phase c.agreed (proj (entries (c.log.take n))) == .start).getLast?.getD 0
              have hidx_le : idx ≤ c.log.length := by
                cases hgl : ((List.range (c.log.length + 1)).filter fun n =>
                    phase c.agreed (proj (entries (c.log.take n))) == .start).getLast? with
                | none => simp [idx, hgl]
                | some m =>
                  have hm := List.mem_range.mp (List.mem_filter.mp (List.mem_of_getLast? hgl)).1
                  simp [idx, hgl]; omega
              exact hc_st idx hidx_le hph_sp
            refine ⟨fun y hy => ⟨fun s m h => absurd h ((hsp_no y hy).1 s m),
                fun r0 m h => absurd h ((hsp_no y hy).2 r0 m)⟩,
              fun n _ _ y hy => hsp_no y (entries_mem_mono (fun e he => List.mem_of_mem_take he) y hy)⟩
          | reopened =>
            rw [hds] at hfol
            obtain ⟨x0, y0, m0, hgl, hcar_d⟩ := hfol
            have hd_pair : d.pair = c.pair := by
              rcases hpl.1 with h | ⟨h, _⟩
              · exact h
              · rcases h with h | h <;> rw [hds] at h <;> cases h
            have hro_d := hro.1 hds net hnet
            obtain ⟨x1, y1, tail1, hglp, hact1, hop, _, _, har⟩ := hro_d.2.2.1
            have hy1_eq : y0 = y1 := by
              have hp : d.proto = .received y0 :: proj (entries d.own) := by
                unfold Conn.proto Conn.log; rw [hcar_d]; rfl
              rw [hp] at hop; cases hop; rfl
            subst hy1_eq
            have hx_eq : x0 = x1 := by
              have hne : c.log ≠ [] := fun h => by rw [h] at hgl; cases hgl
              have hsp : c.log = c.log.dropLast ++ [.entry (.received x0 m0)] := by
                have h1 := List.dropLast_append_getLast hne
                have h2 : c.log.getLast hne = .entry (.received x0 m0) := by
                  rw [List.getLast?_eq_some_getLast hne] at hgl; exact Option.some.inj hgl
                rw [h2] at h1; exact h1.symm
              have hp : c.proto = proj (entries c.log.dropLast) ++ [.received x0] := by
                unfold Conn.proto; rw [hsp, entries_append, proj_append]; simp [entries, proj, Entry.event?]
              rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hglp
              simp only [List.getLast?_singleton, Option.some.injEq, Event.received.injEq] at hglp
              exact hglp
            subst hx_eq
            have hseg_eq : y0.seg = x0.seg := by unfold Rx.seg; rw [har]
            have hx_in : Entry.received x0 m0 ∈ entries c.log := by
              have hmem_ev : Ev.entry (.received x0 m0) ∈ c.log := List.mem_of_getLast? hgl
              exact entries_mem_mono (xs := [.entry (.received x0 m0)])
                (fun e he => by simp only [List.mem_singleton] at he; subst he; exact hmem_ev) _ List.mem_cons_self
            obtain ⟨hdp, hsp, hla⟩ := (hc_all_pl _ hx_in).2 x0 m0 rfl
            refine ⟨fun y hy => ?_, fun n hn hph => ?_⟩
            · rw [hcar_d] at hy; simp only [entries, List.mem_singleton] at hy; subst hy
              exact ⟨(fun _ _ h => by cases h), (fun r0 m h => by
                cases h; rw [hseg_eq, hd_pair]; exact ⟨hdp, hsp, hla⟩)⟩
            · rw [hcar_d] at hn hph ⊢
              cases n with
              | zero => intro y hy; simp [entries] at hy
              | succ n' =>
                -- `y0` is a processed SYN in `d.proto`, so `phase ≠ .start`!
                exfalso
                have htk : ([Ev.entry (.received y0 m0)] : List (Ev Msg)).take (n' + 1) = [.entry (.received y0 m0)] := by
                  simp
                rw [htk] at hph
                have hro_new : RecvOk net (cfgOf secret) d.agreed [] y0 := by
                  have hmem : ([], Event.received y0) ∈ withPrefix d.proto := by
                    rw [hop]; simp [withPrefix, withPrefixAux]
                  exact (hro_d.2.1.2.2.2.2.2.2.2.2.2.2 _ hmem).2.2.2.2.2.2
                have hro_old : RecvOk net (cfgOf secret) c.agreed c.proto.dropLast x0 := by
                  have hne : c.proto ≠ [] := fun h => by rw [h] at hglp; cases hglp
                  have hsp_p : c.proto = c.proto.dropLast ++ [.received x0] := by
                    have h1 := List.dropLast_append_getLast hne
                    have h2 : c.proto.getLast hne = .received x0 := by
                      rw [List.getLast?_eq_some_getLast hne] at hglp; exact Option.some.inj hglp
                    rw [h2] at h1; exact h1.symm
                  have hmem : (c.proto.dropLast, Event.received x0) ∈ withPrefix c.proto := by
                    have h0 : (c.proto.dropLast, Event.received x0) ∈ withPrefix (c.proto.dropLast ++ [.received x0]) := by
                      rw [withPrefix_append_local]; exact List.mem_append_right _ (by simp [withPrefixAux])
                    rwa [← hsp_p] at h0
                  exact (htr_c.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 _ hmem).2.2.2.2.2.2
                have hy_proc : y0.d.action = .process := by
                  have hd_f : (discardsSyn y0.arrival || (y0.seg.header.flags.syn && net.localGroup)) = false := by
                    have h1 := hro_old.2.2.2.2.2.2.2.1
                    by_cases hd : (discardsSyn x0.arrival || (x0.seg.header.flags.syn && net.localGroup)) = true
                    · simp only [hd, ↓reduceIte] at h1; rw [hact1] at h1; cases h1
                    · rw [har, hseg_eq]; exact Bool.eq_false_iff.mpr hd
                  have h2 := hro_new.2.2.2.2.2.2.2.1
                  simp only [hd_f, Bool.false_eq_true, ↓reduceIte] at h2
                  unfold ActionOk at h2
                  have hph0 : phase d.agreed [] = .start := rfl
                  simp only [hph0, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h2
                  exact h2.2.2
                have hy_syn : y0.seg.isSyn = true := by
                  have hd_f : (discardsSyn y0.arrival || (y0.seg.header.flags.syn && net.localGroup)) = false := by
                    have h1 := hro_old.2.2.2.2.2.2.2.1
                    by_cases hd : (discardsSyn x0.arrival || (x0.seg.header.flags.syn && net.localGroup)) = true
                    · simp only [hd, ↓reduceIte] at h1; rw [hact1] at h1; cases h1
                    · rw [har, hseg_eq]; exact Bool.eq_false_iff.mpr hd
                  have h2 := hro_new.2.2.2.2.2.2.2.1
                  simp only [hd_f, Bool.false_eq_true, ↓reduceIte] at h2
                  unfold ActionOk at h2
                  have hph0 : phase d.agreed [] = .start := rfl
                  simp only [hph0, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h2
                  unfold Segment.isInitialSyn at h2; unfold Segment.isSyn
                  exact (Bool.and_eq_true _ _ |>.mp h2.1).1
                have hps : (peerSyn (proj (entries ([Ev.entry (.received y0 m0)] : List (Ev Msg))))).isSome = true := by
                  simp [entries, proj, Entry.event?, peerSyn, rxs, Event.rx?, hy_syn, hy_proc]
                set p0 := proj (entries ([Ev.entry (.received y0 m0)] : List (Ev Msg)))
                unfold phase at hph
                cases hest : established d.agreed p0 <;> cases hfin : (ourFinSeq p0).isSome <;>
                  simp [hps, hest, hfin] at hph
          | resumed =>
            rw [hds] at hfol
            obtain ⟨pb, hpb, hcar_d, hag_d⟩ := hfol
            cases b with
            | none => simp at hpb
            | some p0 =>
              simp only [Option.map_some, Option.some.injEq] at hpb
              subst hpb
              obtain ⟨hp0_pair, hp0_pl, hp0_st⟩ := hb p0 rfl
              have hcs_r : c.start = .reopened := by
                have hns := hlk.1.2.1; rw [hds] at hns; unfold nextStart at hns
                cases hgl : c.toConn.proto.getLast? with
                | none => rw [hgl] at hns; cases hns
                | some ev0 =>
                  rw [hgl] at hns
                  cases ev0 with
                  | received rx0 =>
                    by_cases htl : rx0.d.action = .toListen
                    · simp only [htl, ↓reduceIte] at hns
                      by_cases hcr : c.toConn.start = .reopened
                      · exact hcr
                      · simp [hcr] at hns
                    · simp only [htl, ↓reduceIte] at hns; split at hns <;> cases hns
                  | _ => cases hns
              have hd_pair_c : d.pair = c.pair := by
                rcases hpl.1 with h | ⟨h, _⟩
                · exact h
                · rcases h with h | h <;> rw [hds] at h <;> cases h
              have hd_pair : d.pair = p0.pair := hd_pair_c.trans (hp0_pair c (d :: r') rfl hcs_r)
              have hsub_dl : ∀ e ∈ p0.log.dropLast, e ∈ p0.log := fun e he => by
                have hne : p0.log ≠ [] := fun h => by rw [h] at he; cases he
                rw [← List.dropLast_append_getLast hne]; exact List.mem_append_left _ he
              refine ⟨fun y hy => ?_, fun n hn hph => ?_⟩
              · rw [hcar_d] at hy
                rw [hd_pair]
                exact hp0_pl y (entries_mem_mono hsub_dl y hy)
              · rw [hcar_d] at hn hph ⊢
                have hlen_dl : p0.log.dropLast.length ≤ p0.log.length := by simp
                have htk_dl : p0.log.dropLast.take n = p0.log.take n := by
                  rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by simp at hn; omega)]
                rw [htk_dl] at hph ⊢
                rw [hag_d] at hph
                exact hp0_st n (Nat.le_trans hn hlen_dl) hph
  exact hmain [] (cs nm) none rfl hlink hpairs hreop (fun _ h => by cases h)
    (fun c r heq => by
      rw [hne0] at heq; cases heq; rw [hcar0]
      exact ⟨(fun _ h => by cases h), (fun _ _ _ _ hy => by simp [entries] at hy)⟩)

/-! ## One-line timed `closed_inc_ended` helper -/

theorem closed_inc_ended_timed_of_rowsInv {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hclock : ClockInv mem laws config.receive_bytes key s l)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hreop_clean : ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm,
      ∀ y m, inc.carried = [.entry (.received y m)] →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false)
    {nm : Nat} (hnm : nm ∈ names (toHostLog l)) {inc : Inc Msg} (hinc : inc ∈ cs nm)
    (hend : ended inc.proto = true) :
    (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).latest l) →
      AckDeadlinesOkCalls l nm inc.agreed inc.proto ∧
      FinishedAckOkCalls l nm inc.agreed inc.proto := by
  intro hrec
  have hle : ∀ e ∈ inc.proto, e.time ≤ (tcpHostForm config.receive_bytes key).latest l := by
    rw [← hclock.clock_eq]
    exact inc_proto_time_le_of_host_le hreads hclock.host_time_le hnm inc hinc
  exact closed_inc_ackDeadlines_and_finished_of_recoverable hrec hreads hnm hinc hend
    (hreop_clean nm hnm) hle

/-! ## Master `recoverable_of_tcpTopInv_step` & `onTime_snoc_dataUser_step` -/

private theorem live_slot_to_readyToFinish {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {_s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {t : Nat} {i : Usize} {row : conn.Conn Bf Rn} {pre : List (Inc Msg)} {c : Inc Msg}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row c)
    (hcs : cs (slotRecordId i row) = pre ++ [c])
    (hdead : AckDeadlinesOkCalls l (slotRecordId i row) c.agreed c.proto)
    (hfresh : ∀ idx r, c.proto[idx]? = some (.received r) →
      needsAck c.agreed (c.proto.take idx) r = true → r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < c.proto.length ∧ c.proto[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx c.agreed (c.proto.take idx) r tx = true) ∨
      AckDeferredBelow l (slotRecordId i row) r) :
    ReadyToFinish (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      l (slotRecordId i row) t pre c := by
  let nm := slotRecordId i row
  have hnm : nm ∈ names (toHostLog l) := hm.in_names
  have hrec := hreads.1 nm hnm
  obtain ⟨net, hnet, _, htr⟩ := hrec.2.2.2.2.2.2.2.2 c (by rw [hcs]; simp)
  have htime_c : ∀ y ∈ entries c.log, y.time ≤ t :=
    inc_entries_time_le_of_host_le hreads hhost_le hnm c (by rw [hcs]; simp)
  have hpl_c : IncPortsLoc c :=
    linked_ports_loc_and_startPrefix hreads hnm c (by rw [hcs]; simp)
  obtain ⟨suf, cause, hvf, htr', hdead', how', hpa', hfinAck', hnp', hend', hlast'⟩ :=
    endpoint_reclaim_finish_with (D := AckDeferredBelow l nm) htr hm.no_pending_obl hdead
      hm.not_ended hm.not_awaiting_rst hm.not_pending_abort
      (fun hab => absurd hab (by rw [hm.no_abort_call]; simp))
      htime_c hpl_c.1 hpl_c.2 hfresh
  have hsuf_ne : suf ≠ [] := by
    intro hnil; subst hnil
    simp only [List.append_nil] at hend'
    have := hm.not_ended; unfold Conn.proto at this
    rw [this] at hend'; cases hend'
  have hrst_only : ∀ tx m, .sent tx m ∈ suf → tx.seg.header.flags.rst = true ∧ tx.seg.isSyn = false :=
    fun tx m hmem => ((hvf (.sent tx m) hmem).2.2.2.2.1 tx m rfl).2.2.2
  have ht_pre : ∀ b ∈ pre, ∀ ev ∈ b.proto, ev.time ≤ t := fun b hb =>
    inc_proto_time_le_of_host_le hreads hhost_le hnm b (by rw [hcs]; exact List.mem_append_left _ hb)
  exact ⟨net, suf, cause, hnet, hsuf_ne, hvf, hrst_only, htr', hdead', how', hpa', hfinAck', hnp',
    hend', hlast', ht_pre⟩

private theorem linked_init_ended :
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

private theorem closed_inc_to_incFinishedCalls {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hrows : RowsInv mem laws config key s cs l)
    {nm : Nat} (hnm : nm ∈ names (toHostLog l)) {inc : Inc Msg} (hinc : inc ∈ cs nm)
    (hno : ¬ ActiveRowOwns mem laws s l nm inc)
    (hdead : AckDeadlinesOkCalls l nm inc.agreed inc.proto)
    (hfinAck : FinishedAckOkCalls l nm inc.agreed inc.proto) :
    IncFinishedCalls (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l nm inc := by
  obtain ⟨_, ⟨net, hnet, htr, how, hpa, htw, hnp, hcl, hab, hret, hact⟩, _⟩ :=
    hrows.closed_inc_ended nm hnm inc hinc hno
  exact ⟨net, hnet, htr, hdead, how, hpa, hfinAck, htw, hnp, hcl, hab, hret, hact⟩

private theorem incLive_of_all {P : Inc Msg → Prop} :
    ∀ {xs : List (Inc Msg)}, (∀ c ∈ xs, P c) → IncLive P xs
  | [], _ => trivial
  | a :: _rest, hall =>
    ⟨fun _ => hall a List.mem_cons_self, incLive_of_all (fun c hc => hall c (List.mem_cons_of_mem _ hc))⟩

private def dedupNat : List Nat → List Nat
  | [] => []
  | a :: rest => if a ∈ rest then dedupNat rest else a :: dedupNat rest

private theorem mem_dedupNat {a : Nat} : ∀ {xs : List Nat}, a ∈ dedupNat xs ↔ a ∈ xs
  | [] => Iff.rfl
  | x :: rest => by
    simp only [dedupNat]
    by_cases hx : x ∈ rest
    · simp only [hx, ↓reduceIte, mem_dedupNat, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun heq => heq ▸ hx) id⟩
    · simp only [hx, ↓reduceIte, List.mem_cons, mem_dedupNat]

private theorem nodup_dedupNat : ∀ xs : List Nat, (dedupNat xs).Nodup
  | [] => List.nodup_nil
  | x :: rest => by
    simp only [dedupNat]
    by_cases hx : x ∈ rest
    · simp only [hx, ↓reduceIte]; exact nodup_dedupNat rest
    · simp only [hx, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun h => hx (mem_dedupNat.mp h), nodup_dedupNat rest⟩

/-- Master `OnTime` / `Recoverable` theorem for any step `(s, cs, l) -> (s', cs', l')`:
finishes every live record in `l'` (reusing `hrec` on unchanged live records and
`hmod_live` on modified live records) and drains all owed resets and pending reports
at time `t`. -/
theorem recoverable_of_tcpTopInv_step {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {t : Nat}
    (hrec : (tcpHostForm config.receive_bytes key).Recoverable l t)
    (hclock : ClockInv mem laws config.receive_bytes key s l)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hclock' : ClockInv mem laws config.receive_bytes key s' l')
    (hqueue' : HostQueueInv mem laws s' l')
    (hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l') cs')
    (hrows' : RowsInv mem laws config key s' cs' l')
    (hsub : ∀ e ∈ l, e ∈ l')
    (hle_l : (tcpHostForm config.receive_bytes key).latest l ≤ t)
    (hle' : (tcpHostForm config.receive_bytes key).latest l' ≤ t)
    (hmod_live : ∀ i row' inc', ActiveRowInc mem laws s' cs' l' i row' inc' →
      (cs' (slotRecordId i row') = cs (slotRecordId i row') ∧ slotRecordId i row' ∈ names (toHostLog l)) ∨
      (AckDeadlinesOkCalls l' (slotRecordId i row') inc'.agreed inc'.proto ∧
       ∀ idx r, inc'.proto[idx]? = some (.received r) →
         needsAck inc'.agreed (inc'.proto.take idx) r = true → r.t + ackDelayMs ≤ t →
         (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
           tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
         AckDeferredBelow l' (slotRecordId i row') r))
    (hmod_closed : ∀ nm ∈ names (toHostLog l'), ∀ inc ∈ cs' nm,
      ¬ ActiveRowOwns mem laws s' l' nm inc →
      (nm ∈ names (toHostLog l) ∧ inc ∈ cs nm ∧ ¬ ActiveRowOwns mem laws s l nm inc) ∨
      (AckDeadlinesOkCalls l' nm inc.agreed inc.proto ∧ FinishedAckOkCalls l' nm inc.agreed inc.proto)) :
    (tcpHostForm config.receive_bytes key).Recoverable l' t := by
  classical
  have hrec_latest : (tcpHostForm config.receive_bytes key).Recoverable l
      ((tcpHostForm config.receive_bytes key).latest l) :=
    recoverable_of_ge hrec hle_l
  have hhost_le' : ∀ e ∈ toHostLog l', ∀ ta, e.time = some ta → ta ≤ t := by
    intro e he ta hta
    have h1 := hclock'.host_time_le e he ta hta
    rw [hclock'.clock_eq] at h1
    omega
  obtain ⟨st', hst', -⟩ := hqueue'.owed_match
  obtain ⟨prs', hprs', -⟩ := hqueue'.pending_reports_match
  have hclosed_timed : ∀ nm ∈ names (toHostLog l'), ∀ inc ∈ cs' nm,
      ¬ ActiveRowOwns mem laws s' l' nm inc →
      AckDeadlinesOkCalls l' nm inc.agreed inc.proto ∧
      IncFinishedCalls (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l' nm inc := by
    intro nm hnm inc hinc hno
    have ⟨hd, hf⟩ : AckDeadlinesOkCalls l' nm inc.agreed inc.proto ∧
        FinishedAckOkCalls l' nm inc.agreed inc.proto := by
      rcases hmod_closed nm hnm inc hinc hno with ⟨hnm_l, hinc_l, hno_l⟩ | ⟨hd, hf⟩
      · obtain ⟨hd0, hf0⟩ := (hrows.closed_inc_ended nm hnm_l inc hinc_l hno_l).2.2 hrec_latest
        exact ⟨ackDeadlinesOkCalls_mono hsub hd0, finishedAckOkCalls_mono hsub hf0⟩
      · exact ⟨hd, hf⟩
    exact ⟨hd, closed_inc_to_incFinishedCalls hrows' hnm hinc hno hd hf⟩
  let isLive : Nat → Bool := fun nm =>
    decide (∃ c, (cs' nm).getLast? = some c ∧ ended c.proto = false)
  let todo : List Nat := (dedupNat (names (toHostLog l'))).filter isLive
  have hnodup : todo.Nodup := List.Nodup.filter _ (nodup_dedupNat _)
  refine host_finish_live_records todo hnodup hreads' hst' hprs' hclock'.non_decreasing hle' hhost_le' ?_ ?_
  · intro nm hnm hnot_todo
    have hnot_live : ¬ (∃ c, (cs' nm).getLast? = some c ∧ ended c.proto = false) := by
      intro hlive
      apply hnot_todo
      exact List.mem_filter.mpr ⟨mem_dedupNat.mpr hnm, by simp [isLive, hlive]⟩
    have hall_ended : ∀ c ∈ cs' nm, ended c.proto = true := by
      have hrec_nm := hreads'.1 nm hnm
      have hne_cs : cs' nm ≠ [] := by
        obtain ⟨c0, r0, heq, -⟩ := hrec_nm.1; rw [heq]; exact List.cons_ne_nil _ _
      obtain ⟨pre, last, hsplit⟩ := (List.eq_nil_or_concat (cs' nm)).resolve_left hne_cs
      rw [List.concat_eq_append] at hsplit
      intro c hc
      rw [hsplit, List.mem_append, List.mem_singleton] at hc
      rcases hc with hpre | rfl
      · have hlk := hrec_nm.2.1; rw [hsplit] at hlk
        exact linked_init_ended hlk c hpre
      · by_contra hne
        have hf : ended c.proto = false := Bool.eq_false_iff.mpr hne
        exact hnot_live ⟨c, by rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl, hf⟩
    have hall_no : ∀ c ∈ cs' nm, ¬ ActiveRowOwns mem laws s' l' nm c := by
      intro c hc ⟨i, row', _, _, _, hm⟩
      have h1 := hall_ended c hc; rw [hm.not_ended] at h1; cases h1
    exact ⟨fun c hc => (hclosed_timed nm hnm c hc (hall_no c hc)).1,
      incLive_of_all (fun c hc => (hclosed_timed nm hnm c hc (hall_no c hc)).2)⟩
  · intro nm hnm_todo
    obtain ⟨hmem_ed, hlive_b⟩ := List.mem_filter.mp hnm_todo
    have hnm : nm ∈ names (toHostLog l') := mem_dedupNat.mp hmem_ed
    have hlive : ∃ c, (cs' nm).getLast? = some c ∧ ended c.proto = false := by
      simpa [isLive] using hlive_b
    obtain ⟨c, hgl, hend_f⟩ := hlive
    have hne_cs : cs' nm ≠ [] := fun h => by rw [h] at hgl; cases hgl
    obtain ⟨pre, last, hsplit⟩ := (List.eq_nil_or_concat (cs' nm)).resolve_left hne_cs
    rw [List.concat_eq_append] at hsplit
    have hlast_eq : last = c := by
      rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton] at hgl
      exact Option.some.inj hgl
    rw [hlast_eq] at hsplit
    have hrec_nm := hreads'.1 nm hnm
    have hpre_fin : ∀ d ∈ pre, AckDeadlinesOkCalls l' nm d.agreed d.proto ∧
        IncFinishedCalls (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig l' nm d := by
      intro d hd
      have hlk := hrec_nm.2.1; rw [hsplit] at hlk
      have hend_d : ended d.proto = true := linked_init_ended hlk d hd
      have hno_d : ¬ ActiveRowOwns mem laws s' l' nm d := by
        rintro ⟨i, row', _, _, _, hm⟩; rw [hm.not_ended] at hend_d; cases hend_d
      exact hclosed_timed nm hnm d (by rw [hsplit]; exact List.mem_append_left _ hd) hno_d
    have howns : ActiveRowOwns mem laws s' l' nm c := by
      by_contra hno
      have hend_t := (hrows'.closed_inc_ended nm hnm c (by rw [hsplit]; simp) hno).1
      rw [hend_f] at hend_t; cases hend_t
    obtain ⟨i, row', hslot', hne_cl', hnm_eq, hm'⟩ := howns
    subst hnm_eq
    have hact_inc : ActiveRowInc mem laws s' cs' l' i row' c :=
      ⟨hslot', hne_cl', hgl, hm'⟩
    have ⟨hdead_c, hfresh_c⟩ : AckDeadlinesOkCalls l' (slotRecordId i row') c.agreed c.proto ∧
        ∀ idx r, c.proto[idx]? = some (.received r) →
          needsAck c.agreed (c.proto.take idx) r = true → r.t + ackDelayMs ≤ t →
          (∃ k tx, idx < k ∧ k < c.proto.length ∧ c.proto[k]? = some (.sent tx) ∧
            tx.t < r.t + ackDelayMs ∧ acksRx c.agreed (c.proto.take idx) r tx = true) ∨
          AckDeferredBelow l' (slotRecordId i row') r := by
      rcases hmod_live i row' c hact_inc with ⟨hcs_eq, hnm_l⟩ | ⟨hd, hfr⟩
      · have hproto_le_l : ∀ e ∈ c.proto, e.time ≤ t := by
          have h1 := inc_proto_time_le_of_host_le hreads hclock.host_time_le hnm_l c (by rw [← hcs_eq, hsplit]; simp)
          intro e he
          have h2 := h1 e he
          rw [hclock.clock_eq] at h2; omega
        obtain ⟨hd0, hfr0⟩ := ackDeadlines_and_fresh_of_recoverable hrec hreads hnm_l
          (hcs_eq.symm.trans hsplit) hend_f (hrows.reopen_no_syn_data _ hnm_l) hproto_le_l
        refine ⟨ackDeadlinesOkCalls_mono hsub hd0, fun idx r hi hn hle => ?_⟩
        rcases hfr0 idx r hi hn hle with h1 | hdef
        · exact Or.inl h1
        · exact Or.inr (ackDeferredBelow_mono hsub hdef)
      · exact ⟨hd, hfr⟩
    exact ⟨hnm, pre, c, hsplit, hpre_fin,
      live_slot_to_readyToFinish (_s := s') hreads' hhost_le' hm' hsplit hdead_c hfresh_c⟩

/-- One-line `OnTime` specialization for `call_send` and `call_receive`, where `ev`
appends a single `IsDataUserEntry` (`e.event? = none`) to record `nm0`'s last live
incarnation (`last'.proto = last.proto` identically!). -/
theorem onTime_snoc_dataUser_step {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {now : U64}
    {nm0 : Nat} {init : List (Inc Msg)} {last : Inc Msg} {e : Entry Msg}
    (he : IsDataUserEntry e)
    (ht_e : e.time = (tcpHostForm config.receive_bytes key).clock l now)
    (hnm0 : nm0 ∈ names (toHostLog l))
    (hcs_nm0 : cs nm0 = init ++ [last])
    (hclock : ClockInv mem laws config.receive_bytes key s l)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hlast_live : ended last.proto = false)
    (hclock' : ClockInv mem laws config.receive_bytes key s'
      (l ++ [.host (.conn nm0 ⟨none, none, .entry e⟩)]))
    (hqueue' : HostQueueInv mem laws s'
      (l ++ [.host (.conn nm0 ⟨none, none, .entry e⟩)]))
    (hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [.host (.conn nm0 ⟨none, none, .entry e⟩)]))
      (fun n => if n = nm0 then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n))
    (hrows' : RowsInv mem laws config key s'
      (fun n => if n = nm0 then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n)
      (l ++ [.host (.conn nm0 ⟨none, none, .entry e⟩)])) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    OnTime r l [.host (.conn nm0 ⟨none, none, .entry e⟩)] t t := by
  intro r t hrec
  let ev : CallsEv Msg := .host (.conn nm0 ⟨none, none, .entry e⟩)
  let cs' : Nat → List (Inc Msg) := fun n =>
    if n = nm0 then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n
  have hsub : ∀ x ∈ l, x ∈ l ++ [ev] := fun x hx => List.mem_append_left _ hx
  have hle_l : r.latest l ≤ t := latest_le_clock l now
  have hev_time : ev.time = some t := by
    simp only [ev, CallsEv.time, HostEv.time, Ev.time, ht_e]; rfl
  have hle' : r.latest (l ++ [ev]) ≤ t := by
    rw [latest_snoc_at hle_l hev_time]
  have hproto_last' : ({ last with own := last.own ++ [.entry e] } : Inc Msg).proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      exact proj_snoc_none _ _ rfl
  refine recoverable_of_tcpTopInv_step hrec hclock hreads hrows hclock' hqueue' hreads' hrows'
    hsub hle_l hle' ?_ ?_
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
        hcs_nm0 hlast_live (hrows.reopen_no_syn_data nm0 hnm0) hproto_le_l
      rw [hnm_eq, hproto_last']
      refine ⟨ackDeadlinesOkCalls_mono hsub hd0, fun idx rx hi hn hle => ?_⟩
      rcases hfr0 idx rx hi hn hle with h1 | hdef
      · exact Or.inl h1
      · exact Or.inr (ackDeferredBelow_mono hsub hdef)
    · left
      refine ⟨by simp [cs', hnm_eq], ?_⟩
      have hnm' := hact.2.2.2.in_names
      rw [toHostLog_append, names_append] at hnm'
      simp only [ev, toHostLog, names, List.mem_append, List.mem_singleton] at hnm'
      rcases hnm' with hl | heq
      · exact hl
      · exact absurd heq hnm_eq
  · intro nm hnm inc hinc hno
    have hnm_l : nm ∈ names (toHostLog l) := by
      rw [toHostLog_append, names_append] at hnm
      simp only [ev, toHostLog, names, List.mem_append, List.mem_singleton] at hnm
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
    have hno_l : ¬ ActiveRowOwns mem laws s l nm inc := by
      rintro ⟨i, row, _, _, _, hm⟩
      have hend_t := (hrows'.closed_inc_ended nm hnm inc hinc hno).1
      rw [hm.not_ended] at hend_t; cases hend_t
    exact Or.inl ⟨hnm_l, hinc_l, hno_l⟩

#print axioms recoverable_of_ge
#print axioms inc_entries_time_le_of_host_le
#print axioms inc_proto_time_le_of_host_le
#print axioms closed_inc_ended_timed_of_rowsInv
#print axioms recoverable_of_tcpTopInv_step
#print axioms onTime_snoc_dataUser_step

end TcpLayerTopDataRelOnTime
