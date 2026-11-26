import TcpLayerTopCloseHelpers

/-! # Phase 3 (close): full `call_abort` (`HostQ.Abort` in all states)

Combines `TcpLayerTopCloseStale.call_abort_stale` (stale name or `Closed` row)
with live-row `ABORT` (RFC 9293 §3.10.5):
* `¬ AbortSends` (`Listen`, `SynSent`, `Closing`, `LastAck`, `TimeWait`):
  logs `.user t .abort` + `.wire (.closed t .abort)` with no wire `<RST>`.
* `AbortSends` (`SynReceived`, `Established`, `FinWait1`, `FinWait2`,
  `CloseWait`): logs `CallsEv.abortOwe t nm inc.pair tx more` with
  `<SEQ=SND.NXT><CTL=RST>` (including `seq = 0` when `send.max = send.iss`
  via `RowMatchesInc.unsent_syn_no_syns` and `ECN`-cleared TOS matching
  `diffservNow`), preserving `HostQueueInv.owed_match` (`OwedItemMatches` +
  `Nodup` via `RowsInv.live_no_reset`).

Works for ALL valid configs, arenas, memory, and keys; `closed_inc_ended` and
`OnTime` are discharged directly via `RfcFormTcpUniq` and
`TcpLayerTopRecoverable`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseUserRfc2 TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseAbort

private theorem peerSyns_snoc_nonrx (p : List Event) (e : Event) (h : ∀ r, e ≠ .received r) :
    peerSyns (p ++ [e]) = peerSyns p := by
  unfold peerSyns
  have hrxs : rxs (p ++ [e]) = rxs p := by
    unfold rxs; rw [List.filterMap_append]
    cases e with
    | received r => exact absurd rfl (h r)
    | _ => simp [Event.rx?]
  dsimp only
  rw [hrxs, withPrefix_snoc, List.findSome?_append]
  cases e with
  | received r => exact absurd rfl (h r)
  | _ => simp [List.findSome?]

private theorem mem_of_head?_eq_some {α : Type} {xs : List α} {a : α}
    (h : xs.head? = some a) : a ∈ xs := by
  cases xs with
  | nil => cases h
  | cons x _ => simp at h; subst h; exact List.mem_cons_self ..

private theorem connectionLive_of_listening {M : Type} (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (hls : listening tr = true) : connectionLive a tr reopened = true := by
  unfold listening at hls
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hls
  have hopen : tr.any Entry.openCall = true := by
    have hlc := hls.1.1.1
    unfold lastCall at hlc
    have hmem := mem_of_head?_eq_some hlc
    obtain ⟨e, he, hmap⟩ := List.mem_filterMap.mp hmem
    apply List.any_eq_true.mpr
    refine ⟨e, List.mem_reverse.mp he, ?_⟩
    cases e with
    | user _ c => cases c <;> simp [Entry.openCall] at hmap ⊢
    | _ => simp at hmap
  unfold connectionLive
  rw [hopen, hls.1.1.2]; rfl

private theorem timers_none_wake_eq :
    conn.Timers.NONE.wake.val =
      min conn.Timers.NONE.retransmit.val
        (min conn.Timers.NONE.ack.val
          (min conn.Timers.NONE.time_wait.val
            (min conn.Timers.NONE.persist.val conn.Timers.NONE.idle.val))) := by
  simp [conn.Timers.NONE]

private theorem hasFourTuple_of_abortSends {st : conn.State} (h : TcpLayerTopCloseSpec.AbortSends st) :
    HasFourTuple st := by
  cases st <;> simp [TcpLayerTopCloseSpec.AbortSends, HasFourTuple] at h ⊢

private theorem abortMayRst_of_abortSends {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm r inc)
    (hab : TcpLayerTopCloseSpec.AbortSends r.state) :
    abortMayRst inc.agreed inc.proto = true := by
  have hph := hm.phase_eq
  obtain ⟨htw, hcl, hla, -⟩ := hm.state_sync (hasFourTuple_of_abortSends hab)
  unfold abortMayRst synced
  rw [hph]
  cases hst : r.state <;> simp [TcpLayerTopCloseSpec.AbortSends, hst, rowPhase] at hab htw hcl hla ⊢ <;>
    simp [htw, hcl, hla]

private theorem abortMayRst_false_of_not_abortSends {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm r inc)
    (hne : r.state ≠ conn.State.Closed)
    (hnab : ¬ TcpLayerTopCloseSpec.AbortSends r.state) :
    abortMayRst inc.agreed inc.proto = false := by
  unfold abortMayRst synced
  rw [hm.phase_eq]
  cases hst : r.state with
  | Closed => exact absurd hst hne
  | Listen => simp [rowPhase, hst]
  | SynSent =>
    by_cases hgt : r.send.iss.val < r.send.max.val <;> simp [rowPhase, hst, hgt]
  | SynReceived | Established | FinWait1 | FinWait2 | CloseWait =>
    exact absurd (by simp [TcpLayerTopCloseSpec.AbortSends, hst]) hnab
  | Closing | LastAck | TimeWait =>
    obtain ⟨htw, hcl, hla, -⟩ := hm.state_sync (by simp [HasFourTuple, hst])
    simp [hst] at htw hcl hla
    simp [rowPhase, hst, htw, hcl, hla]

private theorem not_lastAck_of_abortSends {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm r inc)
    (hab : TcpLayerTopCloseSpec.AbortSends r.state) :
    lastAck inc.agreed inc.proto = false ∧ timeWait inc.agreed inc.proto = false := by
  have hft := hasFourTuple_of_abortSends hab
  obtain ⟨htw, -, hla, -⟩ := hm.state_sync hft
  cases hst : r.state <;> simp [TcpLayerTopCloseSpec.AbortSends, hst] at hab htw hla ⊢ <;>
    exact ⟨hla, htw⟩

private theorem prefixesAux_mem_of_getElem? {α : Type} :
    ∀ (acc xs : List α) (k : Nat) (x : α),
      xs[k]? = some x → (acc ++ xs.take k, x) ∈ prefixesAux acc xs
  | _, [], _, _, hk => by cases hk
  | acc, a :: rest, 0, x, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; simp [prefixesAux]
  | acc, a :: rest, k' + 1, x, hk => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [prefixesAux, List.mem_cons]
    right
    have h := prefixesAux_mem_of_getElem? (acc ++ [a]) rest k' x hk
    simpa [List.append_assoc] using h

private theorem mem_prefixes_of_getElem? {α : Type} {xs : List α} {k : Nat} {x : α}
    (hk : xs[k]? = some x) : (xs.take k, x) ∈ prefixes xs :=
  prefixesAux_mem_of_getElem? [] xs k x hk

private theorem withPrefixAux_mem_of_getElem? :
    ∀ (acc xs : List Event) (k : Nat) (x : Event),
      xs[k]? = some x → (acc ++ xs.take k, x) ∈ withPrefixAux acc xs
  | _, [], _, _, hk => by cases hk
  | acc, a :: rest, 0, x, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; simp [withPrefixAux]
  | acc, a :: rest, k' + 1, x, hk => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [withPrefixAux, List.mem_cons]
    right
    have h := withPrefixAux_mem_of_getElem? (acc ++ [a]) rest k' x hk
    simpa [List.append_assoc] using h

private theorem mem_withPrefix_of_getElem? {xs : List Event} {k : Nat} {x : Event}
    (hk : xs[k]? = some x) : (xs.take k, x) ∈ withPrefix xs :=
  withPrefixAux_mem_of_getElem? [] xs k x hk

private theorem ourFinSeq_none_of_listen {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm r inc)
    (htr_inc : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (hst : r.state = conn.State.Listen) :
    ourFinSeq inc.proto = none := by
  have hnoclose : (entries inc.log).any Entry.closeCall = false := by
    by_contra hcl_any
    have hcl_t : (entries inc.log).any Entry.closeCall = true := by
      cases h0 : (entries inc.log).any Entry.closeCall <;> simp [h0] at hcl_any ⊢
    obtain ⟨e, he_mem, he_cl⟩ := List.any_eq_true.mp hcl_t
    cases e with
    | user t0 u0 =>
      cases u0 with
      | close =>
        obtain ⟨i, hi_at⟩ := List.mem_iff_getElem?.mp he_mem
        have hpre_i : ((entries inc.log).take i, Entry.user t0 .close) ∈ prefixes (entries inc.log) :=
          mem_prefixes_of_getElem? hi_at
        have hucs : UserCallsStateOk inc.agreed (entries inc.log) inc.start.isReopened :=
          htr_inc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hlive_i : connectionLive inc.agreed ((entries inc.log).take i) inc.start.isReopened = true :=
          (hucs _ hpre_i).1
        have hph_i : phase inc.agreed (proj ((entries inc.log).take i)) = .start := by
          have hls := (hm.listen_sync hst).2.1
          simp only [listening, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hls
          have hproj_sub : ∃ suf, inc.proto = proj ((entries inc.log).take i) ++ suf := by
            have hsp : entries inc.log = (entries inc.log).take i ++ (entries inc.log).drop i :=
              (List.take_append_drop i (entries inc.log)).symm
            exact ⟨proj ((entries inc.log).drop i), by
              change proj (entries inc.log) = proj ((entries inc.log).take i) ++ proj ((entries inc.log).drop i)
              have h0 : proj (entries inc.log) = proj ((entries inc.log).take i ++ (entries inc.log).drop i) :=
                congrArg proj hsp
              rw [h0]; unfold proj; exact List.filterMap_append ..⟩
          obtain ⟨suf, hsuf⟩ := hproj_sub
          have hps : (peerSyn (proj ((entries inc.log).take i))).isSome = false := by
            cases h1 : peerSyn (proj ((entries inc.log).take i)) with
            | none => rfl
            | some ps =>
              have hmem : ps ∈ rxs (proj ((entries inc.log).take i)) := List.mem_of_find?_eq_some h1
              have hpr := List.find?_some h1
              have hmem' : ps ∈ rxs inc.proto := by
                rw [hsuf]; unfold rxs; rw [List.filterMap_append]; exact List.mem_append_left _ hmem
              have hne_n : (peerSyn inc.proto).isNone = false := by
                unfold peerSyn
                cases hf : (rxs inc.proto).find? _ with
                | some _ => rfl
                | none => exact absurd hpr (by have := List.find?_eq_none.mp hf ps hmem'; simp [this])
              have := hls.1.2
              rw [show proj (entries inc.log) = inc.proto from rfl, hne_n] at this; cases this
          have hos : (ourSyns (proj ((entries inc.log).take i))).isEmpty = true := by
            cases h1 : ourSyns (proj ((entries inc.log).take i)) with
            | nil => rfl
            | cons s0 _ =>
              have hmem' : s0 ∈ ourSyns inc.proto := by
                rw [hsuf]; unfold ourSyns txs
                simp only [List.filterMap_append, List.map_append, List.filter_append]
                exact List.mem_append_left _ (by
                  change s0 ∈ ourSyns (proj ((entries inc.log).take i))
                  rw [h1]; exact List.mem_cons_self ..)
              have hne_e : (ourSyns inc.proto).isEmpty = false := by
                cases h2 : ourSyns inc.proto with
                | nil => rw [h2] at hmem'; cases hmem'
                | cons _ _ => rfl
              have := hls.2
              rw [show proj (entries inc.log) = inc.proto from rfl, hne_e] at this; cases this
          unfold phase established; simp [hps, hos]
        have hlen_lt : i + 1 < (entries inc.log).length :=
          (hm.no_pending_obl.2.2.2.2.1 i t0 hi_at hlive_i (Or.inl hph_i)).1
        have hcco : CloseCallOk inc.agreed (entries inc.log) inc.start.isReopened :=
          htr_inc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        obtain ⟨k, t', _, hk_at⟩ := (hcco.2 i t0 hi_at hlive_i (Or.inl hph_i)).1 hlen_lt
        have hmem_cl : Event.closed t' .userClose ∈ inc.proto :=
          List.mem_filterMap.mpr ⟨.wire (.closed t' .userClose), List.mem_of_getElem? hk_at, rfl⟩
        have hend_tr : ended inc.proto = true := by
          obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hmem_cl
          unfold ended
          exact List.any_eq_true.mpr ⟨(inc.proto.take idx, .closed t' .userClose),
            mem_withPrefix_of_getElem? hidx, rfl⟩
        rw [hm.not_ended] at hend_tr; cases hend_tr
      | _ => simp [Entry.closeCall] at he_cl
    | _ => simp [Entry.closeCall] at he_cl
  unfold ourFinSeq
  cases hf : (txs inc.proto).find? (fun tx => tx.seg.header.flags.fin && !tx.seg.header.flags.rst) with
  | none => rfl
  | some tx =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpr := List.find?_some hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpr
    have htx_ev : Event.sent tx ∈ inc.proto := by
      obtain ⟨ev, hev, heq⟩ := List.mem_filterMap.mp hmem
      cases ev with
      | sent t0 => cases heq; exact hev
      | _ => cases heq
    obtain ⟨en, hen_mem, hen_ev⟩ := List.mem_filterMap.mp htx_ev
    cases en with
    | sent tx0 m0 =>
      simp [Entry.event?] at hen_ev; subst hen_ev
      obtain ⟨i, hi_at⟩ := List.mem_iff_getElem?.mp hen_mem
      have hfac : FinAfterCloseOk inc.agreed (entries inc.log) :=
        htr_inc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hcl_pre := (hfac _ (mem_prefixes_of_getElem? hi_at) hpr.1 hpr.2).1
      have hcl_all : (entries inc.log).any Entry.closeCall = true := by
        have hsp : entries inc.log = (entries inc.log).take i ++ (entries inc.log).drop i :=
          (List.take_append_drop i (entries inc.log)).symm
        rw [hsp, List.any_append, hcl_pre]; rfl
      rw [hnoclose] at hcl_all; cases hcl_all
    | wire w =>
      simp [Entry.event?] at hen_ev; subst hen_ev
      exact absurd hen_mem (fun hm0 => htr_inc.1 (.wire (.sent tx)) hm0)
    | user _ uc => cases uc <;> simp [Entry.event?] at hen_ev
    | _ => simp [Entry.event?] at hen_ev

/-! ## Main theorem: `call_abort` (Phase 3, Field 3) -/

section main

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Helper for the expired-`TIME-WAIT` branch of `host_abort`: when
`time_wait_due = true`, `host_abort` ticks the `TIME-WAIT` row closed with
`CloseReport.Normal`, queues `ClosedNormally`, and refuses `ABORT` with
`ConnectionDoesNotExist`. -/
private theorem call_abort_tw_expired
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8)
    (hrel : TcpTopRel mem laws config key s l h)
    (r : conn.Conn Bf Rn)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r))
    (hgen : r.generation = nm.generation)
    {now1 : U64}
    (hnow1 : now1.val = max s.clock.val now.val)
    {t_rows : Rw}
    (hcall : (tcpHostApi mem).call s now (.Abort nm, data, out) =
      ok ((.Refused .ConnectionDoesNotExist, out),
        { s with clock := now1, rows := t_rows, reports_owed := true }))
    (htw_st : r.state = conn.State.TimeWait)
    (htw_cond : (r.timers.time_wait.val < seq.FAR.val ∧ r.timers.time_wait.val ≤ now1.val) ∨
      (now1 = seq.FAR ∧ r.reopen.tw_at_far = true))
    (hset : TcpLayerTopCloseSpec.RowSet mem s.rows t_rows nm.row
      { r with
        now := if r.now.val < now1.val then now1 else r.now,
        state := conn.State.Closed,
        owes := TcpLayerTopCloseSpec.resetOwes r.reset,
        ack_owed := false,
        changed := true,
        cold_mask := r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
        timers := conn.Timers.NONE,
        send := { r.send with fin := conn.Fin.None },
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        keep_alive_owed := conn.KeepAlive.No,
        reopen := TcpLayerTopCloseSpec.reopenStateNoneVal,
        reports := { r.reports with close := conn.CloseReport.Normal, pending := true } }) :
    CallObl mem laws config key s l h now (.Abort nm, data, out) := by
  have hle : s.clock.val ≤ now1.val := by omega
  have hne_cl : r.state ≠ conn.State.Closed := by rw [htw_st]; simp
  have hft : HasFourTuple r.state := by simp [HasFourTuple, htw_st]
  have hc := hrel.clock_inv
  have hq := hrel.host_queue
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  have hslI : SlotSome mem s nm.row r := slot_of_row hrel hrow
  have hnm_eq : tcpNameId nm = slotRecordId nm.row r := by unfold slotRecordId; rw [hgen]
  set nmId := slotRecordId nm.row r
  have hwfI := hrows.slot_wf nm.row r hslI
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, hlast, hm, _⟩ :=
    hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  obtain ⟨pre, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
  have hinc_mem : inc ∈ cs nmId := List.mem_of_getLast? hlast
  obtain ⟨X, hXdef⟩ : ∃ X : U64, X = if r.now.val < now1.val then now1 else r.now := ⟨_, rfl⟩
  have hX := now_bump r now1
  rw [← hXdef] at hX
  have hXle : X.val ≤ now1.val := hX.2 (Nat.le_trans (hc.row_now_le _ r hslI) hle)
  have hlive_nr : r.reset = conn.Reset.None := hrows.live_no_reset nm.row r hslI hne_cl
  obtain ⟨r1, hr1_eq⟩ : ∃ r1 : conn.Conn Bf Rn, r1 =
    { r with
      now := X,
      state := conn.State.Closed,
      owes := TcpLayerTopCloseSpec.resetOwes r.reset,
      ack_owed := false,
      changed := true,
      cold_mask := r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW),
      timers := conn.Timers.NONE,
      send := { r.send with fin := conn.Fin.None },
      keep_alive_at := seq.FAR,
      user_timeout_at := seq.FAR,
      keep_alive_owed := conn.KeepAlive.No,
      reopen := TcpLayerTopCloseSpec.reopenStateNoneVal,
      reports := { r.reports with close := conn.CloseReport.Normal, pending := true } } := ⟨_, rfl⟩
  have hst1 : r1.state = conn.State.Closed := by rw [hr1_eq]
  have htim1 : r1.timers = conn.Timers.NONE := by rw [hr1_eq]
  have hgen1 : r1.generation = r.generation := by rw [hr1_eq]
  have hnow1_r : r1.now = X := by rw [hr1_eq]
  have hset1 : TcpLayerTopCloseSpec.RowSet mem s.rows t_rows nm.row r1 := by
    rw [hr1_eq]; simpa [hXdef] using hset
  set s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t_rows, reports_owed := true }
  set t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have ht_eq : t = now1.val := by
    show max now.val ((tcpHostForm config.receive_bytes key).latest l) = now1.val
    rw [← hc.clock_eq, hnow1]; omega
  have hlt : (tcpHostForm config.receive_bytes key).latest l ≤ t := Nat.le_max_right _ _
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := fun e he ta hta =>
    Nat.le_trans (hc.host_time_le e he ta hta) (by omega)
  have htr_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    entries_time_le_of_host hreads hm.in_names hinc_mem hhost_le
  obtain ⟨net, hnet, hev_inc, htr_inc⟩ := (hreads.1 nmId hm.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hev_snoc : ∀ {c0 : Inc Msg} {e0 : Ev Msg},
      (∀ x ∈ c0.own, x.Ok net) → e0.Ok net →
      ∀ x ∈ (TcpLayerTopRecoverable.extendLast c0 e0).own, x.Ok net := by
    intro c0 e0 h0 he0 x hx
    simp only [TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h0 x hx
    · exact he0
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have h0 := (hm.state_sync hft).1
    simpa [htw_st] using h0
  have htw_anchor_le : twAnchor inc.agreed inc.proto + 2 * mslMs ≤ t := by
    obtain ⟨htw_min, htw_far⟩ := hnb.time_wait_exact nm.row r inc ⟨hslI, hne_cl, hlast, hm⟩ htw_st
    rcases htw_cond with ⟨hlt_f, hle_n⟩ | ⟨heq_f, hfar_t⟩
    · rw [htw_min] at hlt_f hle_n
      generalize seq.FAR.val = F at hlt_f hle_n
      omega
    · have hdec : twAnchor inc.agreed inc.proto + 2 * mslMs = seq.FAR.val := by
        simpa [hfar_t] using htw_far.symm
      rw [heq_f] at ht_eq; rw [ht_eq, hdec]
  have hvalid1 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (proj (entries inc.log ++ [.wire (.closed t .timeWaitDone)])) := by
    rw [proj_snoc_closed]
    apply validTraceUntimed_snoc_closed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      inc.proto t .timeWaitDone htr_inc.2.2.2.2.1
      (fun e he => by
        obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp he
        have := htr_le en hen
        cases en with
        | user _ uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; simpa [Entry.time, Event.time] using this
        | sent _ _ | received _ _ | wire _ => simp [Entry.event?] at hpr; subst hpr; simpa [Entry.time, Event.time] using this
        | _ => simp [Entry.event?] at hpr)
      hm.not_ended hm.not_awaiting_rst
      (fun h => by rw [hm.not_pending_abort] at h; cases h)
      (fun hla _ => by have h0 := (hm.state_sync hft).2.2.1; simp [htw_st] at h0; rw [h0] at hla; cases hla)
      (fun _ _ => rfl)
      ⟨htw_proto, htw_anchor_le⟩
  have htr1 := TcpLayerTopRecoverable.endpointTraceUntimed_snoc_closed_normal net inc.agreed
    (entries inc.log) inc.start.isReopened t .timeWaitDone (Or.inr rfl)
    htr_inc hm.no_pending_obl hm.no_abort_call htr_le hvalid1
  obtain ⟨htr2, hno2⟩ := TcpLayerTopRecoverable.endpointTraceUntimed_and_noPending_snoc_report_closedNormally
    net inc.agreed (entries inc.log) inc.start.isReopened t .timeWaitDone (Or.inr rfl)
    htr1 hm.no_pending_obl htr_le
  set e1 : Ev Msg := .entry (.wire (.closed t .timeWaitDone))
  set e2 : Ev Msg := .entry (.report t .closedNormally)
  set x1 : Tagged Msg := { pair := none, opens := none, ev := e1 }
  set x2 : Tagged Msg := { pair := none, opens := none, ev := e2 }
  set inc1 := TcpLayerTopRecoverable.extendLast inc e1
  set inc2 := TcpLayerTopRecoverable.extendLast inc1 e2
  set cs' := TcpLayerTopRecoverable.csSnoc
    (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2
  set es : List (CallsEv Msg) :=
    [.host (.conn nmId x1), .queueReport nmId t .closedNormally,
     .hostRefused t (.call nmId .abort) .connectionDoesNotExist]
  have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1, x2].map (HostEv.conn nmId) := by
    rw [toHostLog_append]; rfl
  have hinc1_ent : entries inc1.log = entries inc.log ++ [.wire (.closed t .timeWaitDone)] :=
    entries_extendLast_entry inc (.wire (.closed t .timeWaitDone))
  have hinc1_proto : inc1.proto = inc.proto ++ [.closed t .timeWaitDone] := by
    show proj (entries inc1.log) = proj (entries inc.log) ++ [.closed t .timeWaitDone]
    rw [hinc1_ent, proj_snoc_closed]
  have hinc2_ent : entries inc2.log =
      (entries inc.log ++ [.wire (.closed t .timeWaitDone)]) ++ [.report t .closedNormally] := by
    rw [entries_extendLast_entry, hinc1_ent]
  have hinc2_proto : inc2.proto = inc.proto ++ [.closed t .timeWaitDone] := by
    show proj (entries inc2.log) = proj (entries inc.log) ++ [.closed t .timeWaitDone]
    rw [hinc2_ent, TcpLayerTopCloseUserRfc.proj_snoc_report, proj_snoc_closed]
  have hend1 : ended inc1.proto = true := by
    rw [hinc1_proto]; exact ended_snoc_closed inc.proto t .timeWaitDone
  have hend2 : ended inc2.proto = true := by
    rw [hinc2_proto]; exact ended_snoc_closed inc.proto t .timeWaitDone
  have hev1 : ∀ x ∈ inc1.own, x.Ok net := hev_snoc hev_inc trivial
  have hev2 : ∀ x ∈ inc2.own, x.Ok net := hev_snoc hev1 trivial
  have hinc1_ok : inc1.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    ⟨net, hnet, hev1, by rw [hinc1_ent]; exact htr1⟩
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    ⟨net, hnet, hev2, by rw [hinc2_ent]; exact htr2⟩
  have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc1]) :=
    incReopens_extendLast_closeAbort hreads hm.in_names hcs_eq hhost_le rfl
      (fun _ _ h => by dsimp [e1] at h; cases h)
      (fun _ h => by dsimp [e1] at h; cases h)
      (by rw [hinc1_proto, sndState_snoc_closed]) hinc1_ok
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l ++ [HostEv.conn nmId x1]) (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) :=
    TcpLayerTopRecoverable.hostReads_snoc hreads hm.in_names hcs_eq x1 hhost_le rfl
      (tagOk_none inc.pair (.wire (.closed t .timeWaitDone)) rfl rfl rfl)
      rfl rfl (fun _ _ => trivial)
      (fun _ => nextStart_of_closed inc t .timeWaitDone (by decide))
      (fun p hp => by rw [stateOf_end_tcbs_empty pre inc e1 _ hend1] at hp; cases hp)
      hinc1_ok hre1
  have hhost_le1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nmId x1], ∀ ta, e.time = some ta → ta ≤ t := by
    intro e he ta hta
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with h0 | rfl
    · exact hhost_le e h0 ta hta
    · simp [x1, e1, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
  have hre2 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc2]) :=
    incReopens_extendLast_closeAbort hR1
      (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names)
      (by show TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1 nmId = pre ++ [inc1]; simp [TcpLayerTopRecoverable.csSnoc, inc1])
      hhost_le1 rfl
      (fun _ _ h => by dsimp [e2] at h; cases h)
      (fun _ h => by dsimp [e2] at h; cases h)
      (by rw [hinc2_proto, hinc1_proto]) hinc2_ok
  have hR2_raw : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      ((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2]) cs' :=
    TcpLayerTopRecoverable.hostReads_snoc hR1
      (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names)
      (by show TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1 nmId = pre ++ [inc1]; simp [TcpLayerTopRecoverable.csSnoc, inc1])
      x2 hhost_le1 rfl
      (tagOk_none inc1.pair (.report t .closedNormally) rfl rfl rfl)
      rfl rfl (fun _ _ => trivial)
      (fun _ => by
        unfold nextStart
        rw [show inc2.toConn.proto = inc2.proto from rfl, hinc2_proto,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
      (fun p hp => by rw [stateOf_end_tcbs_empty pre inc1 e2 _ hend2] at hp; cases hp)
      hinc2_ok hre2
  have hR2 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' := by
    rwa [hhost_eq, show toHostLog l ++ [x1, x2].map (HostEv.conn nmId) =
      (toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2] by simp]
  have hslotBack : ∀ j r', SlotSome mem s' j r' →
      (j = nm.row ∧ r' = r1) ∨ (j ≠ nm.row ∧ SlotSome mem s j r') := by
    rintro j r' ⟨n, hn, hj, hrj⟩
    rw [show s'.rows = t_rows from rfl, hset1.2 j] at hrj
    by_cases hji : j = nm.row
    · simp only [hji, ↓reduceIte] at hrj
      exact Or.inl ⟨hji, Option.some.inj (Result.ok_injective hrj.symm)⟩
    · simp only [hji, ↓reduceIte] at hrj
      exact Or.inr ⟨hji, ⟨n, by rw [← hset1.1]; exact hn, hj, hrj⟩⟩
  have hslotFwd_ne : ∀ j r0, j ≠ nm.row → SlotSome mem s j r0 → SlotSome mem s' j r0 := by
    rintro j r0 hne ⟨n, hn, hj, hrj⟩
    exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset1.1]; exact hn, hj,
      by rw [show s'.rows = t_rows from rfl, hset1.2 j]; simp only [hne, ↓reduceIte]; exact hrj⟩
  have hslotI' : SlotSome mem s' nm.row r1 := by
    obtain ⟨n, hn, hi, _⟩ := hslI
    exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset1.1]; exact hn, hi,
      by rw [show s'.rows = t_rows from rfl, hset1.2 nm.row]; simp⟩
  have hne_nmId : ∀ j (r0 : conn.Conn Bf Rn), j ≠ nm.row → slotRecordId j r0 ≠ nmId := by
    intro j r0 hji hid
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj hid))
  obtain ⟨ost, host, hlen, hk1, hnd_ab, hab1, hab2⟩ := hq.owed_match
  obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hq.pending_reports_match
  have host' : owedState (l ++ es) = some ost := by
    unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
  have hprs' : pendingReports (l ++ es) = some (prs ++ [(nmId, .closedNormally)]) := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]
    simp [es, pendingReportsFrom, reportsStep, upsertReport_closedNormally]
  have hcl_none : r.reports.close = conn.CloseReport.None := hrows.live_no_close_report nm.row r hslI hne_cl
  have hrpr1 : rowPendingReports r1 = .closedNormally :: rowPendingReports r := by
    unfold rowPendingReports; rw [hr1_eq]; simp [hcl_none]
  have hnot_mem_prs : (nmId, Report.closedNormally) ∉ prs := by
    intro hmem
    obtain ⟨j, rj, hslj, hidj, hrj⟩ := (hp2 nmId .closedNormally).mp hmem
    by_cases hji : j = nm.row
    · subst hji
      obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
      rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
      unfold rowPendingReports at hrj; simp [hcl_none] at hrj
    · exact hne_nmId j rj hji hidj
  have hpnd' : (prs ++ [(nmId, Report.closedNormally)]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hpnd, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst hxy
    exact hnot_mem_prs hx
  have hnd_es : NonDecreasing (l ++ es) := by
    have h1 : NonDecreasing (l ++ [.host (.conn nmId x1)]) := by
      have := nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId x1)) (t := t)
        (by simpa using hc.non_decreasing) rfl
        (fun x hx tx' htx' => Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt)
        (fun _ h => by cases h)
      simpa using this
    have h2 : NonDecreasing ((l ++ [.host (.conn nmId x1)]) ++ [.queueReport nmId t .closedNormally]) := by
      have := nonDecreasing_insert (l := l ++ [.host (.conn nmId x1)]) (m := [])
        (e := .queueReport nmId t .closedNormally) (t := t) (by simpa using h1) rfl
        (fun x hx tx' htx' => by
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt
          · simp [CallsEv.time, HostEv.time, x1, e1, Ev.time, Entry.time, Event.time] at htx'; omega)
        (fun _ h => by cases h)
      simpa using this
    have h3 : NonDecreasing (((l ++ [.host (.conn nmId x1)]) ++ [.queueReport nmId t .closedNormally]) ++
        [.hostRefused t (.call nmId .abort) .connectionDoesNotExist]) := by
      have := nonDecreasing_insert
        (l := (l ++ [.host (.conn nmId x1)]) ++ [.queueReport nmId t .closedNormally])
        (m := []) (e := .hostRefused t (.call nmId .abort) .connectionDoesNotExist) (t := t)
        (by simpa using h2) rfl
        (fun x hx tx' htx' => by
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt
            · simp [CallsEv.time, HostEv.time, x1, e1, Ev.time, Entry.time, Event.time] at htx'; omega
          · simp [CallsEv.time] at htx'; omega)
        (fun _ h => by cases h)
      simpa using this
    simpa [es, List.append_assoc] using h3
  have hlat' : (tcpHostForm config.receive_bytes key).latest (l ++ es) = t := by
    rw [TcpLayerTopCloseLog.latest_append]
    have hlat_es : (tcpHostForm config.receive_bytes key).latest es = t := by
      simp [es, tcpHostForm, HostCalls.form, Machines.Rfc.latest, CallsEv.time, HostEv.time,
        x1, e1, Ev.time, Entry.time, Event.time]
    rw [hlat_es]; exact Nat.max_eq_right hlt
  have hhost_le' : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ t := by
    intro e he ta hta
    rw [hhost_eq, List.mem_append] at he
    rcases he with h0 | h0
    · exact hhost_le e h0 ta hta
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h0
      rcases h0 with rfl | rfl <;>
        (simp [x1, x2, e1, e2, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega)
  have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ es)
      (h ++ [.above (.call (.Abort nm, data, out)),
             .up (.answer (.Refused .ConnectionDoesNotExist, out))]) := by
    obtain ⟨_, hbe, hab_k, hu, hd⟩ := hrel.kept
    refine ⟨⟨⟨cs', hR2⟩, ⟨ost, host'⟩, ⟨_, hprs'⟩, hnd_es⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]
      simp [tookBelow, es, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below,
        x1, e1, TcpProtoSpec.Ev.below]
    · rw [List.flatMap_append, hab_k, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above,
        x1, e1, TcpProtoSpec.Ev.above, tcpReading, hnm_eq]
    · have hups : ups (h ++ [.above (.call (.Abort nm, data, out)),
            .up (.answer (.Refused .ConnectionDoesNotExist, out))]) =
          ups h ++ [.answer (.Refused .ConnectionDoesNotExist, out)] := by
        simp only [ups, List.filterMap_append]; rfl
      have hmade : (tcpHostForm config.receive_bytes key).madeUp (l ++ es) =
          (tcpHostForm config.receive_bytes key).madeUp l ++ [.user nmId (.refused .connectionDoesNotExist)] := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]; rfl
      rw [hups, hmade]
      exact forall₂_append hu (.cons (Or.inr ⟨nmId, .connectionDoesNotExist, trivial, rfl⟩) .nil)
    · have hdowns : downs (h ++ [.above (.call (.Abort nm, data, out)),
            .up (.answer (.Refused .ConnectionDoesNotExist, out))]) = downs h := by
        simp only [downs, List.filterMap_append]; simp [Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes key).madeDown (l ++ es) =
          (tcpHostForm config.receive_bytes key).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down,
          x1, e1, TcpProtoSpec.Ev.down]
      rw [hdowns, hmade]; exact hd
  have hcs'_nm : cs' nmId = pre ++ [inc2] := by simp [cs', TcpLayerTopRecoverable.csSnoc, inc2]
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
    simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
  have hcm_r1 : ColdMaskSound r1 := by
    have h0 := hrows.cold_mask_sound nm.row r hslI
    have hcd := coldMask_clear_deferred_iw r.cold_mask
    have htx_imp : coldTx r1 = true → coldTx r = true := by
      intro htx; unfold coldTx at htx ⊢; rw [hr1_eq] at htx
      simp only [Bool.false_and, Bool.or_false, Bool.or_eq_true] at htx ⊢
      rcases htx with ((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hrx_imp : coldRx r1 = true → coldRx r = true := by
      intro hrx; unfold coldRx at hrx ⊢; rw [hr1_eq] at hrx
      simp only [TcpLayerTopCloseSpec.reopenStateNoneVal, Bool.or_false, Bool.or_eq_true] at hrx ⊢
      rcases hrx with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    exact ⟨fun htx => by rw [hr1_eq]; exact hcd.2.1 (h0.1 (htx_imp htx)),
      fun hrx => by rw [hr1_eq]; exact hcd.2.2 (h0.2 (hrx_imp hrx))⟩
  have hwf_r1 : SlotWf laws config cs' (l ++ es) nm.row r1 := by
    refine ⟨by rw [hr1_eq]; exact hwfI.1, by rw [hr1_eq]; exact hwfI.2.1,
      by rw [hr1_eq]; exact hwfI.2.2.1, by rw [hr1_eq]; exact hwfI.2.2.2.1,
      by rw [hr1_eq]; exact hwfI.2.2.2.2.1, by rw [hr1_eq]; exact hwfI.2.2.2.2.2.1,
      by rw [hr1_eq]; exact hwfI.2.2.2.2.2.2.1, by rw [hr1_eq]; exact hwfI.2.2.2.2.2.2.2.1,
      by rw [hr1_eq]; exact hwfI.2.2.2.2.2.2.2.2.1, by rw [hr1_eq]; exact hwfI.2.2.2.2.2.2.2.2.2.1,
      by rw [hr1_eq]; exact hwfI.2.2.2.2.2.2.2.2.2.2.1, by rw [hr1_eq]; exact hwfI.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hr1_eq]; exact hwfI.2.2.2.2.2.2.2.2.2.2.2.2.1,
      (fun _ => ⟨by rw [hr1_eq, hlive_nr]; rfl, by rw [htim1]; simp [conn.Timers.NONE],
        by rw [hr1_eq]; exact (coldMask_clear_deferred_iw r.cold_mask).1⟩),
      (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
  have hall_syns' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      TcpProtoSpec.crossingSyns c.proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns c.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro n hn c hc' hnc
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.all_syns_ws nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · have hos : ourSyns inc2.proto = ourSyns inc.proto := by rw [hinc2_proto, ourSyns_snoc_closed]
        have hps : peerSyns inc2.proto = peerSyns inc.proto := by
          rw [hinc2_proto, peerSyns_snoc_nonrx _ _ (fun _ h => by cases h)]
        have hrxs2 : rxs inc2.proto = rxs inc.proto := by
          rw [hinc2_proto]; unfold rxs; rw [List.filterMap_append]; simp [Event.rx?]
        have hcr : crossingSyns inc2.proto = crossingSyns inc.proto := by
          unfold crossingSyns; rw [hos, hrxs2]
        rw [hcr] at hnc; rw [hos, hps]
        exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
    · rw [hcs'_ne n hnn] at hc'; exact hrows.all_syns_ws n hn0 c hc' hnc
  have hactBack : ∀ j r' c, ActiveRowInc mem laws s' cs' (l ++ es) j r' c →
      j ≠ nm.row ∧ ActiveRowInc mem laws s cs l j r' c := by
    rintro j r' c ⟨hsl', hst', hlast', hrmi'⟩
    rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · exact absurd hst1 hst'
    · have hnid := hne_nmId j r' hji
      rw [hcs'_ne _ hnid] at hlast'
      exact ⟨hji, hsl0, hst', hlast', rmi_other_slot_back hnid hhost_eq hrmi'⟩
  have hreop' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      ∀ y m, c.carried = [.entry (.received y m)] →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro n hn c hc' y m hcar
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.reopen_no_syn_data nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y m hcar
      · exact hrows.reopen_no_syn_data nmId hm.in_names inc hinc_mem y m hcar
    · rw [hcs'_ne n hnn] at hc'; exact hrows.reopen_no_syn_data n hn0 c hc' y m hcar
  have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) := {
    key_eq := hc.key_eq, non_decreasing := hnd_es, clock_eq := by rw [hlat', ht_eq]
    host_time_le := fun e he ta hta => by rw [show s'.clock.val = t from ht_eq.symm]; exact hhost_le' e he ta hta,
    owed_cap_pos := hc.owed_cap_pos, owed_cap_ok := hc.owed_cap_ok,
    owed_len_le := hc.owed_len_le, owed_start_lt := hc.owed_start_lt,
    turn_bound := fun n hn => hc.turn_bound n (by rwa [show s'.rows = t_rows from rfl, hset1.1] at hn),
    deferred_clock := fun hm0 => Nat.le_trans (hc.deferred_clock hm0) hle,
    row_now_le := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hnow1_r]; exact hXle
      · exact Nat.le_trans (hc.row_now_le j r' hsl0) hle }
  have hq' : HostQueueInv mem laws s' (l ++ es) := {
    owed_match := ⟨ost, host', hlen, hk1, hnd_ab,
      fun n en hm0 => by
        obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, hmatj⟩ := hab1 n en hm0
        by_cases hji : j = nm.row
        · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
          rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
          rw [hlive_nr] at hrstj; cases hrstj
        · exact ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslotFwd_ne j rj hji hslj, hidj, hrstj, hmatj⟩,
      fun j r' ends seqNo tos0 hop0 tsp tsv tse hsl hrst' => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hr1_eq, hlive_nr] at hrst'; cases hrst'
        · exact hab2 j r' ends seqNo tos0 hop0 tsp tsv tse hsl0 hrst'⟩
    deferred_rows_sync := fun ⟨j, r', hsl, hst', hcd'⟩ => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst'
      · exact hq.deferred_rows_sync ⟨j, r', hsl0, hst', hcd'⟩
    deferred_row_logged := fun j r' hsl hst' hcd' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst'
      · exact List.mem_append_left _ (hq.deferred_row_logged j r' hsl0 hst' hcd')
    deferred_owed_imp := hq.deferred_owed_imp
    deferred_mask_bits := hq.deferred_mask_bits
    deferred_at_far := hq.deferred_at_far
    reports_owed_sound := fun hb0 => by simp [s'] at hb0
    advice_owed_sound := fun hao j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq]; exact hq.advice_owed_sound hao nm.row r hslI
      · exact hq.advice_owed_sound hao j r' hsl0
    pending_reports_match := ⟨prs ++ [(nmId, .closedNormally)], hprs', hpnd',
      fun j r' hsl => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hrpr1, hr1_eq]; simp
        · exact hp1 j r' hsl0,
      fun n rep => by
        rw [List.mem_append, List.mem_singleton]
        constructor
        · rintro (h0 | h1)
          · obtain ⟨j, rj, hslj, hidj, hrj⟩ := (hp2 n rep).mp h0
            by_cases hji : j = nm.row
            · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
              rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
              exact ⟨nm.row, r1, hslotI', by unfold slotRecordId at hidj ⊢; rw [hgen1]; exact hidj,
                by rw [hrpr1]; exact List.mem_cons_of_mem _ hrj⟩
            · exact ⟨j, rj, hslotFwd_ne j rj hji hslj, hidj, hrj⟩
          · cases h1
            exact ⟨nm.row, r1, hslotI', by show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1],
              by rw [hrpr1]; exact List.mem_cons_self ..⟩
        · rintro ⟨j, r', hsl', hid', hr'⟩
          rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · have hid0 : slotRecordId nm.row r = n := by
              rw [← hid']; unfold slotRecordId; rw [hgen1]
            rw [hrpr1, List.mem_cons] at hr'
            rcases hr' with rfl | hr0
            · exact Or.inr (Prod.ext hid0.symm rfl)
            · exact Or.inl ((hp2 n rep).mpr ⟨nm.row, r, hslI, hid0, hr0⟩)
          · exact Or.inl ((hp2 n rep).mpr ⟨j, r', hsl0, hid', hr'⟩)⟩ }
  have hls' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [] := by
    intro n hn c hc' hns
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.listen_start_clean nmId hm.in_names c
          (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hns
      · exfalso
        have hfr : nextStart inc2.toConn = .fresh := by
          have hp : inc2.toConn.proto = inc.proto ++ [.closed t .timeWaitDone] := hinc2_proto
          unfold nextStart
          rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rfl
        rw [hfr] at hns; cases hns
    · rw [hcs'_ne n hnn] at hc'; exact hrows.listen_start_clean n hn0 c hc' hns
  have hrows' : RowsInv mem laws config key s' cs' (l ++ es) := {
    count_ok := by obtain ⟨n, hn, hle0⟩ := hrows.count_ok; exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset1.1]; exact hn, hle0⟩
    gen_mono := fun j r' g hsl hnm' => by
      have hnm0 : tcpNameId { row := j, generation := g } ∈ names (toHostLog l) := by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hnm'
        rcases List.mem_append.mp hnm' with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hgen1]; exact hrows.gen_mono nm.row r g hslI hnm0
      · exact hrows.gen_mono j r' g hsl0 hnm0
    cold_mask_sound := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact hcm_r1
      · exact hrows.cold_mask_sound j r' hsl0
    live_no_reset := fun j r' hsl hst => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst
      · exact hrows.live_no_reset j r' hsl0 hst
    live_no_close_report := fun j r' hsl hst => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst
      · exact hrows.live_no_close_report j r' hsl0 hst
    est_fin_none := fun j r' hsl established => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at established; cases established
      · exact hrows.est_fin_none j r' hsl0 established
    echo_negotiated := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq]
        exact ⟨(hrows.echo_negotiated nm.row r hslI).1, SavedEcho.inactive rfl⟩
      · exact hrows.echo_negotiated j r' hsl0
    rx_shift_eq := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq]; exact hrows.rx_shift_eq nm.row r hslI
      · exact hrows.rx_shift_eq j r' hsl0
    retrans_limits_wf := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq]; exact hrows.retrans_limits_wf nm.row r hslI
      · exact hrows.retrans_limits_wf j r' hsl0
    syn_una_iss_sync := fun j r' hsl hft' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at hft'; exact False.elim hft'
      · exact hrows.syn_una_iss_sync j r' hsl0 hft'
    ts_offset_sync := fun j r' hsl hft' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at hft'; exact False.elim hft'
      · exact hrows.ts_offset_sync j r' hsl0 hft'
    receive_shift_sync := fun j r' hsl hft' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at hft'; exact False.elim hft'
      · exact hrows.receive_shift_sync j r' hsl0 hft'
    pre_sync_clean := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · refine ⟨(fun _ => by rw [hr1_eq]; exact (hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.1),
          (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
      · exact hrows.pre_sync_clean j r' hsl0
    send_max_le_buf := fun j r' hsl hft' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at hft'; exact False.elim hft'
      · exact hrows.send_max_le_buf j r' hsl0 hft'
    reopen_no_syn_data := hreop'
    all_syns_ws := hall_syns'
    listen_start_clean := hls'
    slot_wf := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
      · exact hwf_r1
      · exact slotWf_other_slot hji (fun _ _ => hne_nmId j r' hji) hcs'_ne hhost_eq
          (hne_nmId j r' hji) (hrows.slot_wf j r' hsl0)
    closed_inc_ended := fun n hn c hc' hnot => by
      have hn0 : n ∈ names (toHostLog l) := by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
        rcases List.mem_append.mp hn with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names
      by_cases hself : n = nmId ∧ c = inc2
      · obtain ⟨rfl, rfl⟩ := hself
        refine ⟨hend2, ⟨net, hnet, by rw [hinc2_ent]; exact htr2,
          by rw [hinc2_proto]; exact owedReplies_snoc_closed _ _ t .timeWaitDone,
          by rw [hinc2_proto]; exact pendingAbort_snoc_closed _ _ t .timeWaitDone,
          fun _ => hend2, by rw [hinc2_ent]; exact hno2,
          fun _ => Or.inr hend2, fun _ => hend2,
          fun _ _ _ _ _ => Or.inr (Or.inr hend2),
          fun _ _ _ _ _ _ _ => Or.inr hend2⟩, fun hrec' =>
          closed_inc_ack_of_recoverable hR2 (fun y m d hd => hreop' nmId hn d hd y m) (hls' nmId hn)
            (hall_syns' nmId hn inc2 hc') (fun e he ta hta => by rw [hlat']; exact hhost_le' e he ta hta) hrec' hn hc' hend2⟩
      · have hc0 : c ∈ cs n := by
          by_cases hnn : n = nmId
          · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hpre | rfl
            · rw [hcs_eq]; exact List.mem_append_left _ hpre
            · exact absurd ⟨rfl, rfl⟩ hself
          · rwa [hcs'_ne n hnn] at hc'
        have hnot0 : ¬ ActiveRowOwns mem laws s l n c := by
          rintro ⟨j, rj, hslj, hstj, hidj, hrmij⟩
          by_cases hji : j = nm.row
          · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
            rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
            subst hidj; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hpre | rfl
            · have he := ended_pre_of_linked none pre inc (by rw [← hcs_eq]; exact (hreads.1 nmId hm.in_names).2.1) c hpre
              rw [hrmij.not_ended] at he; cases he
            · exact hself ⟨rfl, rfl⟩
          · exact hnot ⟨j, rj, hslotFwd_ne j rj hji hslj, hstj, hidj,
              rmi_other_slot (by rw [← hidj]; exact hne_nmId j rj hji) hhost_eq hrmij⟩
        obtain ⟨hend0, hpack, _⟩ := hrows.closed_inc_ended n hn0 c hc0 hnot0
        exact ⟨hend0, hpack, fun hrec' =>
          closed_inc_ack_of_recoverable hR2 (fun y m d hd => hreop' n hn d hd y m) (hls' n hn)
            (hall_syns' n hn c hc') (fun e he ta hta => by rw [hlat']; exact hhost_le' e he ta hta) hrec' hn hc' hend0⟩
    unique_tcb := fun j1 j2 r1' r2' hj12 hs1 hs2 hf1 hf2 => by
      rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
      · rw [hst1] at hf1; cases hf1
      · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
        · rw [hst1] at hf2; cases hf2
        · exact hrows.unique_tcb j1 j2 r1' r2' hj12 hs10 hs20 hf1 hf2
    unique_listen := fun j1 j2 r1' r2' hj12 hs1 hs2 hl1 hl2 hp => by
      rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
      · rw [hst1] at hl1; cases hl1
      · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
        · rw [hst1] at hl2; cases hl2
        · exact hrows.unique_listen j1 j2 r1' r2' hj12 hs10 hs20 hl1 hl2 hp
    reopen_saved_sync := fun j r' c hact hftw => by
      obtain ⟨hji, ha0⟩ := hactBack j r' c hact
      have hnid := hne_nmId j r' hji
      obtain ⟨h1, h2, h3, pre0, prev, hcs_prev, hrest⟩ := hrows.reopen_saved_sync j r' c ha0 hftw
      exact ⟨h1, h2, h3, pre0, prev, by rw [hcs'_ne _ hnid]; exact hcs_prev, hrest⟩ }
  have hrel' : TcpTopRel mem laws config key s' (l ++ es)
      (h ++ [.above (.call (.Abort nm, data, out)),
             .up (.answer (.Refused .ConnectionDoesNotExist, out))]) := by
    refine
      { kept := hkept'
        clock_inv := hclk'
        host_queue := hq'
        witness := ⟨cs', hR2, hrows', ?_, ?_⟩
        no_wire_close := by
          rw [hhost_eq]
          apply hrel.no_wire_close.append
          apply NoWireClose.taggedList
          intro tag member _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          all_goals (intro equal; cases equal) }
    · exact {
        rto_floor := fun j r' c hact hne0 => hnb.rto_floor j r' c (hactBack j r' c hact).2 hne0
        persist_floor := fun j r' c hact hne0 => hnb.persist_floor j r' c (hactBack j r' c hact).2 hne0
        persist_at_una := fun j r' c hact =>
          (hnb.persist_at_una j r' c (hactBack j r' c hact).2).clock_mono hle
        time_wait_exact := fun j r' c hact htw => hnb.time_wait_exact j r' c (hactBack j r' c hact).2 htw
        time_wait_only := fun j r' hsl hntw => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact ⟨by rw [htim1]; simp [conn.Timers.NONE], by rw [hr1_eq]; rfl⟩
          · exact hnb.time_wait_only j r' hsl0 hntw
        user_timeout_valid := fun j r' hsl hut_ne => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq] at hut_ne; exact absurd rfl hut_ne
          · exact hnb.user_timeout_valid j r' hsl0 hut_ne
        idle_positive_and_eligible := fun j r' hsl hne0 => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [htim1] at hne0; exact absurd (by simp [conn.Timers.NONE]) hne0
          · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
        idle_deadlines_exact := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact closed_idle_deadlines_exact hst1 htim1 (by rw [hr1_eq]) (by rw [hr1_eq]) (by rw [hr1_eq])
          · exact hnb.idle_deadlines_exact j r' hsl0
        rtt_min_floor := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq]; exact hnb.rtt_min_floor nm.row r hslI
          · exact hnb.rtt_min_floor j r' hsl0
        timers_wake_eq := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [htim1]; exact timers_none_wake_eq
          · exact hnb.timers_wake_eq j r' hsl0 }
    · exact {
        owed_conn_replies := fun j r' c hact ho => hdue.owed_conn_replies j r' c (hactBack j r' c hact).2 ho
        active_open_syn_due := fun j r' c hact hst hni => hdue.active_open_syn_due j r' c (hactBack j r' c hact).2 hst hni
        fin_queued_ready := fun j r' c hact h1 h2 h3 =>
          hdue.fin_queued_ready j r' c (hactBack j r' c hact).2 h1 h2 h3
        ack_deadline_armed := fun j r' c idx rx hact hrx hna hno => by
          obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j r' c idx rx (hactBack j r' c hact).2 hrx hna hno
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with h0 | ⟨a, b0, hd⟩ | h0
          · exact Or.inl h0
          · exact Or.inr (Or.inl ⟨a, b0, hd.imp (ackDeferredBelow_mono (fun _ _ hx => List.mem_append_left _ hx)) (fun h1 => Nat.le_trans h1 hle)⟩)
          · exact Or.inr (Or.inr h0)
        unacked_rto_armed := fun j r' c t0 hact heo => by
          obtain ⟨h1, hdisj⟩ := hdue.unacked_rto_armed j r' c t0 (hactBack j r' c hact).2 heo
          refine ⟨h1, ?_⟩
          rcases hdisj with h0 | h0 | h0
          · exact Or.inl h0
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
        zwp_armed := fun j r' c b0 hact hpw hlen0 => by
          obtain ⟨h1, h2⟩ := hdue.zwp_armed j r' c b0 (hactBack j r' c hact).2 hpw hlen0
          refine ⟨fun h0 => ?_, fun h0 => ?_⟩
          · rcases h1 h0 with h' | h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
            · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
          · rcases h2 h0 with h' | h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
            · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
        fin_queued_progress := fun j r' c hact hfq => by
          rcases hdue.fin_queued_progress j r' c (hactBack j r' c hact).2 hfq with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega)))
        unsent_progress := fun j r' c hact hft hne hbuf huna => by
          rcases hdue.unsent_progress j r' c (hactBack j r' c hact).2 hft hne hbuf huna with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
        pending_reset_tracked := fun j r' hsl hrst' => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq] at hrst'; exact absurd hlive_nr hrst'
          · exact hdue.pending_reset_tracked j r' hsl0 hrst'
        pending_report_pullable := fun j r' c hact hnp => by
          obtain ⟨h1, _⟩ := hdue.pending_report_pullable j r' c (hactBack j r' c hact).2 hnp
          exact ⟨h1, rfl⟩ }
  refine ⟨(.Refused .ConnectionDoesNotExist, out), s', es, hcall, hrel', ?_, ?_⟩
  · intro e he t0 ht0
    simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> (cases ht0; rfl)
  · exact onTime_of_close_abort_step hc hreads hrows hclk' hq' hR2 hrows'
      (by change s.clock.val ≤ t; rw [ht_eq]; exact hle)
      (by change s'.clock.val ≤ t; rw [ht_eq])
      ⟨hslI, hne_cl, hlast, hm⟩ hcs_eq hcs'_nm hcs'_ne
      (fun n hn => by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
        rcases List.mem_append.mp hn with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names)
      rfl (fun j r' c hact => Or.inr ⟨(hactBack j r' c hact).1, hne_nmId j r' (hactBack j r' c hact).1, (hactBack j r' c hact).2⟩)
      (Or.inr ⟨[.closed t .timeWaitDone], hinc2_proto,
        (fun e he rx h0 => by rw [List.mem_singleton] at he; subst he; cases h0),
        (fun e he => by rw [List.mem_singleton] at he; subst he; rfl),
        List.cons_ne_nil _ _, hend2⟩)

/-- `TsClockOk` for `tcpLocalConfigOf` (`clock := { ticks := id, offset := 0 }`, `tolPpm := 0`)
from the per-ms `bytesSent` bound in `RowMatchesInc.ts_sync`. -/
private theorem tsClockOk_of_ts_sync (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (p : List Event)
    (hstep : ∀ t, bytesSent p t - (if t = 0 then 0 else bytesSent p (t - 1)) < 2147483648) :
    TsClockOk (tcpLocalConfigOf receiveBytes key).clock 0 (bytesSent p) mslMs := by
  have hstep_le : ∀ t1 t2, t1 ≤ t2 →
      bytesSent p t2 - bytesSent p t1 < (t2 - t1 + 1) * 2 ^ 31 := by
    intro t1 t2 hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := hstep (t1 + d + 1)
      have h2 : t1 + d + 1 ≠ 0 := by omega
      simp only [h2, ↓reduceIte, Nat.add_sub_cancel] at h1
      have h3 : (t1 + (d + 1)) = (t1 + d) + 1 := by omega
      rw [h3]
      have h4 : bytesSent p (t1 + d + 1) - bytesSent p t1 ≤
          (bytesSent p (t1 + d + 1) - bytesSent p (t1 + d)) +
          (bytesSent p (t1 + d) - bytesSent p t1) := by omega
      have h5 : t1 + d - t1 = d := by omega
      have h6 : t1 + d + 1 - t1 = d + 1 := by omega
      rw [h5] at ih; rw [h6]
      have hpow : (2 : Nat) ^ 31 = 2147483648 := by decide
      omega
  refine ⟨⟨by decide, 1, 1, by decide, by decide, by decide, by decide,
      fun t1 t2 _ => by dsimp only [tcpLocalConfigOf, id]; omega⟩,
    fun t1 t2 h => h,
    fun t1 t2 _ => by dsimp only [tcpLocalConfigOf, id]; omega,
    by have h0 := hstep 0; simp only [↓reduceIte, Nat.sub_zero] at h0; exact h0,
    fun t1 t2 h => by dsimp only [tcpLocalConfigOf, id]; exact hstep_le t1 t2 h,
    fun t1 t2 _ hmsl => by dsimp only [tcpLocalConfigOf, id, mslMs] at hmsl ⊢; omega⟩

/-- No `.pathMtuReduced` or `.pathMtuConfirmed` event can appear in any incarnation
trace of a `Kept` TCP host log (since `tcpReading.below` never emits `CallsBelow.host (.conn _ (.pathMtu*))`),
so `pathLimit ≥ 32`. -/
private theorem pathLimit_ge_32_of_kept (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    {l : List (CallsEv Msg)} {h : List LayerEv} {cs : Nat → List (Inc Msg)}
    {nmId : Nat} {inc : Inc Msg}
    (hkept : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (hreads : HostReads (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hnm : nmId ∈ names (toHostLog l)) (hinc_mem : inc ∈ cs nmId) :
    32 ≤ pathLimit (tcpLocalConfigOf receiveBytes key) inc.proto := by
  have hown_of_log : ∀ (before : Option (Conn Msg)) (cs0 : List (Conn Msg)),
      Linked before cs0 →
      (match before with
       | none => True
       | some b => ∀ e ∈ b.log, (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuReduced t0 n))) ∧
           (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuConfirmed t0 n)))) →
      (∀ c0 ∈ cs0, ∀ e ∈ c0.own, (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuReduced t0 n))) ∧
          (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuConfirmed t0 n)))) →
      (∀ c0, cs0.head? = some c0 → c0.carried = [] ∨
        ∀ e ∈ c0.carried, (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuReduced t0 n))) ∧
          (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuConfirmed t0 n)))) →
      ∀ c0 ∈ cs0, ∀ e ∈ c0.log, (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuReduced t0 n))) ∧
        (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuConfirmed t0 n))) := by
    intro before cs0
    induction cs0 generalizing before with
    | nil => intro _ _ _ _ _ h; cases h
    | cons c0 rest ih =>
      intro hlink hbef hown hhead
      have hc0_car : ∀ e ∈ c0.carried, (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuReduced t0 n))) ∧
          (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuConfirmed t0 n))) := by
        rcases hhead c0 rfl with hem | hok
        · intro e he; rw [hem] at he; cases he
        · exact hok
      have hc0_log : ∀ e ∈ c0.log, (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuReduced t0 n))) ∧
          (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuConfirmed t0 n))) := by
        intro e he
        rcases List.mem_append.mp he with hc | ho
        · exact hc0_car e hc
        · exact hown c0 (List.mem_cons_self ..) e ho
      intro d hd
      rw [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hc0_log
      · cases rest with
        | nil => cases hd
        | cons d0 rest' =>
          obtain ⟨hfol, hlink'⟩ := hlink
          refine ih (some c0) hlink' hc0_log
            (fun x hx => hown x (List.mem_cons_of_mem _ hx)) ?_ d hd
          intro x hx; simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
          right
          have hfol_car := hfol.2.2
          cases hst_d : d0.start with
          | fresh =>
            rw [hst_d] at hfol_car; intro e he; rw [hfol_car] at he; cases he
          | listen =>
            rw [hst_d] at hfol_car
            intro e he; rw [hfol_car] at he
            unfold listenCarried at he
            rcases List.mem_append.mp he with h1 | h2
            · exact hc0_log e (List.mem_of_mem_take h1)
            · exact hc0_log e (List.mem_of_mem_drop (List.mem_filter.mp h2).1)
          | reopened =>
            rw [hst_d] at hfol_car
            obtain ⟨_, y, m, _, hd_car⟩ := hfol_car
            intro e he; rw [hd_car, List.mem_singleton] at he; subst he
            exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
          | resumed r0 =>
            rw [hst_d] at hfol_car
            obtain ⟨b, hbef_eq, hd_car, -, -⟩ := hfol_car
            subst hbef_eq
            intro e he; rw [hd_car] at he
            have he_in : e ∈ b.log := by
              cases hl : b.log with
              | nil => rw [hl] at he; cases he
              | cons a0 xs0 =>
                rw [hl] at he
                rw [← List.dropLast_append_getLast (List.cons_ne_nil a0 xs0)]
                exact List.mem_append_left _ he
            exact hbef e he_in
  have hsub_no : ∀ x ∈ subLog nmId (toHostLog l),
      (∀ t0 n, x.ev ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuReduced t0 n))) ∧
      (∀ t0 n, x.ev ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuConfirmed t0 n))) := by
    intro x hx
    have hhost_mem : HostEv.conn nmId x ∈ toHostLog l := by
      have : ∀ xs : List (HostEv Msg), x ∈ subLog nmId xs → HostEv.conn nmId x ∈ xs := by
        intro xs; induction xs with
        | nil => intro h; cases h
        | cons a rest ih =>
          intro h; cases a with
          | conn n y =>
            simp only [subLog] at h
            split_ifs at h with hne
            · subst hne; rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (ih h)
            · exact List.mem_cons_of_mem _ (ih h)
          | _ => exact List.mem_cons_of_mem _ (ih h)
      exact this (toHostLog l) hx
    have hce_of : ∀ (ls : List (CallsEv Msg)), HostEv.conn nmId x ∈ toHostLog ls →
        ((∃ t0 n, x.ev = TcpProtoSpec.Ev.entry (.wire (.pathMtuReduced t0 n))) ∨
         (∃ t0 n, x.ev = TcpProtoSpec.Ev.entry (.wire (.pathMtuConfirmed t0 n)))) →
        ∃ b ∈ ls.flatMap CallsEv.below,
          (∃ n, b = CallsBelow.host (.conn nmId (.pathMtuReduced n))) ∨
          (∃ n, b = CallsBelow.host (.conn nmId (.pathMtuConfirmed n))) := by
      intro ls; induction ls with
      | nil => intro h; cases h
      | cons ce rest ih =>
        intro hmem hpmtu
        cases ce with
        | host hev =>
          simp only [toHostLog, List.mem_cons] at hmem
          rcases hmem with rfl | hrest
          · rcases hpmtu with ⟨t0, n, heq⟩ | ⟨t0, n, heq⟩
            · exact ⟨CallsBelow.host (.conn nmId (.pathMtuReduced n)),
                List.mem_flatMap.mpr ⟨CallsEv.host (HostEv.conn nmId x), List.mem_cons_self ..,
                  by simp [CallsEv.below, HostEv.below, Tagged.below, heq, TcpProtoSpec.Ev.below, hostBelowToCalls]⟩,
                Or.inl ⟨n, rfl⟩⟩
            · exact ⟨CallsBelow.host (.conn nmId (.pathMtuConfirmed n)),
                List.mem_flatMap.mpr ⟨CallsEv.host (HostEv.conn nmId x), List.mem_cons_self ..,
                  by simp [CallsEv.below, HostEv.below, Tagged.below, heq, TcpProtoSpec.Ev.below, hostBelowToCalls]⟩,
                Or.inr ⟨n, rfl⟩⟩
          · obtain ⟨b, hb, hbk⟩ := ih hrest hpmtu
            exact ⟨b, List.mem_flatMap.mpr (by
              obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hb
              exact ⟨c, List.mem_cons_of_mem _ hc, hbc⟩), hbk⟩
        | closedOwe _ _ _ _ | listenOwe _ _ _ _ _ =>
          simp only [toHostLog, List.mem_cons] at hmem
          rcases hmem with h0 | hrest
          · cases h0
          · obtain ⟨b, hb, hbk⟩ := ih hrest hpmtu
            exact ⟨b, List.mem_flatMap.mpr (by
              obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hb
              exact ⟨c, List.mem_cons_of_mem _ hc, hbc⟩), hbk⟩
        | connRstOwe _ _ _ _ _ _ _ =>
          simp only [toHostLog, List.mem_cons] at hmem
          rcases hmem with h0 | h0 | hrest
          · cases h0; rcases hpmtu with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> cases h1
          · cases h0; rcases hpmtu with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> cases h1
          · obtain ⟨b, hb, hbk⟩ := ih hrest hpmtu
            exact ⟨b, List.mem_flatMap.mpr (by
              obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hb
              exact ⟨c, List.mem_cons_of_mem _ hc, hbc⟩), hbk⟩
        | abortOwe _ _ _ _ _ =>
          simp only [toHostLog, List.mem_cons] at hmem
          rcases hmem with h0 | h0 | h0 | hrest
          · cases h0; rcases hpmtu with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> cases h1
          · cases h0; rcases hpmtu with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> cases h1
          · cases h0; rcases hpmtu with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> cases h1
          · obtain ⟨b, hb, hbk⟩ := ih hrest hpmtu
            exact ⟨b, List.mem_flatMap.mpr (by
              obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hb
              exact ⟨c, List.mem_cons_of_mem _ hc, hbc⟩), hbk⟩
        | unsentSeg _ _ _ _ _ | queueReport _ _ _ | negativeAdvice _ _ _ =>
          simp only [toHostLog, List.mem_cons] at hmem
          rcases hmem with h0 | hrest
          · cases h0; rcases hpmtu with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> cases h1
          · obtain ⟨b, hb, hbk⟩ := ih hrest hpmtu
            exact ⟨b, List.mem_flatMap.mpr (by
              obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hb
              exact ⟨c, List.mem_cons_of_mem _ hc, hbc⟩), hbk⟩
        | _ =>
          simp only [toHostLog] at hmem
          obtain ⟨b, hb, hbk⟩ := ih hmem hpmtu
          exact ⟨b, List.mem_flatMap.mpr (by
            obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hb
            exact ⟨c, List.mem_cons_of_mem _ hc, hbc⟩), hbk⟩
    have hnot_below : ∀ (done es : List LayerEv) (b : CallsBelow Msg),
        b ∈ tookBelow tcpReading done es →
        ¬ ((∃ n, b = CallsBelow.host (.conn nmId (.pathMtuReduced n))) ∨
           (∃ n, b = CallsBelow.host (.conn nmId (.pathMtuConfirmed n)))) := by
      intro done es
      induction es generalizing done with
      | nil => intro b hb; simp [tookBelow] at hb
      | cons e rest ih =>
        intro b hb
        simp only [tookBelow, List.mem_append] at hb
        rcases hb with hhead | htail
        · cases e with
          | below x =>
            simp only [List.mem_singleton] at hhead; subst hhead
            cases x with
            | Upward up => cases up <;> (rintro (⟨_, h0⟩ | ⟨_, h0⟩) <;> cases h0)
            | PathMtu _ _ | ProbeDue _ _ => rintro (⟨_, h0⟩ | ⟨_, h0⟩) <;> cases h0
          | unsent f =>
            simp only [List.mem_singleton] at hhead; subst hhead
            rintro (⟨_, h0⟩ | ⟨_, h0⟩) <;> cases h0
          | _ => cases hhead
        · exact ih (done ++ [e]) b htail
    refine ⟨fun t0 n heq => ?_, fun t0 n heq => ?_⟩
    · obtain ⟨b, hb, hbk⟩ := hce_of l hhost_mem (Or.inl ⟨t0, n, heq⟩)
      have hb' : b ∈ l.flatMap (tcpHostForm receiveBytes key).below := hb
      rw [hkept.below] at hb'
      exact hnot_below [] h b hb' hbk
    · obtain ⟨b, hb, hbk⟩ := hce_of l hhost_mem (Or.inr ⟨t0, n, heq⟩)
      have hb' : b ∈ l.flatMap (tcpHostForm receiveBytes key).below := hb
      rw [hkept.below] at hb'
      exact hnot_below [] h b hb' hbk
  have hrr := hreads.1 nmId hnm
  obtain ⟨⟨c0, rest0, hcs0_eq, -, hc0_car⟩, hlink0, -, -, -, hflat0, -, -, -⟩ := hrr
  have hown_all : ∀ c ∈ (cs nmId).map Inc.toConn, ∀ e ∈ c.own,
      (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuReduced t0 n))) ∧
      (∀ t0 n, e ≠ TcpProtoSpec.Ev.entry (.wire (.pathMtuConfirmed t0 n))) := by
    intro c hc e he
    obtain ⟨ci, hci, rfl⟩ := List.mem_map.mp hc
    have he_flat : e ∈ ((cs nmId).map fun c => c.own).flatten :=
      List.mem_flatten.mpr ⟨ci.own, List.mem_map.mpr ⟨ci, hci, rfl⟩, he⟩
    rw [← hflat0] at he_flat
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he_flat
    exact hsub_no x hx
  have hlog_all := hown_of_log none ((cs nmId).map Inc.toConn) hlink0 trivial hown_all
    (fun c hc => Or.inl (by rw [hcs0_eq] at hc; simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hc; subst hc; exact hc0_car))
    inc.toConn (List.mem_map.mpr ⟨inc, hinc_mem, rfl⟩)
  have hno_pmtu : ∀ ev ∈ inc.proto,
      (∀ t0 n, ev ≠ Event.pathMtuReduced t0 n) ∧ (∀ t0 n, ev ≠ Event.pathMtuConfirmed t0 n) := by
    intro ev hev
    obtain ⟨en, hen_mem, hen_ev⟩ := List.mem_filterMap.mp hev
    have hev_mem : ∃ e ∈ inc.log, match e with
        | .entry en0 => en0 = en
        | .reset t0 s0 e0 => en = .optionReset t0 s0.bytes e0
        | .dropped .. => False := by
      suffices ∀ xs : List (TcpProtoSpec.Ev Msg), en ∈ entries xs →
          ∃ e ∈ xs, match e with
            | .entry en0 => en0 = en
            | .reset t0 s0 e0 => en = .optionReset t0 s0.bytes e0
            | .dropped .. => False from this inc.log hen_mem
      intro xs; induction xs with
      | nil => intro h0; cases h0
      | cons a rest ih =>
        cases a with
        | entry en0 =>
          intro h0; rcases List.mem_cons.mp h0 with rfl | h0
          · exact ⟨.entry en, List.mem_cons_self .., rfl⟩
          · obtain ⟨e, he, hok⟩ := ih h0; exact ⟨e, List.mem_cons_of_mem _ he, hok⟩
        | dropped _ _ _ =>
          intro h0; obtain ⟨e, he, hok⟩ := ih h0; exact ⟨e, List.mem_cons_of_mem _ he, hok⟩
        | reset t0 s0 e0 =>
          intro h0; rcases List.mem_cons.mp h0 with rfl | h0
          · exact ⟨.reset t0 s0 e0, List.mem_cons_self .., rfl⟩
          · obtain ⟨e, he, hok⟩ := ih h0; exact ⟨e, List.mem_cons_of_mem _ he, hok⟩
    obtain ⟨e, he_log, hmatch⟩ := hev_mem
    have hno := hlog_all e he_log
    cases e with
    | entry en0 =>
      subst hmatch
      cases en0 with
      | wire w =>
        simp only [Entry.event?, Option.some.injEq] at hen_ev; subst hen_ev
        exact ⟨fun t0 n h0 => hno.1 t0 n (by rw [h0]), fun t0 n h0 => hno.2 t0 n (by rw [h0])⟩
      | sent _ _ | received _ _ =>
        simp [Entry.event?] at hen_ev; subst hen_ev
        exact ⟨(fun _ _ h0 => by cases h0), (fun _ _ h0 => by cases h0)⟩
      | user _ uc =>
        cases uc <;> simp [Entry.event?] at hen_ev
        subst hen_ev; exact ⟨(fun _ _ h0 => by cases h0), (fun _ _ h0 => by cases h0)⟩
      | _ => simp [Entry.event?] at hen_ev
    | reset _ _ _ => subst hmatch; simp [Entry.event?] at hen_ev
    | dropped _ _ _ => exact False.elim hmatch
  unfold pathLimit
  suffices ∀ (xs : List Event) (acc : Nat), 32 ≤ acc →
      (∀ ev ∈ xs, (∀ t0 n, ev ≠ Event.pathMtuReduced t0 n) ∧ (∀ t0 n, ev ≠ Event.pathMtuConfirmed t0 n)) →
      32 ≤ xs.foldl (fun limit e =>
        match e with
        | .pathMtuReduced _ n => min limit n
        | .pathMtuConfirmed _ n => min (tcpLocalConfigOf receiveBytes key).initialPathLimit n
        | _ => limit) acc by
    exact this inc.proto (tcpLocalConfigOf receiveBytes key).initialPathLimit
      (by simp [tcpLocalConfigOf]) hno_pmtu
  intro xs; induction xs with
  | nil => intro acc hacc _; exact hacc
  | cons a rest ih =>
    intro acc hacc hno
    have ha := hno a (List.mem_cons_self ..)
    have hr : ∀ ev ∈ rest, (∀ t0 n, ev ≠ Event.pathMtuReduced t0 n) ∧ (∀ t0 n, ev ≠ Event.pathMtuConfirmed t0 n) :=
      fun ev h0 => hno ev (List.mem_cons_of_mem _ h0)
    cases a with
    | pathMtuReduced t0 n => exact absurd rfl (ha.1 t0 n)
    | pathMtuConfirmed t0 n => exact absurd rfl (ha.2 t0 n)
    | _ => exact ih acc hacc hr

private theorem call_abort_no_sends
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8)
    (hrel : TcpTopRel mem laws config key s l h)
    (r r1 : conn.Conn Bf Rn) (now1 : U64) (t_rows : Rw) (b : Bool)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r))
    (hgen : r.generation = nm.generation)
    (hne_cl : r.state ≠ conn.State.Closed)
    (hnow1 : now1.val = max s.clock.val now.val)
    (htw_due : ¬ TcpLayerTopCloseSpec.isTimeWaitDue r now1 = true)
    (hset : mem.fictionet_corelayerRowsSelf_RowsConnInst.count t_rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t_rows j =
        if j = nm.row then ok (some r1) else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hb : b = (r1.reports.pending || s.reports_owed))
    (hcall : (tcpHostApi mem).call s now (.Abort nm, data, out) =
      ok ((.Taken, out), { s with clock := now1, rows := t_rows, reports_owed := b }))
    (hgen1 : r1.generation = r.generation)
    (hst1 : r1.state = .Closed)
    (htim1 : r1.timers = conn.Timers.NONE)
    (hrep_eq : r1.reports = r.reports)
    (hr1_rst : r1.reset = conn.Reset.None)
    (hr1_now : r1.now.val ≤ now1.val)
    (hr1_retrans : r1.retrans = r.retrans)
    (hr1_rx_shift : r1.recv.buffer.storage = r.recv.buffer.storage)
    (hr1_recv_edge : r1.recv.edge = r.recv.edge ∧ r1.recv.next = r.recv.next)
    (hr1_reopen_tw : r1.reopen.tw_at_far = false)
    (hr1_ut : r1.user_timeout_at = seq.FAR)
    (hr1_ka : r1.keep_alive_at = seq.FAR)
    (hr1_idle : r1.keep_alive_owed = conn.KeepAlive.No)
    (hr1_rtt : r1.rtt_config = r.rtt_config)
    (hcm_r1 : ColdMaskSound r1)
    (hwf_r1 : ∀ cs' l', SlotWf laws config cs' l' nm.row r1)
    (hr1_echo : EchoRow r1)
    (habS : ¬ TcpLayerTopCloseSpec.AbortSends r.state) :
    CallObl mem laws config key s l h now (.Abort nm, data, out) := by
  have hc := hrel.clock_inv
  have hq := hrel.host_queue
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  have hslI : SlotSome mem s nm.row r := slot_of_row hrel hrow
  have hnm_eq : tcpNameId nm = slotRecordId nm.row r := by unfold slotRecordId; rw [hgen]
  set nmId := slotRecordId nm.row r
  have hwfI := hrows.slot_wf nm.row r hslI
  have hinc_ex : ∃ inc, (cs nmId).getLast? = some inc ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nmId r inc := by
    cases hst : r.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      obtain ⟨_, inc, hlast, hrmi, _⟩ := hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
      exact ⟨inc, hlast, hrmi⟩
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      have hft : HasFourTuple r.state := by simp [HasFourTuple, hst]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, hlast, hrmi, _⟩ :=
        hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
      exact ⟨inc, hlast, hrmi⟩
  obtain ⟨inc, hlast, hm⟩ := hinc_ex
  obtain ⟨pre, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
  have hinc_mem : inc ∈ cs nmId := List.mem_of_getLast? hlast
  have hle : s.clock.val ≤ now1.val := by omega
  have hb_eq : b = s.reports_owed := by rw [hb, hrep_eq]; exact reports_owed_keep hrel hrow
  set s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t_rows, reports_owed := b }
  set t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have ht_eq : t = now1.val := by
    show max now.val ((tcpHostForm config.receive_bytes key).latest l) = now1.val
    rw [← hc.clock_eq, hnow1]; omega
  have hlt : (tcpHostForm config.receive_bytes key).latest l ≤ t := Nat.le_max_right _ _
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := fun e he ta hta =>
    Nat.le_trans (hc.host_time_le e he ta hta) (by omega)
  have htr_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    entries_time_le_of_host hreads hm.in_names hinc_mem hhost_le
  obtain ⟨net, hnet, hev_inc, htr_inc⟩ := (hreads.1 nmId hm.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hev_snoc : ∀ {c0 : Inc Msg} {e0 : Ev Msg},
      (∀ x ∈ c0.own, x.Ok net) → e0.Ok net →
      ∀ x ∈ (TcpLayerTopRecoverable.extendLast c0 e0).own, x.Ok net := by
    intro c0 e0 h0 he0 x hx
    simp only [TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h0 x hx
    · exact he0
  have hslotBack : ∀ j r', SlotSome mem s' j r' →
      (j = nm.row ∧ r' = r1) ∨ (j ≠ nm.row ∧ SlotSome mem s j r') := by
    rintro j r' ⟨n, hn, hj, hrj⟩
    rw [show s'.rows = t_rows from rfl, hset.2 j] at hrj
    by_cases hji : j = nm.row
    · simp only [hji, ↓reduceIte] at hrj
      exact Or.inl ⟨hji, Option.some.inj (Result.ok_injective hrj.symm)⟩
    · simp only [hji, ↓reduceIte] at hrj
      exact Or.inr ⟨hji, ⟨n, by rw [← hset.1]; exact hn, hj, hrj⟩⟩
  have hslotFwd_ne : ∀ j r0, j ≠ nm.row → SlotSome mem s j r0 → SlotSome mem s' j r0 := by
    rintro j r0 hne ⟨n, hn, hj, hrj⟩
    exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hj,
      by rw [show s'.rows = t_rows from rfl, hset.2 j]; simp only [hne, ↓reduceIte]; exact hrj⟩
  have hslotI' : SlotSome mem s' nm.row r1 := by
    obtain ⟨n, hn, hi, _⟩ := hslI
    exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hi,
      by rw [show s'.rows = t_rows from rfl, hset.2 nm.row]; simp⟩
  have hlive_nr : r.reset = conn.Reset.None := hrows.live_no_reset nm.row r hslI hne_cl
  have hne_nmId : ∀ j (r0 : conn.Conn Bf Rn), j ≠ nm.row → slotRecordId j r0 ≠ nmId := by
    intro j r0 hji hid
    have hname := tcpNameId_inj hid
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row hname)
  set e1 : Ev Msg := .entry (.user t .abort)
  set e2 : Ev Msg := .entry (.wire (.closed t .abort))
  set x1 : Tagged Msg := { pair := none, opens := none, ev := e1 }
  set x2 : Tagged Msg := { pair := none, opens := none, ev := e2 }
  set es : List (CallsEv Msg) := [.host (.conn nmId x1), .host (.conn nmId x2)]
  have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1, x2].map (HostEv.conn nmId) := by
    rw [toHostLog_append]; rfl
  have hlive_inc : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true := by
    cases hst : r.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      exact connectionLive_of_listening inc.agreed (entries inc.log) inc.start.isReopened (hm.listen_sync hst).2.1
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      exact (hm.live_sync (by simp [HasFourTuple, hst])).1
  -- Step 1: `.user t .abort`
  obtain ⟨htr1, hno1⟩ := endpoint_snoc_abort_user (tcpLocalConfigOf config.receive_bytes) key net 0
    tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened t
    htr_inc hm.no_pending_obl htr_le hlive_inc
  set inc1 := TcpLayerTopRecoverable.extendLast inc e1
  have hinc1_ent : entries inc1.log = entries inc.log ++ [.user t .abort] :=
    entries_extendLast_entry inc (.user t .abort)
  have hinc1_proto : inc1.proto = inc.proto := by
    show proj (entries inc1.log) = proj (entries inc.log)
    rw [hinc1_ent, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
  have hev1 : ∀ x ∈ inc1.own, x.Ok net := hev_snoc hev_inc trivial
  have hinc1_ok : inc1.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    ⟨net, hnet, hev1, by rw [hinc1_ent]; exact htr1⟩
  have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc1]) :=
    incReopens_extendLast_closeAbort hreads hm.in_names hcs_eq hhost_le rfl
      (fun _ _ h => by dsimp [e1] at h; cases h)
      (fun _ h => by dsimp [e1] at h; cases h)
      (by rw [hinc1_proto]) hinc1_ok
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l ++ [HostEv.conn nmId x1]) (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) :=
    TcpLayerTopRecoverable.hostReads_snoc hreads hm.in_names hcs_eq x1 hhost_le rfl
      (tagOk_none inc.pair (.user t .abort) rfl rfl rfl)
      rfl rfl (fun _ _ => trivial)
      (fun h => by rw [show inc1.toConn.proto = inc.proto from hinc1_proto, hm.not_ended] at h; cases h)
      (stateOf_same_proto_tcbs pre inc e1 _ hinc1_proto hm.not_ended
        (fun _ _ _ _ h => by dsimp [e1] at h; cases h) (fun _ _ h => by dsimp [e1] at h; cases h))
      hinc1_ok hre1
  -- Step 2: `.wire (.closed t .abort)`
  have hnla_ok : ¬ (lastAck inc.agreed inc.proto = true ∧ ourFinAcked inc.agreed inc.proto = true) := by
    cases hst : r.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      have hof := ourFinSeq_none_of_listen hm htr_inc hst
      rintro ⟨_, hofa⟩; unfold ourFinAcked at hofa; simp [hof] at hofa
    | LastAck =>
      obtain ⟨_, _, _, hofa⟩ := hm.state_sync (by simp [HasFourTuple, hst])
      simp [hst] at hofa
      rintro ⟨_, h2⟩; rw [hofa] at h2; cases h2
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | TimeWait =>
      obtain ⟨_, _, hla, _⟩ := hm.state_sync (by simp [HasFourTuple, hst])
      simp [hst] at hla
      rintro ⟨h1, _⟩; rw [hla] at h1; cases h1
  have hntw_ok : ¬ (timeWait inc.agreed inc.proto = true ∧ twAnchor inc.agreed inc.proto + 2 * mslMs ≤ t) := by
    rintro ⟨htw_t, hle_tw⟩
    cases hst : r.state with
    | Closed => exact absurd hst hne_cl
    | Listen =>
      have hof := ourFinSeq_none_of_listen hm htr_inc hst
      unfold timeWait ourFinAcked at htw_t; simp [hof] at htw_t
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      have h0 := (hm.state_sync (by simp [HasFourTuple, hst])).1
      simp [hst] at h0; rw [h0] at htw_t; cases htw_t
    | TimeWait =>
      obtain ⟨htw_min, htw_far⟩ := hnb.time_wait_exact nm.row r inc ⟨hslI, hne_cl, hlast, hm⟩ hst
      have hnot_due : ¬ (r.state = conn.State.TimeWait ∧
          ((r.timers.time_wait.val < seq.FAR.val ∧ r.timers.time_wait.val ≤ now1.val) ∨
           (now1 = seq.FAR ∧ r.reopen.tw_at_far = true))) := by
        intro hcond
        exact htw_due ((TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff r now1).mpr hcond)
      have hnow_le_far : now1.val ≤ seq.FAR.val := by
        have hb := now1.hBounds
        have hf : seq.FAR.val = 18446744073709551615 := by simp [seq.FAR, core.num.U64.MAX, U64.rMax]
        change now1.val < 2 ^ 64 at hb; omega
      by_cases hlt_far : twAnchor inc.agreed inc.proto + 2 * mslMs < seq.FAR.val
      · have h1 : r.timers.time_wait.val < seq.FAR.val ∧ r.timers.time_wait.val ≤ now1.val := by
          generalize seq.FAR.val = F at htw_min hnow_le_far hlt_far ⊢; omega
        exact hnot_due ⟨hst, Or.inl h1⟩
      · have heq_far : twAnchor inc.agreed inc.proto + 2 * mslMs = seq.FAR.val := by
          generalize seq.FAR.val = F at hnow_le_far hlt_far ⊢; omega
        have hnow_far : now1 = seq.FAR := UScalar.eq_of_val_eq (by
          generalize seq.FAR.val = F at hnow_le_far heq_far ⊢; omega)
        have htw_f : r.reopen.tw_at_far = true := by rw [htw_far, heq_far]; exact decide_eq_true rfl
        exact hnot_due ⟨hst, Or.inr ⟨hnow_far, htw_f⟩⟩
  have hno_rst_ab := abortMayRst_false_of_not_abortSends hm hne_cl habS
  have htr1_le : ∀ x ∈ entries inc.log ++ [Entry.user t .abort], x.time ≤ t := by
    intro x hx; rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with h0 | rfl
    · exact htr_le x h0
    · exact Nat.le_refl _
  have hvalid2 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (proj (entries inc.log ++ [Entry.user t .abort]) ++ [.closed t .abort]) := by
    rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
    apply validTraceUntimed_snoc_closed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      inc.proto t .abort htr_inc.2.2.2.2.1
      (fun e he => by
        obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp he
        have := htr_le en hen
        cases en with
        | user _ uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; simpa [Entry.time, Event.time] using this
        | sent _ _ | received _ _ | wire _ => simp [Entry.event?] at hpr; subst hpr; simpa [Entry.time, Event.time] using this
        | _ => simp [Entry.event?] at hpr)
      hm.not_ended hm.not_awaiting_rst
      (fun _ => rfl)
      (fun hl ho => absurd ⟨hl, ho⟩ hnla_ok)
      (fun htw hle_tw => absurd ⟨htw, hle_tw⟩ hntw_ok)
      (fun hmay => by rw [hno_rst_ab] at hmay; cases hmay)
  obtain ⟨htr2, hno2⟩ := endpoint_snoc_closed_after_abort (tcpLocalConfigOf config.receive_bytes) key net 0
    tcpEndpointConfig inc.agreed (entries inc.log ++ [Entry.user t .abort]) inc.start.isReopened t
    (entries inc.log).length htr1 hno1 htr1_le hvalid2
    (by simp) (by simp)
    (fun i ti ie hi hat => by
      have hilt : i < (entries inc.log ++ [Entry.user t .abort]).length :=
        (List.getElem?_eq_some_iff.mp hat).1
      simp only [List.length_append, List.length_singleton] at hilt; omega)
  set inc2 := TcpLayerTopRecoverable.extendLast inc1 e2
  set cs' := TcpLayerTopRecoverable.csSnoc
    (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2
  have hinc2_ent : entries inc2.log = (entries inc.log ++ [.user t .abort]) ++ [.wire (.closed t .abort)] := by
    rw [entries_extendLast_entry, hinc1_ent]
  have hinc2_proto : inc2.proto = inc.proto ++ [.closed t .abort] := by
    show proj (entries inc2.log) = proj (entries inc.log) ++ [.closed t .abort]
    rw [hinc2_ent, proj_snoc_closed, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
  have hend2 : ended inc2.proto = true := by rw [hinc2_proto]; exact ended_snoc_closed _ t .abort
  have hev2 : ∀ x ∈ inc2.own, x.Ok net := hev_snoc hev1 trivial
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    ⟨net, hnet, hev2, by rw [hinc2_ent]; exact htr2⟩
  have hhost_le1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nmId x1], ∀ ta, e.time = some ta → ta ≤ t := by
    intro e he ta hta; rw [List.mem_append, List.mem_singleton] at he
    rcases he with h0 | rfl
    · exact hhost_le e h0 ta hta
    · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
  have hre2 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc2]) :=
    incReopens_extendLast_closeAbort hR1
      (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names)
      (by simp [TcpLayerTopRecoverable.csSnoc, inc1]) hhost_le1 rfl
      (fun _ _ h => by dsimp [e2] at h; cases h)
      (fun _ h => by dsimp [e2] at h; cases h)
      (by rw [hinc2_proto, hinc1_proto, sndState_snoc_closed]) hinc2_ok
  have hR2_raw := TcpLayerTopRecoverable.hostReads_snoc hR1
    (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names)
    (by simp [TcpLayerTopRecoverable.csSnoc, inc1]) x2 hhost_le1 rfl
    (tagOk_none inc1.pair (.wire (.closed t .abort)) rfl rfl rfl)
    rfl rfl (fun _ _ => trivial)
    (fun _ => nextStart_of_closed inc1 t .abort (by decide))
    (fun p hp => by rw [stateOf_end_tcbs_empty pre inc1 e2 _ hend2] at hp; cases hp)
    hinc2_ok hre2
  have hR2 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' := by
    rwa [hhost_eq, show toHostLog l ++ [x1, x2].map (HostEv.conn nmId) =
      (toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2] by simp]
  obtain ⟨ost, host, hlen, hk1, hnd_ab, hab1, hab2⟩ := hq.owed_match
  obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hq.pending_reports_match
  have host' : owedState (l ++ es) = some ost := by
    unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
  have hprs' : pendingReports (l ++ es) = some prs := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
  have hnd_es : NonDecreasing (l ++ es) := by
    have h1 : NonDecreasing (l ++ [.host (.conn nmId x1)]) := by
      have := nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId x1)) (t := t)
        (by simpa using hc.non_decreasing) rfl
        (fun x hx tx' htx' => Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt)
        (fun _ h => by cases h)
      simpa using this
    have h2 : NonDecreasing ((l ++ [.host (.conn nmId x1)]) ++ [.host (.conn nmId x2)]) := by
      have := nonDecreasing_insert (l := l ++ [.host (.conn nmId x1)]) (m := [])
        (e := .host (.conn nmId x2)) (t := t) (by simpa using h1) rfl
        (fun x hx tx' htx' => by
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt
          · simp [x1, e1, CallsEv.time, HostEv.time, Ev.time, Entry.time] at htx'; omega)
        (fun _ h => by cases h)
      simpa using this
    simpa [es, List.append_assoc] using h2
  have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ es)
      (h ++ [.above (.call (.Abort nm, data, out)), .up (.answer (.Taken, out))]) := by
    obtain ⟨_, hbe, hab_k, hu, hd⟩ := hrel.kept
    refine ⟨⟨⟨cs', hR2⟩, ⟨_, host'⟩, ⟨_, hprs'⟩, hnd_es⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]
      simp [tookBelow, es, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below, x1, x2, e1, e2, TcpProtoSpec.Ev.below]
    · rw [List.flatMap_append, hab_k, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above, x1, x2, e1, e2, TcpProtoSpec.Ev.above, UserCall.toAsk, tcpReading, hnm_eq]
    · have hups : ups (h ++ [.above (.call (.Abort nm, data, out)), .up (.answer (.Taken, out))]) =
          ups h ++ [.answer (.Taken, out)] := by simp only [ups, List.filterMap_append]; rfl
      have hmade : (tcpHostForm config.receive_bytes key).madeUp (l ++ es) =
          (tcpHostForm config.receive_bytes key).madeUp l ++ [.user nmId .taken] := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.up, HostEv.up, Tagged.up, x1, x2, e1, e2, TcpProtoSpec.Ev.isOpen, TcpProtoSpec.Ev.up]
      rw [hups, hmade]; exact forall₂_append hu (.cons ⟨nmId, rfl⟩ .nil)
    · have hdowns : downs (h ++ [.above (.call (.Abort nm, data, out)), .up (.answer (.Taken, out))]) = downs h := by
        simp only [downs, List.filterMap_append]; simp [Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes key).madeDown (l ++ es) =
          (tcpHostForm config.receive_bytes key).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down, x1, x2]
      rw [hdowns, hmade]; exact hd
  have hlat' : (tcpHostForm config.receive_bytes key).latest (l ++ es) = t := by
    have hlat_es : (tcpHostForm config.receive_bytes key).latest es = t := by
      change (tcpHostForm config.receive_bytes key).latest ([.host (.conn nmId x1)] ++ [.host (.conn nmId x2)]) = t
      rw [TcpLayerTopCloseLog.latest_append, latest_single, latest_single]
      change max t t = t; omega
    rw [TcpLayerTopCloseLog.latest_append, hlat_es]; exact Nat.max_eq_right hlt
  have hhost_le' : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ now1.val := by
    rw [← ht_eq, hhost_eq]
    intro e he ta hta; rw [List.mem_append] at he
    rcases he with h0 | h1
    · exact hhost_le e h0 ta hta
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl
      · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
      · simp [x2, e2, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
    simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
  have hcs'_nm : cs' nmId = pre ++ [inc2] := by
    simp [cs', TcpLayerTopRecoverable.csSnoc, inc2]
  have hall_syns' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      TcpProtoSpec.crossingSyns c.proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns c.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
    intro n hn c hc' hnc
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.all_syns_ws nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · have hos : ourSyns inc2.proto = ourSyns inc.proto := by rw [hinc2_proto, ourSyns_snoc_closed]
        have hps : peerSyns inc2.proto = peerSyns inc.proto := by
          rw [hinc2_proto, peerSyns_snoc_nonrx _ _ (fun _ h => by cases h)]
        have hrxs2 : rxs inc2.proto = rxs inc.proto := by
          rw [hinc2_proto]; simp [rxs, List.filterMap_append, Event.rx?]
        have hcr : crossingSyns inc2.proto = crossingSyns inc.proto := by
          unfold crossingSyns; rw [hos, hrxs2]
        rw [hcr] at hnc; rw [hos, hps]
        exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
    · rw [hcs'_ne n hnn] at hc'; exact hrows.all_syns_ws n hn0 c hc' hnc
  have hreop' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      ∀ y m, c.carried = [.entry (.received y m)] →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro n hn c hc' y m hcar
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.reopen_no_syn_data nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y m hcar
      · exact hrows.reopen_no_syn_data nmId hm.in_names inc hinc_mem y m hcar
    · rw [hcs'_ne n hnn] at hc'; exact hrows.reopen_no_syn_data n hn0 c hc' y m hcar
  have hactBack : ∀ j r' c, ActiveRowInc mem laws s' cs' (l ++ es) j r' c →
      j ≠ nm.row ∧ ActiveRowInc mem laws s cs l j r' c := by
    rintro j r' c ⟨hsl', hst', hlast', hrmi'⟩
    rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · exact absurd hst1 hst'
    · have hnid := hne_nmId j r' hji
      rw [hcs'_ne _ hnid] at hlast'
      exact ⟨hji, hsl0, hst', hlast', rmi_other_slot_back hnid hhost_eq hrmi'⟩
  have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) := {
    key_eq := hc.key_eq, non_decreasing := hnd_es, clock_eq := by rw [hlat', ht_eq]
    host_time_le := hhost_le', owed_cap_pos := hc.owed_cap_pos, owed_cap_ok := hc.owed_cap_ok,
    owed_len_le := hc.owed_len_le, owed_start_lt := hc.owed_start_lt,
    turn_bound := fun n hn => hc.turn_bound n (by rwa [show s'.rows = t_rows from rfl, hset.1] at hn),
    deferred_clock := fun hm0 => Nat.le_trans (hc.deferred_clock hm0) hle,
    row_now_le := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact hr1_now
      · exact Nat.le_trans (hc.row_now_le j r' hsl0) hle }
  have hq' : HostQueueInv mem laws s' (l ++ es) := {
    owed_match := ⟨ost, host', hlen, hk1, hnd_ab,
      fun n en hm0 => by
        obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, hmatj⟩ := hab1 n en hm0
        by_cases hji : j = nm.row
        · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
          rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
          rw [hlive_nr] at hrstj; cases hrstj
        · exact ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslotFwd_ne j rj hji hslj, hidj, hrstj, hmatj⟩,
      fun j r' ends seqNo tos0 hop0 tsp tsv tse hsl hrst' => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hr1_rst] at hrst'; cases hrst'
        · exact hab2 j r' ends seqNo tos0 hop0 tsp tsv tse hsl0 hrst'⟩
    deferred_rows_sync := fun ⟨j, r', hsl, hst', hcd'⟩ => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst'
      · exact hq.deferred_rows_sync ⟨j, r', hsl0, hst', hcd'⟩
    deferred_row_logged := fun j r' hsl hst' hcd' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst'
      · exact List.mem_append_left _ (hq.deferred_row_logged j r' hsl0 hst' hcd')
    deferred_owed_imp := hq.deferred_owed_imp
    deferred_mask_bits := hq.deferred_mask_bits
    deferred_at_far := hq.deferred_at_far
    reports_owed_sound := fun hb0 j r' hsl => by
      rw [show s'.reports_owed = b from rfl, hb_eq] at hb0
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hrep_eq]; exact hq.reports_owed_sound hb0 nm.row r hslI
      · exact hq.reports_owed_sound hb0 j r' hsl0
    advice_owed_sound := fun hao j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_retrans]; exact hq.advice_owed_sound hao nm.row r hslI
      · exact hq.advice_owed_sound hao j r' hsl0
    pending_reports_match := ⟨prs, hprs', hpnd,
      fun j r' hsl => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · unfold rowPendingReports; rw [hrep_eq]; exact hp1 nm.row r hslI
        · exact hp1 j r' hsl0,
      fun n rep => by
        rw [hp2]
        constructor
        · rintro ⟨j, rj, hslj, hidj, hrj⟩
          by_cases hji : j = nm.row
          · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
            rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
            exact ⟨nm.row, r1, hslotI', by unfold slotRecordId; rw [hgen1]; exact hidj,
              by unfold rowPendingReports; rw [hrep_eq]; exact hrj⟩
          · exact ⟨j, rj, hslotFwd_ne j rj hji hslj, hidj, hrj⟩
        · rintro ⟨j, r', hsl', hid', hr'⟩
          rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact ⟨nm.row, r, hslI, by unfold slotRecordId at hid'; rw [hgen1] at hid'; exact hid',
              by unfold rowPendingReports at hr'; rw [hrep_eq] at hr'; exact hr'⟩
          · exact ⟨j, r', hsl0, hid', hr'⟩⟩ }
  have hls' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [] := by
    intro n hn c hc' hns
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.listen_start_clean nmId hm.in_names c
          (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hns
      · exfalso
        have hfr : nextStart inc2.toConn = .fresh := by
          have hp : inc2.toConn.proto = inc.proto ++ [.closed t .abort] := hinc2_proto
          unfold nextStart
          rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rfl
        rw [hfr] at hns; cases hns
    · rw [hcs'_ne n hnn] at hc'; exact hrows.listen_start_clean n hn0 c hc' hns
  have hrows' : RowsInv mem laws config key s' cs' (l ++ es) := {
    count_ok := by obtain ⟨n, hn, hle0⟩ := hrows.count_ok; exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hle0⟩
    gen_mono := fun j r' g hsl hnm' => by
      have hnm0 : tcpNameId { row := j, generation := g } ∈ names (toHostLog l) := by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hnm'
        rcases List.mem_append.mp hnm' with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hgen1]; exact hrows.gen_mono nm.row r g hslI hnm0
      · exact hrows.gen_mono j r' g hsl0 hnm0
    cold_mask_sound := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact hcm_r1
      · exact hrows.cold_mask_sound j r' hsl0
    live_no_reset := fun j r' hsl hst => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst
      · exact hrows.live_no_reset j r' hsl0 hst
    live_no_close_report := fun j r' hsl hst => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst
      · exact hrows.live_no_close_report j r' hsl0 hst
    est_fin_none := fun j r' hsl established => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at established; cases established
      · exact hrows.est_fin_none j r' hsl0 established
    echo_negotiated := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact hr1_echo
      · exact hrows.echo_negotiated j r' hsl0
    rx_shift_eq := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_rx_shift]; exact hrows.rx_shift_eq nm.row r hslI
      · exact hrows.rx_shift_eq j r' hsl0
    retrans_limits_wf := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_retrans]; exact hrows.retrans_limits_wf nm.row r hslI
      · exact hrows.retrans_limits_wf j r' hsl0
    syn_una_iss_sync := fun j r' hsl hft' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at hft'; exact False.elim hft'
      · exact hrows.syn_una_iss_sync j r' hsl0 hft'
    ts_offset_sync := fun j r' hsl hft' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at hft'; exact False.elim hft'
      · exact hrows.ts_offset_sync j r' hsl0 hft'
    receive_shift_sync := fun j r' hsl hft' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at hft'; exact False.elim hft'
      · exact hrows.receive_shift_sync j r' hsl0 hft'
    pre_sync_clean := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · refine ⟨fun _ => ?_, (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
        rw [hr1_recv_edge.1, hr1_recv_edge.2]
        cases hst_r : r.state with
        | Closed => exact absurd hst_r hne_cl
        | Listen => exact ((hrows.pre_sync_clean nm.row r hslI).2.1 hst_r).2.2.2
        | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          exact (hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [HasFourTuple, hst_r])).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hrows.pre_sync_clean j r' hsl0
    send_max_le_buf := fun j r' hsl hft => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at hft; exact False.elim hft
      · exact hrows.send_max_le_buf j r' hsl0 hft
    reopen_no_syn_data := hreop'
    all_syns_ws := hall_syns'
    listen_start_clean := hls'
    slot_wf := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
      · exact hwf_r1 cs' (l ++ es)
      · exact slotWf_other_slot hji (fun _ _ => hne_nmId j r' hji) hcs'_ne hhost_eq
          (hne_nmId j r' hji) (hrows.slot_wf j r' hsl0)
    closed_inc_ended := fun n hn c hc' hnot => by
      have hn0 : n ∈ names (toHostLog l) := by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
        rcases List.mem_append.mp hn with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names
      by_cases hself : n = nmId ∧ c = inc2
      · obtain ⟨rfl, rfl⟩ := hself
        refine ⟨hend2, ⟨net, hnet, by rw [hinc2_ent]; exact htr2,
          by rw [hinc2_proto]; exact owedReplies_snoc_closed _ _ t .abort,
          by rw [hinc2_proto]; exact pendingAbort_snoc_closed _ _ t .abort,
          fun _ => hend2, by rw [hinc2_ent]; exact hno2,
          fun _ => Or.inr hend2, fun _ => hend2,
          fun _ _ _ _ _ => Or.inr (Or.inr hend2),
          fun _ _ _ _ _ _ _ => Or.inr hend2⟩, fun hrec' =>
          closed_inc_ack_of_recoverable hR2 (fun y m d hd => hreop' nmId hn d hd y m) (hls' nmId hn)
            (hall_syns' nmId hn inc2 hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend2⟩
      · have hc0 : c ∈ cs n := by
          by_cases hnn : n = nmId
          · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hpre | rfl
            · rw [hcs_eq]; exact List.mem_append_left _ hpre
            · exact absurd ⟨rfl, rfl⟩ hself
          · rwa [hcs'_ne n hnn] at hc'
        have hnot0 : ¬ ActiveRowOwns mem laws s l n c := by
          rintro ⟨j, rj, hslj, hstj, hidj, hrmij⟩
          by_cases hji : j = nm.row
          · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
            rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
            subst hidj; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hpre | rfl
            · have he := ended_pre_of_linked none pre inc (by rw [← hcs_eq]; exact (hreads.1 nmId hm.in_names).2.1) c hpre
              rw [hrmij.not_ended] at he; cases he
            · exact hself ⟨rfl, rfl⟩
          · exact hnot ⟨j, rj, hslotFwd_ne j rj hji hslj, hstj, hidj,
              rmi_other_slot (by rw [← hidj]; exact hne_nmId j rj hji) hhost_eq hrmij⟩
        obtain ⟨hend0, hpack, _⟩ := hrows.closed_inc_ended n hn0 c hc0 hnot0
        exact ⟨hend0, hpack, fun hrec' =>
          closed_inc_ack_of_recoverable hR2 (fun y m d hd => hreop' n hn d hd y m) (hls' n hn)
            (hall_syns' n hn c hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend0⟩
    unique_tcb := fun j1 j2 r1' r2' hj12 hs1 hs2 hf1 hf2 => by
      rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
      · rw [hst1] at hf1; cases hf1
      · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
        · rw [hst1] at hf2; cases hf2
        · exact hrows.unique_tcb j1 j2 r1' r2' hj12 hs10 hs20 hf1 hf2
    unique_listen := fun j1 j2 r1' r2' hj12 hs1 hs2 hl1 hl2 hp => by
      rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
      · rw [hst1] at hl1; cases hl1
      · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
        · rw [hst1] at hl2; cases hl2
        · exact hrows.unique_listen j1 j2 r1' r2' hj12 hs10 hs20 hl1 hl2 hp
    reopen_saved_sync := fun j r' c hact hftw => by
      obtain ⟨hji, ha0⟩ := hactBack j r' c hact
      have hnid := hne_nmId j r' hji
      obtain ⟨h1, h2, h3, pre0, prev, hcs_prev, hrest⟩ := hrows.reopen_saved_sync j r' c ha0 hftw
      exact ⟨h1, h2, h3, pre0, prev, by rw [hcs'_ne _ hnid]; exact hcs_prev, hrest⟩ }
  have hrel' : TcpTopRel mem laws config key s' (l ++ es)
      (h ++ [.above (.call (.Abort nm, data, out)), .up (.answer (.Taken, out))]) := by
    refine
      { kept := hkept'
        clock_inv := hclk'
        host_queue := hq'
        witness := ⟨cs', hR2, hrows', ?_, ?_⟩
        no_wire_close := by
          rw [hhost_eq]
          apply hrel.no_wire_close.append
          apply NoWireClose.taggedList
          intro tag member _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          all_goals (intro equal; cases equal) }
    · exact {
        rto_floor := fun j r' c hact hne0 => hnb.rto_floor j r' c (hactBack j r' c hact).2 hne0
        persist_floor := fun j r' c hact hne0 => hnb.persist_floor j r' c (hactBack j r' c hact).2 hne0
        persist_at_una := fun j r' c hact =>
          (hnb.persist_at_una j r' c (hactBack j r' c hact).2).clock_mono hle
        time_wait_exact := fun j r' c hact htw => hnb.time_wait_exact j r' c (hactBack j r' c hact).2 htw
        time_wait_only := fun j r' hsl hntw => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact ⟨by rw [htim1]; simp [conn.Timers.NONE], hr1_reopen_tw⟩
          · exact hnb.time_wait_only j r' hsl0 hntw
        user_timeout_valid := fun j r' hsl hut_ne => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_ut] at hut_ne; exact absurd rfl hut_ne
          · exact hnb.user_timeout_valid j r' hsl0 hut_ne
        idle_positive_and_eligible := fun j r' hsl hne0 => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [htim1] at hne0; exact absurd (by simp [conn.Timers.NONE]) hne0
          · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
        idle_deadlines_exact := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact closed_idle_deadlines_exact hst1 htim1 hr1_ka hr1_ut hr1_idle
          · exact hnb.idle_deadlines_exact j r' hsl0
        rtt_min_floor := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_rtt]; exact hnb.rtt_min_floor nm.row r hslI
          · exact hnb.rtt_min_floor j r' hsl0
        timers_wake_eq := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [htim1]; exact timers_none_wake_eq
          · exact hnb.timers_wake_eq j r' hsl0 }
    · exact {
        owed_conn_replies := fun j r' c hact ho => hdue.owed_conn_replies j r' c (hactBack j r' c hact).2 ho
        active_open_syn_due := fun j r' c hact hst hni => hdue.active_open_syn_due j r' c (hactBack j r' c hact).2 hst hni
        fin_queued_ready := fun j r' c hact h1 h2 h3 =>
          hdue.fin_queued_ready j r' c (hactBack j r' c hact).2 h1 h2 h3
        ack_deadline_armed := fun j r' c idx rx hact hrx hna hno => by
          obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j r' c idx rx (hactBack j r' c hact).2 hrx hna hno
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with h | ⟨a, b0, hd⟩ | h
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨a, b0, hd.imp (ackDeferredBelow_mono (fun _ _ hx => List.mem_append_left _ hx)) (fun h0 => Nat.le_trans h0 hle)⟩)
          · exact Or.inr (Or.inr h)
        unacked_rto_armed := fun j r' c t0 hact heo => by
          obtain ⟨h1, hdisj⟩ := hdue.unacked_rto_armed j r' c t0 (hactBack j r' c hact).2 heo
          refine ⟨h1, ?_⟩
          rcases hdisj with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
        zwp_armed := fun j r' c b0 hact hpw hlen0 => by
          obtain ⟨h1, h2⟩ := hdue.zwp_armed j r' c b0 (hactBack j r' c hact).2 hpw hlen0
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases h1 h with h0 | h0 | h0
            · exact Or.inl h0
            · exact Or.inr (Or.inl h0)
            · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
          · rcases h2 h with h0 | h0 | h0
            · exact Or.inl h0
            · exact Or.inr (Or.inl h0)
            · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
        fin_queued_progress := fun j r' c hact hfq => by
          rcases hdue.fin_queued_progress j r' c (hactBack j r' c hact).2 hfq with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega)))
        unsent_progress := fun j r' c hact hft hne hbuf huna => by
          rcases hdue.unsent_progress j r' c (hactBack j r' c hact).2 hft hne hbuf huna with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
        pending_reset_tracked := fun j r' hsl hrst' => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_rst] at hrst'; exact absurd rfl hrst'
          · exact hdue.pending_reset_tracked j r' hsl0 hrst'
        pending_report_pullable := fun j r' c hact hnp => by
          obtain ⟨h1, h2⟩ := hdue.pending_report_pullable j r' c (hactBack j r' c hact).2 hnp
          exact ⟨h1, by rw [show s'.reports_owed = b from rfl, hb_eq]; exact h2⟩ }
  refine ⟨(.Taken, out), s', es, hcall, hrel', ?_, ?_⟩
  · intro e he t0 ht0
    simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> (cases ht0; rfl)
  · exact onTime_of_close_abort_step hc hreads hrows hclk' hq' hR2 hrows'
      (by change s.clock.val ≤ t; rw [ht_eq]; exact hle)
      (by change s'.clock.val ≤ t; rw [ht_eq])
      ⟨hslI, hne_cl, hlast, hm⟩ hcs_eq hcs'_nm hcs'_ne
      (fun n hn => by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
        rcases List.mem_append.mp hn with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names)
      rfl (fun j r' c hact => Or.inr ⟨(hactBack j r' c hact).1, hne_nmId j r' (hactBack j r' c hact).1, (hactBack j r' c hact).2⟩)
      (Or.inr ⟨[.closed t .abort], hinc2_proto,
        (fun e he rx h => by rw [List.mem_singleton] at he; subst he; cases h),
        (fun e he => by rw [List.mem_singleton] at he; subst he; rfl),
        List.cons_ne_nil _ _, hend2⟩)

/-- **Phase 3, Field 3 (`call_abort`)**: complete `HostQ.Abort` proof in every
state (stale, `Closed`, `Listen`, `SynSent`, `SynReceived`, `Established`,
`FinWait1`, `FinWait2`, `Closing`, `LastAck`, `TimeWait` active & expired),
over all valid configs, arenas, memory, and keys. -/
theorem call_abort
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8)
    (hrel : TcpTopRel mem laws config key s l h) :
    CallObl mem laws config key s l h now (.Abort nm, data, out) := by
  by_cases hlive : ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r) ∧
      r.generation = nm.generation ∧ r.state ≠ conn.State.Closed
  · obtain ⟨r, hrow, hgen, hne_cl⟩ := hlive
    -- Unpack `TcpTopRel`
    have hc := hrel.clock_inv
    have hq := hrel.host_queue
    obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
    have hslI : SlotSome mem s nm.row r := slot_of_row hrel hrow
    have hnm_eq : tcpNameId nm = slotRecordId nm.row r := by
      unfold slotRecordId; rw [hgen]
    set nmId := slotRecordId nm.row r
    -- Extract the active incarnation `inc` and `RowMatchesInc` for slot `nm.row`
    have hwfI := hrows.slot_wf nm.row r hslI
    have hinc_ex : ∃ inc, (cs nmId).getLast? = some inc ∧
        RowMatchesInc (bufLaw laws) (runsLaw laws) l nmId r inc := by
      cases hst : r.state with
      | Closed => exact absurd hst hne_cl
      | Listen =>
        obtain ⟨_, inc, hlast, hrmi, _⟩ := hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
        exact ⟨inc, hlast, hrmi⟩
      | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        have hft : HasFourTuple r.state := by simp [HasFourTuple, hst]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, inc, hlast, hrmi, _⟩ :=
          hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        exact ⟨inc, hlast, hrmi⟩
    obtain ⟨inc, hlast, hm⟩ := hinc_ex
    obtain ⟨pre, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
    have hinc_mem : inc ∈ cs nmId := List.mem_of_getLast? hlast
    -- Run `step_clock` + `host_abort`
    obtain ⟨now1, hsc, hnow1⟩ := step_clock_ex mem s now
    have hle : s.clock.val ≤ now1.val := by omega
    obtain ⟨ans, t_rows, b, hab_host, o, hrow', -, -, hmat⟩ :=
      TcpLayerTopCloseSpec.host_abort_spec mem laws.rows { s with clock := now1 } now1 nm
    have hcall := api_abort s now nm data out hsc hab_host
    rw [hrow] at hrow'
    obtain rfl : o = some r := Result.ok_injective hrow'.symm
    obtain ⟨htw_true, htw_false⟩ := hmat r rfl hgen
    -- Split on whether `time_wait_due` fires on an expired `TIME-WAIT` row!
    by_cases htw_due : TcpLayerTopCloseSpec.isTimeWaitDue r now1 = true
    · obtain ⟨hans_ref, hset_tw, hb_tw⟩ := htw_true htw_due
      subst hans_ref hb_tw
      obtain ⟨htw_st, htw_cond⟩ := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff r now1).mp htw_due
      exact call_abort_tw_expired now nm data out hrel r hrow hgen hnow1 hcall htw_st htw_cond hset_tw
    have htw_dec : TcpLayerTopCloseSpec.isTimeWaitDue r now1 = false := by
      cases h0 : TcpLayerTopCloseSpec.isTimeWaitDue r now1 <;> simp [h0] at htw_due ⊢
    obtain ⟨res, r1, hc_ab, hset, hb, hok_ans, -⟩ := htw_false htw_dec
    obtain ⟨X, hXdef⟩ : ∃ X : U64, X = if r.now.val < now1.val then now1 else r.now := ⟨_, rfl⟩
    rw [← hXdef] at hc_ab
    obtain ⟨res', r1', hc_ab', -, hne_ab⟩ :=
      TcpLayerTopCloseSpec.abort_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { r with now := X }
    rw [hc_ab] at hc_ab'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc_ab')
    obtain ⟨hres_ok, hr1_eq, hab_sends, hab_nosends⟩ := hne_ab hne_cl
    have hans_taken : ans = .Taken := hok_ans hres_ok
    subst hans_taken
    have hX := now_bump r now1
    rw [← hXdef] at hX
    have hXle : X.val ≤ now1.val := hX.2 (Nat.le_trans (hc.row_now_le _ r hslI) hle)
    have hrep_eq : r1.reports = r.reports := by rw [hr1_eq]
    have hb_eq : b = s.reports_owed := by
      rw [hb, hrep_eq]; exact reports_owed_keep hrel hrow
    set s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t_rows, reports_owed := b }
    set t : Nat := (tcpHostForm config.receive_bytes key).clock l now
    have ht_eq : t = now1.val := by
      show max now.val ((tcpHostForm config.receive_bytes key).latest l) = now1.val
      rw [← hc.clock_eq, hnow1]; omega
    have hlt : (tcpHostForm config.receive_bytes key).latest l ≤ t := Nat.le_max_right _ _
    have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := fun e he ta hta =>
      Nat.le_trans (hc.host_time_le e he ta hta) (by omega)
    have htr_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
      entries_time_le_of_host hreads hm.in_names hinc_mem hhost_le
    -- Extract `net` and `EndpointTraceUntimed` for `inc`
    obtain ⟨net, hnet, hev_inc, htr_inc⟩ := (hreads.1 nmId hm.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
    have hev_snoc : ∀ {c0 : Inc Msg} {e0 : Ev Msg},
        (∀ x ∈ c0.own, x.Ok net) → e0.Ok net →
        ∀ x ∈ (TcpLayerTopRecoverable.extendLast c0 e0).own, x.Ok net := by
      intro c0 e0 h0 he0 x hx
      simp only [TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h0 x hx
      · exact he0
    -- Common `SlotSome` facts for `s'`
    have hslotBack : ∀ j r', SlotSome mem s' j r' →
        (j = nm.row ∧ r' = r1) ∨ (j ≠ nm.row ∧ SlotSome mem s j r') := by
      rintro j r' ⟨n, hn, hj, hrj⟩
      rw [show s'.rows = t_rows from rfl, hset.2 j] at hrj
      by_cases hji : j = nm.row
      · simp only [hji, ↓reduceIte] at hrj
        exact Or.inl ⟨hji, Option.some.inj (Result.ok_injective hrj.symm)⟩
      · simp only [hji, ↓reduceIte] at hrj
        exact Or.inr ⟨hji, ⟨n, by rw [← hset.1]; exact hn, hj, hrj⟩⟩
    have hslotFwd_ne : ∀ j r0, j ≠ nm.row → SlotSome mem s j r0 → SlotSome mem s' j r0 := by
      rintro j r0 hne ⟨n, hn, hj, hrj⟩
      exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hj,
        by rw [show s'.rows = t_rows from rfl, hset.2 j]; simp only [hne, ↓reduceIte]; exact hrj⟩
    have hslotI' : SlotSome mem s' nm.row r1 := by
      obtain ⟨n, hn, hi, _⟩ := hslI
      exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hi,
        by rw [show s'.rows = t_rows from rfl, hset.2 nm.row]; simp⟩
    have hgen1 : r1.generation = r.generation := by rw [hr1_eq]
    have hst1 : r1.state = .Closed := by rw [hr1_eq]
    have htim1 : r1.timers = conn.Timers.NONE := by rw [hr1_eq]
    have hcm1 : r1.cold_mask = r.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW) := by rw [hr1_eq]
    have hlive_nr : r.reset = conn.Reset.None := hrows.live_no_reset nm.row r hslI hne_cl
    have hne_nmId : ∀ j (r0 : conn.Conn Bf Rn), j ≠ nm.row → slotRecordId j r0 ≠ nmId := by
      intro j r0 hji hid
      have hname := tcpNameId_inj hid
      exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row hname)
    -- Common `ColdMaskSound` and `SlotWf` on `r1` (independent of `r1.reset`!)
    have hcm_r1 : ColdMaskSound r1 := by
      have h0 := hrows.cold_mask_sound nm.row r hslI
      have hcd := coldMask_clear_deferred_iw r.cold_mask
      have htx_imp : coldTx r1 = true → coldTx r = true := by
        intro htx
        unfold coldTx at htx ⊢
        rw [hr1_eq] at htx
        simp only [Bool.false_and, Bool.or_false, Bool.or_eq_true] at htx ⊢
        rcases htx with ((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · simp at h
        · exact Or.inr h
      have hrx_imp : coldRx r1 = true → coldRx r = true := by
        intro hrx; unfold coldRx at hrx ⊢; rw [hr1_eq] at hrx
        simp only [TcpLayerTopCloseSpec.reopenStateNoneVal, Bool.or_false, Bool.or_eq_true] at hrx ⊢
        rcases hrx with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      exact ⟨(fun htx => by rw [hcm1]; exact hcd.2.1 (h0.1 (htx_imp htx))),
        (fun hrx => by rw [hcm1]; exact hcd.2.2 (h0.2 (hrx_imp hrx)))⟩
    have hwf_r1 : ∀ cs' l', SlotWf laws config cs' l' nm.row r1 := by
      intro cs' l'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hr1_eq]; exact ringWf_clear hwfI.1
      · rw [hr1_eq]; exact ringWf_clear hwfI.2.1
      · rw [hr1_eq]; exact hwfI.2.2.1
      · rw [hr1_eq]; exact hwfI.2.2.2.1
      · rw [hr1_eq]; exact hwfI.2.2.2.2.1
      · rw [hr1_eq]; exact hwfI.2.2.2.2.2.1
      · rw [hr1_eq]; exact hwfI.2.2.2.2.2.2.1
      · rw [hr1_eq]; exact runsInv_clear (runsLaw laws) r.recv.early _ _
      · rw [hr1_eq]; exact hwfI.2.2.2.2.2.2.2.2.1
      · rw [hr1_eq]; exact hwfI.2.2.2.2.2.2.2.2.2.1
      · rw [hr1_eq]; exact hwfI.2.2.2.2.2.2.2.2.2.2.1
      · rw [hr1_eq]; exact hwfI.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [hr1_eq]; exact hwfI.2.2.2.2.2.2.2.2.2.2.2.2.1
      · intro _
        refine ⟨?_, ?_, ?_⟩
        · have : r1.owes = TcpLayerTopCloseSpec.resetOwes r1.reset := by rw [hr1_eq]
          rw [this]; cases r1.reset <;> rfl
        · rw [htim1]; simp [conn.Timers.NONE]
        · rw [hcm1]; exact (coldMask_clear_deferred_iw r.cold_mask).1
      · intro h; rw [hst1] at h; cases h
      · intro h; rw [hst1] at h; cases h
    -- Split on `AbortSends r.state`!
    by_cases habS : TcpLayerTopCloseSpec.AbortSends r.state
    · -- **Case B: `AbortSends r.state`** (`SynReceived`, `Established`, `FinWait1`, `FinWait2`, `CloseWait`)
      obtain ⟨w, tv, hwv, htvv, hr1_rst⟩ := hab_sends habS
      set ts_p : Bool := match r.agreed.stamps with | .On => true | .Off => false
      set ts_v : U32 := match r.agreed.stamps with | .On => tv | .Off => 0#u32
      set ts_e : U32 := match r.agreed.stamps with | .On => r.ts_recent | .Off => 0#u32
      have hft := hasFourTuple_of_abortSends habS
      have hpair := hm.pair_eq hft
      have hnet_info := network_of_endsToPair hpair
      have hnet_eq : net = (match r.ends.network with
          | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
          | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv) := by
        rw [hnet_info.1] at hnet; exact Option.some.inj hnet.symm
      set tos' : U8 := r.tos &&& 252#u8
      -- Show `UInt32.ofNat w.val = (sndState inc.agreed inc.proto).nxt`!
      have hw_eq_nxt : UInt32.ofNat w.val = (sndState inc.agreed inc.proto).nxt := by
        by_cases hgt : r.send.iss.val < r.send.max.val
        · simp only [hgt, ↓reduceIte] at hwv
          have hsnd := hm.snd_sync hft hgt
          rw [hwv, hsnd.2.2.1]
          apply UInt32.eq_of_toBitVec_eq
          apply BitVec.eq_of_toNat_eq
          change (r.send.max.val % 4294967296) % 4294967296 = r.send.max.val % 4294967296
          exact Nat.mod_mod _ _
        · simp only [hgt, ↓reduceIte] at hwv
          have hwf4 := hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          have his_le : r.send.iss.val ≤ r.send.max.val := by
            have h1 := hwf4.2.1; have h2 := hwf4.2.2.1; have h3 := hwf4.2.2.2.1; omega
          have heq_im : r.send.max.val = r.send.iss.val := by omega
          have hnosyn := hm.unsent_syn_no_syns hft heq_im
          rw [hwv, sndState_init_of_ourSyns_nil inc.agreed inc.proto hnosyn]
          rfl
      -- Construct `tx` (with RFC 7323 Timestamps when negotiated) and `more` for `CallsEv.abortOwe`
      set tr1 := entries inc.log ++ [Entry.user t .abort]
      set ts_opt : Option (UInt32 × UInt32) :=
        match r.agreed.stamps with
        | .On => some (UInt32.ofNat tv.val, UInt32.ofNat r.ts_recent.val)
        | .Off => none
      set tx := abortRstTx net inc.pair.localSocket.port inc.pair.remoteSocket.port
        (sndState inc.agreed inc.proto).nxt t ts_opt
      set more := abortRstMore net tcpEndpointConfig tr1
      have hX_eq_t : X.val = t := by
        have h1 := hc.row_now_le _ r hslI
        rw [hXdef]; split_ifs <;> omega
      have hts_val : ∀ tv0 te0, ts_opt = some (tv0, te0) →
          tv0 = (tcpLocalConfigOf config.receive_bytes key).tsValue net
            inc.pair.localSocket.port inc.pair.remoteSocket.port t := by
        intro tv0 te0 hts_eq
        cases hstmp : r.agreed.stamps with
        | Off => simp [ts_opt, hstmp] at hts_eq
        | On =>
          simp only [ts_opt, hstmp, Option.some.injEq, Prod.mk.injEq] at hts_eq
          obtain ⟨rfl, -⟩ := hts_eq
          have hoff := hrows.ts_offset_sync nm.row r hslI hft
          dsimp only at hoff
          have hoff' : r.send_cold.ts_offset.val =
              tcpTsOffset key net inc.pair.localSocket.port inc.pair.remoteSocket.port % 4294967296 := by
            rw [← hnet_info.2.2.2.1, ← hnet_info.2.2.2.2.1] at hoff
            cases hnw : r.ends.network with
            | V4 l0 r0 => simp only [hnw] at hoff hnet_eq; rw [hnet_eq]; exact hoff
            | V6 l0 r0 => simp only [hnw] at hoff hnet_eq; rw [hnet_eq]; exact hoff
          apply UInt32.toNat_inj.mp
          rw [htvv, UInt32.toNat_add, LocalConfig.tsValue]
          simp only [tcpLocalConfigOf, id, Nat.zero_add, UInt32.toNat_ofNat', hX_eq_t, hoff']
          omega
      have hts_clk : ts_opt.isSome = true →
          TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0
            (bytesSent (proj tr1)) mslMs := by
        intro hsome
        cases hstmp : r.agreed.stamps with
        | Off => simp [ts_opt, hstmp] at hsome
        | On =>
          rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
          exact tsClockOk_of_ts_sync config.receive_bytes key inc.proto (hm.ts_sync hft hstmp).2.2.2.1
      have hpl_ts : ts_opt.isSome = true →
          32 ≤ pathLimit (tcpLocalConfigOf config.receive_bytes key) (proj tr1) := by
        intro _
        rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
        exact pathLimit_ge_32_of_kept config.receive_bytes key hrel.kept hreads hm.in_names hinc_mem
      set es : List (CallsEv Msg) := [.abortOwe t nmId inc.pair tx more]
      set e1 : Ev Msg := .entry (.user t .abort)
      set e2 : Ev Msg := .entry (.sent tx more)
      set e3 : Ev Msg := .entry (.wire (.closed t .abort))
      set x1 : Tagged Msg := { pair := some inc.pair, opens := none, ev := e1 }
      set x2 : Tagged Msg := { pair := some inc.pair, opens := none, ev := e2 }
      set x3 : Tagged Msg := { pair := some inc.pair, opens := none, ev := e3 }
      have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1, x2, x3].map (HostEv.conn nmId) := by
        rw [toHostLog_append]; rfl
      -- Step-by-step `EndpointTraceUntimed`, `NoPendingEndpointObligations`, and `HostReads`!
      have hlive_inc : connectionLive inc.agreed (entries inc.log) inc.start.isReopened = true :=
        (hm.live_sync hft).1
      -- Step 1: `.user t .abort`
      obtain ⟨htr1, hno1⟩ := endpoint_snoc_abort_user (tcpLocalConfigOf config.receive_bytes) key net 0
        tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened t
        htr_inc hm.no_pending_obl htr_le hlive_inc
      set inc1 := TcpLayerTopRecoverable.extendLast inc e1
      have hinc1_ent : entries inc1.log = tr1 := entries_extendLast_entry inc (.user t .abort)
      have hinc1_proto : inc1.proto = inc.proto := by
        show proj (entries inc1.log) = proj (entries inc.log)
        rw [hinc1_ent, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
      have hev1 : ∀ x ∈ inc1.own, x.Ok net := hev_snoc hev_inc trivial
      have hinc1_ok : inc1.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
        ⟨net, hnet, hev1, by rw [hinc1_ent]; exact htr1⟩
      have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc1]) :=
        incReopens_extendLast_closeAbort hreads hm.in_names hcs_eq hhost_le rfl
          (fun _ _ h => by dsimp [e1] at h; cases h)
          (fun _ h => by dsimp [e1] at h; cases h)
          (by rw [hinc1_proto]) hinc1_ok
      have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog l ++ [HostEv.conn nmId x1]) (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) :=
        TcpLayerTopRecoverable.hostReads_snoc hreads hm.in_names hcs_eq x1 hhost_le rfl
          (tagOk_some_nonopen inc.pair (.user t .abort) (fun _ _ _ h => by cases h) rfl)
          rfl rfl (fun _ _ => trivial)
          (fun h => by rw [show inc1.toConn.proto = inc.proto from hinc1_proto, hm.not_ended] at h; cases h)
          (stateOf_same_proto_tcbs pre inc e1 _ hinc1_proto hm.not_ended
            (fun _ _ _ _ h => by dsimp [e1] at h; cases h) (fun _ _ h => by dsimp [e1] at h; cases h))
          hinc1_ok hre1
      -- Step 2: `.sent tx more`
      have hends_inc := hostReads_entries_ends_match_pair hreads hm.in_names inc hinc_mem
      have hph_ne_start : phase inc.agreed inc.proto ≠ .start := by
        rw [hm.phase_eq]
        cases hst_r : r.state <;> simp [TcpLayerTopCloseSpec.AbortSends, rowPhase, hst_r] at habS ⊢
      have hports1 : ∀ pe ∈ (proj tr1).filterMap (fun ev => match ev with
            | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
            | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
            | _ => none),
          pe = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
        intro pe hpe
        rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)] at hpe
        exact hostReads_proto_ports_match_pair hreads hm.in_names inc hinc_mem hph_ne_start pe hpe
      have hlocal1 : (∀ y n, Entry.sent y n ∈ tr1 → n.localAddress = net.localAddress) ∧
          (∀ y n, Entry.received y n ∈ tr1 → n.localAddress = net.localAddress) := by
        have hnet_la : net.localAddress = inc.pair.localSocket.address := by
          rw [hnet_eq]; exact hnet_info.2.2.2.2.2
        refine ⟨fun y n hy => ?_, fun y n hy => ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | h0
          · rw [hnet_la]; exact ((hends_inc _ hy).1 y n rfl).2.2
          · cases h0
        · rw [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | h0
          · rw [hnet_la]; exact ((hends_inc _ hy).2 y n rfl).2.2
          · cases h0
      have hnl_tw := not_lastAck_of_abortSends hm habS
      have habMay := abortMayRst_of_abortSends hm habS
      have htx_def : tx = abortRstTx net inc.pair.localSocket.port inc.pair.remoteSocket.port
          (sndState inc.agreed (proj tr1)).nxt t ts_opt := by
        have hpr1 : proj tr1 = inc.proto := by
          show proj (entries inc.log ++ [Entry.user t .abort]) = proj (entries inc.log)
          rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
        rw [hpr1]
      obtain ⟨htr2, hno2⟩ := endpoint_snoc_abort_sent (tcpLocalConfigOf config.receive_bytes) key net 0
        tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
        inc.pair.localSocket.port inc.pair.remoteSocket.port t ts_opt
        htr1 hno1
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]; exact hm.not_ended)
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]; exact hm.not_awaiting_rst)
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]; exact hm.not_pending_abort)
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]; exact habMay)
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
            exact fun h => by rw [show proj (entries inc.log) = inc.proto from rfl, hnl_tw.1] at h; cases h.1)
        (by rw [TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
            exact fun h => by rw [show proj (entries inc.log) = inc.proto from rfl, hnl_tw.2] at h; cases h.1)
        hports1 hlocal1 hts_val hts_clk hpl_ts
      rw [← htx_def] at htr2 hno2
      have htxf := abortRstTx_fields net inc.pair.localSocket.port inc.pair.remoteSocket.port
        (sndState inc.agreed inc.proto).nxt t ts_opt
      have hrst_tx : tx.seg.header.flags.rst = true := by rw [htxf.2.2.2.2.1]; decide
      have hsyn_tx : tx.seg.header.flags.syn = false := by rw [htxf.2.2.2.2.1]; decide
      set inc2 := TcpLayerTopRecoverable.extendLast inc1 e2
      have hinc2_ent : entries inc2.log = tr1 ++ [.sent tx more] := by
        rw [entries_extendLast_entry inc1 (.sent tx more), hinc1_ent]
      have hinc2_proto : inc2.proto = inc.proto ++ [.sent tx] := by
        show proj (entries inc2.log) = proj (entries inc.log) ++ [.sent tx]
        rw [hinc2_ent, proj_snoc_sent, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
      have hev2 : ∀ x ∈ inc2.own, x.Ok net := hev_snoc hev1 trivial
      have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
        ⟨net, hnet, hev2, by rw [hinc2_ent]; exact htr2⟩
      have hhost_le1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nmId x1], ∀ ta, e.time = some ta → ta ≤ t := by
        intro e he ta hta; rw [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hhost_le e he ta hta
        · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
      have hnm1 : nmId ∈ names (toHostLog l ++ [HostEv.conn nmId x1]) := by
        rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names
      have hcs1_eq : TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1 nmId = pre ++ [inc1] := by
        simp [TcpLayerTopRecoverable.csSnoc, inc1]
      have hiss2 : (sndState inc1.agreed inc2.proto).iss = (sndState inc1.agreed inc1.proto).iss := by
        rw [hinc2_proto, hinc1_proto]
        unfold sndState; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [sndStep, hrst_tx]
      have hre2 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc2]) :=
        incReopens_extendLast_closeAbort hR1 hnm1 hcs1_eq hhost_le1 (by simp [e2, Ev.time, Entry.time, tx, abortRstTx])
          (fun _ _ h => by dsimp [e2] at h; cases h)
          (fun _ h => by dsimp [e2] at h; cases h)
          hiss2 hinc2_ok
      have htx_ends : ∀ lp rp la, e2.ends = some (lp, rp, la) →
          lp = inc.pair.localSocket.port ∧ rp = inc.pair.remoteSocket.port ∧ la = inc.pair.localSocket.address := by
        intro lp rp la he
        simp only [e2, Ev.ends, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨htxf.1, htxf.2.1, by simp [more, abortRstMore, hnet_eq]; exact hnet_info.2.2.2.2.2⟩
      have hne2 : ended inc2.proto = false := by
        rw [hinc2_proto]; unfold ended
        rw [withPrefix_snoc, List.any_append, List.any_cons, List.any_nil]
        have h1 : (withPrefix inc.proto).any _ = false := hm.not_ended
        simp [h1, hm.not_awaiting_rst]
      have hR2 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          ((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2])
          (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2) :=
        TcpLayerTopRecoverable.hostReads_snoc hR1 hnm1 hcs1_eq x2 hhost_le1
          (by simp [x2, e2, Ev.time, Entry.time, tx, abortRstTx])
          (tagOk_some_nonopen inc.pair (.sent tx more) htx_ends rfl)
          rfl rfl (fun _ _ => trivial)
          (fun h => by rw [show inc2.toConn.proto = inc2.proto from rfl, hne2] at h; cases h)
          (stateOf_snoc_abortRst_tcbs pre inc1 tx more _ hsyn_tx hrst_tx
            (by rw [hinc1_proto]; exact hm.not_ended) (by rw [hinc1_proto]; exact hm.not_awaiting_rst))
          hinc2_ok hre2
      -- Step 3: `.wire (.closed t .abort)`
      have htr2_le : ∀ x ∈ tr1 ++ [Entry.sent tx more], x.time ≤ t := by
        intro x hx; rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact htr_le x hx
          · exact Nat.le_refl _
        · simp [Entry.time, tx, abortRstTx]
      have hnpab2 : pendingAbort inc.agreed (proj (tr1 ++ [Entry.sent tx more])) = true := by
        rw [proj_snoc_sent, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
        exact abortRstTx_pendingAbort inc.agreed inc.proto net inc.pair.localSocket.port
          inc.pair.remoteSocket.port (sndState inc.agreed inc.proto).nxt t ts_opt hm.no_owed_rst
      have hnrst2 : awaitingRstClose (proj (tr1 ++ [Entry.sent tx more])) = false := by
        rw [proj_snoc_sent, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
        unfold awaitingRstClose lastRxTx
        rw [List.filter_append]
        simp [List.getLast?_append_of_ne_nil]
      have hne_tr2 : ended (proj (tr1 ++ [Entry.sent tx more])) = false := by
        rw [← hinc2_ent]; exact hne2
      have hof_tx : ourFinSeq (inc.proto ++ [.sent tx]) = ourFinSeq inc.proto := by
        unfold ourFinSeq
        have htxs : txs (inc.proto ++ [.sent tx]) = txs inc.proto ++ [tx] := by
          simp [txs, List.filterMap_append, Event.tx?]
        rw [htxs, List.find?_append]
        cases h0 : (txs inc.proto).find? _ with
        | some _ => rfl
        | none =>
          have hnf : (tx.seg.header.flags.fin && !tx.seg.header.flags.rst) = false := by
            rw [htxf.2.2.2.2.1]; decide
          simp [hnf]
      have hac_tx : activeClose inc.agreed (inc.proto ++ [.sent tx]) = activeClose inc.agreed inc.proto := by
        unfold activeClose
        rw [withPrefix_snoc, List.find?_append]
        cases h0 : (withPrefix inc.proto).find? _ with
        | some _ => rfl
        | none =>
          have hnf : (tx.seg.header.flags.fin && !tx.seg.header.flags.rst) = false := by
            rw [htxf.2.2.2.2.1]; decide
          simp [hnf]
      have hnl2 : lastAck inc.agreed (proj (tr1 ++ [Entry.sent tx more])) = false := by
        rw [proj_snoc_sent, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
        rw [show proj (entries inc.log) = inc.proto from rfl]
        unfold lastAck at hnl_tw ⊢
        have hpfin : peerFinSeq inc.agreed (inc.proto ++ [.sent tx]) = peerFinSeq inc.agreed inc.proto := by
          unfold peerFinSeq receiveState
          rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          cases List.foldl (receiveStep inc.agreed) none (withPrefix inc.proto) <;> rfl
        rw [hac_tx, hof_tx, hpfin]
        exact hnl_tw.1
      have htw2 : timeWait inc.agreed (proj (tr1 ++ [Entry.sent tx more])) = false := by
        rw [proj_snoc_sent, TcpLayerTopCloseUserRfc.proj_snoc_user (hnc := by decide)]
        rw [show proj (entries inc.log) = inc.proto from rfl]
        have hsnd : sndState inc.agreed (inc.proto ++ [.sent tx]) = sndState inc.agreed inc.proto := by
          unfold sndState; rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp [sndStep, hrst_tx]
        have hpfin : peerFinSeq inc.agreed (inc.proto ++ [.sent tx]) = peerFinSeq inc.agreed inc.proto := by
          unfold peerFinSeq receiveState
          rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
          cases List.foldl (receiveStep inc.agreed) none (withPrefix inc.proto) <;> rfl
        unfold timeWait ourFinAcked at hnl_tw ⊢
        rw [hac_tx, hof_tx, hpfin, hsnd]
        exact hnl_tw.2
      have hvalid3 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
          (proj (tr1 ++ [Entry.sent tx more]) ++ [.closed t .abort]) := by
        apply validTraceUntimed_snoc_closed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
          (proj (tr1 ++ [Entry.sent tx more])) t .abort
          htr2.2.2.2.2.1
          (fun e he => by
            obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp he
            have := htr2_le en hen
            cases en with
            | user _ uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; simpa [Entry.time, Event.time] using this
            | sent _ _ | received _ _ | wire _ => simp [Entry.event?] at hpr; subst hpr; simpa [Entry.time, Event.time] using this
            | _ => simp [Entry.event?] at hpr)
          hne_tr2 hnrst2 (fun _ => rfl)
          (fun hl _ => by rw [hnl2] at hl; cases hl)
          (fun htw _ => by rw [htw2] at htw; cases htw)
          (fun _ => hnpab2)
      obtain ⟨htr3, hno3⟩ := endpoint_snoc_closed_after_abort (tcpLocalConfigOf config.receive_bytes) key net 0
        tcpEndpointConfig inc.agreed (tr1 ++ [Entry.sent tx more]) inc.start.isReopened t
        (entries inc.log).length htr2 hno2 htr2_le hvalid3
        (by simp [tr1]) (by rw [List.getElem?_append_left (by simp [tr1])]; simp [tr1])
        (fun i ti ie hi hat => by
          have hilt : i < (tr1 ++ [Entry.sent tx more]).length := (List.getElem?_eq_some_iff.mp hat).1
          simp only [tr1, List.length_append, List.length_singleton] at hi hilt
          have heq : i = (entries inc.log).length + 1 := by omega
          subst heq; simp [tr1] at hat)
      set inc3 := TcpLayerTopRecoverable.extendLast inc2 e3
      have hinc3_ent : entries inc3.log = (tr1 ++ [.sent tx more]) ++ [.wire (.closed t .abort)] := by
        rw [entries_extendLast_entry inc2 (.wire (.closed t .abort)), hinc2_ent]
      have hinc3_proto : inc3.proto = inc2.proto ++ [.closed t .abort] := by
        show proj (entries inc3.log) = _
        rw [hinc3_ent, proj_snoc_closed, ← hinc2_ent]; rfl
      have hev3 : ∀ x ∈ inc3.own, x.Ok net := hev_snoc hev2 trivial
      have hinc3_ok : inc3.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
        ⟨net, hnet, hev3, by rw [hinc3_ent]; exact htr3⟩
      have hhost_le2 : ∀ e ∈ (toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2],
          ∀ ta, e.time = some ta → ta ≤ t := by
        intro e he ta hta; rw [List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hhost_le1 e he ta hta
        · simp [x2, e2, HostEv.time, Ev.time, Entry.time, tx, abortRstTx] at hta; omega
      have hnm2 : nmId ∈ names ((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2]) := by
        rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hnm1
      have hcs2_eq : TcpLayerTopRecoverable.csSnoc
          (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2 nmId = pre ++ [inc2] := by
        simp [TcpLayerTopRecoverable.csSnoc, inc2]
      have hiss3 : (sndState inc2.agreed inc3.proto).iss = (sndState inc2.agreed inc2.proto).iss := by
        rw [hinc3_proto, sndState_snoc_closed]
      have hre3 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc3]) :=
        incReopens_extendLast_closeAbort hR2 hnm2 hcs2_eq hhost_le2 rfl
          (fun _ _ h => by dsimp [e3] at h; cases h)
          (fun _ h => by dsimp [e3] at h; cases h)
          hiss3 hinc3_ok
      have hend3 : ended inc3.proto = true := by rw [hinc3_proto]; exact ended_snoc_closed _ t .abort
      set cs' := TcpLayerTopRecoverable.csSnoc
        (TcpLayerTopRecoverable.csSnoc (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2)
        nmId pre inc2 e3
      have hR3_raw := TcpLayerTopRecoverable.hostReads_snoc hR2 hnm2 hcs2_eq x3 hhost_le2 rfl
        (tagOk_some_nonopen inc.pair (.wire (.closed t .abort)) (fun _ _ _ h => by cases h) rfl)
        rfl rfl (fun _ _ => trivial)
        (fun _ => nextStart_of_closed inc2 t .abort (by decide))
        (fun p hp => by rw [stateOf_end_tcbs_empty pre inc2 e3 _ hend3] at hp; cases hp)
        hinc3_ok hre3
      have hR3 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' := by
        rwa [hhost_eq, show toHostLog l ++ [x1, x2, x3].map (HostEv.conn nmId) =
          ((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2]) ++ [HostEv.conn nmId x3] by simp]
      -- `owedState` and `pendingReports`
      obtain ⟨ost, host, hlen, hk1, hnd_ab, hab1, hab2⟩ := hq.owed_match
      obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hq.pending_reports_match
      have host' : owedState (l ++ es) = some { ost with
          aborts := ost.aborts ++ [(nmId, .conn inc.pair.localSocket.address inc.pair.remoteSocket.address tx more)] } := by
        unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
      have hprs' : pendingReports (l ++ es) = some prs := by
        unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]; rfl
      have hnd_es : NonDecreasing (l ++ es) := by
        have := nonDecreasing_insert (l := l) (m := []) (e := .abortOwe t nmId inc.pair tx more) (t := t)
          (by simpa using hc.non_decreasing) rfl
          (fun x hx tx' htx' => Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt)
          (fun _ h => by cases h)
        simpa [es] using this
      -- `Kept`
      have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ es)
          (h ++ [.above (.call (.Abort nm, data, out)), .up (.answer (.Taken, out))]) := by
        obtain ⟨_, hbe, hab_k, hu, hd⟩ := hrel.kept
        refine ⟨⟨⟨cs', hR3⟩, ⟨_, host'⟩, ⟨_, hprs'⟩, hnd_es⟩, ?_, ?_, ?_, ?_⟩
        · rw [List.flatMap_append, hbe, tookBelow_append]; simp [tookBelow, es, CallsEv.below]; rfl
        · rw [List.flatMap_append, hab_k, tookAbove_append]
          simp [tookAbove, es, CallsEv.above, tcpReading, hnm_eq]; rfl
        · have hups : ups (h ++ [.above (.call (.Abort nm, data, out)), .up (.answer (.Taken, out))]) =
              ups h ++ [.answer (.Taken, out)] := by simp only [ups, List.filterMap_append]; rfl
          have hmade : (tcpHostForm config.receive_bytes key).madeUp (l ++ es) =
              (tcpHostForm config.receive_bytes key).madeUp l ++ [.user nmId .taken] := by
            unfold Machines.Rfc.madeUp; rw [List.flatMap_append]; rfl
          rw [hups, hmade]
          exact forall₂_append hu (.cons ⟨nmId, rfl⟩ .nil)
        · have hdowns : downs (h ++ [.above (.call (.Abort nm, data, out)), .up (.answer (.Taken, out))]) = downs h := by
            simp only [downs, List.filterMap_append]; simp [Ev.asDown]
          have hmade : (tcpHostForm config.receive_bytes key).madeDown (l ++ es) =
              (tcpHostForm config.receive_bytes key).madeDown l := by
            unfold Machines.Rfc.madeDown; rw [List.flatMap_append]; simp [es, tcpHostForm, HostCalls.form, CallsEv.down]
          rw [hdowns, hmade]; exact hd
      -- `OwedItemMatches` for the newly owed abort `<RST>`
      have howed_item : OwedItemMatches (abortResetOwed r.ends w tos' r.hop_limit ts_p ts_v ts_e)
          (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address tx more) := by
        unfold OwedItemMatches abortResetOwed
        dsimp only
        refine ⟨hnet_info.2.1, hnet_info.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hds := hm.settings_sync.2.2.2.2.2.2.2.2.1
          have hds1 : diffservNow tcpEndpointConfig tr1 = diffservNow tcpEndpointConfig (entries inc.log) := by
            unfold diffservNow lastCall; rw [List.reverse_append, List.filterMap_append]; simp
          change tos'.val / 4 = diffservNow tcpEndpointConfig tr1
          rw [hds1, hds]; exact tos_mask_div4 r.tos
        · intro v hv
          have httl := hm.settings_sync.2.2.2.2.2.2.2.2.2.1
          have httl1 : ttlNow tcpEndpointConfig tr1 = ttlNow tcpEndpointConfig (entries inc.log) := by
            unfold ttlNow lastCall; rw [List.reverse_append, List.filterMap_append]; simp
          change v.val = ttlNow tcpEndpointConfig tr1
          rw [httl1, httl, hv]
        · rw [htxf.1, hnet_info.2.2.2.1]
        · rw [htxf.2.1, hnet_info.2.2.2.2.1]
        · rw [htxf.2.2.1, hw_eq_nxt]
        · rw [htxf.2.2.2.1]; rfl
        · rw [htxf.2.2.2.2.1]; have : arrive.RST = 4#u8 := by unfold arrive.RST; rfl
          rw [this]; rfl
        · exact htxf.2.2.2.2.2.1
        · exact htxf.2.2.2.2.2.2.1
        · exact htxf.2.2.2.2.2.2.2.2
        · rw [htxf.2.2.2.2.2.2.2.1]
          cases hstmp : r.agreed.stamps <;> simp [ts_opt, ts_p, ts_v, ts_e, hstmp]
        · change WireRoundTrip.encode net tx.seg = _
          rw [hnet_eq]; rfl
        · rfl
        · change false = ((tos'.val % 4 == 2) || (tos'.val % 4 == 1))
          have h0 : tos'.val % 4 = 0 := by
            let a : BitVec 8 := r.tos.bv
            let b : BitVec 8 := (252#u8).bv
            let c : BitVec 8 := (3#u8).bv
            have h1 : (a &&& b) &&& c = 0#8 := by
              rw [BitVec.and_assoc]
              have : b &&& c = 0#8 := by decide
              rw [this, BitVec.and_zero]
            have h2 : ((a &&& b) &&& c).toNat = 0 := by rw [h1]; rfl
            rw [BitVec.toNat_and] at h2
            have hc3 : c.toNat = 3 := by decide
            rw [hc3] at h2
            have h3 : (a &&& b).toNat &&& 3 = (a &&& b).toNat % 4 := by
              simpa using (Nat.and_two_pow_sub_one_eq_mod (a &&& b).toNat 2)
            change (a &&& b).toNat % 4 = 0
            rw [← h3]; exact h2
          rw [h0]; rfl
        · have h1 := abortRstTx_encodes net inc.pair.localSocket.port inc.pair.remoteSocket.port
            (sndState inc.agreed inc.proto).nxt t ts_opt
          change Encodes net tx.seg tx.bytes at h1
          rwa [hnet_eq] at h1
      -- `nmId ∉ ost.aborts.map Prod.fst` (via `live_no_reset`!)
      have hnot_in_ab : nmId ∉ ost.aborts.map Prod.fst := by
        intro hmem
        obtain ⟨⟨n0, en0⟩, hmem0, hn0⟩ := List.mem_map.mp hmem
        dsimp only at hn0; subst hn0
        obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, -⟩ := hab1 nmId en0 hmem0
        by_cases hji : j = nm.row
        · subst hji
          obtain ⟨_, _, _, h1⟩ := hslj
          obtain ⟨_, _, _, h2⟩ := hslI
          rw [h1] at h2
          obtain rfl := Option.some.inj (Result.ok_injective h2)
          rw [hlive_nr] at hrstj; cases hrstj
        · exact hne_nmId j rj hji hidj
      -- Assemble `TcpTopRel s' (l ++ es) ...`
      have hlat' : (tcpHostForm config.receive_bytes key).latest (l ++ es) = t := by
        rw [TcpLayerTopCloseLog.latest_append, latest_single]
        change max ((tcpHostForm config.receive_bytes key).latest l) t = t
        exact Nat.max_eq_right hlt
      have hhost_le' : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ now1.val := by
        rw [← ht_eq, hhost_eq]
        intro e he ta hta
        rw [List.mem_append] at he
        rcases he with he | he
        · exact hhost_le e he ta hta
        · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · simp [x1, e1, HostEv.time, Ev.time, Entry.time] at hta; omega
          · simp [x2, e2, HostEv.time, Ev.time, Entry.time, tx, abortRstTx] at hta; omega
          · simp [x3, e3, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
      have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
        simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
      have hcs'_nm : cs' nmId = pre ++ [inc3] := by
        simp [cs', TcpLayerTopRecoverable.csSnoc, inc3]
      have hall_syns' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
          TcpProtoSpec.crossingSyns c.proto = false →
          (∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
            s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
          (∀ s1 ∈ TcpProtoSpec.peerSyns c.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns c.proto,
            s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
        intro n hn c hc' hnc
        have hn0 : n ∈ names (toHostLog l) := by
          rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
          rcases List.mem_append.mp hn with h0 | h0
          · exact h0
          · simp [names] at h0; rw [h0]; exact hm.in_names
        by_cases hnn : n = nmId
        · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
          rcases hc' with hpre | rfl
          · exact hrows.all_syns_ws nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
          · have hos : ourSyns inc3.proto = ourSyns inc.proto := by
              rw [hinc3_proto, hinc2_proto, ourSyns_snoc_closed]
              unfold ourSyns
              rw [show txs (inc.proto ++ [.sent tx]) = txs inc.proto ++ [tx] by simp [txs, List.filterMap_append, Event.tx?]]
              have his : tx.seg.isSyn = false := by unfold Segment.isSyn; exact hsyn_tx
              simp [List.filter_append, List.map_append, his]
            have hps : peerSyns inc3.proto = peerSyns inc.proto := by
              rw [hinc3_proto, hinc2_proto, peerSyns_snoc_nonrx _ _ (fun _ h => by cases h),
                peerSyns_snoc_nonrx _ _ (fun _ h => by cases h)]
            have hrxs3 : rxs inc3.proto = rxs inc.proto := by
              rw [hinc3_proto, hinc2_proto]
              simp [rxs, List.filterMap_append, Event.rx?]
            have hcr : crossingSyns inc3.proto = crossingSyns inc.proto := by
              unfold crossingSyns; rw [hos, hrxs3]
            rw [hcr] at hnc; rw [hos, hps]
            exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
        · rw [hcs'_ne n hnn] at hc'
          exact hrows.all_syns_ws n hn0 c hc' hnc
      have hactBack : ∀ j r' c, ActiveRowInc mem laws s' cs' (l ++ es) j r' c →
          j ≠ nm.row ∧ ActiveRowInc mem laws s cs l j r' c := by
        rintro j r' c ⟨hsl', hst', hlast', hrmi'⟩
        rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
        · exact absurd hst1 hst'
        · have hnid := hne_nmId j r' hji
          rw [hcs'_ne _ hnid] at hlast'
          exact ⟨hji, hsl0, hst', hlast', rmi_other_slot_back hnid hhost_eq hrmi'⟩
      have hreop' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
          ∀ y m, c.carried = [.entry (.received y m)] →
            y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
        intro n hn c hc' y m hcar
        have hn0 : n ∈ names (toHostLog l) := by
          rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
          rcases List.mem_append.mp hn with h0 | h0
          · exact h0
          · simp [names] at h0; rw [h0]; exact hm.in_names
        by_cases hnn : n = nmId
        · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
          rcases hc' with hpre | rfl
          · exact hrows.reopen_no_syn_data nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y m hcar
          · exact hrows.reopen_no_syn_data nmId hm.in_names inc hinc_mem y m hcar
        · rw [hcs'_ne n hnn] at hc'
          exact hrows.reopen_no_syn_data n hn0 c hc' y m hcar
      have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) := {
        key_eq := hc.key_eq
        non_decreasing := hnd_es
        clock_eq := by rw [hlat', ht_eq]
        host_time_le := hhost_le'
        owed_cap_pos := hc.owed_cap_pos
        owed_cap_ok := hc.owed_cap_ok
        owed_len_le := hc.owed_len_le
        owed_start_lt := hc.owed_start_lt
        turn_bound := fun n hn => hc.turn_bound n (by rw [show s'.rows = t_rows from rfl, hset.1] at hn; exact hn)
        deferred_clock := fun hm0 => Nat.le_trans (hc.deferred_clock hm0) hle
        row_now_le := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq]; exact hXle
          · exact Nat.le_trans (hc.row_now_le j r' hsl0) hle }
      have hq' : HostQueueInv mem laws s' (l ++ es) := by
        refine {
          owed_match := ⟨_, host', hlen, hk1, ?_, ?_, ?_⟩
          deferred_rows_sync := fun ⟨j, r', hsl, hst, hcm⟩ => by
            rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
            · exact absurd hst1 hst
            · exact hq.deferred_rows_sync ⟨j, r', hsl0, hst, hcm⟩
          deferred_row_logged := fun j r' hsl hst hcm => by
            rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
            · exact absurd hst1 hst
            · exact List.mem_append_left _ (hq.deferred_row_logged j r' hsl0 hst hcm)
          deferred_owed_imp := hq.deferred_owed_imp
          deferred_mask_bits := hq.deferred_mask_bits
          deferred_at_far := hq.deferred_at_far
          reports_owed_sound := fun hro j r' hsl => by
            rw [show s'.reports_owed = b from rfl, hb_eq] at hro
            rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
            · rw [hrep_eq]; exact hq.reports_owed_sound hro nm.row r hslI
            · exact hq.reports_owed_sound hro j r' hsl0
          advice_owed_sound := fun hao j r' hsl => by
            rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
            · rw [hr1_eq]; exact hq.advice_owed_sound hao nm.row r hslI
            · exact hq.advice_owed_sound hao j r' hsl0
          pending_reports_match := ⟨prs, hprs', hpnd, ?_, ?_⟩ }
        · rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hnd_ab, List.nodup_singleton _, fun a ha b0 hb0 h => ?_⟩
          rw [List.mem_singleton] at hb0; subst hb0; subst h; exact hnot_in_ab ha
        · intro n0 en0 hmem
          rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with h0 | h0
          · obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, hm0⟩ := hab1 n0 en0 h0
            have hji : j ≠ nm.row := by
              rintro rfl
              obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
              rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
              rw [hlive_nr] at hrstj; cases hrstj
            exact ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslotFwd_ne j rj hji hslj, hidj, hrstj, hm0⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
            exact ⟨nm.row, r1, r.ends, w, tos', r.hop_limit, ts_p, ts_v, ts_e, hslotI',
              by show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1], hr1_rst, howed_item⟩
        · intro j r' ends seqNo tos0 hop0 tsp tsv tse hsl hrst'
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
          · rw [hr1_rst] at hrst'; cases hrst'
            have hrid1 : slotRecordId nm.row r' = nmId := by
              show slotRecordId nm.row r' = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1]
            rw [hrid1]
            exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), howed_item⟩
          · obtain ⟨en0, hmem0, hm0⟩ := hab2 j r' ends seqNo tos0 hop0 tsp tsv tse hsl0 hrst'
            exact ⟨en0, List.mem_append_left _ hmem0, hm0⟩
        · intro j r' hsl
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · simp only [rowPendingReports, hrep_eq]; exact hp1 nm.row r hslI
          · exact hp1 j r' hsl0
        · intro n0 rr
          rw [hp2]
          constructor
          · rintro ⟨j, rj, hslj, hidj, hin⟩
            by_cases hji : j = nm.row
            · subst hji
              obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
              rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
              exact ⟨nm.row, r1, hslotI', by unfold slotRecordId; rw [hgen1]; exact hidj,
                by simp only [rowPendingReports, hrep_eq]; exact hin⟩
            · exact ⟨j, rj, hslotFwd_ne j rj hji hslj, hidj, hin⟩
          · rintro ⟨j, r', hsl', hid', hin⟩
            rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
            · exact ⟨nm.row, r, hslI, by unfold slotRecordId at hid' ⊢; rw [← hgen1]; exact hid',
                by simp only [rowPendingReports, hrep_eq] at hin; exact hin⟩
            · exact ⟨j, r', hsl0, hid', hin⟩
      have hls' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
          nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [] := by
        intro n hn c hc' hns
        have hn0 : n ∈ names (toHostLog l) := by
          rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
          rcases List.mem_append.mp hn with h0 | h0
          · exact h0
          · simp [names] at h0; rw [h0]; exact hm.in_names
        by_cases hnn : n = nmId
        · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
          rcases hc' with hpre | rfl
          · exact hrows.listen_start_clean nmId hm.in_names c
              (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hns
          · exfalso
            have hfr : nextStart inc3.toConn = .fresh := by
              have hp : inc3.toConn.proto = inc2.proto ++ [.closed t .abort] := hinc3_proto
              unfold nextStart
              rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
              rfl
            rw [hfr] at hns; cases hns
        · rw [hcs'_ne n hnn] at hc'; exact hrows.listen_start_clean n hn0 c hc' hns
      have hrows' : RowsInv mem laws config key s' cs' (l ++ es) := {
        count_ok := by obtain ⟨n, hn, hle0⟩ := hrows.count_ok; exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset.1]; exact hn, hle0⟩
        gen_mono := fun j r' g hsl hnm_in => by
          have hnm0 : tcpNameId { row := j, generation := g } ∈ names (toHostLog l) := by
            rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hnm_in
            rcases List.mem_append.mp hnm_in with h0 | h0
            · exact h0
            · simp [names] at h0; rw [h0]; exact hm.in_names
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hgen1]; exact hrows.gen_mono nm.row r g hslI hnm0
          · exact hrows.gen_mono j r' g hsl0 hnm0
        cold_mask_sound := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact hcm_r1
          · exact hrows.cold_mask_sound j r' hsl0
        live_no_reset := fun j r' hsl hst => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact absurd hst1 hst
          · exact hrows.live_no_reset j r' hsl0 hst
        live_no_close_report := fun j r' hsl hst => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact absurd hst1 hst
          · exact hrows.live_no_close_report j r' hsl0 hst
        est_fin_none := fun j r' hsl established => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hst1] at established; cases established
          · exact hrows.est_fin_none j r' hsl0 established
        echo_negotiated := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq]
            exact ⟨(hrows.echo_negotiated nm.row r hslI).1, SavedEcho.inactive rfl⟩
          · exact hrows.echo_negotiated j r' hsl0
        rx_shift_eq := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq]; exact hrows.rx_shift_eq nm.row r hslI
          · exact hrows.rx_shift_eq j r' hsl0
        retrans_limits_wf := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq]; exact hrows.retrans_limits_wf nm.row r hslI
          · exact hrows.retrans_limits_wf j r' hsl0
        syn_una_iss_sync := fun j r' hsl hft' => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hst1] at hft'; exact False.elim hft'
          · exact hrows.syn_una_iss_sync j r' hsl0 hft'
        ts_offset_sync := fun j r' hsl hft' => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hst1] at hft'; exact False.elim hft'
          · exact hrows.ts_offset_sync j r' hsl0 hft'
        receive_shift_sync := fun j r' hsl hft' => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hst1] at hft'; exact False.elim hft'
          · exact hrows.receive_shift_sync j r' hsl0 hft'
        pre_sync_clean := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · refine ⟨fun _ => ?_, (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
            rw [hr1_eq]
            cases hst_r : r.state with
            | Closed => exact absurd hst_r hne_cl
            | Listen => exact ((hrows.pre_sync_clean nm.row r hslI).2.1 hst_r).2.2.2
            | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
              exact (hwfI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by simp [HasFourTuple, hst_r])).2.2.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hrows.pre_sync_clean j r' hsl0
        send_max_le_buf := fun j r' hsl hft => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hst1] at hft; exact False.elim hft
          · exact hrows.send_max_le_buf j r' hsl0 hft
        reopen_no_syn_data := hreop'
        all_syns_ws := hall_syns'
        listen_start_clean := hls'
        slot_wf := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
          · exact hwf_r1 cs' (l ++ es)
          · exact slotWf_other_slot hji (fun _ _ => hne_nmId j r' hji) hcs'_ne hhost_eq
              (hne_nmId j r' hji) (hrows.slot_wf j r' hsl0)
        closed_inc_ended := fun n hn c hc' hnot => by
          have hn0 : n ∈ names (toHostLog l) := by
            rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
            rcases List.mem_append.mp hn with h0 | h0
            · exact h0
            · simp [names] at h0; rw [h0]; exact hm.in_names
          by_cases hself : n = nmId ∧ c = inc3
          · obtain ⟨rfl, rfl⟩ := hself
            refine ⟨hend3, ⟨net, hnet, by rw [hinc3_ent]; exact htr3,
              by rw [hinc3_proto]; exact owedReplies_snoc_closed _ _ t .abort,
              by rw [hinc3_proto]; exact pendingAbort_snoc_closed _ _ t .abort,
              fun _ => hend3,
              by rw [hinc3_ent]; exact hno3,
              fun _ => Or.inr hend3, fun _ => hend3,
              fun _ _ _ _ _ => Or.inr (Or.inr hend3),
              fun _ _ _ _ _ _ _ => Or.inr hend3⟩, fun hrec' =>
              closed_inc_ack_of_recoverable hR3 (fun y m d hd => hreop' nmId hn d hd y m) (hls' nmId hn)
                (hall_syns' nmId hn inc3 hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend3⟩
          · have hc0 : c ∈ cs n := by
              by_cases hnn : n = nmId
              · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
                rcases hc' with hpre | rfl
                · rw [hcs_eq]; exact List.mem_append_left _ hpre
                · exact absurd ⟨rfl, rfl⟩ hself
              · rwa [hcs'_ne n hnn] at hc'
            have hnot0 : ¬ ActiveRowOwns mem laws s l n c := by
              rintro ⟨j, rj, hslj, hstj, hidj, hrmij⟩
              by_cases hji : j = nm.row
              · subst hji
                obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
                rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
                subst hidj
                rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
                rcases hc' with hpre | rfl
                · have he := ended_pre_of_linked none pre inc (by rw [← hcs_eq]; exact (hreads.1 nmId hm.in_names).2.1) c hpre
                  rw [hrmij.not_ended] at he; cases he
                · exact hself ⟨rfl, rfl⟩
              · exact hnot ⟨j, rj, hslotFwd_ne j rj hji hslj, hstj, hidj,
                  rmi_other_slot (by rw [← hidj]; exact hne_nmId j rj hji) hhost_eq hrmij⟩
            obtain ⟨hend0, hpack, _⟩ := hrows.closed_inc_ended n hn0 c hc0 hnot0
            exact ⟨hend0, hpack, fun hrec' =>
              closed_inc_ack_of_recoverable hR3 (fun y m d hd => hreop' n hn d hd y m) (hls' n hn)
                (hall_syns' n hn c hc') (by rw [hlat', ht_eq]; exact hhost_le') hrec' hn hc' hend0⟩
        unique_tcb := fun j1 j2 r1' r2' hj12 hs1 hs2 hf1 hf2 => by
          rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
          · rw [hst1] at hf1; cases hf1
          · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
            · rw [hst1] at hf2; cases hf2
            · exact hrows.unique_tcb j1 j2 r1' r2' hj12 hs10 hs20 hf1 hf2
        unique_listen := fun j1 j2 r1' r2' hj12 hs1 hs2 hl1 hl2 hp => by
          rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
          · rw [hst1] at hl1; cases hl1
          · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
            · rw [hst1] at hl2; cases hl2
            · exact hrows.unique_listen j1 j2 r1' r2' hj12 hs10 hs20 hl1 hl2 hp
        reopen_saved_sync := fun j r' c hact hftw => by
          obtain ⟨hji, ha0⟩ := hactBack j r' c hact
          have hnid := hne_nmId j r' hji
          obtain ⟨h1, h2, h3, pre0, prev, hcs_prev, hrest⟩ := hrows.reopen_saved_sync j r' c ha0 hftw
          exact ⟨h1, h2, h3, pre0, prev, by rw [hcs'_ne _ hnid]; exact hcs_prev, hrest⟩ }
      have hrel' : TcpTopRel mem laws config key s' (l ++ es)
          (h ++ [.above (.call (.Abort nm, data, out)), .up (.answer (.Taken, out))]) := by
        refine
          { kept := hkept'
            clock_inv := hclk'
            host_queue := hq'
            witness := ⟨cs', hR3, hrows', ?_, ?_⟩
            no_wire_close := by
              rw [hhost_eq]
              apply hrel.no_wire_close.append
              apply NoWireClose.taggedList
              intro tag member _
              simp only [List.mem_cons, List.not_mem_nil, or_false] at member
              rcases member with rfl | rfl | rfl
              all_goals (intro equal; cases equal) }
        · -- `NotBeforeInv`
          exact {
            rto_floor := fun j r' c hact hne0 => hnb.rto_floor j r' c (hactBack j r' c hact).2 hne0
            persist_floor := fun j r' c hact hne0 => hnb.persist_floor j r' c (hactBack j r' c hact).2 hne0
            persist_at_una := fun j r' c hact =>
              (hnb.persist_at_una j r' c (hactBack j r' c hact).2).clock_mono hle
            time_wait_exact := fun j r' c hact htw => hnb.time_wait_exact j r' c (hactBack j r' c hact).2 htw
            time_wait_only := fun j r' hsl hntw => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact ⟨by rw [htim1]; simp [conn.Timers.NONE], by rw [hr1_eq]; rfl⟩
              · exact hnb.time_wait_only j r' hsl0 hntw
            user_timeout_valid := fun j r' hsl hut_ne => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq] at hut_ne; exact absurd rfl hut_ne
              · exact hnb.user_timeout_valid j r' hsl0 hut_ne
            idle_positive_and_eligible := fun j r' hsl hne0 => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [htim1] at hne0; exact absurd (by simp [conn.Timers.NONE]) hne0
              · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
            idle_deadlines_exact := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · exact closed_idle_deadlines_exact hst1 htim1 (by rw [hr1_eq]) (by rw [hr1_eq]) (by rw [hr1_eq])
              · exact hnb.idle_deadlines_exact j r' hsl0
            rtt_min_floor := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq]; exact hnb.rtt_min_floor nm.row r hslI
              · exact hnb.rtt_min_floor j r' hsl0
            timers_wake_eq := fun j r' hsl => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [htim1]; exact timers_none_wake_eq
              · exact hnb.timers_wake_eq j r' hsl0 }
        · -- `DueInv`
          refine {
            owed_conn_replies := fun j r' c hact ho => hdue.owed_conn_replies j r' c (hactBack j r' c hact).2 ho
            active_open_syn_due := fun j r' c hact hst hni => hdue.active_open_syn_due j r' c (hactBack j r' c hact).2 hst hni
            fin_queued_ready := fun j r' c hact h1 h2 h3 =>
              hdue.fin_queued_ready j r' c (hactBack j r' c hact).2 h1 h2 h3
            ack_deadline_armed := fun j r' c idx rx hact hrx hna hno => by
              obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j r' c idx rx (hactBack j r' c hact).2 hrx hna hno
              refine ⟨h1, h2, h3, ?_⟩
              rcases hdisj with h | ⟨a, b, hd⟩ | h
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨a, b, hd.imp (ackDeferredBelow_mono (fun _ _ hx => List.mem_append_left _ hx)) (fun h0 => Nat.le_trans h0 hle)⟩)
              · exact Or.inr (Or.inr h)
            unacked_rto_armed := fun j r' c t0 hact heo => by
              obtain ⟨h1, hdisj⟩ := hdue.unacked_rto_armed j r' c t0 (hactBack j r' c hact).2 heo
              refine ⟨h1, ?_⟩
              rcases hdisj with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
            zwp_armed := fun j r' c b0 hact hpw hlen0 => by
              obtain ⟨h1, h2⟩ := hdue.zwp_armed j r' c b0 (hactBack j r' c hact).2 hpw hlen0
              refine ⟨fun h => ?_, fun h => ?_⟩
              · rcases h1 h with h0 | h0 | h0
                · exact Or.inl h0
                · exact Or.inr (Or.inl h0)
                · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
              · rcases h2 h with h0 | h0 | h0
                · exact Or.inl h0
                · exact Or.inr (Or.inl h0)
                · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
            fin_queued_progress := fun j r' c hact hfq => by
              rcases hdue.fin_queued_progress j r' c (hactBack j r' c hact).2 hfq with h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega)))
            unsent_progress := fun j r' c hact hft hne hbuf huna => by
              rcases hdue.unsent_progress j r' c (hactBack j r' c hact).2 hft hne hbuf huna with h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
            pending_reset_tracked := fun j r' hsl hrst' => by
              rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
              · rw [hr1_eq, hr1_rst]; rfl
              · exact hdue.pending_reset_tracked j r' hsl0 hrst'
            pending_report_pullable := fun j r' c hact hnp => by
              obtain ⟨h1, h2⟩ := hdue.pending_report_pullable j r' c (hactBack j r' c hact).2 hnp
              exact ⟨h1, by rw [show s'.reports_owed = b from rfl, hb_eq]; exact h2⟩ }
      refine ⟨(.Taken, out), s', es, hcall, hrel', ?_, ?_⟩
      · intro e he t0 ht0
        rw [List.mem_singleton] at he; subst he; cases ht0; rfl
      · exact onTime_of_close_abort_step hc hreads hrows hclk' hq' hR3 hrows'
          (by change s.clock.val ≤ t; rw [ht_eq]; exact hle)
          (by change s'.clock.val ≤ t; rw [ht_eq])
          ⟨hslI, hne_cl, hlast, hm⟩ hcs_eq hcs'_nm hcs'_ne
          (fun n hn => by
            rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
            rcases List.mem_append.mp hn with h0 | h0
            · exact h0
            · simp [names] at h0; rw [h0]; exact hm.in_names)
          rfl (fun j r' c hact => Or.inr ⟨(hactBack j r' c hact).1, hne_nmId j r' (hactBack j r' c hact).1, (hactBack j r' c hact).2⟩)
          (Or.inr ⟨[.sent tx, .closed t .abort], (by rw [hinc3_proto, hinc2_proto, List.append_assoc]; rfl),
            (fun e he rx h => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> cases h),
            (fun e he => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with rfl | rfl <;> rfl),
            List.cons_ne_nil _ _, hend3⟩)
    · -- **Case A: `¬ AbortSends r.state`** (`Listen`, `SynSent`, `Closing`, `LastAck`, `TimeWait`)
      exact call_abort_no_sends now nm data out hrel r r1 now1 t_rows b hrow hgen hne_cl hnow1
        htw_due hset hb hcall hgen1 hst1 htim1 hrep_eq (by rw [hab_nosends habS, hlive_nr])
        (by rw [hr1_eq]; exact hXle) (by rw [hr1_eq]) (by rw [hr1_eq])
        ⟨by rw [hr1_eq], by rw [hr1_eq]⟩ (by rw [hr1_eq]; rfl) (by rw [hr1_eq])
        (by rw [hr1_eq]) (by rw [hr1_eq]) (by rw [hr1_eq]) hcm_r1 hwf_r1
        (by rw [hr1_eq]; exact ⟨(hrows.echo_negotiated nm.row r hslI).1, SavedEcho.inactive rfl⟩) habS
  · -- Stale name or `Closed` row
    exact call_abort_stale now nm data out hrel (fun r hrow hgen => by
      by_contra hne
      exact hlive ⟨r, hrow, hgen, hne⟩)

end main

end TcpLayerTopCloseAbort

#print axioms TcpLayerTopCloseAbort.call_abort
