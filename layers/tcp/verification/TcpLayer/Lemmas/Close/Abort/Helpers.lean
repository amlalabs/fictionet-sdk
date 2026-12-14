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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Conn.TimersNone

/-! # Phase 3 (close): full `call_abort` (`HostQ.Abort` in all states)

Combines `TcpLayerTopCloseStale.call_abort_stale_records` (stale name or `Closed` row)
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

/-! The parts, each its own module:

- `TcpLayerTopCloseAbortHelpers`: peer SYNs, listening, the timer wake, the abort's sends and the prefix facts
- `TcpLayerTopCloseAbortTwExpired`: call_abort on a TIME-WAIT row whose timer expired
- `TcpLayerTopCloseAbortNoSends`: call_abort when the abort sends nothing
- `TcpLayerTopCloseAbortRecords`: call_abort with the records, in every state
-/

/-! # TcpLayerTopCloseAbort: peer SYNs, listening, the timer wake, the abort's sends and the prefix facts -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv




open TcpLayerTopHandshakeReclaim

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseAbort

theorem peerSyns_snoc_nonrx (p : List Event) (e : Event) (h : ∀ r, e ≠ .received r) :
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

theorem connectionLive_of_listening {M : Type} (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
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

theorem timers_none_wake_eq :
    conn.Timers.NONE.wake.val =
      min conn.Timers.NONE.retransmit.val
        (min conn.Timers.NONE.ack.val
          (min conn.Timers.NONE.time_wait.val
            (min conn.Timers.NONE.persist.val conn.Timers.NONE.idle.val))) := by
  simp [conn.Timers.NONE_eq]

theorem hasFourTuple_of_abortSends {st : conn.State} (h : TcpLayerTopCloseSpec.AbortSends st) :
    HasFourTuple st := by
  cases st <;> simp [TcpLayerTopCloseSpec.AbortSends, HasFourTuple] at h ⊢

theorem abortMayRst_of_abortSends {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    (hab : TcpLayerTopCloseSpec.AbortSends r.state) :
    abortMayRst inc.agreed inc.proto = true := by
  have hph := hm.phase_eq
  obtain ⟨htw, hcl, hla, -⟩ := hm.state_sync (hasFourTuple_of_abortSends hab)
  unfold abortMayRst synced
  rw [hph]
  cases hst : r.state <;> simp [TcpLayerTopCloseSpec.AbortSends, hst, rowPhase] at hab htw hcl hla ⊢ <;>
    simp [htw, hcl, hla]

theorem abortMayRst_false_of_not_abortSends {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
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

theorem not_lastAck_of_abortSends {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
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

theorem ourFinSeq_none_of_listen {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm r inc)
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr_inc : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened offer handed cookie)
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
          htr_inc.user_calls_state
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
          htr_inc.close_call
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
        htr_inc.fin_after_close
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

end TcpLayerTopCloseAbort
