import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Data.Align.AckDeadlinesAndFreshOfRecoverable
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.RowsInvPlus.Host.Steps
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Lemmas.Cookie.Tag

/-! # `RowsInvPlus` / `TcpTopInvPlus` over the 9 non-data host & lifecycle steps

Discharges `TcpTopInvPlus` (`RowsInvPlus` = `RowsInv` + `RecordsInv`) across all
9 non-data host/lifecycle transitions:
1. `unblocked`: `records_unblocked` (exact `RecordsPreserved.unblocked` signature)
   and `unblocked_step_plus`.
2. `release`: leaves the host as it is.
3. `refused`: `refused_upperRefusal_plus`.
4. `pull`: `pull_core_plus`, `pull_step_plus` (including `Takes.refused`), and
   `pull_of_same_hostLog`.
5. `deferred`: `deferred_nothing_plus`, `deferred_reset_plus` and
   `deferred_of_same_hostLog` (the prepared-row callback is
   `TcpLayerTopRowsInvPlusPrepare.deferred_row_plus`).
6. `call_status`: `call_status_plus` (exact `RecordsPreserved.call_status` signature).
7. `call_set`: `call_set_plus` (exact `RecordsPreserved.call_set` signature;
   modular on `SettingPreserves` / `SettingWf` / `RowStepOk`).
8. `call_open_passive`: `call_open_passive_plus` (exact
   `RecordsPreserved.call_open_passive` signature).
9. `call_open_active`: `call_open_active_plus` (exact
   `RecordsPreserved.call_open_active` signature).
-/

/-! The parts, each its own module:

- `TcpLayerTopRowsInvPlusHostCommon`: shared same-host-log, refused-call and fresh-slot lifts
- `TcpLayerTopRowsInvPlusHostUnblocked`: unblocked, release and refused
- `TcpLayerTopRowsInvPlusHostPullUp`: pull: the rows witness after a pull up, pull_core_plus and pull_step_plus
- `TcpLayerTopRowsInvPlusHostPullSame`: pull with the same host log
- `TcpLayerTopRowsInvPlusHostDeferred`: deferred, with the lowerDeferred first-handoff arming
- `TcpLayerTopRowsInvPlusHostSettingKept`: SettingRecordsKept and the setting's changed parts
- `TcpLayerTopRowsInvPlusHostSettingFields`: the records fields of apply_setting and RowRecords from RowStepOk
- `TcpLayerTopRowsInvPlusHostLocalSetting`: the implementation-local setting step
- `TcpLayerTopRowsInvPlusHostStatusObservers`: the observers and RowMatchesInc after a STATUS or setting entry
- `TcpLayerTopRowsInvPlusHostStepConn`: the STATUS or setting step on one connection
- `TcpLayerTopRowsInvPlusHostStatus`: call_status over TcpTopInvPlus
- `TcpLayerTopRowsInvPlusHostSet`: call_set over TcpTopInvPlus
- `TcpLayerTopRowsInvPlusHostFlushReset`: flushing a row's owed reset
- `TcpLayerTopRowsInvPlusHostPassiveRefused`: call_open_passive refused with the port in use
- `TcpLayerTopRowsInvPlusHostActiveFields`: the records fields and RowRecords of an active open
- `TcpLayerTopRowsInvPlusHostFreshSplice`: TcpTopInvPlus after splicing in a fresh opened row
- `TcpLayerTopRowsInvPlusHostFreshPassive`: the fresh passive open
- `TcpLayerTopRowsInvPlusHostPassive`: call_open_passive over TcpTopInvPlus
- `TcpLayerTopRowsInvPlusHostFreshActive`: the fresh active open
- `TcpLayerTopRowsInvPlusHostActive`: call_open_active over TcpTopInvPlus
-/

/-! # TcpLayerTopRowsInvPlusHost: shared same-host-log, refused-call and fresh-slot lifts -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv

open TcpLayerTopRowsInvPlus


open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Section 1: Shared same-host-log, refused-call, and fresh-slot lifts -/

section Common

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem slotSome_row {mem : memory.Memory M Bf Rn Rw Ow}
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    (h : SlotSome mem s i row) :
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) := by
  obtain ⟨_, _, _, hr⟩ := h; exact hr

theorem ackDeferredBelow_mono_local {l l' : List (CallsEv Msg)} {nm : Nat} {rx : Rx}
    (hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ l')
    (h : AckDeferredBelow l nm rx) : AckDeferredBelow l' nm rx := by
  obtain ⟨t0, hmem, h1, h2⟩ := h
  exact ⟨t0, hsub t0 nm hmem, h1, h2⟩

theorem ackDeadlinesOkCalls_mono_local {l l' : List (CallsEv Msg)} {nm : Nat}
    {a : Agreed} {p : List Event}
    (hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ l')
    (h : AckDeadlinesOkCalls l nm a p) : AckDeadlinesOkCalls l' nm a p := by
  intro i j rx hlt hrx hna hnext
  exact (h i j rx hlt hrx hna hnext).imp id (ackDeferredBelow_mono_local hsub)

theorem finishedAckOkCalls_mono_local {l l' : List (CallsEv Msg)} {nm : Nat}
    {a : Agreed} {p : List Event}
    (hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ l')
    (h : FinishedAckOkCalls l nm a p) : FinishedAckOkCalls l' nm a p := by
  intro i rx hrx hna
  rcases h i rx hrx hna with ⟨k, t, hk, hget, htime, hacks⟩ | ⟨k, e, hk, hget, htime, hend⟩
  · exact Or.inl ⟨k, t, hk, hget, htime.imp id (ackDeferredBelow_mono_local hsub), hacks⟩
  · exact Or.inr ⟨k, e, hk, hget, htime.imp id (ackDeferredBelow_mono_local hsub), hend⟩

/-- The carried row facts for a specific reconstruction of the host log. -/
def RowsWitnessAt (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (cs : Nat → List (Inc Msg)) : Prop :=
  HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) ∧
  RowsInvPlus mem laws config key cookieKey deviceMtu s cs l ∧ NotBeforeInv deviceMtu mem laws s cs l ∧ DueInv deviceMtu mem laws s cs l

theorem plus_of_rowsWitness {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (witness : RowsWitnessAt mem laws config key cookieKey deviceMtu s l cs) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h :=
  ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs, witness⟩, rel.only_logged, rel.opened⟩

theorem rowsWitnessAt_of_same_rows_same_hostLog
    {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (witness : RowsWitnessAt mem laws config key cookieKey deviceMtu s l cs)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hslot_iff : ∀ i r, SlotSome mem s' i r ↔ SlotSome mem s i r)
    (hsame : toHostLog l' = toHostLog l)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hsub : ∀ t0 nm, CallsEv.deferred t0 nm ∈ l → CallsEv.deferred t0 nm ∈ l')
    (hrecBack : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l'
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l') →
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l))
    (kept : TimerRunsWhileKept cs l')
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption) :
    RowsWitnessAt mem laws config key cookieKey deviceMtu s' l' cs := by
  obtain ⟨hR, ⟨hRows, hRec⟩, hNB, hDue⟩ := witness
  have hact_back : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs l' i row inc →
      ActiveRowInc deviceMtu mem laws s cs l i row inc := by
    intro i row inc active
    obtain ⟨slot, live, last, matched⟩ := active
    exact ⟨(hslot_iff i row).mp slot, live, last,
      TcpLayerTopHandshakeSpecs.rowMatchesInc_of_toHostLog_eq hsame.symm matched⟩
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hsame]; exact hR
  · refine
      TcpLayerTopFrameRows.rowsInv_same_slots (gen := hs'_gen) (kept := kept) hRows hcnt (fun i r hs => (hslot_iff i r).mp hs)
        (fun nm h => by rw [hsame] at h; exact h) (fun _ _ _ hm => TcpLayerTopHandshakeSpecs.rowMatchesInc_of_toHostLog_eq hsame hm) hact_back
        (fun nm inc ⟨i, r, hs, hst, hid, hm⟩ => ⟨i, r, (hslot_iff i r).mpr hs, hst, hid, TcpLayerTopHandshakeSpecs.rowMatchesInc_of_toHostLog_eq hsame hm⟩)
        (fun _ _ _ _ _ he3 hrec' =>
          let ⟨ha, hf⟩ := he3 (hrecBack hrec')
          ⟨ackDeadlinesOkCalls_mono_local hsub ha, finishedAckOkCalls_mono_local hsub hf⟩)
  · exact recordsInv_of_same hRec (fun i r hs => (hslot_iff i r).mp hs) (fun _ _ _ => rfl)
  · exact
      { rto_floor := fun i row inc ha => hNB.rto_floor i row inc (hact_back i row inc ha)
        persist_floor := fun i row inc ha => hNB.persist_floor i row inc (hact_back i row inc ha)
        persist_at_una := fun i row inc ha =>
          (hNB.persist_at_una i row inc (hact_back i row inc ha)).clock_mono hclk
        time_wait_exact := fun i row inc ha => hNB.time_wait_exact i row inc (hact_back i row inc ha)
        time_wait_only := fun i row hs => hNB.time_wait_only i row ((hslot_iff i row).mp hs)
        user_timeout_valid := fun i row hs =>
          hNB.user_timeout_valid i row ((hslot_iff i row).mp hs)
        idle_positive_and_eligible := fun i row hs =>
          hNB.idle_positive_and_eligible i row ((hslot_iff i row).mp hs)
        idle_deadlines_exact := fun i row hs =>
          hNB.idle_deadlines_exact i row ((hslot_iff i row).mp hs)
        rtt_min_floor := fun i row hs => hNB.rtt_min_floor i row ((hslot_iff i row).mp hs)
        timers_wake_eq := fun i row hs => hNB.timers_wake_eq i row ((hslot_iff i row).mp hs) }
  · exact
      TcpLayerTopFrameHostDue.due_after_rows hclk hsub hDue
        (fun i row inc ha => .inr (hact_back i row inc ha))
        (fun i row hs =>
          hDue.pending_reset_tracked i row ((hslot_iff i row).mp hs))

/-- **Master same-rows / same-host-log lift.** Any step that preserves the
slot table (`SlotSome mem s' i r ↔ SlotSome mem s i r`), keeps `toHostLog`,
does not move the host clock back, keeps deferred markers and pulls back
`Recoverable` lifts a plain `TcpTopRel` conclusion directly to `TcpTopInvPlus`
by reusing the old witness `cs`. -/
theorem tcpTopInvPlus_of_same_rows_same_hostLog
    {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)} {h h' : List LayerEv}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hRel' : TcpTopRel mem laws config key cookieKey deviceMtu s' l' h')
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hslot_iff : ∀ i r, SlotSome mem s' i r ↔ SlotSome mem s i r)
    (hsame : toHostLog l' = toHostLog l)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hsub : ∀ t0 nm, CallsEv.deferred t0 nm ∈ l → CallsEv.deferred t0 nm ∈ l')
    (hrecBack : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l'
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l') →
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l))
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (kept : ∀ cs, TimerRunsWhileKept cs l → TimerRunsWhileKept cs l' := by exact fun _ => (·.append)) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s' l' h' := by
  obtain ⟨cs, witness⟩ := H.witness
  exact plus_of_rowsWitness hRel'
    (rowsWitnessAt_of_same_rows_same_hostLog (cs := cs) witness hcnt hslot_iff hsame hclk hsub hrecBack
      (kept cs witness.2.1.1.timers_kept))

theorem slotSome_iff_of_rows {s s' : Tcp M Bf Rn Rw Ow}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hrow : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) :
    ∀ i r, SlotSome mem s' i r ↔ SlotSome mem s i r := by
  intro i r
  unfold SlotSome
  rw [hcnt, hrow i]

/-- A host call that answers `.Refused te` and leaves the rows as they are has the one log step
`refusedSteps`. -/
theorem callSteps_of_refused
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (c : fictionet_interface_streams.tcp.TcpHostCall) (data : Slice U8)
    (te : fictionet_interface_streams.tcp.TcpError) (err : CallError)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (hcall : (tcpHostApi mem).call s now (c, data) = ok ((.Refused te, []), s'))
    (heq : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s' { s with clock := eff })
    (hmatch : tcpErrorMatches te err)
    {steps : Nat → HostA → List (CallsEv Msg)}
    (named : ∀ t, steps t (.Refused te, []) = refusedSteps t (c, data) te := by intro t; rfl)
    (other : ∀ nm n, c ≠ .ReceiveRead nm n := by intro _ _ h; cases h) :
    CallSteps mem laws config key cookieKey deviceMtu s l h now (c, data) steps := by
  let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  let ask : HostForm.Above := tcpReading.above (ups h) (.call (c, data))
  let ev : CallsEv Msg := .hostRefused t ask err
  have hup_ev : List.Forall₂ tcpReading.up
      (ups ([.above (.call (c, data)), .up (.answer (.Refused te, []))] : List LayerEv)) ev.up := by
    cases c <;>
      (simp only [ups, ev, ask, tcpReading, CallsEv.up];
       exact .cons (Or.inr ⟨_, err, hmatch, rfl⟩) .nil)
  obtain ⟨hRel1, hAt, hOT⟩ := TcpLayerTopHandshakeSpecs.step_noop_event
    (xs := [.above (.call (c, data)), .up (.answer (.Refused te, []))])
    now eff ev H.toRel heff rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ h0 => by simp [ev] at h0)
    (unmatchedIcmpOk_append H.toRel.kept.allowed.2.2.2.2.1 (by simp [ev]))
    (by simp [ev, CallsEv.below, tookBelow])
    (by simp [ev, CallsEv.above, tookAbove, ask])
    hup_ev
    (by simp [ev, CallsEv.down, downs])
    (by
      cases c with
      | ReceiveRead nm n => exact (other nm n rfl).elim
      | Set nm setting =>
        show CallsEv.receiveQuiet (.hostRefused t (.call (tcpNameId nm) (tcpSettingAsk setting)) err) = true
        unfold tcpSettingAsk
        split <;> first | rfl | (split <;> rfl)
      | _ => rfl)
  have hRel' := TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv heq hRel1
  have hsame : toHostLog (l ++ [ev]) = toHostLog l := by rw [toHostLog_append]; simp [toHostLog, ev]
  have hclk : s.clock.val ≤ s'.clock.val := by
    rw [heq.2.2.2.2.2.2.2.2.2.2.2.1]; change s.clock.val ≤ eff.val; omega
  have hlatle : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev]) := by
    rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _
  have hneu : TcpLayerTopCloseLog.Neutral ev := ⟨rfl, fun _ => rfl, fun _ => rfl, nofun, rfl⟩
  have hrecBack : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ [ev])
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev])) →
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) :=
    TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
      (fun _ _ h0 => nomatch h0) hlatle
  refine .intro hcall ((named t).trans (by simp only [refusedSteps, refusalOf_of_matches hmatch]; rfl)) ?_ hAt hOT
  have hs'_gen : s'.generation = s.generation := heq.generation
  exact tcpTopInvPlus_of_same_rows_same_hostLog H hRel'
    heq.2.2.2.2.2.2.2.2.2.2.2.2.1
    (slotSome_iff_of_rows heq.2.2.2.2.2.2.2.2.2.2.2.2.1 heq.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    hsame hclk (fun _ _ hx => List.mem_append_left _ hx) hrecBack

end Common

/-! ## Section 5: `call_status` & `call_set` (EXACT `RecordsPreserved` signatures) -/

section StatusSet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem closed_ack_of_recoverable_latest_local
    {l' : List (CallsEv Msg)} {cs' : Nat → List (Inc Msg)} {nm : Nat} {c : Inc Msg}
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l') cs' (tcpCookieTags cookieKey))
    (hreop : Uniq.AllReopenClean (cs' nm)) (hls : Uniq.AllListenStartClean (cs' nm))
    (hws : Uniq.SynsWsConsistent c.proto)
    (ht' : ∀ e ∈ toHostLog l', ∀ ta, e.time = some ta → ta ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l')
    (hrec' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l'
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l'))
    (hnm : nm ∈ names (toHostLog l')) (hc : c ∈ cs' nm) (hend : ended c.proto = true) :
    AckDeadlinesOkCalls l' nm c.agreed c.proto ∧ FinishedAckOkCalls l' nm c.agreed c.proto := by
  have hack := Uniq.ackDeadlinesOkCalls_of_recoverable hR' ht' hrec' hnm hreop hls hc hws
  obtain ⟨net, -, -, htr⟩ := (hR'.1 nm hnm).2.2.2.2.2.2.2.2 c hc
  exact ⟨hack, TcpLayerTopDataAlign.finishedAckOkCalls_of_ended_ackDeadlines htr.2.2.2.2.1 hend hack⟩

end StatusSet

#print axioms tcpTopInvPlus_of_same_rows_same_hostLog

#print axioms callSteps_of_refused

end TcpLayerTopRowsInvPlusHost
