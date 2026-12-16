import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLeave
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressAsked
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryTurn
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietHeads

/-! # Native `pull` on a chosen ordinary packet or wildcard

With no SEND error owed the head stays for `prepare`, or waits for a source, or
can never go: then it leaves, the later sources of its row are checked again, and
the answer says why. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Native code has one verdict on a head. -/
theorem udpVerdict_unique {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {s : Udp UM U P Rows Addr} {i : Usize} {a b c a' b' c' : Bool} (one : Verdict mem s i a b c)
    (two : Verdict mem s i a' b' c') : a' = a ∧ b' = b ∧ c' = c := by
  cases one <;> cases two <;> simp_all

section Pull

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPk (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What a native run did with a head that can never go. -/
theorem udp_unsendable_dropped {mem : memory.Memory UM U P Rows Addr} {s s' : UdpState} {i : Usize} {now : U64}
    {p : layer.Pulled Ab} {notLocal : Bool} (verdict : Verdict mem s i false false notLocal)
    (run : Udp.unsendable mem s i now = ok (p, s')) :
    p = answerOf false notLocal ∧ ∃ mid rows', Udp.refuse mem s i = ok mid ∧ Rechecked mem mid i rows' ∧
      s' = { mid with rows := rows' } := by
  cases unsendable_to_run mem run with
  | deferred other _ => cases (udpVerdict_unique verdict other).2.1
  | checked other drop recheck =>
    obtain ⟨rfl, _, rfl⟩ := udpVerdict_unique verdict other
    cases drop with
    | dropped refuse => exact ⟨rfl, _, _, refuse, recheck, rfl⟩

theorem PublicSourceState.pull_ordinary {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n i : Usize}
    {u s1 u' : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups} {now : U64} {p : layer.Pulled Ab}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups none) (idle : u.send_error = none)
    (ordinary : publicSourceAt entries i 0 = false) (select : UdpSelectRun mem n u now s1 (some i))
    (run : udpPull mem u now = ok (p, u')) :
    (p = .Nothing ∧ PublicSourceState mem c₀ facts₀ n u' l h q tagged (entries.map (·.settled)) lookups none) ∨
    ∃ earlier packet later why q',
      tagged = earlier ++ (i, packet) :: later ∧ pendingAtRow i earlier = [] ∧
      ((p = .Up (.Sent (.Refused .DoesNotFit)) ∧ why = .doesNotFit) ∨
        (p = .Up (.Sent (.Refused .SourceNotLocal)) ∧ why = .sourceNotLocal)) ∧
      PublicSourceState mem c₀ facts₀ n u' (l ++ [coldWildcardOrdinaryRefusal c₀ q packet why])
        (h ++ (pulled p).map PublicUdpHistoryItem.layerEvent) q' (earlier ++ later)
        (publicSourceDropped (cfgWithLive c₀ q.live) entries i) lookups none := by
  have laws := udpRowsOkOfLawful storage.rows
  have hM := Lawful.of_chain storage.metas
  have idle1 : s1.send_error = none := by rw [select.frame]; exact idle
  have st1 := st.with_selection laws select.frame select.count select.rows
  have b := st1.body
  obtain ⟨_, noErrors⟩ := b.free idle1
  obtain ⟨inside, sock, read, live⟩ := select.chosen i rfl
  obtain ⟨es, met, pay, queue⟩ := (b.fifo i sock inside read).tx
  cases es with
  | nil => exact (live (UScalar.eq_of_val_eq (by simpa using queue.view.len))).elim
  | cons m rest =>
  have view := queue.view
  have front : publicSourceAt (entries.map (·.settled)) i 0 = false := by
    rw [publicSourceAt_map fun e => ⟨e.settled_slot, e.settled_pos⟩]; exact ordinary
  obtain ⟨earlier, packet, later, split, first, _, sent, queued⟩ := b.ordinary_front inside front read view
  have top : Udp.first mem s1 i = ok (some m) := (first_effect mem _ _ _).mpr (.socket read
    (front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst view))
  have bound : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  obtain ⟨b0, check, refused⟩ := sent.head_verdict laws b.config b.bootstrapMode b.boot b.count top bound
  have ran := (udp_pull_of_head idle select top check).symm.trans run
  cases b0 with
  | true =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inl ⟨rfl, st1⟩
  | false =>
    obtain ⟨notLocal, why, verdict, reason, allowed⟩ := refused rfl
    obtain ⟨answer, mid, rows', refuse, recheck, rfl⟩ := udp_unsendable_dropped verdict ran
    obtain ⟨tx', taken⟩ := refuse_takes_head laws read view refuse
    have w : UdpSendRowWritten mem s1 mid i sock { sock with tx := tx', wait_v6 := .None } :=
      ⟨taken.frame, taken.count, read, taken.rowAt, taken.rowOther, rfl, rfl, rfl, rfl, rfl⟩
    have whole := b
    rw [split] at whole
    have left := whole.ordinary_left inside front first w rfl view taken.view
    have config := left.config
    obtain ⟨sock', es', met', w', wait, checks, view', checked⟩ := udp_row_rechecked hM laws
      config.source4 config.source6 config.addresses taken.rowAt taken.view recheck
    have body := left.row_rechecked inside w' wait taken.view view' checked
    let q' : RunWithConfig :=
      { res := { udp := { q.res.udp with sending := ((earlier ++ later).map Prod.snd).map Udp.Host.PendingSend.taken }
                 pending := (earlier ++ later).map Prod.snd }
        live := q.live }
    have pending : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
      rw [← b.queueMap, split, List.map_append, List.map_cons]
    have step : RetainedUdpEvent.step facts₀ c₀ q (coldWildcardOrdinaryRefusal c₀ q packet why) q' :=
      ⟨rfl, b.agrees, rfl, by rw [effectiveConfigFacts_sendFacts q.live sendFacts],
        earlier.map Prod.snd, packet, later.map Prod.snd, pending, rfl, rfl,
        st1.slotSound idle1 noErrors packet queued, allowed, List.map_append, by simp [q']⟩
    have run' := Rfc.Runs.snoc st.run step
    obtain ⟨ab, rfl, reading, known⟩ : ∃ ab, p = .Up ab ∧
        udpPullReading.up (.record ab) (.inl (.result (.send (.refused why)))) ∧
        ((.Up ab = (.Up (.Sent (.Refused .DoesNotFit)) : layer.Pulled Ab) ∧ why = .doesNotFit) ∨
          (.Up ab = (.Up (.Sent (.Refused .SourceNotLocal)) : layer.Pulled Ab) ∧ why = .sourceNotLocal)) := by
      rcases reason with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, answer, rfl, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨_, answer, rfl, .inr ⟨rfl, rfl⟩⟩
    refine .inr ⟨earlier, packet, later, why, q', split, first, known, run',
      publicUdpReading_append_layer (step := pulled (.Up ab)) st.kept ⟨_, run'⟩ rfl rfl (.cons reading .nil) .nil,
      ?_, body.with_ups fun hd => ?_, fun _ _ x hx => ?_, fun _ => st.lookupSound idle, ?_⟩
    · rw [show ({ mid with rows := rows' } : UdpState).send_error = s1.send_error by rw [taken.frame]]
      exact .inl idle1
    · rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, ups_append, ← publicUdpPortHistory_eq]
      rcases known with ⟨eq, _⟩ | ⟨eq, _⟩ <;> cases eq <;> exact handlePort_append _ _ _
    · refine st1.slotSound idle1 noErrors x ?_
      rw [pending]
      rw [show q'.res.pending = earlier.map Prod.snd ++ later.map Prod.snd from List.map_append] at hx
      exact (List.mem_append.mp hx).elim (List.mem_append_left _)
        fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · exact (st1.checks.written w (show UdpRowChecksTrue _ sock from st1.checks _ _ read)).written w'
        (checks (st1.checks _ _ read).1)

theorem PublicSourceState.pull_wildcard {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u s1 u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups} {t : ColdWildcardTracked} {now : U64}
    {p : layer.Pulled Ab}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups none) (idle : u.send_error = none)
    (queued : .wildcard t ∈ entries) (head : t.pos = 0) (select : UdpSelectRun mem n u now s1 (some t.occ.slot))
    (run : udpPull mem u now = ok (p, u')) :
    (p = .Nothing ∧ PublicSourceState mem c₀ facts₀ n u' l h q tagged (entries.map (·.settled)) lookups none) ∨
    (p = .Nothing ∧ t.phase = .unchecked ∧ coldWildcardNoSource t.occ.family u.source4 u.source6 ∧
      PublicSourceState mem c₀ facts₀ n u' l h q tagged (entries.map (·.settled)) lookups none) ∨
    (p = .Up (.Sent (.Refused .DoesNotFit)) ∧
      (∀ len : Usize, len.val = t.occ.payload.length →
        fits_family t.occ.remote len u.size4_max u.size6_max = ok false) ∧
      PublicSourceState mem c₀ facts₀ n u' l h q tagged
        (publicSourceDropped (cfgWithLive c₀ q.live) entries t.occ.slot) (lookups.set t.occ.slot .none) none) := by
  have laws := udpRowsOkOfLawful storage.rows
  have hM := Lawful.of_chain storage.metas
  have st1 := st.with_selection laws select.frame select.count select.rows
  have b := st1.body
  have member : PublicSourceEntry.wildcard t.settled ∈ entries.map (·.settled) :=
    List.mem_map.mpr ⟨_, queued, rfl⟩
  obtain ⟨inside, sock, read, live⟩ := select.chosen _ rfl
  obtain ⟨es, met, pay, queue⟩ := (b.fifo _ sock inside read).tx
  cases es with
  | nil => exact (live (UScalar.eq_of_val_eq (by simpa using queue.view.len))).elim
  | cons m rest =>
  have view := queue.view
  obtain ⟨top, entry, _⟩ := b.front member head read view
  obtain ⟨chk, native, wild⟩ := entry
  have first : Udp.first mem s1 t.occ.slot = ok (some m) := (first_effect mem _ _ _).mpr (.socket read
    (front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst view))
  have wild : ColdWildcardEntryMatch t.occ chk pay.val m := wild
  obtain ⟨b0, check, refused⟩ := wild.head_verdict (ColdWildcardPhase.queuedCheck_cases native) b.config first
  have ran := (udp_pull_of_head idle select first check).symm.trans run
  cases b0 with
  | true =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .inl ⟨rfl, st1⟩
  | false =>
  rcases refused rfl with ⟨rfl, noSource, _, verdict⟩ | ⟨unfit, verdict⟩
  · cases unsendable_to_run mem ran with
    | checked other _ _ => cases (udpVerdict_unique verdict other).2.1
    | deferred _ put =>
      obtain ⟨_, again, frame, count, rows, _⟩ := udp_deferred_chosen_run laws b.count inside read now
      obtain rfl := Library.ok_inj (again.symm.trans put)
      have next := st1.with_selection laws frame count rows
      rw [show (entries.map (·.settled)).map (·.settled) = entries.map (·.settled) by
        rw [List.map_map]; exact List.map_congr_left fun e _ => e.settled_settled] at next
      refine .inr (.inl ⟨rfl, ?_, ?_, next⟩)
      · obtain ⟨occ, pos, kind⟩ := t
        cases kind with
        | unchecked => rfl
        | syncedHeld | prepared _ | pendingUnsentRefusal _ => cases native
      · rw [show u.source4 = s1.source4 by rw [select.frame], show u.source6 = s1.source6 by rw [select.frame]]
        exact noSource
  · obtain ⟨rfl, mid, rows', refuse, recheck, rfl⟩ := udp_unsendable_dropped verdict ran
    obtain ⟨tx', taken⟩ := refuse_takes_head laws read view refuse
    have w : UdpSendRowWritten mem s1 mid t.occ.slot sock { sock with tx := tx', wait_v6 := .None } :=
      ⟨taken.frame, taken.count, read, taken.rowAt, taken.rowOther, rfl, rfl, rfl, rfl, rfl⟩
    have st2 := st1.moved (b.entry_left inside top w rfl view taken.view) (by rw [taken.frame])
      (by rw [taken.frame]) (fun _ _ => set_none_failed)
      (st1.checks.written w (show UdpRowChecksTrue _ sock from st1.checks _ _ read))
    have config := st2.body.config
    obtain ⟨sock', es', met', w', wait, checks, view', checked⟩ := udp_row_rechecked hM laws
      config.source4 config.source6 config.addresses taken.rowAt taken.view recheck
    refine .inr (.inr ⟨rfl, fun len lenEq => ?_, st2.moved
      (st2.body.row_rechecked inside w' wait taken.view view' checked) rfl rfl (fun _ _ h => h)
      (st2.checks.written w' (checks (st1.checks _ _ read).1))⟩)
    rw [show u.size4_max = s1.size4_max by rw [select.frame], show u.size6_max = s1.size6_max by rw [select.frame],
      ← wild.remoteEq, show len = m.len from UScalar.eq_of_val_eq (lenEq.trans wild.lenEq.symm)]
    exact unfit

end Pull

end StackGlue.Poll
