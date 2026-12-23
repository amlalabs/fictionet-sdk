import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressPull

/-! # Native `pull` on a head from 0.0.0.0

It stays for `prepare`, or leaves with its answer, and the later sources of its row are
checked again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPo (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem answerOf_dropped (notLocal : Bool) :
    answerOf false notLocal = .Up (.Sent (.Refused (if notLocal then .SourceNotLocal else .DoesNotFit))) := by
  cases notLocal <;> rfl

/-- The first entry of the row, one of the history's, left by a native refusal. -/
theorem PublicSourceState.head_dropped {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n i : Usize} {s mid : Udp UM U P Rows Addr} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups} {rows' : Rows} {sock : Socket U P} {m : Meta}
    {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (st : PublicSourceState mem c₀ facts₀ n s l h q tagged entries lookups none) (inside : i.val < n.val)
    (top : publicSourceAt entries i 0 = true) (read : (uRowsPo mem).row s.rows i = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay)
    (refuse : Udp.refuse mem s i = ok mid) (recheck : Rechecked mem mid i rows') :
    PublicSourceState mem c₀ facts₀ n { mid with rows := rows' } l h q tagged
      ((publicSourceLeft entries i).map (.onRow i (·.rechecked (cfgWithLive c₀ q.live).s4
        (cfgWithLive c₀ q.live).s6 (cfgWithLive c₀ q.live).addrs))) (lookups.set i .none) none := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨tx', taken⟩ := refuse_takes_head laws read view refuse
  have w : UdpSendRowWritten mem s mid i sock { sock with tx := tx', wait_v6 := .None } :=
    ⟨taken.frame, taken.count, read, taken.rowAt, taken.rowOther, rfl, rfl, rfl, rfl, rfl⟩
  have st2 := st.moved (st.body.entry_left inside top w rfl view taken.view) (by rw [taken.frame])
    (by rw [taken.frame]) (fun _ _ => set_none_failed)
    (st.checks.written w (show UdpRowChecksTrue _ sock from st.checks _ _ read))
  have config := st2.body.config
  obtain ⟨sock', es', met', w', wait, checks, view', checked⟩ := udp_row_rechecked (Lawful.of_chain storage.metas) laws
    config.source4 config.source6 config.addresses taken.rowAt taken.view recheck
  exact st2.moved (st2.body.row_rechecked inside w' wait taken.view view' checked) rfl rfl (fun _ _ h => h)
    (st2.checks.written w' (checks (st.checks _ _ read).1))

/-- The row native code chose, its first entry `e`, and the two things it can do. -/
private theorem other_head {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u s1 u' : Udp UM U P Rows Addr} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups} {e : PublicSourceEntry} {now : U64}
    {p : layer.Pulled Ab} (st1 : PublicSourceState mem c₀ facts₀ n s1 l h q tagged (entries.map (·.settled)) lookups none)
    (idle : u.send_error = none) (queued : e ∈ entries) (head : e.pos = 0)
    (select : UdpSelectRun mem n u now s1 (some e.slot)) (run : udpPull mem u now = ok (p, u')) :
    ∃ sock m rest met, ∃ pay : Slice U8, e.slot.val < n.val ∧ publicSourceAt (entries.map (·.settled)) e.slot 0 = true ∧
      (uRowsPo mem).row s1.rows e.slot = ok (some sock) ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx (m :: rest) met pay ∧
      e.Match pay.val m ∧ (∃ check, PublicSourceWire e.settled check pay.val m) ∧ Udp.first mem s1 e.slot = ok (some m) ∧
      ((p = .Nothing ∧ u' = s1) ∨ (unspecified_source mem m s1.bootstrap = ok false → Udp.sendable mem s1 m = ok false) ∧
        UnsendableRun mem s1 e.slot now p u') := by
  have b := st1.body
  have member : e.settled ∈ entries.map (·.settled) := List.mem_map_of_mem queued
  obtain ⟨inside, sock, read, live⟩ := select.chosen _ rfl
  obtain ⟨es, met, pay, queue⟩ := (b.fifo _ sock inside read).tx
  cases es with
  | nil => exact (live (UScalar.eq_of_val_eq (by simpa using queue.view.len))).elim
  | cons m rest =>
  obtain ⟨top, entry, wire, _⟩ := b.front member (by simpa using head) (by rw [PublicSourceEntry.settled_slot]; exact read)
    queue.view
  rw [PublicSourceEntry.settled_slot] at top
  have first : Udp.first mem s1 e.slot = ok (some m) := (first_effect mem _ _ _).mpr (.socket read
    (front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst queue.view))
  refine ⟨sock, m, rest, met, pay, inside, top, read, queue.view, PublicSourceEntry.settled_match.mp entry, wire, first, ?_⟩
  obtain ⟨s1', o, chose, which⟩ := udpPull_idle_cases idle run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (select.run.symm.trans chose)
  rcases which with ⟨rfl, rfl, _⟩ | ⟨slot, m', same_, first', blocked, ran⟩
  · exact .inl ⟨rfl, rfl⟩
  · obtain rfl := Option.some.inj same_
    obtain rfl := Option.some.inj (Library.ok_inj (first.symm.trans first'))
    exact .inr ⟨blocked, ran⟩

theorem PublicSourceState.pull_bootstrap {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u s1 u' : Udp UM U P Rows Addr} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups} {t : BootstrapUdpTracked} {now : U64}
    {p : layer.Pulled Ab}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups none) (idle : u.send_error = none)
    (queued : .bootstrap t ∈ entries) (head : t.pos = 0) (select : UdpSelectRun mem n u now s1 (some t.occ.slot))
    (run : udpPull mem u now = ok (p, u')) :
    (p = .Nothing ∧ PublicSourceState mem c₀ facts₀ n u' l h q tagged (entries.map (·.settled)) lookups none) ∨
    ∃ fits : Bool, p = .Up (.Sent (.Refused (if fits then .SourceNotLocal else .DoesNotFit))) ∧
      (∀ len : Usize, len.val = t.occ.payload.length →
        fits_family (.V4 t.occ.remote) len u.size4_max u.size6_max = ok fits) ∧
      PublicSourceState mem c₀ facts₀ n u' l h q tagged
        (publicSourceDropped (cfgWithLive c₀ q.live) entries t.occ.slot) (lookups.set t.occ.slot .none) none := by
  have st1 := st.with_selection (udpRowsOkOfLawful storage.rows) select.frame select.count select.rows
  obtain ⟨sock, m, rest, met, pay, inside, top, read, view, entry, ⟨_, wire⟩, first, ⟨rfl, rfl⟩ | ⟨_, ran⟩⟩ :=
    other_head (e := .bootstrap t) st1 idle queued head select run
  · exact .inl ⟨rfl, st1⟩
  have entry : BootstrapUdpEntry t.occ t.check pay.val m := entry
  have on : (cfgWithLive c₀ q.live).boot = .Acquiring := st1.body.queuedPhase _ (List.mem_map_of_mem queued)
  have acquiring : BootstrapMode.acquiring mem s1.bootstrap = ok true := by
    have mode := bootstrap_acquiring_spec mem _ s1.bootstrap st1.body.bootstrapMode
    rw [on] at mode
    have is_ : mem = { mem with BOOTSTRAP := ok .Acquiring } := by
      have := st1.body.boot.mode; rw [on] at this; rw [← this]
    rw [is_]; exact mode
  have unspecified : unspecified_source mem m s1.bootstrap = ok true := by
    unfold unspecified_source
    rw [entry.entryEq]
    rcases entry.checkOf with check | check <;> simp [check, acquiring]
  obtain ⟨fits, size, _⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
  have verdict : Verdict mem s1 t.occ.slot false false fits :=
    .unspecified ((first_copy_ok mem _ _ _).mpr first) unspecified size
  refine .inr ⟨fits, ?_⟩
  cases ran with
  | deferred other _ => cases (udpVerdict_unique verdict other).2.1
  | checked other drop recheck =>
    obtain ⟨rfl, _, rfl⟩ := udpVerdict_unique verdict other
    cases drop with
    | dropped refuse =>
      refine ⟨answerOf_dropped _, fun len lenEq => ?_, st1.head_dropped storage inside top read view refuse recheck⟩
      rw [show u.size4_max = s1.size4_max by rw [select.frame], show u.size6_max = s1.size6_max by rw [select.frame],
        ← entry.remoteEq, show len = m.len from UScalar.eq_of_val_eq (lenEq.trans wire.lenEq.symm)]
      exact size

end StackGlue.Poll
