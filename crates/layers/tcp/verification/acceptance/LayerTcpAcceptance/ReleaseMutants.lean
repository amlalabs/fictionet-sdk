import TcpLayer.Top.Calls.Start
import LayerTcpAcceptance.ClosedAck
import LayerTcpAcceptance.DroppedArrival
import LayerTcpAcceptance.Discharged
import LayerTcpAcceptance.Settlement

/-! # Examples: TCP's release theorem with a part of the layer changed

`ReleaseWith takes settle refit` (`Settlement.lean`) is the statement of `TcpTop.tcp_meets_rfc` with the layer
`takes` in place of TCP's and the settlements `settle` and `refit`; `release_as_it_runs` is the theorem itself.

* `dropped_arrival_refused`: false of a layer that drops every arrival without a word.
* `failing_settle_refused`, `failing_refit_refused`: false when one of the two settlements does not return.
* `settle_yes_unchecked`, `settle_no_unchecked`: still true of a `Tcp::settle` that answers `true`
  and clears nothing, and of a settlement that always answers `false`. So the theorem does not
  say when a settlement must succeed, or that a place whose settlement succeeded was cleared: the
  form allows `settleClean` and `settleNoop` after every log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpTop TcpSegmentCheck

set_option autoImplicit false

namespace TcpLayerAcceptance

theorem settlesBy_runs {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)) (deviceMtu : U32) :
    settlesBy mem memoryOf deviceMtu Tcp.settle Tcp.refit = tcpHostApiWithSettleOn mem memoryOf deviceMtu := rfl

/-- With nothing changed it is the release theorem. -/
theorem release_as_it_runs : ReleaseWith tcpTakes Tcp.settle Tcp.refit := by
  intro M Bf Rn Rw Ow mem laws counts
  simpa only [settlesBy_runs] using
    (written_out_iff mem (tcpTakes mem) (tcpHostApiWithSettleOn mem)).mpr
      (tcp_meets_rfc mem laws.buf laws.runs laws.rows laws.owed laws.more counts)

/-! ## The host with no connection, as `startTcp` gives it -/

/-- No connection, no cookie key, no device yet. -/
def topInit : TcpInit Unit (Slice U8) (Slice assemble.Run) Unit (Slice Owed) :=
  { config := topConfig, arenas := topArenas, key := Std.Array.repeat 32#usize 0#u8
    cookieKey := none, deviceMtu := ⟨0#u32, .inl rfl⟩ }

theorem top_starts : startTcp topMem topInit = ok (some topHost) := by
  have made : Tcp.new topMem topInit.config topInit.arenas topInit.key = ok (some topHost) := top_new
  have placed : Tcp.set_device_mtu topMem topHost topInit.deviceMtu.val = ok topHost := rfl
  have unkeyed : topInit.cookieKey = none := rfl
  simp only [startTcp, made, unkeyed, placed, bind_ok]

theorem top_laws : TcpStorageLaws topMem := ⟨buffer_lawful, runs_lawful, emptyRows_lawful, owed_lawful,
  fun rows _ => ⟨none, rows, rfl, .refl _ rows⟩⟩

theorem top_counts : Counts topMem := fun _ => ⟨0#usize, rfl⟩

/-- Memory for a place, whatever size is asked for: this host has no place. -/
def topMemoryOf (_ : RowPlaces) : Option (memory.RowMemory (Slice U8) (Slice assemble.Run)) :=
  some { receive := .new _, send := .new _, early := .new _, scoreboard := .new _, flights := .new _ }

/-! ## Changes the theorem refuses -/

/-- A log with no input from above has no settlement and no report pull. -/
private theorem calls_of_above_nil {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {l : List TcpSettleEv}
    (none_above : l.flatMap (tcpForm config key cookieKey deviceMtu).above = []) :
    ∃ calls : List (CallsEv Msg), l = calls.map .base := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons e rest ih =>
    rw [List.flatMap_cons, List.append_eq_nil_iff] at none_above
    obtain ⟨calls, rfl⟩ := ih none_above.2
    cases e with
    | base e₀ => exact ⟨e₀ :: calls, rfl⟩
    | settleNoop | settleClean | settleFlush | settleWaits | pullReport =>
      exact absurd none_above.1 (List.cons_ne_nil _ _)

/-- A layer that drops an arrival without a word does not meet the release theorem: RFC 9293
3.10.7.1 owes a reset to an ACK for which there is no connection. -/
theorem dropped_arrival_refused : ¬ ReleaseWith dropsArrivals Tcp.settle Tcp.refit := by
  intro claim
  obtain ⟨Rel, starts, meets⟩ := claim topMem top_laws top_counts
  obtain ⟨o, given, start⟩ := starts topInit
  have start := start topHost (Library.ok_inj (given.symm.trans top_starts))
  obtain ⟨l, timed, finished, kept⟩ :=
    finished_after_drop (meets topMemoryOf topInit) start recoverable_start (.Upward (.Transport 6#u8 ackDg))
      (by rintro _ ⟨⟩; trivial)
  obtain ⟨calls, rfl⟩ := calls_of_above_nil kept.above
  have finished := ((settle_finished_iff _).mp finished).1.1
  rw [project_map_base] at finished
  have below := kept.below
  have above := kept.above
  have down : (tcpForm (topInit.host topMem) topInit.key topInit.cookieKey topInit.deviceMtu.val).madeDown
      (calls.map .base) = [] := List.forall₂_nil_left_iff.mp kept.down
  rw [Rfc.madeDown] at down
  rw [List.flatMap_map] at below above down
  have none_above : calls.flatMap CallsEv.above = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun e member => ?_
    exact List.map_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp above e member)
  exact closed_ack_not_finished calls down none_above
    (below.trans (by
      simp only [Machines.Calls.tookBelow, List.append_nil, tcpReadingWithSettle, tcpReading, ackDg, sl_val]
      rfl))
    (fun e member t at_ => timed (.base e) (List.mem_map_of_mem member) t at_) finished

/-- On the new host each settlement returns. -/
private theorem settlements_return {settle : Settle} {refit : Refit} (claim : ReleaseWith tcpTakes settle refit)
    (sizes : Option RowPlaces) (sized : SettleSized topMem topMemoryOf sizes) :
    ∃ answered, (settlesBy topMem topMemoryOf topInit.deviceMtu.val settle refit).call topHost 0#u64
      (.inr (.inl (0#usize, sizes))) = ok answered := by
  obtain ⟨Rel, starts, meets⟩ := claim topMem top_laws top_counts
  obtain ⟨o, given, start⟩ := starts topInit
  have start := start topHost (Library.ok_inj (given.symm.trans top_starts))
  obtain ⟨_, _, _, returned, -⟩ := (meets topMemoryOf topInit).call 0#u64 (.inr (.inl (0#usize, sizes))) sized start
  exact ⟨_, returned⟩

/-- A `Tcp::settle` that does not return does not meet it. -/
theorem failing_settle_refused : ¬ ReleaseWith tcpTakes (fun _ _ _ => fail .panic) Tcp.refit := by
  intro claim
  obtain ⟨_, returned⟩ := settlements_return claim none trivial
  simp [settlesBy] at returned

/-- Nor does a `Tcp::refit` that does not return. -/
theorem failing_refit_refused : ¬ ReleaseWith tcpTakes Tcp.settle (fun _ _ _ _ => fail .panic) := by
  intro claim
  obtain ⟨_, returned⟩ := settlements_return claim (some ⟨0#usize, 0#usize, 0#usize, 0#usize⟩)
    ⟨_, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, _, rfl, rfl⟩
  simp [settlesBy, topMemoryOf] at returned

/-! ## Changes the theorem does not see -/

section Unchecked

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32}

/-- A settlement that changes nothing keeps the relation of the host that runs: it may always answer `false`, and `true`
when no memory came with the call. -/
private theorem unchanged_settle_keeps {did : Bool} {sizes : Option RowPlaces} (fits : did = true → sizes = none)
    {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle} (t : Nat) (at_ : Usize)
    (related : TcpRel mem laws config key cookieKey deviceMtu s log h) :
    let r := tcpForm config key cookieKey deviceMtu
    ∃ es, TcpRel mem laws config key cookieKey deviceMtu s (log ++ es)
        (h ++ [.above (.call (.inr (.inl (at_, sizes)))), .up (.answer (.inr (.inl did)))]) ∧
      r.At t es ∧ OnTime r log es t t := by
  obtain ⟨kept, prior, related⟩ := related
  obtain ⟨e, settles, hostless, quiet, timed⟩ : ∃ e, settlement e = some ((at_.val, sizes), did) ∧ e.toBase = [] ∧
      (∀ slot, e.fitted slot = none) ∧ (SettleFlushTimeOk (log ++ [e]) ↔ SettleFlushTimeOk log) := by
    cases did with
    | false => exact ⟨.settleNoop at_.val sizes, rfl, rfl, fun _ => rfl, settleFlushTimeOk_append_settleNoop ..⟩
    | true =>
      obtain rfl := fits rfl
      exact ⟨.settleClean at_.val none, rfl, rfl, fun _ => ite_self _, settleFlushTimeOk_append_settleClean ..⟩
  have times := timed.mpr kept.allowed.2
  have grown : project (log ++ [e]) = project log := by rw [project_append]; simp [project, hostless]
  have same : config.after (log ++ [e]) = config.after log := after_append_quiet config (by simpa using quiet)
  have after : OpenResolutionRelOf mem laws (config.after (log ++ [e])) key cookieKey deviceMtu
      (SettledBefore (log ++ [e])) s (project (log ++ [e])) prior := by
    rw [same, grown]
    exact ⟨related.1, related.2.1.mono (settledBefore_append _), related.2.2⟩
  have allowed := (open_resolution_kept after).allowed
  refine ⟨[e], ⟨kept_append_settle settles kept ⟨allowed, times⟩, prior, after⟩, settle_at settles,
    settle_onTime_of kept.allowed.2 times fun ⟨rest, own, later, finished, _⟩ => recoverable_open after.1 allowed
      (form_recoverable_strict ?_ after.2.1.refused)⟩
  rw [same, grown]
  exact form_recoverable_weaken ⟨rest, own, later, finished⟩

end Unchecked

/-- A `Tcp::settle` that changes nothing and always answers `did`, with a `Tcp::refit` that does in each call what the one
that runs does, or changes nothing and answers `false`, meets the release theorem. -/
private theorem unchanged_settle_accepted (did : Bool) (refit : Refit)
    (each : ∀ {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
      (replacement : memory.RowMemory Bf Rn),
      refit mem s at_ replacement = Tcp.refit mem s at_ replacement ∨ refit mem s at_ replacement = ok (false, s)) :
    ReleaseWith tcpTakes (fun _ s _ => ok (did, s)) refit := by
  intro M Bf Rn Rw Ow mem laws counts
  refine ⟨fun c => TcpRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val,
    tcp_starts mem laws counts, fun memoryOf c => ?_⟩
  have runs := tcp_meets_open_resolution_with_settle (mem := mem) (memoryOf := memoryOf) (laws := laws)
    (config := c.host mem) (key := c.key) (cookieKey := c.cookieKey) (deviceMtu := c.deviceMtu.val)
  rw [← settlesBy_runs] at runs
  exact
    { runs with
      call := fun {s} {l} {h} now q admitted related => by
        rcases q with q | ⟨at_, _ | sizes⟩ | ⟨⟩
        · exact runs.call now (.inl q) admitted related
        · obtain ⟨es, kept⟩ := unchanged_settle_keeps (did := did) (sizes := none) (fun _ => rfl) _ at_ related
          exact ⟨.inr (.inl did), s, es, (by simp only [settlesBy, bind_ok]; rfl), kept⟩
        · obtain ⟨replacement, brought, -⟩ := id admitted
          rcases each mem s at_ replacement with same | same
          · have step := runs.call now (.inr (.inl (at_, some sizes))) admitted related
            simp only [settlesBy, brought, same] at step ⊢
            exact step
          · obtain ⟨es, kept⟩ := unchanged_settle_keeps (did := false) (sizes := some sizes) nofun _ at_ related
            exact ⟨.inr (.inl false), s, es, (by simp only [settlesBy, brought, same, bind_ok]; rfl), kept⟩
        · exact runs.call now (.inr (.inr ())) admitted related }

/-- A `Tcp::settle` that answers `true` for every place and clears nothing meets the release theorem
too. -/
theorem settle_yes_unchecked : ReleaseWith tcpTakes (fun _ s _ => ok (true, s)) Tcp.refit :=
  unchanged_settle_accepted _ _ fun _ _ _ _ => .inl rfl

/-- So do settlements that answer `false` for every place. -/
theorem settle_no_unchecked : ReleaseWith tcpTakes (fun _ s _ => ok (false, s)) (fun _ s _ _ => ok (false, s)) :=
  unchanged_settle_accepted _ _ fun _ _ _ _ => .inr rfl

end TcpLayerAcceptance
