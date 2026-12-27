import TcpLayer.Top.Calls.MeetsRfc
import LayerTcpAcceptance.ClosedAck
import LayerTcpAcceptance.DroppedArrival
import LayerTcpAcceptance.Discharged

/-! # Examples: TCP's release theorem with a part of the layer changed

`ReleaseWith takes settle` is the statement of `TcpTop.tcp_meets_rfc`, in the names the proofs use
(`TcpTop.written_out_iff`), with the layer `takes` in place of TCP's and `settle` in place of
`Tcp::settle`; `release_as_it_runs` is the theorem itself.

* `dropped_arrival_refused`: false of a layer that drops every arrival without a word.
* `failing_settle_refused`: false of a `Tcp::settle` that does not return.
* `settle_yes_unchecked`, `settle_no_unchecked`: still true of a `Tcp::settle` that answers `true`
  and clears nothing, or answers `false`, whatever place it is asked for. So the theorem does not
  say when a settlement must succeed, or that a place whose settlement succeeded was cleared: the
  form allows `settleClean` and `settleNoop` after every log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpTop TcpSegmentCheck

set_option autoImplicit false

namespace TcpLayerAcceptance

/-- A `Tcp::settle`, on any storage. -/
abbrev Settle := ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
  Tcp M Bf Rn Rw Ow → Usize → Result (Bool × Tcp M Bf Rn Rw Ow)

/-- TCP's API with `settle` for its settlement; every other call is the one that runs. -/
def settlesBy {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (deviceMtu : U32)
    (settle : Tcp M Bf Rn Rw Ow → Usize → Result (Bool × Tcp M Bf Rn Rw Ow)) :
    Api (Tcp M Bf Rn Rw Ow) TcpSettleCall TcpSettleAnswer :=
  { tcpHostApiWithSettleOn mem deviceMtu with
    call := fun s now q =>
      match q with
      | .inr (.inl at_) => do
          let (did, s') ← settle s at_
          ok (.inr (.inl did), s')
      | q => (tcpHostApiWithSettleOn mem deviceMtu).call s now q }

theorem settlesBy_runs {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (deviceMtu : U32) :
    settlesBy mem deviceMtu (Tcp.settle mem) = tcpHostApiWithSettleOn mem deviceMtu := by
  refine congrArg (fun call => { tcpHostApiWithSettleOn mem deviceMtu with call := call })
    (funext fun s => funext fun now => funext fun q => ?_)
  rcases q with q | at_ | ⟨⟩ <;> rfl

/-- The statement of `TcpTop.tcp_meets_rfc_named`, of the layer `takes` and the settlement `settle`. -/
def ReleaseWith
    (takes : ∀ {M Bf Rn Rw Ow : Type}, memory.Memory M Bf Rn Rw Ow →
      fictionet_core.layer.Takes (Tcp M Bf Rn Rw Ow) Bl Ab Rf Ur fictionet_core.layer.NoUnit Rd Nr Unit)
    (settle : Settle) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow) (_ : TcpStorageLaws mem)
    (_ : Counts mem),
    ∃ Rel : TcpInit M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop,
      Starts (startTcp mem) Rel ∧
      ∀ c, MeetsRfc (takes mem) (settlesBy mem c.deviceMtu.val (settle mem))
        (tcpForm c.config c.key c.cookieKey c.deviceMtu.val) tcpReadingWithSettle
        TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True) (Rel c)
        (arrivalEvidence := some (tcpArrivalEvidence c.deviceMtu.val))

/-- With nothing changed it is the release theorem. -/
theorem release_as_it_runs : ReleaseWith tcpTakes Tcp.settle := by
  intro M Bf Rn Rw Ow mem laws counts
  simpa only [settlesBy_runs] using
    (written_out_iff mem (tcpTakes mem) (tcpHostApiWithSettleOn mem)).mpr
      (tcp_meets_rfc mem laws.buf laws.runs laws.rows laws.owed counts)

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

theorem top_laws : TcpStorageLaws topMem := ⟨buffer_lawful, runs_lawful, emptyRows_lawful, owed_lawful⟩

theorem top_counts : Counts topMem := fun _ => ⟨0#usize, rfl⟩

/-! ## Changes the theorem refuses -/

/-- A log with no input from above has no settlement and no report pull. -/
private theorem calls_of_above_nil {config : memory.Config} {key : Std.Array U8 32#usize}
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
    | settleNoop _ | settleClean _ | settleFlush _ _ _ | pullReport _ =>
      exact absurd none_above.1 (List.cons_ne_nil _ _)

/-- A layer that drops an arrival without a word does not meet the release theorem: RFC 9293
3.10.7.1 owes a reset to an ACK for which there is no connection. -/
theorem dropped_arrival_refused : ¬ ReleaseWith dropsArrivals Tcp.settle := by
  intro claim
  obtain ⟨Rel, starts, meets⟩ := claim topMem top_laws top_counts
  obtain ⟨o, given, start⟩ := starts topInit
  have start := start topHost (Library.ok_inj (given.symm.trans top_starts))
  have calls_fresh : (tcpHostFormStrict topConfig.receive_bytes 0#u32 topInit.key none
      (SettledBefore [])).Recoverable [] 0 :=
    recoverable_of_hostFinished HostForm.form_finished_nil rfl rfl List.Pairwise.nil
      (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ h => by cases h) hostReceiveRefusedOk_nil 0
  have fresh : (tcpForm topInit.config topInit.key topInit.cookieKey topInit.deviceMtu.val).Recoverable
      [] 0 :=
    (settle_recoverable_iff settleFlushTimeOk_nil 0).mpr
      (recoverable_with_resolution (log := []) .empty calls_fresh)
  obtain ⟨l, timed, finished, kept⟩ :=
    finished_after_drop (meets topInit) start fresh (.Upward (.Transport 6#u8 ackDg))
      (by rintro _ ⟨⟩; trivial)
  obtain ⟨calls, rfl⟩ := calls_of_above_nil kept.above
  have finished := ((settle_finished_iff _).mp finished).1.1
  rw [project_map_base] at finished
  have below := kept.below
  have above := kept.above
  have down : (tcpForm topInit.config topInit.key topInit.cookieKey topInit.deviceMtu.val).madeDown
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

/-- A settlement that does not return does not meet it. -/
theorem failing_settle_refused : ¬ ReleaseWith tcpTakes (fun _ _ _ => fail .panic) := by
  intro claim
  obtain ⟨Rel, starts, meets⟩ := claim topMem top_laws top_counts
  obtain ⟨o, given, start⟩ := starts topInit
  have start := start topHost (Library.ok_inj (given.symm.trans top_starts))
  obtain ⟨_, _, _, returned, -⟩ := (meets topInit).call 0#u64 (.inr (.inl 0#usize)) trivial start
  simp [settlesBy] at returned

/-! ## Changes the theorem does not see -/

section Unchecked

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32}

/-- A settlement that changes nothing keeps the relation of the host that runs, whichever way it
answers. -/
private theorem unchanged_settle_keeps (did : Bool) {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv}
    {h : List LayerEvSettle} (t : Nat) (at_ : Usize)
    (related : TcpRel mem laws config key cookieKey deviceMtu s log h) :
    let r := tcpForm config key cookieKey deviceMtu
    ∃ es, TcpRel mem laws config key cookieKey deviceMtu s (log ++ es)
        (h ++ [.above (.call (.inr (.inl at_))), .up (.answer (.inr (.inl did)))]) ∧
      r.At t es ∧ OnTime r log es t t := by
  obtain ⟨kept, prior, base, named, rest⟩ := related
  cases did with
  | false =>
    refine ⟨[.settleNoop at_.val], ⟨kept_append_settle_noop at_ kept, prior, ?_⟩,
      settle_at_settleNoop _ _, settle_onTime_settleNoop kept.allowed.2 _ _⟩
    rw [project_append, project_settleNoop, List.append_nil]
    exact ⟨base, named.mono (settledBefore_append _), rest⟩
  | true =>
    refine ⟨[.settleClean at_.val], ⟨kept_append_settle_clean at_ kept, prior, ?_⟩,
      settle_at_settleClean _ _, settle_onTime_settleClean kept.allowed.2 _ _⟩
    rw [project_append, project_settleClean, List.append_nil]
    exact ⟨base, named.mono (settledBefore_append _), rest⟩

end Unchecked

private theorem unchanged_settle_accepted (did : Bool) :
    ReleaseWith tcpTakes (fun _ s _ => ok (did, s)) := by
  intro M Bf Rn Rw Ow mem laws counts
  refine ⟨fun c => TcpRel mem laws c.config c.key c.cookieKey c.deviceMtu.val,
    tcp_starts mem laws counts, fun c => ?_⟩
  have runs := tcp_meets_open_resolution_with_settle (mem := mem) (laws := laws) (config := c.config)
    (key := c.key) (cookieKey := c.cookieKey) (deviceMtu := c.deviceMtu.val)
  exact
    { kept := runs.kept
      arrive := runs.arrive
      call := fun now q admitted related => by
        rcases q with q | at_ | ⟨⟩
        · exact runs.call now (.inl q) admitted related
        · obtain ⟨es, after, timed, deadline⟩ := unchanged_settle_keeps did _ at_ related
          exact ⟨.inr (.inl did), _, es, (by simp only [settlesBy, bind_ok]; rfl), after, timed, deadline⟩
        · exact runs.call now (.inr (.inr ())) admitted related
      pull := runs.pull
      header := runs.header
      want := runs.want
      prepare := runs.prepare
      unblocked := runs.unblocked
      wake := runs.wake
      progress := runs.progress }

/-- A settlement that answers `true` for every place and clears nothing meets the release theorem
too. -/
theorem settle_yes_unchecked : ReleaseWith tcpTakes (fun _ s _ => ok (true, s)) :=
  unchanged_settle_accepted true

/-- So does one that answers `false` for every place. -/
theorem settle_no_unchecked : ReleaseWith tcpTakes (fun _ s _ => ok (false, s)) :=
  unchanged_settle_accepted false

end TcpLayerAcceptance
