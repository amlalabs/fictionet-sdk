import TcpLayer.Top.Join.ResolutionMeets
import TcpLayer.Top.Join.ResolutionCallbacks
import TcpLayer.Top.Join.SettleRel
import TcpLayer.Lemmas.ResolutionOnTime
import TcpLayer.Lemmas.Settle.RefitKeeps
import TcpLayer.Lemmas.Settle.SettleKeeps
import TcpLayer.Top.Join.NamesSettle
import TcpLayer.Top.Join.WaitersHeldCalls

/-! The open TCP resolution proof with closed-row settlement and addressed
report pulls. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

theorem OpenResolutionRelWithSettle.start {s : Tcp M Bf Rn Rw Ow}
    (initial : TcpTopInvPlus mem laws config key cookieKey deviceMtu s [] [])
    (untagged : TcpLayerTop.RowsUntagged mem s.rows) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s [] [] := by
  have hbase := OpenResolutionRel.start initial untagged
  obtain ⟨base, named, rest⟩ := hbase
  exact ⟨kept_empty_with_settle (open_resolution_kept ⟨base, named, rest⟩).allowed, [],
    base, named.mono fun _ _ => False.elim, rest⟩

theorem OpenResolutionRelWithSettle.with_too_big {s : Tcp M Bf Rn Rw Ow}
    {log : List TcpSettleEv} {h : List LayerEvSettle}
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h)
    (next : Option fictionet_interface_datagrams.TooBig) :
    OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu
      { s with too_big := next } log h := by
  obtain ⟨hk, hBase, baseRel⟩ := related
  exact ⟨hk, hBase, baseRel.with_too_big next⟩

/-- The one event a settlement of the place `at_` of the host `s` that answered `did` puts in the log, when `sizes`
came with the call. The row at the place decides which. -/
inductive SettleEvent (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (sizes : Option RowPlaces) : Bool → TcpSettleEv → Prop
  /-- It cleared nothing. -/
  | noop : SettleEvent mem s at_ sizes false (.settleNoop at_.val sizes)
  /-- It cleared a row that owed no reset. -/
  | clean {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (shut : row.state = .Closed) (free : row.reset = .None) : SettleEvent mem s at_ sizes true (.settleClean at_.val sizes)
  /-- It gave the reset the row owed to the host, and cleared the row. -/
  | flush {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
      (shut : row.state = .Closed) (owes : row.reset ≠ .None) : SettleEvent mem s at_ sizes true
        (.settleFlush at_.val s.clock.val (tcpNameId { row := at_, generation := row.generation }) sizes)
  /-- It gave the place memory while the last connection there waits. -/
  | waits {memory : RowPlaces} (rests : PlaceRests mem s at_) (came : sizes = some memory) :
      SettleEvent mem s at_ sizes true (.settleWaits at_.val memory)

theorem SettleEvent.settlement {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {sizes : Option RowPlaces} {did : Bool}
    {e : TcpSettleEv} (event : SettleEvent mem s at_ sizes did e) :
    TcpLayerTopJoin.settlement e = some ((at_.val, sizes), did) := by
  cases event with
  | waits _ came => rw [came]; rfl
  | _ => rfl

/-- A settlement clears only its own place, and no place whose connection waits. -/
theorem SettleEvent.clears {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {sizes : Option RowPlaces} {did : Bool}
    {e : TcpSettleEv} (event : SettleEvent mem s at_ sizes did e) {place : Nat} (cleared : e.cleared = some place) :
    did = true ∧ place = at_.val ∧ ¬ PlaceRests mem s at_ := by
  cases event with
  | noop | waits => cases cleared
  | clean read shut | flush read shut =>
    cases cleared
    refine ⟨rfl, rfl, ?_⟩
    rintro ⟨_, read', -, waits⟩
    cases Library.ok_inj (read.symm.trans read')
    exact nomatch (shut :).symm.trans waits

/-- Memory comes only to the settlement's own place. -/
theorem SettleEvent.fits {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {sizes : Option RowPlaces} {did : Bool}
    {e : TcpSettleEv} (event : SettleEvent mem s at_ sizes did e) {place : Nat} (fitted : e.fitted place ≠ none) :
    did = true ∧ place = at_.val := by
  cases event <;> simp_all [TcpSettleEv.fitted]

/-- A place that is cleared holds no connection and owes no reset. -/
private theorem _root_.TcpLayerTopRowsInvPlus.PairsFree.of_cleared {s next : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (free : PairsFree mem s) (step : Cleared mem at_ s next) : PairsFree mem next := by
  intro i j row owing ends slot four slot' owes
  have here : i ≠ at_ := by
    rintro rfl
    rw [show row.state = .Closed from step.closed _ slot] at four
    exact four
  have there : j ≠ at_ := by
    rintro rfl
    rw [step.unowed _ slot'] at owes
    cases owes
  exact free ((step.elsewhere i row here).mp slot) four ((step.elsewhere j owing there).mp slot') owes

private theorem Cleared.connections {s next : Tcp M Bf Rn Rw Ow} {at_ : Usize} (step : Cleared mem at_ s next) :
    ConnectionsStay mem s next := fun i row slot four => by
  by_cases here : i = at_
  · subst here
    rw [show row.state = .Closed from step.closed _ slot] at four
    exact four.elim
  · exact ⟨row, (step.elsewhere i row here).mp slot, four, rfl, rfl, fun past => ⟨past, id⟩⟩

private theorem Cleared.handshakes {s next : Tcp M Bf Rn Rw Ow} {at_ : Usize} {log : List (CallsEv Msg)}
    (step : Cleared mem at_ s next) (known : TcpTop.HandshakesKnown mem s log) : TcpTop.HandshakesKnown mem next log := by
  have kept : ∀ {i row}, SlotSome mem next i row → row.incarnation.state ≠ .Closed → SlotSome mem s i row :=
    fun {i row} slot open_ => (step.elsewhere i row fun here => open_ (step.closed _ (here ▸ slot))).mp slot
  refine ⟨fun i row slot => ?_, fun i row slot state => known.heeds (kept slot (by rw [state]; nofun)) state⟩
  by_cases closed : row.incarnation.state = .Closed
  · intro _; rw [closed]; exact ⟨nofun, nofun⟩
  · exact known.settled (kept slot closed)

private theorem Refitted.handshakes {s next : Tcp M Bf Rn Rw Ow} {at_ : Usize} {log : List (CallsEv Msg)}
    (step : Refitted mem at_ s next) (known : TcpTop.HandshakesKnown mem s log) : TcpTop.HandshakesKnown mem next log := by
  constructor <;> intro i row slot <;> obtain ⟨_, prior, rfl | ⟨-, _, _, _, rfl⟩⟩ := step.rows.back i row slot
  exacts [known.settled prior, (known.settled prior :), known.heeds prior, (known.heeds prior :)]

/-- A settlement (`Tcp::settle`, `Tcp::refit`) preserves
`OpenResolutionRelWithSettle` at any call time `now`, with one event of its own. -/
theorem tcp_settle_keeps_open_resolution
    {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (now : U64) (at_ : Usize) {sizes : Option RowPlaces} (sized : SettleSized mem memoryOf sizes)
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ did next e, settleWith mem memoryOf s at_ sizes = ok (did, next) ∧ SettleEvent mem s at_ sizes did e ∧
      OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next
        (log ++ [e]) (h ++ [.above (.call (.inr (.inl (at_, sizes)))), .up (.answer (.inr (.inl did)))]) ∧
      r.At (r.clock log now) [e] ∧
      OnTime r log [e] (r.clock log now) (r.clock log now) := by
  intro r
  obtain ⟨hk, hBase, before, named, waits, trace, -, accounted, held, lost, skips, leads⟩ := related
  obtain ⟨did, next, es, run, clock, same, adds, keeps⟩ := TcpLayerSettle.settleWith_step at_ sized before
  have latest : s.clock.val = r.latest log := by
    rw [before.clock_inv.clock_eq, settle_latest_eq hk.allowed.2]
    exact ((resolution_latest (project log)).trans (strict_latest (project log))).symm
  obtain ⟨e, event, base, fitted⟩ : ∃ e, SettleEvent mem s at_ sizes did e ∧ e.toBase = es ∧
      ∀ slot, e.fitted slot = if at_.val = slot then (if did then sizes else none) else none := by
    rcases adds with (_ | ⟨read, shut, free⟩ | ⟨read, shut, owes⟩) | ⟨rfl, given, rests, rfl⟩
    · exact ⟨_, .noop, rfl, by simp [TcpSettleEv.fitted]⟩
    · exact ⟨_, .clean read shut free, rfl, by simp [TcpSettleEv.fitted]⟩
    · exact ⟨_, .flush read shut owes, by rw [← before.clock_inv.clock_eq]; rfl, by simp [TcpSettleEv.fitted]⟩
    · obtain ⟨memory, rfl⟩ := Option.isSome_iff_exists.mp given
      exact ⟨_, .waits rests rfl, rfl, by simp [TcpSettleEv.fitted]⟩
  have hostless : toHostLog es = [] := adds.elim (·.hostless) fun waits => waits.2.2.2 ▸ rfl
  have quiet : (∀ x ∈ es, x.sizeQuiet = true) ∧ (∀ x ∈ es, x.callQuiet = true) ∧ resolutions es = [] ∧
      SendsNoText es ∧ NoSyn es = true ∧ TcpLayerTopTimersRowUnsentCond.LossesDue es ∧
      (∀ x ∈ es, ∀ nm, opens nm x = false) ∧ ∀ token nm, CallsEv.resolution (.waiting token (some nm)) ∉ es := by
    rcases adds with (_ | _ | _) | ⟨-, -, -, rfl⟩ <;> simp [NoSyn, opens, CallsEv.sizeQuiet, CallsEv.callQuiet, resolutions,
      SendsNoText,
      hostless, TcpLayerTopTimersRowUnsentCond.LossesDue, TcpLayerTopTimersRowUnsentCond.LossDue]
  obtain ⟨sizeQuiet, callQuiet, unresolved, textless, synless, lossless, unopened, waitless⟩ := quiet
  have resized := resized_after config log (base ▸ hostless) fitted
  have after := keeps _ resized
  have buffers := resized.sameFor deviceMtu
  have hosts : toHostLog (project log ++ es) = toHostLog (project log) := by
    rw [toHostLog_append, hostless, List.append_nil]
  obtain ⟨_, -, rows, -⟩ := before.witness
  obtain ⟨cleared, returns, known⟩ : (RowsKept mem s next ∨ Cleared mem at_ s next ∧ e.cleared = some at_.val) ∧
      ClearsWaits mem s next es ∧ TcpTop.HandshakesKnown mem next (project log) := by
    rcases settle_rows laws (rows.1.count_ok.imp fun _ found => found.1) run with
      ⟨-, rfl, -⟩ | ⟨rfl, cleared, row, read, shut, -⟩ | ⟨-, -, -, step⟩
    · exact ⟨.inl (.refl _), .of_rows rfl, leads.known⟩
    · refine ⟨.inr ⟨cleared, ?_⟩, cleared.clearsWaits, cleared.handshakes leads.known⟩
      cases event with
      | clean | flush => rfl
      | waits rests =>
        obtain ⟨_, read', -, waits⟩ := rests
        cases Library.ok_inj (read.symm.trans read')
        exact nomatch (shut :).symm.trans waits
    · refine ⟨.inl step.kept, .of_stable (step.rows.mono fun _ _ _ same => ?_), step.handshakes leads.known⟩
      obtain rfl | ⟨-, _, _, _, rfl⟩ := same <;> rfl
  -- The names of the cleared place count as settled from here on.
  have names_ : NamesOk mem (SettledBefore (log ++ [e])) next (project log ++ es) := by
    have kept := TcpLayerSettle.kept_resized buffers before.kept
    have opened := named.opened.of_hostless hostless
    rcases cleared with rows | ⟨cleared, clears⟩
    · exact (named.of_quiet (xs := []) (lasting_settledBefore log) kept (by rw [List.append_nil]; exact after.kept)
        after.only_logged nofun rows.holders opened).mono (settledBefore_append _)
    · refine (named.of_cleared (lasting_settledBefore log) kept after.kept after.only_logged (fun i member => ?_) cleared
        opened).mono (settledBefore_of_clear clears)
      obtain ⟨_, -, rows', -⟩ := after.witness
      exact absurd (rows'.1.gen_mono i 0#u64 member).1 (by decide)
  have grown : project (log ++ [e]) = project log ++ es := by rw [project_append, ← base]; simp [project]
  have related : OpenResolutionRelOf mem laws (config.after (log ++ [e])) key cookieKey deviceMtu
      (SettledBefore (log ++ [e])) next (project (log ++ [e])) hBase := by
    rw [grown]
    refine ⟨after, names_, waits, by rwa [resolutions_append, unresolved, List.append_nil], .of_kept after,
      TcpLayerSettle.settle_waiters_accounted laws accounted run, held.of_settle waitless rows.1.gen_mono (cleared.imp_right And.left) returns,
      lost.append lossless, ?_, ?_⟩
    · exact SameFor.sackedSkip (by rw [hosts]; exact buffers)
        (fun nm member => by rw [TcpHostConfig.runs, TcpHostConfig.runs, resized.kept nm (hosts ▸ member)])
        (skips.append before textless)
    · exact ⟨cleared.elim (leads.free.of_rows rows.1.unique_tcb ·.pairs) (leads.free.of_cleared ·.1),
        leads.syns.append (.of_noSyn synless), leads.waits.kept before (after.host_queue.owed_match.imp fun _ => And.left)
          unopened (TcpLayerSettle.settleWith_queue laws run) (cleared.elim (·.connections) (·.1.connections)),
        known.of_hosts hosts⟩
  have allowed := (open_resolution_kept related).allowed
  have times : SettleFlushTimeOk (log ++ [e]) := by
    cases event with
    | noop => exact (settleFlushTimeOk_append_settleNoop ..).mpr hk.allowed.2
    | clean => exact (settleFlushTimeOk_append_settleClean ..).mpr hk.allowed.2
    | waits => exact (settleFlushTimeOk_append_settleWaits ..).mpr hk.allowed.2
    | flush =>
      exact (settleFlushTimeOk_append_settleFlush ..).mpr
        ⟨hk.allowed.2, (latest.trans (openResolutionFormWithSettle_latest log)).le⟩
  refine ⟨did, next, e, run, event, ⟨kept_append_settle event.settlement hk ⟨allowed, times⟩, hBase, related⟩,
    settle_at event.settlement, settle_onTime_of hk.allowed.2 times fun ⟨rest, own, later, finished, _⟩ =>
      recoverable_open related.1 allowed (form_recoverable_strict ?_ related.2.1.refused)⟩
  rw [grown]
  exact TcpLayerSettle.settle_recoverable before after hostless sizeQuiet callQuiet buffers clock
    (latest ▸ Nat.le_max_right _ _) (form_recoverable_weaken ⟨rest, own, later, finished⟩)

/-- A call of the application keeps `OpenResolutionRelWithSettle`. -/
theorem call_keeps_open_resolution {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (now : U64) {q : HostQ} (admits : tcpAdmits deviceMtu q)
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ x next es, inPlaceCall mem s now q = ok (x, next) ∧
      OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next (log ++ es)
        (h ++ [.above (.call (.inl q)), .up (.answer (.inl x))]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) := by
  intro r
  obtain ⟨kept, prior, before⟩ := related
  obtain ⟨x, next, es, run, after, timed, deadline⟩ :=
    (tcp_meets_open_resolution (lasting_settledBefore log)).call now q admits before
  refine ⟨x, next, es.map TcpSettleEv.base, run, step_base kept before after, ?_, ?_⟩
  · rw [settle_clock_eq kept.allowed.2]; exact settle_at_map_base timed
  · rw [settle_clock_eq kept.allowed.2]; exact settle_onTime_of_base kept.allowed.2 deadline

/-- A pull of the host's next record keeps `OpenResolutionRelWithSettle`, and so does the refusal of that record by the
layer above. -/
theorem pull_keeps_open_resolution {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}
    (now : U64) (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    let Rel := OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu
    ∃ p s' es, (tcpTakes mem).pull s now = ok (p, s') ∧ Rel s' (log ++ es) (h ++ pulled p) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) ∧
      ∀ x, p = .Up x → ∀ why, ∃ s'' es', (tcpTakes mem).refused s' now why = ok s'' ∧
        Rel s'' (log ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (log ++ es) now) es' ∧
        OnTime r (log ++ es) es' (r.clock (log ++ es) now) (r.clock (log ++ es) now) := by
  intro r Rel
  obtain ⟨hk, hBase, baseRel⟩ := related
  obtain ⟨p, s', es, hrun, baseAfter, hat, hon, href⟩ := (tcp_meets_open_resolution (lasting_settledBefore log)).pull now baseRel
  have afterRel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s'
      (log ++ es.map TcpSettleEv.base) (h ++ pulled p) := by
    simpa only [liftEv_pulled] using step_base hk baseRel baseAfter
  refine ⟨p, s', es.map TcpSettleEv.base, hrun, afterRel, ?_, ?_, ?_⟩
  · rw [settle_clock_eq hk.allowed.2]; exact settle_at_map_base hat
  · rw [settle_clock_eq hk.allowed.2]; exact settle_onTime_of_base hk.allowed.2 hon
  · intro x hp why
    subst p
    obtain ⟨s'', es', hrun', baseAfter', hat', hon'⟩ := href x rfl why trivial
    have baseAfter1 : OpenResolutionRelOf mem laws (config.after (log ++ es.map TcpSettleEv.base)) key cookieKey deviceMtu (SettledBefore (log ++ es.map TcpSettleEv.base)) s''
        (project (log ++ es.map TcpSettleEv.base) ++ es')
        ((hBase ++ pulled (.Up x)) ++ [.above (.refusal why)]) := by
      simpa only [project_append, project_map_base, settledBefore_append_base, after_append_base, pulled, List.append_assoc,
        List.singleton_append] using baseAfter'
    have baseMid : OpenResolutionRelOf mem laws (config.after (log ++ es.map TcpSettleEv.base)) key cookieKey deviceMtu (SettledBefore (log ++ es.map TcpSettleEv.base)) s'
        (project (log ++ es.map TcpSettleEv.base)) (hBase ++ pulled (.Up x)) := by
      simpa only [project_append, project_map_base, settledBefore_append_base, after_append_base] using baseAfter
    have nextRel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s''
        (log ++ es.map TcpSettleEv.base ++ es'.map TcpSettleEv.base)
        (h ++ [.up (.record x), .above (.refusal why)]) := by
      simpa only [pulled, liftEv, liftAsked, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append] using step_base afterRel.1 baseMid baseAfter1
    have hok' := afterRel.1.allowed.2
    refine ⟨s'', es'.map TcpSettleEv.base, hrun', nextRel, ?_, ?_⟩
    · rw [settle_clock_eq hok', project_append, project_map_base, settledBefore_append_base, after_append_base]
      exact settle_at_map_base hat'
    · rw [settle_clock_eq hok']
      have hon1 : OnTime (openResolutionForm (config.after (log ++ es.map TcpSettleEv.base)) deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base)))
          (project (log ++ es.map TcpSettleEv.base)) es'
          ((openResolutionForm (config.after (log ++ es.map TcpSettleEv.base)) deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
            (project (log ++ es.map TcpSettleEv.base)) now)
          ((openResolutionForm (config.after (log ++ es.map TcpSettleEv.base)) deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
            (project (log ++ es.map TcpSettleEv.base)) now) := by
        simpa only [project_append, project_map_base, settledBefore_append_base, after_append_base] using hon'
      exact settle_onTime_of_base hok' hon1

/-- Ordinary host calls, settlements and report pulls keep the open TCP
resolution relation. -/
theorem tcp_meets_open_resolution_with_settle :
    MeetsRfc (tcpTakes mem) (tcpHostApiWithSettleOn mem memoryOf deviceMtu)
      (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle
      TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True)
      (OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu)
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) := by
  have each := fun log => tcp_meets_open_resolution (mem := mem) (laws := laws) (config := config.after log)
    (key := key) (cookieKey := cookieKey) (deviceMtu := deviceMtu) (lasting_settledBefore log)
  refine {
    kept := fun rel => rel.1
    arrive := ?_
    call := ?_
    pull := ?_
    header := ?_
    want := ?_
    prepare := ?_
    unblocked := ?_
    wake := ?_
    progress := ?_ }
  · intro s log h now b rel evidence
    have base := each log
    obtain ⟨hk, hBase, baseRel⟩ := rel
    obtain ⟨a, s', hrun, hhands, hsteps⟩ := base.arrive now b baseRel evidence
    have hdone := TcpEffect.takes_arrive_answer_done hrun
    subst a
    refine ⟨.Done, s', hrun, hhands, ?_⟩
    rcases hsteps with delivered | untaken
    · obtain ⟨es, hactive, hat, hon, _, _⟩ := delivered
      have baseAfter : OpenResolutionRelOf mem laws (config.after log) key cookieKey deviceMtu (SettledBefore log) s'
          (project log ++ es) (hBase ++ [.below b]) :=
        hactive (by intro hc; cases hc)
      refine Or.inl ⟨es.map TcpSettleEv.base,
        (fun _ => step_base hk baseRel baseAfter), ?_, ?_, (fun hc => by cases hc),
        (fun _ hc => by cases hc)⟩
      · rw [settle_clock_eq hk.allowed.2]; exact settle_at_map_base hat
      · rw [settle_clock_eq hk.allowed.2]; exact settle_onTime_of_base hk.allowed.2 hon
    · obtain ⟨_, howes, hctrl, es, baseAfter, hat, hon⟩ := untaken
      refine Or.inr ⟨rfl, howes, hctrl, es.map TcpSettleEv.base,
        step_base hk baseRel baseAfter, ?_, ?_⟩
      · rw [settle_clock_eq hk.allowed.2]; exact settle_at_map_base hat
      · rw [settle_clock_eq hk.allowed.2]; exact settle_onTime_of_base hk.allowed.2 hon
  · intro s log h now q admits rel
    have base := each log
    cases q with
    | inl q₀ =>
      obtain ⟨x, s', es, run, after, timed, deadline⟩ := call_keeps_open_resolution now admits rel
      refine ⟨.inl x, s', es, ?_, after, timed, deadline⟩
      dsimp only [tcpHostApiWithSettleOn]
      rw [run, bind_ok]
      rfl
    | inr internal =>
      cases internal with
      | inl asked =>
        obtain ⟨at_, sizes⟩ := asked
        obtain ⟨did, next, e, hrun, -, nextRel, hat, hon⟩ :=
          tcp_settle_keeps_open_resolution now at_ admits rel
        have hcall : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call s now (.inr (.inl (at_, sizes))) =
            ok (.inr (.inl did), next) := by
          dsimp only [tcpHostApiWithSettleOn]
          rw [hrun, bind_ok]
          rfl
        exact ⟨.inr (.inl did), next, [e], hcall, nextRel, hat, hon⟩
      | inr request =>
        cases request
        obtain ⟨kept, prior, before⟩ := rel
        obtain ⟨report, next, es, hread, after, timed, deadline, _⟩ := base.pull now before
        refine ⟨.inr (.inr report), next, addressedReportEvents report es, ?_, ?_, ?_, ?_⟩
        · dsimp only [tcpHostApiWithSettleOn]
          dsimp only [tcpTakes] at hread
          rw [hread, bind_ok]
          rfl
        · exact ⟨kept_append_addressed_pull kept (open_resolution_kept before) (open_resolution_kept after),
            prior ++ pulled report, by simpa only [project_append, project_addressedReportEvents, settledBefore_append_report, after_append_report] using after⟩
        · rw [settle_clock_eq kept.allowed.2]; exact settle_at_report (settled := SettledBefore log) report timed
        · rw [settle_clock_eq kept.allowed.2]; exact settle_onTime_report kept.allowed.2 report deadline
  · intro s log h now rel
    obtain ⟨p, next, es, run, after, timed, onTime, refused⟩ := pull_keeps_open_resolution now rel
    exact ⟨p, next, es, run, after, timed, onTime, fun x up why _ => refused x up why⟩
  · intro s log h rq _
    have base := each log
    cases rq
  · intro s log h now rq _
    have base := each log
    cases rq
  · intro s log h now rel
    have base := each log
    obtain ⟨hk, hBase, baseRel⟩ := rel
    obtain ⟨o, prepared, es, hread, basePrep, hat, hsend, hquiet⟩ := base.prepare now baseRel
    have prepRel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu prepared
        (log ++ es.map TcpSettleEv.base) h := by
      have h0 := step_base hk baseRel (xs := []) (by simpa only [List.append_nil] using basePrep)
      simpa only [List.map_nil, List.append_nil] using h0
    have basePrepProj : OpenResolutionRelOf mem laws (config.after (log ++ es.map TcpSettleEv.base)) key cookieKey deviceMtu (SettledBefore (log ++ es.map TcpSettleEv.base)) prepared
        (project (log ++ es.map TcpSettleEv.base)) hBase := by
      simpa only [project_append, project_map_base, settledBefore_append_base, after_append_base] using basePrep
    have hok' := prepRel.1.allowed.2
    refine ⟨o, prepared, es.map TcpSettleEv.base, hread, prepRel, ?_, ?_, ?_⟩
    · rw [settle_clock_eq hk.allowed.2]; exact settle_at_map_base hat
    · intro hd ho
      subst o
      obtain ⟨hbound, hsized, hon, hemit, hunsent, hdef⟩ := hsend hd rfl
      refine ⟨hbound, hsized, ?_, ?_, ?_, ?_⟩
      · rw [settle_clock_eq hk.allowed.2]; exact settle_onTime_of_base hk.allowed.2 hon
      · intro out hlen
        obtain ⟨s'', out', es', hrun, hlen', baseAfter, hat', hon'⟩ := hemit out hlen
        have baseAfterProj : OpenResolutionRelOf mem laws (config.after (log ++ es.map TcpSettleEv.base)) key cookieKey deviceMtu (SettledBefore (log ++ es.map TcpSettleEv.base)) s''
            (project (log ++ es.map TcpSettleEv.base) ++ es')
            (hBase ++ [.down (.unit hd.requested out'.val)]) := by
          simpa only [project_append, project_map_base, settledBefore_append_base, after_append_base] using baseAfter
        refine ⟨s'', out', es'.map TcpSettleEv.base, hrun, hlen',
          step_base prepRel.1 basePrepProj baseAfterProj, ?_, ?_⟩
        · rw [settle_clock_eq hok', project_append, project_map_base, settledBefore_append_base, after_append_base]
          exact settle_at_map_base hat'
        · rw [settle_clock_eq hok']
          have hon1 : OnTime (openResolutionForm (config.after (log ++ es.map TcpSettleEv.base)) deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base)))
              (project (log ++ es.map TcpSettleEv.base)) es'
              ((openResolutionForm (config.after (log ++ es.map TcpSettleEv.base)) deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
                (project (log ++ es.map TcpSettleEv.base)) now)
              ((openResolutionForm (config.after (log ++ es.map TcpSettleEv.base)) deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
                (project (log ++ es.map TcpSettleEv.base)) now) := by
            simpa only [project_append, project_map_base, settledBefore_append_base, after_append_base] using hon'
          exact settle_onTime_of_base hok' hon1
      · intro f
        obtain ⟨s'', es', hrun, baseAfter, hat', hon'⟩ := hunsent f
        have baseAfterProj : OpenResolutionRelOf mem laws (config.after (log ++ es.map TcpSettleEv.base)) key cookieKey deviceMtu (SettledBefore (log ++ es.map TcpSettleEv.base)) s''
            (project (log ++ es.map TcpSettleEv.base) ++ es')
            (hBase ++ [.down (.request hd.requested), .unsent f]) := by
          simpa only [project_append, project_map_base, settledBefore_append_base, after_append_base] using baseAfter
        refine ⟨s'', es'.map TcpSettleEv.base, hrun,
          step_base prepRel.1 basePrepProj baseAfterProj, ?_, ?_⟩
        · rw [settle_clock_eq hok', project_append, project_map_base, settledBefore_append_base, after_append_base]
          exact settle_at_map_base hat'
        · rw [settle_clock_eq hok']
          have hon1 : OnTime (openResolutionForm (config.after (log ++ es.map TcpSettleEv.base)) deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base)))
              (project (log ++ es.map TcpSettleEv.base)) es'
              ((openResolutionForm (config.after (log ++ es.map TcpSettleEv.base)) deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
                (project (log ++ es.map TcpSettleEv.base)) now)
              ((openResolutionForm (config.after (log ++ es.map TcpSettleEv.base)) deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
                (project (log ++ es.map TcpSettleEv.base)) now) := by
            simpa only [project_append, project_map_base, settledBefore_append_base, after_append_base] using hon'
          exact settle_onTime_of_base hok' hon1
      · obtain ⟨s'', es', hrun, ⟨baseAfter, hdefers⟩, hat', hon'⟩ := hdef
        have baseAfterProj : OpenResolutionRelOf mem laws (config.after (log ++ es.map TcpSettleEv.base)) key cookieKey deviceMtu (SettledBefore (log ++ es.map TcpSettleEv.base)) s''
            (project (log ++ es.map TcpSettleEv.base) ++ es')
            (hBase ++ [.deferred (callTime now)]) := by
          simpa only [project_append, project_map_base, settledBefore_append_base, after_append_base] using baseAfter
        refine ⟨s'', es'.map TcpSettleEv.base, hrun,
          ⟨step_base prepRel.1 basePrepProj baseAfterProj, ?_⟩, ?_, ?_⟩
        · rcases hdefers with hnone | ⟨d, rfl, hdefD, htimeD, hwaitsD⟩
          · exact Or.inl fun e he => by
              obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
              exact hnone e₀ he₀
          · refine Or.inr ⟨.base d, rfl, hdefD, ?_, ?_⟩
            · rw [settle_clock_eq hok', project_append, project_map_base, settledBefore_append_base, after_append_base]
              exact htimeD
            · intro e hw
              cases e with
              | base e₀ => exact settle_asks_base (settled := SettledBefore log) (hwaitsD e₀ hw)
              | settleNoop | settleClean | settleFlush | settleWaits | pullReport => cases hw
        · rw [settle_clock_eq hok', project_append, project_map_base, settledBefore_append_base, after_append_base]
          exact settle_at_map_base hat'
        · rw [settle_clock_eq hok']
          have hon1 : OnTime (openResolutionForm (config.after (log ++ es.map TcpSettleEv.base)) deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base)))
              (project (log ++ es.map TcpSettleEv.base)) es'
              ((openResolutionForm (config.after (log ++ es.map TcpSettleEv.base)) deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
                (project (log ++ es.map TcpSettleEv.base)) now)
              ((openResolutionForm (config.after (log ++ es.map TcpSettleEv.base)) deviceMtu key cookieKey (SettledBefore (log ++ es.map TcpSettleEv.base))).clock
                (project (log ++ es.map TcpSettleEv.base)) now) := by
            simpa only [project_append, project_map_base, settledBefore_append_base, after_append_base] using hon'
          exact settle_onTime_of_base hok' hon1
    · intro ho
      subst o
      obtain ⟨hon, hdone⟩ := hquiet rfl
      refine ⟨?_, fun hnothing => ?_⟩
      · rw [settle_clock_eq hk.allowed.2]
        exact settle_onTime_of_base hk.allowed.2 hon
      · obtain ⟨hdue, hfin⟩ := hdone hnothing
        refine ⟨fun w hw hlt => ?_, fun w hw hmax hrec => ?_⟩
        · rw [settle_clock_eq hk.allowed.2] at hlt ⊢
          rw [settle_due_iff, project_append, project_map_base, settledBefore_append_base, after_append_base]
          exact hdue w hw hlt
        · rw [settle_latest_eq hok', settle_recoverable_iff hok',
            project_append, project_map_base, settledBefore_append_base, after_append_base] at hrec
          have hfinBase := hfin w hw hmax hrec
          change (openResolutionFormWithSettle config deviceMtu key cookieKey).Finished
            (log ++ es.map TcpSettleEv.base)
          rw [settle_finished_iff, project_append, project_map_base, settledBefore_append_base, after_append_base]
          exact ⟨hfinBase, hok'⟩
  · intro s log h rel
    have base := each log
    obtain ⟨hk, hBase, baseRel⟩ := rel
    obtain ⟨s', hrun, baseAfter⟩ := base.unblocked baseRel
    exact ⟨s', hrun, hk, hBase, baseAfter⟩
  · intro s log h rel
    have base := each log
    obtain ⟨hk, hBase, baseRel⟩ := rel
    obtain ⟨w, hrun, hdead⟩ := base.wake baseRel
    refine ⟨w, hrun, fun hrec t hmiss => ?_⟩
    rw [settle_latest_eq hk.allowed.2, settle_recoverable_iff hk.allowed.2] at hrec
    exact hdead hrec t (fun hrecT => hmiss ((settle_recoverable_iff hk.allowed.2 t).mpr hrecT))
  · have steps (log : List TcpSettleEv) := (TcpLayerTopAssemblyDischarges.phaseFourTimersPlus (mem := mem) (laws := laws)
      (config := config.after log) (key := key) (cookieKey := cookieKey) (deviceMtu := deviceMtu)).progress_step
    refine ⟨TcpLayerTopTimersProgress.rank, TcpLayerNoHangs.nhWork mem 0#u64,
      fun now s' rel => ?_, fun now s' rel => ?_, fun now s' rel => ?_, fun now s' s'' w rel => ?_,
      fun now hd s' out s'' out' rel => ?_, fun now hd s' f s'' rel => ?_⟩ <;> obtain ⟨kept, _, base, -⟩ := rel
    · exact (steps _).1 now s' base
    · exact (steps _).2.1 now s' base
    · exact (steps _).2.2.1 now s' base
    · rw [settle_clock_host kept.allowed.2]
      exact (steps _).2.2.2.1 now s' s'' w base
    · exact (steps _).2.2.2.2.1 now hd s' out s'' out' base
    · exact (steps _).2.2.2.2.2 now hd s' f s'' base

/-- A failed resolution (`failed_v6`) keeps `OpenResolutionRelWithSettle`. Its event has no time, and
every deadline that could still be met before it can be met after it. -/
theorem tcp_resolution_failed_with_settle {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv}
    {h : List LayerEvSettle} (now : U64) (token : U128) (nonzero : token ≠ 0#u128)
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ next es, (tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next (log ++ es)
        (h ++ [.failed token.val]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) := by
  intro r
  obtain ⟨hk, hBase, baseRel⟩ := related
  obtain ⟨next, names, run, -, after⟩ := baseRel.failed (lasting_settledBefore log) now token nonzero
  refine ⟨next, [CallsEv.resolution (.failed token.val names)].map TcpSettleEv.base, run,
    step_base hk baseRel after, settle_at_map_base (config' := config.after log) (settled := SettledBefore log) ?_,
    settle_onTime_of_base hk.allowed.2 ?_⟩
  · intro e member t timed
    obtain rfl := List.mem_singleton.mp member
    cases timed
  · rw [settle_clock_eq hk.allowed.2]
    exact after.onTime (onTime_resolution (open_resolution_kept after).allowed.1
      (by rw [← resolution_latest]; exact Nat.le_max_right _ _))

/-- A segment put off for want of the next hop's IPv6 address (`waiting_for_v6`, then `deferred`) keeps
`OpenResolutionRelWithSettle`. Its events are at the clock of the call, and every deadline that could
still be met before them can be met after them. -/
theorem tcp_resolution_waiting_with_settle
    (prepareKeeps : ∀ {config s log crossed} (now : U64),
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s log crossed →
      ∃ out next events, (tcpTakes mem).LayerInst.prepare s now = ok (out, next) ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu next (log ++ events) crossed)
    {s offered : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {prior h : List LayerEvSettle} {now : U64}
    {hd : fictionet_core.layer.Header Rd} (token : U128) (nonzero : token ≠ 0#u128)
    (before : ∃ log, OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log prior)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, offered))
    (related : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu offered log h) :
    let r := openResolutionFormWithSettle config deviceMtu key cookieKey
    ∃ marked next es, (tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu next (log ++ es)
        (h ++ [.waiting token.val, .deferred (callTime now)]) ∧
      r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now) := by
  intro r
  obtain ⟨priorLog, _, _, priorBase⟩ := before
  obtain ⟨hk, hBase, readyBase⟩ := related
  obtain ⟨marked, next, events, record, waitRun, deferRun, -, kept, timed, onTime⟩ :=
    waiting_v6_extends_resolution_trace prepareKeeps token nonzero
      ⟨project priorLog, priorBase.1⟩ prepared readyBase (lasting_settledBefore log)
  have baseAfter : OpenResolutionRelOf mem laws (config.after log) key cookieKey deviceMtu (SettledBefore log) next
      (project log ++ (events ++ [.resolution (.waiting token.val record)]))
      (hBase ++ [.waiting token.val, .deferred (callTime now)]) := by
    simpa only [List.append_assoc] using kept
  refine ⟨marked, next, _, waitRun, deferRun, step_base hk readyBase baseAfter, ?_, ?_⟩
  · rw [settle_clock_eq hk.allowed.2]
    exact settle_at_map_base (settled := SettledBefore log) timed
  · rw [settle_clock_eq hk.allowed.2]
    exact settle_onTime_of_base hk.allowed.2 onTime

#print axioms OpenResolutionRelWithSettle.start
#print axioms OpenResolutionRelWithSettle.with_too_big
#print axioms tcp_settle_keeps_open_resolution
#print axioms tcp_meets_open_resolution_with_settle
#print axioms tcp_resolution_failed_with_settle
#print axioms tcp_resolution_waiting_with_settle

end TcpLayerTopJoin
