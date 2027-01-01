import LayerTcpAcceptance.SettledGone
import LayerTcpAcceptance.StartedHost

/-! # TCP meets the form in which settled names stay unknown -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h xs : List LayerEvSettle}

theorem GivesRel.kept (given : GivesRel mem laws config key cookieKey deviceMtu s l h) :
    Kept (settleForm config key cookieKey deviceMtu) tcpReadingWithSettle l h := by
  obtain ⟨rel, -, gone, -⟩ := given
  have kept := rel.1
  obtain ⟨-, _, base, named, -⟩ := rel
  exact ⟨⟨kept.allowed, base.only_logged.nothing_reclaimed, gone, named.opened⟩, kept.below, kept.above, kept.up, kept.down⟩

/-- Every step the program does not ask for keeps the rows' names. -/
private theorem quiet_none {h xs : List LayerEvSettle} (none_ : tookAbove tcpReadingWithSettle h xs = []) :
    ∀ a ∈ tookAbove tcpReadingWithSettle h xs, a = .base (.call 0 .abort) ∨ a = .pullReport :=
  fun a member => by rw [none_] at member; cases member

private theorem tookAbove_pulled {h : List LayerEvSettle} (p : fictionet_core.layer.Pulled Ab) :
    tookAbove tcpReadingWithSettle h (pulled p) = [] := by cases p <;> rfl

/-- What `prepare` leaves is the state of a base step, so the row an `emit`, `unsent` or `deferred`
commits is the one it prepared. -/
private theorem prepared_base (rel : OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s l h)
    {now : U64} {o} (read : (tcpTakes mem).LayerInst.prepare s now = ok (o, s')) :
    ∃ log hBase es₀, TcpTopRel mem laws (config.after l) key cookieKey deviceMtu s log hBase ∧
      TcpTopRel mem laws (config.after l) key cookieKey deviceMtu s' (log ++ es₀) hBase := by
  obtain ⟨-, hBase, base⟩ := rel
  obtain ⟨_, _, es₀, read', kept, -⟩ := (tcp_meets_open_resolution (lasting_settledBefore l)).prepare now base
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (read'.symm.trans read)
  exact ⟨_, hBase, es₀, base.1.toRel, kept.1.toRel⟩

theorem settleForm_latest (l : List TcpSettleEv) :
    (settleForm config key cookieKey deviceMtu).latest l = (tcpForm config key cookieKey deviceMtu).latest l := by
  induction l with
  | nil => rfl
  | cons e rest ih => exact congrArg (max _) ih

theorem settleForm_clock (l : List TcpSettleEv) (now : U64) :
    (settleForm config key cookieKey deviceMtu).clock l now = (tcpForm config key cookieKey deviceMtu).clock l now :=
  congrArg (max _) (settleForm_latest l)

/-- A call of the application. -/
theorem GivesRel.call (given : GivesRel mem laws config key cookieKey deviceMtu s l h) (now : U64) {q : HostQ}
    (admits : tcpAdmits deviceMtu q) :
    let r := settleForm config key cookieKey deviceMtu
    ∃ x next es, inPlaceCall mem s now q = ok (x, next) ∧
      GivesRel mem laws config key cookieKey deviceMtu next (l ++ es)
        (h ++ [.above (.call (.inl q)), .up (.answer (.inl x))]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨x, next, es, run, rel, at_, onTime⟩ := call_keeps_open_resolution now admits given.1
  dsimp only
  rw [settleForm_clock]
  exact ⟨x, next, es, run, given.of_call run rel, at_, onTime⟩

/-- The release theorem of TCP over `settleForm`: no connection is ended for resources, and a name
given up with its place stays unknown. -/
theorem tcp_meets_settle_form :
    MeetsRfc (tcpTakes mem) (tcpHostApiWithSettleOn mem memoryOf deviceMtu) (settleForm config key cookieKey deviceMtu)
      tcpReadingWithSettle TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True)
      (GivesRel mem laws config key cookieKey deviceMtu)
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) := by
  have base := tcp_meets_open_resolution_with_settle (mem := mem) (memoryOf := memoryOf) (laws := laws) (config := config)
    (key := key) (cookieKey := cookieKey) (deviceMtu := deviceMtu)
  refine {
    kept := GivesRel.kept
    arrive := fun {s l h} now b given evidence => ?_
    call := fun {s l h} now q admits given => ?_
    pull := fun {s l h} now given => ?_
    header := fun rq _ => nomatch rq
    want := fun _ rq _ => nomatch rq
    prepare := fun {s l h} now given => ?_
    unblocked := fun {s l h} given => ?_
    wake := fun {s l h} given => ?_
    progress := ?_ }
  all_goals try simp only [settleForm_clock]
  · obtain ⟨a, s', run, hands, steps⟩ := base.arrive now b given.1 evidence
    have done := TcpEffect.takes_arrive_answer_done run
    subst a
    have rows : HoldersKept mem s s' := ((RowsKept.refl s).of_arrive (laws := laws) run).holders
    refine ⟨.Done, s', run, hands, steps.imp ?_ ?_⟩
    · rintro ⟨es, rel, at_, onTime, -, -⟩
      exact ⟨es, fun taken => given.of_quiet (rel taken) rows (quiet_none rfl), at_, onTime, nofun, nofun⟩
    · rintro ⟨_, owes, control, es, rel, at_, onTime⟩
      exact ⟨rfl, owes, control, es, given.of_quiet rel rows (quiet_none rfl), at_, onTime⟩
  · rcases q with q | ⟨place, sizes⟩ | ⟨⟩
    case inr.inl =>
      obtain ⟨did, s', e, run, event, rel, at_, onTime⟩ := tcp_settle_keeps_open_resolution now place admits given.1
      exact ⟨_, s', [e], by dsimp only [tcpHostApiWithSettleOn]; rw [run, bind_ok]; rfl, given.of_settle run event rel, at_, onTime⟩
    all_goals
      obtain ⟨x, s', es, run, rel, at_, onTime⟩ := base.call now _ admits given.1
      refine ⟨x, s', es, run, ?_, at_, onTime⟩
      dsimp only [tcpHostApiWithSettleOn] at run
      obtain ⟨⟨answer, _⟩, call, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    · exact given.of_call call rel
    · exact given.of_quiet rel ((RowsKept.refl s).of_pull laws call).holders
        fun a member => .inr (by simpa [tookAbove, tcpReadingWithSettle] using member)
  · obtain ⟨p, s', es, run, rel, at_, onTime, refused⟩ := base.pull now given.1
    have after := given.of_quiet rel ((RowsKept.refl s).of_pull laws run).holders
      (quiet_none (tookAbove_pulled p))
    refine ⟨p, s', es, run, after, at_, onTime, fun x up why back => ?_⟩
    obtain ⟨last, es', run', rel', at', onTime'⟩ := refused x up why back
    refine ⟨last, es', run', ?_, at', onTime'⟩
    subst up
    have same : last = s' :=
      (Library.ok_inj ((TcpEffect.Tcp.takes_refused_eq mem s' now why).symm.trans run')).symm
    have split : h ++ [.up (.record x), .above (.refusal why)] = (h ++ pulled (.Up x)) ++ [.above (.refusal why)] := by
      simp only [pulled, List.append_assoc, List.singleton_append]
    rw [split] at rel' ⊢
    exact after.of_quiet rel' (RowsKept.of_rows (congrArg Tcp.rows same)).holders
      fun a member => .inl (by simpa [tookAbove, tcpReadingWithSettle, tcpReading] using member)
  · obtain ⟨o, prepared, es, read, rel, at_, some_, none_⟩ := base.prepare now given.1
    have after : GivesRel mem laws config key cookieKey deviceMtu prepared (l ++ es) h := by
      have := given.of_quiet (xs := []) (by simpa only [List.append_nil] using rel)
        ((RowsKept.refl s).of_prepare (laws := laws) read).holders (quiet_none rfl)
      simpa only [List.append_nil] using this
    refine ⟨o, prepared, es, read, after, at_, fun hd selected => ?_, fun quiet => ?_⟩
    rotate_left
    · obtain ⟨onTime, rest⟩ := none_ quiet
      refine ⟨onTime, fun done => ⟨(rest done).1, fun w wake last recovered => (rest done).2 w wake last ?_⟩⟩
      rw [settleForm_latest] at recovered; exact recovered
    subst selected
    obtain ⟨log, _, es₀, first, second⟩ := prepared_base given.1 read
    obtain ⟨bound, sized, onTime, emit, unsent, deferred⟩ := some_ hd rfl
    refine ⟨bound, sized, onTime, fun out len => ?_, fun why => ?_, ?_⟩
    · obtain ⟨next, out', es', run, sameLen, rel', at', onTime'⟩ := emit out len
      exact ⟨next, out', es', run, sameLen, after.of_quiet rel'
        ((RowsRel.of_emit (laws := laws) first read len run).mono fun _ _ _ => SegmentDone.held) (quiet_none rfl), at', onTime'⟩
    · obtain ⟨next, es', run, rel', at', onTime'⟩ := unsent why
      exact ⟨next, es', run, after.of_quiet rel'
        ((RowsRel.of_unsent (laws := laws) first read second run).mono fun _ _ _ => SegmentDone.held) (quiet_none rfl), at', onTime'⟩
    · obtain ⟨next, es', run, ⟨rel', defers⟩, at', onTime'⟩ := deferred
      exact ⟨next, es', run, ⟨after.of_quiet rel'
        ((RowsKept.refl prepared).of_deferred laws run).holders (quiet_none rfl), by rw [settleForm_clock]; exact defers⟩, at', onTime'⟩
  · obtain ⟨n, counted⟩ := counted_of_rel given.1
    obtain ⟨s', run, rel⟩ := base.unblocked given.1
    have := given.of_quiet (es := []) (xs := []) (by simpa only [List.append_nil] using rel)
      ((RowsKept.refl s).of_unblocked laws counted run).holders (quiet_none rfl)
    exact ⟨s', run, by simpa only [List.append_nil] using this⟩
  · obtain ⟨w, run, before⟩ := base.wake given.1
    exact ⟨w, run, fun recovered => before (by rw [settleForm_latest] at recovered; exact recovered)⟩
  · obtain ⟨rank, burst, taken, empty, prepare, poll, emit, unsent⟩ := base.progress
    exact ⟨rank, burst, fun now s' given => taken now s' given.1, fun now s' given => empty now s' given.1,
      fun now s' given => prepare now s' given.1, fun now s' s'' w given => poll now s' s'' w given.1,
      fun now hd s' out s'' out' given => emit now hd s' out s'' out' given.1,
      fun now hd s' why s'' given => unsent now hd s' why s'' given.1⟩

/-- The host that the constructor gives. -/
theorem gives_starts (counts : Counts mem) :
    Starts (startTcp mem) (fun c s l h => GivesRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s l h) := by
  intro c
  obtain ⟨o, made, start⟩ := tcp_starts mem laws counts c
  exact ⟨o, made, fun s given => ⟨start s given, .nil, fun early _ _ split => by simp at split, .nil,
    startTcp_listens laws (made.trans (congrArg ok given)), fun _ => startTcp_vacant laws (made.trans (congrArg ok given))⟩⟩

/-- The relation of `tcp_meets_settle_form` for the host that `c` starts. -/
abbrev GivesOf (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (c : TcpInit M Bf Rn Rw Ow) : Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop :=
  GivesRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val

end TcpLayerAcceptance
