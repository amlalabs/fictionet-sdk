import LinkLayer.Top.Form.Late
import StackProofs.Acceptance.LinkRules

/-! # The link layer's log, read by the rules of the whole stack

The link layer's proofs keep a log of `linkConfigRfc`. `LinkEvent.of` reads each of its events as one of
`linkForm`. `linkForm` allows every such log (`runs_of`), so the log is kept (`kept_of`); its times are the same
(`time_of`); and it can be finished from a time under the one form exactly when it can under the other
(`recoverable_iff`). -/

open Machines Machines.Rfc Machines.Calls LinkLayerForm

set_option autoImplicit false

namespace StackAccept

variable {c : _root_.Link.Calls.Config} {cs next : LinkConfigState} {l es : List LinkConfigEv} {t t' : Nat}

/-- The link layer's state as `linkForm` has it. -/
def LinkHost.of (cs : LinkConfigState) : LinkHost where
  broadcasts := cs.broadcasts
  station := ⟨cs.address.hw, cs.address.mac, cs.address.individual⟩
  state := cs.state

def LinkHost.back (q : LinkHost) : LinkConfigState where
  broadcasts := q.broadcasts
  address := ⟨q.station.hw, q.station.mac, q.station.individual⟩
  state := q.state

def LinkEvent.of : LinkConfigEv → LinkEvent
  | .normal e => .rule e
  | .directAddress4 asked => .address4 asked
  | .directSetIpv4Broadcasts all => .broadcasts all
  | .directRequest6 t asked own reports => .address6 t asked own reports
  | .directSetAddress new => .station ⟨new.hw, new.mac, new.individual⟩
  | .directLearn4 address mac _ => .neighbour (LinkLayerState.bytes4 address) (mac.val.map _root_.Link.ofWire)

/-- An address is given and taken by the setters alone, and never as an event of `Link.Calls`. -/
def BySetters (l : List LinkConfigEv) : Prop := ∀ e, .normal e ∈ l → e.asks = false

open Classical in
theorem noBroadcast_eq (c c' : _root_.Link.Calls.Config) (same : c.station.ipv4Broadcasts = c'.station.ipv4Broadcasts) (q : _root_.Link.Calls.State) :
    noBroadcast c q = filterBroadcastArp c' q := by
  have single : ∀ a : _root_.Link.Bytes, decide (¬ c.station.isIpv4Broadcast a) = !isIpv4BroadcastBool c'.station a := by
    intro a
    have iff := isIpv4BroadcastBool_eq_true_iff c'.station a
    have moved : c.station.isIpv4Broadcast a ↔ c'.station.isIpv4Broadcast a := by
      unfold _root_.Link.Station.Config.isIpv4Broadcast
      rw [same]
    rw [Bool.eq_iff_iff]
    simp [moved, ← iff]
  simp only [noBroadcast, filterBroadcastArp, single]

/-! ## `linkForm` allows the log -/

theorem step_of {e : LinkConfigEv} (setters : ∀ own, e = .normal own → own.asks = false)
    (step : LinkConfigStep c cs e next) : LinkStep c (.of cs) (.of e) (.of next) := by
  cases next with | mk broadcasts address state =>
  cases e with
  | normal own => obtain ⟨took, rfl, rfl⟩ := step; exact ⟨setters own rfl, _, took, rfl⟩
  | directAddress4 _ | directRequest6 _ _ _ _ => obtain ⟨took, rfl, rfl⟩ := step; exact ⟨_, took, rfl⟩
  | directSetIpv4Broadcasts all => cases step; exact congrArg (LinkHost.mk _ _) (noBroadcast_eq _ _ rfl _).symm
  | directSetAddress new => cases step; rfl
  | directLearn4 a mac clock =>
    obtain ⟨now, same⟩ := step
    cases same
    simp only [LinkEvent.of, LinkStep, LinkHost.of, withNeighbour, taughtState, taughtTable, now]
    rfl

theorem runs_of (setters : BySetters l) (runs : Runs (fun x => x = linkConfigInit c) (LinkConfigStep c) l cs) :
    Runs (· = LinkHost.first c) (LinkStep c) (l.map .of) (.of cs) := by
  induction runs with
  | nil first => subst first; exact .nil rfl
  | @snoc log _ _ e _ step ih =>
    rw [List.map_append]
    exact .snoc (ih fun own member => setters own (List.mem_append_left _ member))
      (step_of (fun own is => setters own (by simp [is])) step)

/-! ## Two runs of `linkForm` over one log agree -/

theorem dadNonce_bound {log : List LinkEvent} {q : LinkHost} (runs : Runs (· = LinkHost.first c) (LinkStep c) log q) :
    LinkLayerProgress.DadNonceBound (q.settings c) q.state := by
  induction runs with
  | nil first => subst first; intro a v held; simp [LinkHost.first, _root_.Link.Calls.State.initial] at held
  | @snoc _ _ _ e _ step ih =>
    cases e with
    | rule _ => obtain ⟨_, _, took, rfl⟩ := step; exact linkStep_dadNonce_bound ih took
    | address4 _ | address6 _ _ _ _ => obtain ⟨_, took, rfl⟩ := step; exact linkStep_dadNonce_bound ih took
    | broadcasts _ | station _ | neighbour _ _ => subst step; exact ih
    | dropped _ => obtain ⟨_, rfl⟩ := step; exact ih

theorem runs_agree {log : List LinkEvent} {p q : LinkHost} (runs : Runs (· = LinkHost.first c) (LinkStep c) log p)
    (other : Runs (· = LinkHost.first c) (LinkStep c) log q) :
    p.broadcasts = q.broadcasts ∧ p.station = q.station ∧ LinkLayerProgress.StateAgree p.state q.state := by
  induction runs generalizing q with
  | nil first =>
    subst first
    cases LinkLayerProgress.runs_nil_eq other
    exact ⟨rfl, rfl, .refl _⟩
  | @snoc log p _ e before step ih =>
    generalize is : log ++ [e] = all at other
    cases other with
    | nil => simp at is
    | @snoc _ q _ _ before' step' =>
      obtain ⟨rfl, same⟩ := List.append_inj' is rfl
      cases same
      obtain ⟨broadcasts, station, agree⟩ := ih before'
      have bound := dadNonce_bound before
      have bound' := dadNonce_bound before'
      cases p with | mk all here first =>
      cases q with | mk all' here' second =>
      dsimp only at broadcasts station agree
      subst broadcasts station
      cases e with
      | rule _ =>
        obtain ⟨_, _, took, rfl⟩ := step
        obtain ⟨_, _, took', rfl⟩ := step'
        exact ⟨rfl, rfl, LinkLayerProgress.step_agree agree bound bound' took took'⟩
      | address4 _ | address6 _ _ _ _ =>
        obtain ⟨_, took, rfl⟩ := step
        obtain ⟨_, took', rfl⟩ := step'
        exact ⟨rfl, rfl, LinkLayerProgress.step_agree agree bound bound' took took'⟩
      | broadcasts all =>
        subst step step'
        exact ⟨rfl, rfl, { agree with arp_eq := congrArg (fun arp => (noBroadcast _ { second with arp }).arp) agree.arp_eq }⟩
      | station new =>
        subst step step'
        refine ⟨rfl, rfl, { agree with arp_eq := ?_ }⟩
        simp only [fromStation, agree.arp_eq]
      | neighbour a mac =>
        subst step step'
        refine ⟨rfl, rfl, { agree with arp_eq := ?_ }⟩
        simp only [withNeighbour, agree.arp_eq]
      | dropped a =>
        obtain ⟨_, rfl⟩ := step
        obtain ⟨_, rfl⟩ := step'
        refine ⟨rfl, rfl, { agree with arp_eq := ?_ }⟩
        simp only [withoutReplies, agree.arp_eq]

/-! ## The same log -/

theorem time_of (e : LinkConfigEv) : (linkForm c).time (.of e) = (linkConfigRfc c).time e := by cases e <;> rfl

theorem latest_of (l : List LinkConfigEv) : (linkForm c).latest (l.map .of) = (linkConfigRfc c).latest l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.map_cons, latest, time_of, ih]

theorem at_of (timed : (linkConfigRfc c).At t es) : (linkForm c).At t (es.map .of) := by
  intro e member t' is
  obtain ⟨e, there, rfl⟩ := List.mem_map.mp member
  exact timed e there t' (time_of e ▸ is)

/-- The log is kept, with everything that crossed. -/
theorem kept_of {Bl Ab Rq Ur Rd Rf Q A N : Type}
    {rd : Reading _root_.Link.Calls.Below _root_.Link.Calls.Up _root_.Link.Calls.Above _root_.Link.Calls.Down
      (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} {h : List (Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)}
    (setters : BySetters l) (kept : Kept (linkConfigRfc c) rd l h) : Kept (linkForm c) rd (l.map .of) h := by
  have side : ∀ {A : Type} (f : LinkEvent → List A) (g : LinkConfigEv → List A), (∀ e, f (.of e) = g e) →
      (l.map LinkEvent.of).flatMap f = l.flatMap g := by
    intro A f g same
    rw [List.flatMap_map]
    exact congrArg (l.flatMap ·) (funext same)
  obtain ⟨cs, runs⟩ := kept.allowed
  exact
    { allowed := ⟨_, runs_of setters runs⟩
      below := (side _ _ fun e => by cases e <;> rfl).trans kept.below
      above := (side _ _ fun e => by cases e <;> rfl).trans kept.above
      up := by
        have := kept.up
        rwa [madeUp, ← side (linkForm c).up _ fun e => by cases e <;> rfl] at this
      down := by
        have := kept.down
        rwa [madeDown, ← side (linkForm c).down _ fun e => by cases e <;> rfl] at this }

/-! ## Finished in time in both or in neither -/

theorem own_asks {e : _root_.Link.Calls.Ev} (own : (_root_.Link.Calls.rfc c).Own e) : e.asks = false := by
  cases e <;> first | rfl | exact absurd own.2 (List.cons_ne_nil _ _)

/-- Nothing Link does by itself, and no setting, mends what is too late. -/
theorem late_stays {q q' : LinkHost} {e : LinkEvent} (late : TooLate c q.back t) (step : LinkStep c q e q')
    (own : (linkForm c).Own e) (later : ∀ t', (linkForm c).time e = some t' → t ≤ t') : TooLate c q'.back t := by
  cases e with
  | rule e => obtain ⟨_, state, took, rfl⟩ := step; exact late.step took (fun _ => own) later
  | address4 asked => obtain ⟨state, took, rfl⟩ := step; exact late.same (address4_keeps_nd (cs := q.back) took)
  | address6 t' asked own' reports =>
    obtain ⟨state, took, rfl⟩ := step
    exact late.step took (fun none_ => nomatch none_) later
  | broadcasts _ | station _ | neighbour _ _ => subst step; exact late.same rfl
  | dropped _ => obtain ⟨_, rfl⟩ := step; exact late.same rfl

/-- What a layer's own events may do under `duties`, and what they must: all that `linkForm` lets Link do by
itself is allowed at most, and all that Link's own rules let it do at least. -/
structure Duties {W : Type} (c : _root_.Link.Calls.Config)
    (duties : Machines.Rfc LinkEvent _root_.Link.Calls.Below _root_.Link.Calls.Up W _root_.Link.Calls.Down) : Prop where
  finished : duties.Finished = (linkForm c).Finished
  time : duties.time = (linkForm c).time
  most : ∀ e, duties.Own e → (linkForm c).Own e
  least : ∀ e, (linkForm c).Own (.rule e) → duties.Own (.rule e)

theorem linkForm_duties : Duties c (linkForm c) := ⟨rfl, rfl, fun _ own => own, fun _ own => own⟩

/-- At a state that Link's own events finish or that is too late, the log can be finished from `t` under
`duties` exactly when it can under the link layer's form. -/
theorem recoverable_iff {W : Type}
    {duties : Machines.Rfc LinkEvent _root_.Link.Calls.Below _root_.Link.Calls.Up W _root_.Link.Calls.Down}
    (of_ : Duties c duties) (setters : BySetters l)
    (runs : Runs (fun x => x = linkConfigInit c) (LinkConfigStep c) l cs)
    (settled : Finishes c cs t ∨ TooLate c cs t) :
    duties.Recoverable (l.map .of) t ↔ (linkConfigRfc c).Recoverable l t := by
  rcases settled with finishes | late
  · refine iff_of_true ?_ (finishes.recoverable runs)
    obtain ⟨es, q, own, later, ran, done⟩ := finishes
    refine ⟨es.map .rule, ?_, ?_, ?_⟩
    · intro e member
      obtain ⟨e, there, rfl⟩ := List.mem_map.mp member
      exact of_.least e (own e there)
    · intro e member t' timed
      obtain ⟨e, there, rfl⟩ := List.mem_map.mp member
      rw [of_.time] at timed
      exact later e there t' timed
    · rw [of_.finished]
      have all := runs_of (l := l ++ es.map .normal) (fun e member => by
        rcases List.mem_append.mp member with old | new
        · exact setters e old
        · obtain ⟨e', there, is⟩ := List.mem_map.mp new
          cases is
          exact own_asks (own _ there)) (linkConfigRuns_append_normal runs ran)
      rw [List.map_append, List.map_map] at all
      exact ⟨_, all, done⟩
  · refine iff_of_false ?_ (late.not_recoverable runs)
    rintro ⟨ext, own, later, finished⟩
    rw [of_.finished] at finished
    obtain ⟨last, all, done⟩ := finished
    obtain ⟨mid, read, rest⟩ := LinkLayerProgress.runs_split_append all
    have start : TooLate c mid.back t :=
      TooLate.agree (cs := (LinkHost.of cs).back) (late.same rfl) (runs_agree (runs_of setters runs) read).2.2
    have stays : ∀ q, Runs (· = mid) (LinkStep c) ext q → TooLate c q.back t := by
      intro q run
      clear all done rest
      induction run with
      | nil first => subst first; exact start
      | snoc _ step ih =>
        refine late_stays (ih (fun e member => own e (List.mem_append_left _ member))
          fun e member => later e (List.mem_append_left _ member)) step (of_.most _ (own _ (by simp))) ?_
        intro t' timed
        exact later _ (List.mem_append_right _ (List.mem_singleton_self _)) t' (by rw [of_.time]; exact timed)
    exact (stays last rest).not_done done

end StackAccept
