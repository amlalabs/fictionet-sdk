import Http3EngineRefines.Handle
import Http3EngineRefines.Drive
import Http3EngineSpec.Satisfiable

/-! # The translated engine as an instance of the spec's `Interface.Engine`

`rustEngine` is the spec's engine contract (`Http3Engine.Interface.Engine`,
the structure `Obligations` is stated over) filled with the Aeneas
translation of `engines/http3/src`:

- `start` runs `Http3.new` on a Rust configuration related to the spec's;
- `prepare` runs the Rust `prepare` on the Rust event of the spec input
  (`toRust`), and plans the whole move to the committed state
  (`Http3Engine.Satisfiable.fullPlan`), so `Output.reserve` is the Rust `reserve`
  (`inst_ready`);
- `commit` runs the Rust `commit`;
- `drive` runs the Rust `drive` and returns the spec input of the event it
  chose (`fromRust`).

The spec's state, configuration and connection are ghosts tied to the
engine by `Rel`. Two further states exist only because the spec's
`start` and `commit` are total: `refused`, a configuration `new` refused
(never reachable: a reachable start is `Supported`, the instance's
`supports`), and `beyond`, the spec successor of an
input whose successor breaks the capacity bound (never reachable: `Engine.step`
reserves before it commits, `step_running`).

What is proved here: `rust_start`, `rust_startBounded`, `rust_startFloor`,
`rust_prepareSound`, `rust_drive`, and `rust_prepareComplete` for the inputs
the Rust `Event` can name (`Representable`). The writer (`Obligations.write`)
is not the Rust writer yet: `write` refuses every command, and no theorem
here says otherwise. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

/-! ## Events -/

theorem scalar_val_iff {ty : UScalarTy} (x y : UScalar ty) : x.val = y.val ↔ x = y :=
  ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩

theorem critical_iff (k k' : fictionet_engine_http3.Critical) : critical k = critical k' ↔ k = k' := by
  cases k <;> cases k' <;> simp [critical]

theorem direction_iff (d d' : fictionet_engine_http3.Direction) : direction d = direction d' ↔ d = d' := by
  cases d <;> cases d' <;> simp [direction]

theorem failure_iff (f f' : fictionet_engine_http3.OpenFailure) : failure f = failure f' ↔ f = f' := by
  cases f <;> cases f' <;> simp [failure]

theorem request_iff (r r' : fictionet_engine_http3.OpenRequest) : request r = request r' ↔ r = r' := by
  obtain ⟨e, t, d⟩ := r
  obtain ⟨e', t', d'⟩ := r'
  simp [request, scalar_val_iff, direction_iff]

theorem cause_iff (k k' : fictionet_engine_http3.CloseCause) : cause k = cause k' ↔ k = k' := by
  cases k <;> cases k' <;> simp [cause, scalar_val_iff]

theorem error_iff (e e' : fictionet_engine_http3.Error) : error e = error e' ↔ e = e' := by
  cases e <;> cases e' <;> simp [error, scalar_val_iff]

theorem decoderInstr_iff (i i' : fictionet_engine_http3.DecoderInstruction) :
    decoderInstr i = decoderInstr i' ↔ i = i' := by
  cases i <;> cases i' <;> simp [decoderInstr, scalar_val_iff]

theorem encoderInstr_iff (i i' : fictionet_engine_http3.EncoderInstruction) :
    encoderInstr i = encoderInstr i' ↔ i = i' := by
  cases i <;> cases i' <;> simp [encoderInstr, scalar_val_iff]

theorem fault_iff (f f' : fictionet_engine_http3.Fault) : fault f = fault f' ↔ f = f' := by
  obtain ⟨e, sc⟩ := f
  obtain ⟨e', sc'⟩ := f'
  cases sc <;> cases sc' <;> simp [fault, scope, error_iff]

set_option linter.unusedTactic false in
/-- A spec input names at most one Rust event. -/
theorem eventRel_unique {ev ev' : fictionet_engine_http3.Event} {e : Http3Engine.Event}
    (h : EventRel ev e) (h' : EventRel ev' e) : ev = ev' := by
  -- A frame names one Rust frame (`frameRel_unique`).
  by_cases hfr : ∃ w f d, ev = .Frame w f d
  · obtain ⟨w, f, d, rfl⟩ := hfr
    obtain ⟨v, x, rp, hf, rfl⟩ := h
    cases ev' with
    | Frame w' f' d' =>
      obtain ⟨v', x', rp', hf', he⟩ := h'
      simp only [Http3Engine.Event.frame.injEq] at he
      obtain ⟨hw, rfl, rfl, -, -⟩ := he
      rw [UScalar.eq_of_val_eq hw, frameRel_unique hf hf']
    | UnknownData _ _ => obtain ⟨_, _, he⟩ := h'; cases he
    | DataChunk _ _ => obtain ⟨_, _, he⟩ := h'; cases he
    | _ => simp only [EventRel] at h'; cases h'
  by_cases hfr' : ∃ w f d, ev' = .Frame w f d
  · obtain ⟨w, f, d, rfl⟩ := hfr'
    obtain ⟨_, _, _, _, rfl⟩ := h'
    cases ev <;> simp only [EventRel] at h <;>
      first
        | exact absurd ⟨_, _, _, rfl⟩ hfr
        | (obtain ⟨_, _, h⟩ := h; cases h; done)
        | cases h
  cases ev <;> (try exact absurd ⟨_, _, _, rfl⟩ hfr) <;> simp only [EventRel] at h <;>
    obtain ⟨b, hb, rfl⟩ := h <;>
    cases ev' <;> (try exact absurd ⟨_, _, _, rfl⟩ hfr') <;> simp only [EventRel] at h' <;>
    (first | (obtain ⟨b', hb', h'⟩ := h') | skip) <;>
    simp_all [scalar_val_iff, critical_iff, direction_iff, failure_iff, request_iff, cause_iff, error_iff,
      fault_iff, decoderInstr_iff, encoderInstr_iff, push_map_iff, prefixOf_iff]


/-- The Rust event a spec input is, when the Rust `Event` can name it. -/
noncomputable def toRust (e : Http3Engine.Event) : Option fictionet_engine_http3.Event := by
  classical
  exact if h : ∃ ev, EventRel ev e then some (Classical.choose h) else none

theorem toRust_rel {e : Http3Engine.Event} {ev : fictionet_engine_http3.Event}
    (h : toRust e = some ev) : EventRel ev e := by
  classical
  unfold toRust at h
  split at h
  · rename_i hx
    cases h
    exact Classical.choose_spec hx
  · cases h

theorem toRust_of {e : Http3Engine.Event} {ev : fictionet_engine_http3.Event}
    (h : EventRel ev e) : toRust e = some ev := by
  classical
  have hx : ∃ ev, EventRel ev e := ⟨ev, h⟩
  unfold toRust
  simp only [hx, ↓reduceDIte]
  exact congrArg some (eventRel_unique (Classical.choose_spec hx) h)

/-- The Rust `Event` can name the spec input. Until every spec input has a
Rust event, `rust_prepareComplete` is stated for these. -/
def Representable (e : Http3Engine.Event) : Prop := (toRust e).isSome

theorem representable_iff (e : Http3Engine.Event) : Representable e ↔ ∃ ev, EventRel ev e := by
  unfold Representable
  constructor
  · intro h
    cases ht : toRust e with
    | none => rw [ht] at h; cases h
    | some ev => exact ⟨ev, toRust_rel ht⟩
  · rintro ⟨ev, hev⟩
    rw [toRust_of hev]; rfl

/-! ## States -/

/-- A running engine: the translated state, the spec configuration it was
started with, and the spec connection it is (`Rel`). -/
structure State (ROWS LOWER UPPER : Usize) where
  c : Http3Engine.Config
  s : Engine ROWS LOWER UPPER
  a : Http3Engine.Connection
  rel : Rel c s a

inductive Inst (ROWS LOWER UPPER : Usize) where
  | running (st : State ROWS LOWER UPPER)
  /-- `new` refused the configuration: nothing runs. -/
  | refused (c : Http3Engine.Config) (n : Http3Engine.Negotiated)
  /-- The spec successor of an input whose successor breaks the capacity
  bound. `Engine.step` never commits such an input. -/
  | beyond (cap : Output.Capacity) (a : Http3Engine.Connection)

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- What the Rust `prepare` decides for a spec input. -/
noncomputable def rustPrepare (st : State ROWS LOWER UPPER) (e : Http3Engine.Event) :
    Option (fictionet_engine_http3.Transition × fictionet_engine_http3.Charge) := by
  classical
  exact
  match toRust e with
  | none => none
  | some ev =>
    if h : ∃ o, Http3.prepare st.s ev = ok o then Classical.choose h else none
/-- `commit` on a running engine: the Rust `commit` of the transition
`prepare` chose, when its charge is within the capacity; otherwise the
spec successor with that charge (`beyond`). -/
noncomputable def commitRunning (st : State ROWS LOWER UPPER) (e : Http3Engine.Event) :
    Inst ROWS LOWER UPPER := by
  classical
  exact match rustPrepare st e with
  | none => .running st
  | some (t, ch) =>
    if h : ∃ p : Engine ROWS LOWER UPPER × Http3Engine.Connection, Http3.commit st.s t = ok p.1 ∧
        Within ch (capacity st.s.config) ∧ p.1.config = st.s.config ∧ Http3Engine.Step st.c st.a e p.2 ∧
        Rel st.c p.1 p.2 then
      .running ⟨st.c, (Classical.choose h).1, (Classical.choose h).2, (Classical.choose_spec h).2.2.2.2⟩
    else if h2 : ∃ a', Http3Engine.Step st.c st.a e a' ∧ ChargeOf ch a' then
      .beyond (capacity st.s.config) (Classical.choose h2)
    else .running st

def Inst.view : Inst ROWS LOWER UPPER → Http3Engine.Connection
  | .running st => st.a
  | .refused c n => Http3Engine.initial c n
  | .beyond _ a => a

def Inst.capacity : Inst ROWS LOWER UPPER → Output.Capacity
  | .running st => Http3EngineRefines.capacity st.s.config
  | .refused c _ => (⟨0, 0, 0, 0, 0, 0⟩ : Output.Capacity).withFloor c
  | .beyond cap _ => cap


theorem view_running (st : State ROWS LOWER UPPER) : (Inst.running st).view = st.a := rfl

theorem capacity_running (st : State ROWS LOWER UPPER) :
    (Inst.running st).capacity = capacity st.s.config := rfl
/-- `new` started `s` on a Rust configuration related to `c`. -/
def StartedBy (c : Http3Engine.Config) (n : Http3Engine.Negotiated) (s : Engine ROWS LOWER UPPER) : Prop :=
  ∃ cfg setup, ConfigRel cfg c ∧ SetupRel setup n ∧
    Http3.new ROWS LOWER UPPER cfg setup = ok (some s) ∧ Rel c s (Http3Engine.initial c n)

theorem StartedBy.rel {c : Http3Engine.Config} {n : Http3Engine.Negotiated} {s : Engine ROWS LOWER UPPER}
    (h : StartedBy c n s) : Rel c s (Http3Engine.initial c n) := by
  obtain ⟨_, _, _, _, _, r⟩ := h
  exact r

/-- A supported configuration with valid remembered SETTINGS starts. -/
theorem started_of {c : Http3Engine.Config} {n : Http3Engine.Negotiated} {cfg : fictionet_engine_http3.Config}
    (hc : ConfigRel cfg c) (valid : ScalarValid c) (sm : Small cfg) (fl : Output.Floor c (capacity cfg))
    (f : Fits ROWS LOWER UPPER cfg) (hn : RememberedValid n) :
    ∃ s : Engine ROWS LOWER UPPER, ∃ setup, SetupRel setup n ∧
      Http3.new ROWS LOWER UPPER cfg setup = ok (some s) ∧ StartedBy c n s := by
  obtain ⟨setup, hsr⟩ := setup_exists n hn
  obtain ⟨o, ho, hst⟩ := new_starts (ROWS := ROWS) (LOWER := LOWER) (UPPER := UPPER) hc n setup
    hsr.1 hsr.2.1 hsr.2.2
  cases o with
  | none => exact absurd ⟨valid, sm, fl, f⟩ hst
  | some s => exact ⟨s, setup, hsr, ho, cfg, setup, hc, hsr, ho, hst.2.1⟩

noncomputable def startInst (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Inst ROWS LOWER UPPER := by
  classical
  exact if h : ∃ s : Engine ROWS LOWER UPPER, StartedBy c n s then
    .running ⟨c, Classical.choose h, Http3Engine.initial c n, (Classical.choose_spec h).rel⟩
  else .refused c n

/-- The spec opportunity as a Rust one. A room is capped at the largest
`u64`; no queue holds more (`dispatch_lower_cap`). -/
def rustOpportunity : Http3Engine.Opportunity → Option fictionet_engine_http3.Opportunity
  | .lower room => some (.Lower (UScalar.ofNatCore (min room (2 ^ 64 - 1)) (by simp only [UScalarTy.numBits]; omega)))
  | .upper room => some (.Upper (UScalar.ofNatCore (min room (2 ^ 64 - 1)) (by simp only [UScalarTy.numBits]; omega)))
  | .service => some .Service
  | .resume .. => none
  | .expire _ => none

/-- The spec input a Rust event is. `UnknownData` names its octets only by
count, so it has no single spec input; `drive` never offers it. -/
def fromRust : fictionet_engine_http3.Event → Option Http3Engine.Event
  | .SendOpportunity => some .sendOpportunity
  | .OpenQpack k => some (.openQpack (critical k))
  | .Allocate d => some (.allocate (direction d))
  | .AbandonAllocation d stream => some (.abandonAllocation (direction d) stream.val)
  | .RetireStream stream => some (.retireStream stream.val)
  | .Opened r stream => some (.opened (request r) stream.val)
  | .OpenFailed r reason => some (.openFailed (request r) (failure reason))
  | .PeerOpen stream => some (.peerOpen stream.val)
  | .Prefix stream k stop => some (.prefix stream.val k.val stop)
  | .UnknownData _ _ => none
  | .DataChunk _ _ => none
  | .Malformed stream f => some (.malformed stream.val (fault f))
  | .Decoder stream i => some (.decoder stream.val (decoderInstr i))
  | .Encoder stream i => some (.encoder stream.val (encoderInstr i))
  | .SectionRequired stream push enc => some (.sectionRequired stream.val (push.map (·.val)) enc.val)
  | .SectionPrefix stream push p => some (.sectionPrefix stream.val (push.map (·.val)) (prefixOf p))
  | .SectionTooLarge stream minimum => some (.sectionTooLarge stream.val minimum.val)
  | .Frame _ _ _ => none
  | .Finish stream => some (.finish stream.val)
  | .Reset stream err => some (.reset stream.val (error err))
  | .Stop stream err => some (.stop stream.val (error err))
  | .StopReading stream => some (.stopReading stream.val)
  | .CancelRequest stream err => some (.cancelRequest stream.val (error err))
  | .Tick now => some (.tick now.val)
  | .TransportActivity => some .transportActivity
  | .EarlyOutcome epoch accepted => some (.earlyOutcome epoch.val accepted)
  | .EarlyRestarted old new => some (.earlyRestarted old.val new.val)
  | .Excessive => some .excessive
  | .Keepalive => some .keepalive
  | .IdleClose => some .idleClose
  | .AbortConnection => some .abortConnection
  | .TransportClosed k => some (.transportClosed (cause k))
  | .OriginInvalid => some .originInvalid
  | .ServiceUnavailable => some .serviceUnavailable
  | .SendGoaway bound => some (.sendGoaway bound.val)
  | .GracefulClose => some .gracefulClose
  | .Feedback i => some (.feedback (decoderInstr i))
  | .Encode i => some (.encode (encoderInstr i) none)
  | .IncreasePush push => some (.increasePush push.val)
  | .Drain l u => some (.drain l.val u.val)

/-- Every Rust event but `UnknownData`, `DataChunk` and `Frame` is exactly
the spec input `fromRust` gives. -/
theorem fromRust_of {ev : fictionet_engine_http3.Event} {e : Http3Engine.Event} (h : EventRel ev e)
    (known : ∀ stream length, ev ≠ .UnknownData stream length)
    (notData : ∀ stream length, ev ≠ .DataChunk stream length)
    (notFrame : ∀ stream f d, ev ≠ .Frame stream f d) : fromRust ev = some e := by
  cases ev <;> simp only [EventRel] at h <;> (try subst h) <;> (try rfl)
  · rename_i stream length
    exact absurd rfl (known stream length)
  · rename_i stream length
    exact absurd rfl (notData stream length)
  · rename_i stream f d
    exact absurd rfl (notFrame stream f d)

/-- The spec's scheduler never chooses unknown stream octets. -/
theorem dispatch_known (c : Http3Engine.Config) (a : Http3Engine.Connection) (o : Http3Engine.Opportunity)
    (stream : Nat) (bytes : Http3Engine.Bytes) : Http3Engine.dispatch c a o ≠ some (.unknownData stream bytes) := by
  classical
  intro h
  cases o <;> simp only [Http3Engine.dispatch] at h <;> (repeat' split at h) <;> simp_all

/-- The spec's scheduler never chooses DATA payload. -/
theorem dispatch_no_data (c : Http3Engine.Config) (a : Http3Engine.Connection) (o : Http3Engine.Opportunity)
    (stream : Nat) (bytes : Http3Engine.Bytes) : Http3Engine.dispatch c a o ≠ some (.dataChunk stream bytes) := by
  classical
  intro h
  cases o <;> simp only [Http3Engine.dispatch] at h <;> (repeat' split at h) <;> simp_all

/-- The spec's scheduler never chooses a frame. -/
theorem dispatch_no_frame (c : Http3Engine.Config) (a : Http3Engine.Connection) (o : Http3Engine.Opportunity)
    (stream : Nat) (v : Http3Engine.Frame) (d x r : Bool) :
    Http3Engine.dispatch c a o ≠ some (.frame stream v d x r) := by
  classical
  intro h
  cases o <;> simp only [Http3Engine.dispatch] at h <;> (repeat' split at h) <;> simp_all

/-- `drive` on a running engine: the spec input of the event the Rust
`drive` returned (`fromRust`), so the event identity comes from the Rust. -/
noncomputable def driveInst (_config : Http3Engine.Config) :
    Inst ROWS LOWER UPPER → Http3Engine.Opportunity → Option Http3Engine.Event
  | .running st, o => by
    classical
    exact match rustOpportunity o with
    | none => none
    | some op =>
      if h : ∃ ev, Http3.drive st.s op = ok (some ev) then fromRust (Classical.choose h) else none
  | _, _ => none

/-- The configurations a build of this size starts: `new` accepts a Rust
configuration related to it (`Small`, the capacity floor, and `Fits`, the
row and queue sizes `ROWS`, `LOWER` and `UPPER`). Owner decision 1. -/
def Supported (ROWS LOWER UPPER : Usize) (c : Http3Engine.Config) : Prop :=
  ∃ cfg, ConfigRel cfg c ∧ Small cfg ∧ Output.Floor c (capacity cfg) ∧ Fits ROWS LOWER UPPER cfg

/-- The translated engine as the spec's engine. -/
noncomputable def rustEngine (ROWS LOWER UPPER : Usize) : Http3Engine.Interface.Engine (Inst ROWS LOWER UPPER) where
  start := startInst
  supports := Supported ROWS LOWER UPPER
  capacity := Inst.capacity
  prepare
    | .running st, e => (rustPrepare st e).map fun _ => Http3Engine.Satisfiable.fullPlan st.a (commitRunning st e).view
    | _, _ => none
  commit
    | .running st, e => commitRunning st e
    | other, _ => other
  write _ _ := .unencodable
  drive := driveInst
  view := Inst.view

/-! ## Commit -/

theorem rustPrepare_of (st : State ROWS LOWER UPPER) {e : Http3Engine.Event} {ev : fictionet_engine_http3.Event}
    (he : EventRel ev e) :
    ∃ o, Http3.prepare st.s ev = ok o ∧ rustPrepare st e = o ∧ Prepared st.c st.s st.a e o := by
  obtain ⟨o, ho, hp⟩ := prepare_prepared st.rel he
  refine ⟨o, ho, ?_, hp⟩
  have hx : ∃ o', Http3.prepare st.s ev = ok o' := ⟨o, ho⟩
  have hc : ok (Classical.choose hx) = ok o := (Classical.choose_spec hx).symm.trans ho
  simp only [ok.injEq] at hc
  simp only [rustPrepare, toRust_of he, hx, ↓reduceDIte]
  exact hc

/-- A prepared input commits to a spec successor; within the capacity it is
the Rust `commit`, related by `Rel`, and otherwise it breaks the bound. -/
theorem commit_running (st : State ROWS LOWER UPPER) {e : Http3Engine.Event}
    {t : fictionet_engine_http3.Transition} {ch : fictionet_engine_http3.Charge}
    (hr : rustPrepare st e = some (t, ch)) (hp : Prepared st.c st.s st.a e (some (t, ch))) :
    Http3Engine.Step st.c st.a e (commitRunning st e).view ∧
    (commitRunning st e).capacity = capacity st.s.config ∧
    (Output.Bounded (capacity st.s.config) (commitRunning st e).view ↔ Within ch (capacity st.s.config)) ∧
    (Within ch (capacity st.s.config) → ∃ st', commitRunning st e = .running st' ∧ st'.c = st.c ∧
      Http3.commit st.s t = ok st'.s) := by
  classical
  obtain ⟨a', step, charge, commit⟩ := hp
  unfold commitRunning
  simp only [hr]
  by_cases h : ∃ p : Engine ROWS LOWER UPPER × Http3Engine.Connection, Http3.commit st.s t = ok p.1 ∧
      Within ch (capacity st.s.config) ∧ p.1.config = st.s.config ∧ Http3Engine.Step st.c st.a e p.2 ∧
      Rel st.c p.1 p.2
  · simp only [h, ↓reduceDIte]
    obtain ⟨hc, hw, hcfg, hstep, hrel⟩ := Classical.choose_spec h
    refine ⟨hstep, by simp [Inst.capacity, hcfg], ⟨fun _ => hw, fun _ => ?_⟩, fun _ => ⟨_, rfl, rfl, hc⟩⟩
    have b := hrel.bounded
    rw [hcfg] at b
    exact b
  · simp only [h, ↓reduceDIte]
    have hw : ¬ Within ch (capacity st.s.config) := by
      intro w
      obtain ⟨s', hs', hcfg, hrel⟩ := commit w
      exact h ⟨(s', a'), hs', w, hcfg, step, hrel⟩
    have h2 : ∃ a', Http3Engine.Step st.c st.a e a' ∧ ChargeOf ch a' := ⟨a', step, charge⟩
    simp only [h2, ↓reduceDIte]
    obtain ⟨hstep, hch⟩ := Classical.choose_spec h2
    refine ⟨hstep, rfl, ⟨fun b => (within_iff hch).mpr b, fun w => absurd w hw⟩, fun w => absurd w hw⟩

/-- `Engine.ready` of the instance is the Rust `reserve` of the charge the
Rust `prepare` computed. -/
theorem inst_ready (st : State ROWS LOWER UPPER) {e : Http3Engine.Event} {ev : fictionet_engine_http3.Event}
    (he : EventRel ev e) :
    ∃ o, Http3.prepare st.s ev = ok o ∧
      ((rustEngine ROWS LOWER UPPER).ready (.running st) e = true ↔
        ∃ t ch, o = some (t, ch) ∧ Within ch (capacity st.s.config)) := by
  obtain ⟨o, ho, hr, hp⟩ := rustPrepare_of st he
  refine ⟨o, ho, ?_⟩
  unfold Engine.ready
  cases o with
  | none =>
    simp [rustEngine, hr]
  | some p =>
    obtain ⟨t, ch⟩ := p
    obtain ⟨_, hcap, hb, _⟩ := commit_running st hr hp
    simp only [rustEngine, hr, Option.map_some, capacity_running, view_running]
    rw [Http3Engine.Satisfiable.reserve_fullPlan, hb]
    simp

/-! ## Reachable states -/

theorem step_running (st : State ROWS LOWER UPPER) {e : Http3Engine.Event} {next : Inst ROWS LOWER UPPER}
    (hs : (rustEngine ROWS LOWER UPPER).step (.running st) e = some next) :
    ∃ st', next = .running st' ∧ st'.c = st.c := by
  unfold Engine.step Engine.submit at hs
  cases hr : rustPrepare st e with
  | none => simp [rustEngine, hr] at hs
  | some p =>
    obtain ⟨t, ch⟩ := p
    cases ht : toRust e with
    | none => simp [rustPrepare, ht] at hr
    | some ev =>
      obtain ⟨o, ho, hr', hp⟩ := rustPrepare_of st (toRust_rel ht)
      rw [hr] at hr'
      subst hr'
      obtain ⟨_, _, hb, hrun⟩ := commit_running st hr hp
      simp only [rustEngine, hr, Option.map_some, capacity_running, view_running] at hs
      by_cases hres : Output.reserve (capacity st.s.config) st.a
          (Http3Engine.Satisfiable.fullPlan st.a (commitRunning st e).view) = true
      · have hres' := hres
        rw [Http3Engine.Satisfiable.reserve_fullPlan, hb] at hres'
        obtain ⟨st', h1, h2, _⟩ := hrun hres'
        simp only [hres, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        exact ⟨st', h1, h2⟩
      · simp [hres] at hs

/-- Every reachable state is a running engine started with the
configuration: a reachable start is supported (`Supported`), and `new`
accepts a supported configuration. -/
theorem reachable_running {trust : Http3Engine.SetupTrust} {config : Http3Engine.Config}
    {x : Inst ROWS LOWER UPPER}
    (h : (rustEngine ROWS LOWER UPPER).Reachable trust config x) :
    ∃ st, x = .running st ∧ st.c = config := by
  classical
  induction h with
  | start n valid hn _ sup =>
    obtain ⟨cfg, hc, sm, fl, f⟩ := sup
    obtain ⟨s, _, _, _, hs⟩ := started_of (ROWS := ROWS) (LOWER := LOWER) (UPPER := UPPER) hc
      (scalar_of_valid valid) sm fl f hn.2.1
    have hx : ∃ s : Engine ROWS LOWER UPPER, StartedBy config n s := ⟨s, hs⟩
    show ∃ st, startInst config n = .running st ∧ st.c = config
    unfold startInst
    simp only [hx, ↓reduceDIte]
    exact ⟨_, rfl, rfl⟩
  | step event _ hs ih =>
    obtain ⟨st, rfl, hc⟩ := ih
    obtain ⟨st', h1, h2⟩ := step_running st hs
    exact ⟨st', h1, by rw [h2, hc]⟩

/-- A reachable running engine keeps its configuration. -/
theorem reachable_config {trust : Http3Engine.SetupTrust} {config : Http3Engine.Config}
    {x : Inst ROWS LOWER UPPER} (h : (rustEngine ROWS LOWER UPPER).Reachable trust config x) :
    ∀ st, x = .running st → st.c = config := by
  classical
  induction h with
  | start n _ _ _ _ =>
    intro st hx
    change startInst config n = _ at hx
    unfold startInst at hx
    split at hx
    · cases hx; rfl
    · cases hx
  | step event _ hs ih =>
    intro st hx
    subst hx
    rename_i prev _
    cases prev with
    | running p =>
      obtain ⟨st', h1, h2⟩ := step_running p hs
      cases h1
      rw [h2]; exact ih p rfl
    | refused c n => simp [Engine.step, Engine.submit, rustEngine] at hs
    | beyond cap a => simp [Engine.step, Engine.submit, rustEngine] at hs

/-! ## The obligations -/

/-- `Obligations.start`. -/
theorem rust_start (config : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (rustEngine ROWS LOWER UPPER).view ((rustEngine ROWS LOWER UPPER).start config n) =
      Http3Engine.initial config n := by
  classical
  show (startInst config n).view = _
  unfold startInst
  split <;> rfl

/-- `Obligations.startBounded`. -/
theorem rust_startBounded (config : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Output.Bounded ((rustEngine ROWS LOWER UPPER).capacity ((rustEngine ROWS LOWER UPPER).start config n))
      ((rustEngine ROWS LOWER UPPER).view ((rustEngine ROWS LOWER UPPER).start config n)) := by
  classical
  show Output.Bounded (startInst config n).capacity (startInst config n).view
  unfold startInst
  split
  · rename_i h
    exact (Classical.choose_spec h).rel.bounded
  · exact Http3Engine.Satisfiable.initial_bounded _ config n

/-- `Obligations.startFloor`. -/
theorem rust_startFloor (config : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    Output.Floor config ((rustEngine ROWS LOWER UPPER).capacity ((rustEngine ROWS LOWER UPPER).start config n)) := by
  classical
  show Output.Floor config (startInst config n).capacity
  unfold startInst
  split
  · rename_i h
    exact (Classical.choose_spec h).rel.floor
  · exact Output.Capacity.withFloor_floor _ config

/-- `Obligations.prepareSound`. -/
theorem rust_prepareSound {trust : Http3Engine.SetupTrust} (config : Http3Engine.Config)
    (x : Inst ROWS LOWER UPPER) (e : Http3Engine.Event) (plan : Output.Plan)
    (reach : (rustEngine ROWS LOWER UPPER).Reachable trust config x)
    (hp : (rustEngine ROWS LOWER UPPER).prepare x e = some plan) :
    Http3Engine.Step config ((rustEngine ROWS LOWER UPPER).view x) e
        ((rustEngine ROWS LOWER UPPER).view ((rustEngine ROWS LOWER UPPER).commit x e)) ∧
      plan.Realizes ((rustEngine ROWS LOWER UPPER).view x)
        ((rustEngine ROWS LOWER UPPER).view ((rustEngine ROWS LOWER UPPER).commit x e)) ∧
      (rustEngine ROWS LOWER UPPER).capacity ((rustEngine ROWS LOWER UPPER).commit x e) =
        (rustEngine ROWS LOWER UPPER).capacity x := by
  cases x with
  | refused c n => simp [rustEngine] at hp
  | beyond cap a => simp [rustEngine] at hp
  | running st =>
    have hc := reachable_config reach st rfl
    cases hr : rustPrepare st e with
    | none => simp [rustEngine, hr] at hp
    | some p =>
      obtain ⟨t, ch⟩ := p
      cases ht : toRust e with
      | none => simp [rustPrepare, ht] at hr
      | some ev =>
        obtain ⟨o, _, hr', hpre⟩ := rustPrepare_of st (toRust_rel ht)
        rw [hr] at hr'
        subst hr'
        obtain ⟨hstep, hcap, _, _⟩ := commit_running st hr hpre
        simp only [rustEngine, hr, Option.map_some, Option.some.injEq] at hp
        subst hp
        refine ⟨?_, Http3Engine.Satisfiable.fullPlan_realizes _ _, ?_⟩
        · rw [← hc]; exact hstep
        · exact hcap

/-- `Obligations.prepareComplete`, for every input the Rust `Event` can name. -/
theorem rust_prepareComplete {trust : Http3Engine.SetupTrust}
    (config : Http3Engine.Config) (x : Inst ROWS LOWER UPPER) (e : Http3Engine.Event)
    (after : Http3Engine.Connection) (rep : Representable e)
    (reach : (rustEngine ROWS LOWER UPPER).Reachable trust config x)
    (step : Http3Engine.Step config ((rustEngine ROWS LOWER UPPER).view x) e after) :
    ((rustEngine ROWS LOWER UPPER).prepare x e).isSome = true := by
  obtain ⟨st, rfl, hc⟩ := reachable_running reach
  obtain ⟨ev, hev⟩ := (representable_iff e).mp rep
  obtain ⟨o, _, hr, hp⟩ := rustPrepare_of st hev
  cases o with
  | none =>
    exact absurd ⟨after, by rw [hc]; exact step⟩ hp
  | some p => simp [rustEngine, hr]

/-- No queue holds `2^64` items, so capping a room there changes no
dispatch. -/
theorem dispatch_cap (h : Rel c s a) (room : Nat) :
    Http3Engine.dispatch c a (.lower room) = Http3Engine.dispatch c a (.lower (min room (2 ^ 64 - 1))) ∧
    Http3Engine.dispatch c a (.upper room) = Http3Engine.dispatch c a (.upper (min room (2 ^ 64 - 1))) := by
  obtain ⟨n, _, hnv⟩ := lower_allowance_spec h.toCore
  obtain ⟨ys, hys, hya⟩ := h.upperHeld
  obtain ⟨m, _, hmv⟩ := DequeProofs.len_spec s.upper ys hys
  have hn : n.val < 2 ^ 64 := by
    have := n.hBounds
    rcases System.Platform.numBits_eq with e | e <;> simp [e] at this <;> omega
  have hm : m.val < 2 ^ 64 := by
    have := m.hBounds
    rcases System.Platform.numBits_eq with e | e <;> simp [e] at this <;> omega
  have hl : a.upper.length = m.val := by rw [hya, List.length_map, hmv]
  constructor
  · simp only [Http3Engine.dispatch]
    have : min (min room (2 ^ 64 - 1)) (Http3Engine.lowerAllowance a) =
        min room (Http3Engine.lowerAllowance a) := by omega
    rw [this]
  · simp only [Http3Engine.dispatch]
    have : min (min room (2 ^ 64 - 1)) a.upper.length = min room a.upper.length := by omega
    rw [this]

/-- With no retained section and no push, nothing waits to resume or
expire. -/
theorem dispatch_resume_none (h : Rel c s a) (id : Nat) (d x r : Bool) :
    Http3Engine.dispatch c a (.resume id d x r) = none := by
  classical
  simp only [Http3Engine.dispatch]
  split
  · rename_i hc
    obtain ⟨_, _, row', hs, _, hb, _⟩ := hc
    obtain ⟨rs, _, _, _, hst⟩ := h.rowsHeld
    rw [hst] at hs
    unfold lookup at hs
    cases hf : rs.find? (fun p => p.1.val == id) with
    | none => rw [hf] at hs; cases hs
    | some p =>
      rw [hf] at hs
      simp only [Option.map_some, Option.some.injEq] at hs
      subst hs
      cases hp : p.2.pending <;> simp [Http3Engine.BatchPending, row, hp] at hb
  · rfl

theorem dispatch_expire_none (h : Rel c s a) (push : Nat) :
    Http3Engine.dispatch c a (.expire push) = none := by
  classical
  simp only [Http3Engine.dispatch]
  split
  · rename_i hc
    obtain ⟨_, _, p, hp, _, hst, _⟩ := hc
    obtain ⟨v, rfl⟩ := pushes_row h.toCore hp
    exact absurd rfl hst
  · rfl

/-- `Obligations.drive`: the Rust `drive` offers an event exactly when the
spec's scheduler chooses one and `Engine.ready` admits it, and the event it
offers is the one the spec chose (`fromRust` of the Rust result). -/
theorem rust_drive {trust : Http3Engine.SetupTrust} (config : Http3Engine.Config)
    (x : Inst ROWS LOWER UPPER) (o : Http3Engine.Opportunity)
    (reach : (rustEngine ROWS LOWER UPPER).Reachable trust config x) :
    (rustEngine ROWS LOWER UPPER).drive config x o = (rustEngine ROWS LOWER UPPER).dispatch config x o := by
  classical
  cases x with
  | refused c n =>
    simp only [rustEngine, Engine.dispatch, driveInst]
    cases Http3Engine.dispatch config (Inst.refused c n).view o with
    | none => rfl
    | some e => simp [Option.filter, Engine.ready, rustEngine]
  | beyond cap a =>
    simp only [rustEngine, Engine.dispatch, driveInst]
    cases Http3Engine.dispatch config (Inst.beyond cap a).view o with
    | none => rfl
    | some e => simp [Option.filter, Engine.ready, rustEngine]
  | running st =>
    have hc := reachable_config reach st rfl
    subst hc
    have h := st.rel
    -- the Rust opportunity and the spec opportunity its decisions are about
    have main : ∀ op o', rustOpportunity o = some op → OpportunityRel op o' →
        Http3Engine.dispatch st.c st.a o = Http3Engine.dispatch st.c st.a o' →
        (rustEngine ROWS LOWER UPPER).drive st.c (.running st) o =
          (rustEngine ROWS LOWER UPPER).dispatch st.c (.running st) o := by
      intro op o' hop hrel hd
      obtain ⟨r, hr, hsr⟩ := schedule_spec h hrel
      show driveInst st.c (.running st) o =
        (Http3Engine.dispatch st.c st.a o).filter ((rustEngine ROWS LOWER UPPER).ready (.running st))
      simp only [driveInst, hop, hd]
      cases r with
      | none =>
        have hdr : Http3.drive st.s op = ok none := by
          unfold Http3.drive; simp only [hr, bind_ok]
        cases hdo : Http3Engine.dispatch st.c st.a o' with
        | none => simp [hdr]
        | some e => rw [hdo] at hsr; cases hsr
      | some ev =>
        cases hdo : Http3Engine.dispatch st.c st.a o' with
        | none => rw [hdo] at hsr; cases hsr
        | some e =>
          rw [hdo] at hsr
          have known : ∀ stream length, ev ≠ .UnknownData stream length := by
            rintro stream length rfl
            obtain ⟨bytes, _, he⟩ := hsr
            exact dispatch_known st.c st.a o' _ _ (he ▸ hdo)
          have notData : ∀ stream length, ev ≠ .DataChunk stream length := by
            rintro stream length rfl
            obtain ⟨bytes, _, he⟩ := hsr
            exact dispatch_no_data st.c st.a o' _ _ (he ▸ hdo)
          have notFrame : ∀ stream f d, ev ≠ .Frame stream f d := by
            rintro stream f d rfl
            obtain ⟨v, x, r, _, he⟩ := hsr
            exact dispatch_no_frame st.c st.a o' _ _ _ _ _ (he ▸ hdo)
          have hfr := fromRust_of hsr known notData notFrame
          obtain ⟨o2, ho2, hready⟩ := inst_ready st hsr
          have key : ∃ b, Http3.ready st.s ev = ok b ∧
              (b = true ↔ (rustEngine ROWS LOWER UPPER).ready (.running st) e = true) := by
            unfold Http3.ready
            rw [ho2, bind_ok]
            cases o2 with
            | none => exact ⟨false, rfl, by rw [hready]; simp⟩
            | some p =>
              obtain ⟨t, ch⟩ := p
              obtain ⟨b, hb, hbi⟩ := reserve_spec st.s ch
              refine ⟨b, by simp [hb], ?_⟩
              rw [hready, hbi]
              simp
          obtain ⟨b, hb, hbi⟩ := key
          have hdr : Http3.drive st.s op = ok (if b then some ev else none) := by
            unfold Http3.drive
            simp only [hr, bind_ok, hb]
            cases b <;> rfl
          cases b
          · have hf : (rustEngine ROWS LOWER UPPER).ready (.running st) e = false := by
              rw [Bool.eq_false_iff]; intro t; exact absurd (hbi.mpr t) (by simp)
            simp only [hdr, ok.injEq, reduceCtorEq, exists_false, Bool.false_eq_true, ↓reduceIte]
            rw [Option.filter_some, hf]; rfl
          · have ht : (rustEngine ROWS LOWER UPPER).ready (.running st) e = true := hbi.mp rfl
            have hx : ∃ ev', Http3.drive st.s op = ok (some ev') := ⟨ev, hdr⟩
            have hch : Classical.choose hx = ev := by
              have hc := (Classical.choose_spec hx).symm.trans hdr
              simp only [ok.injEq, ↓reduceIte, Option.some.injEq] at hc
              exact hc
            simp only [hx, ↓reduceDIte, hch, hfr]
            rw [Option.filter_some, ht]; rfl
    cases o with
    | lower room =>
      exact main _ (.lower (min room (2 ^ 64 - 1))) rfl
        (by simp [OpportunityRel, UScalar.ofNatCore_val_eq]) (dispatch_cap h room).1
    | upper room =>
      exact main _ (.upper (min room (2 ^ 64 - 1))) rfl
        (by simp [OpportunityRel, UScalar.ofNatCore_val_eq]) (dispatch_cap h room).2
    | service => exact main _ .service rfl rfl rfl
    | resume id d x r =>
      simp [rustEngine, Engine.dispatch, driveInst, rustOpportunity, Inst.view, dispatch_resume_none h]
    | expire push =>
      simp [rustEngine, Engine.dispatch, driveInst, rustOpportunity, Inst.view, dispatch_expire_none h]

#print axioms rust_start
#print axioms rust_startBounded
#print axioms rust_startFloor
#print axioms rust_prepareSound
#print axioms rust_prepareComplete
#print axioms rust_drive

end Http3EngineRefines
