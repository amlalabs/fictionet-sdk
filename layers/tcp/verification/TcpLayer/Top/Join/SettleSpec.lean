import TcpLayer.Top.Join.NamesSeat
import TcpLayer.Top.Join.ResolutionActiveFailure
import RfcFormTcpReading

/-! The TCP call specification for closed-row settlement (RFC 9293 §3.10)
and an addressed pull of the reports TCP already owes. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp fictionet_core
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- An ordinary TCP host call, a closed-row settlement, or an addressed report pull. -/
abbrev TcpSettleCall :=
  Sum (fictionet_interface_streams.tcp.TcpHostCall × Slice U8) (Sum Usize Unit)

/-- The ordinary answer, the settlement result, or the report that was pulled. -/
abbrev TcpSettleAnswer :=
  Sum (fictionet_interface_streams.tcp.TcpHostAnswer × List U8) (Sum Bool (layer.Pulled Ab))

/-- TCP boundary events with settlement and addressed report calls. -/
abbrev LayerEvSettle :=
  Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf TcpSettleCall TcpSettleAnswer Nr

inductive TcpSettleAbove where
  | base (a : HostForm.Above)
  | settle (slot : Nat)
  | pullReport

inductive TcpSettleUp where
  | base (u : HostForm.Up)
  | settled (did : Bool)
  | emptyReport (taken : Bool)

inductive TcpSettleEv where
  | base (e : CallsEv Msg)
  | settleNoop (slot : Nat)
  | settleClean (slot : Nat)
  | settleFlush (slot : Nat) (t : Nat) (nm : Nat)
  /-- The pull request and, when no record came up, its empty answer.
  The TCP report itself keeps its original event and timing. -/
  | pullReport (empty : Option Bool)

def TcpSettleEv.toBase : TcpSettleEv → List (CallsEv Msg)
  | .base e => [e]
  | .settleNoop _ | .settleClean _ | .pullReport _ => []
  | .settleFlush _ t nm => [.flushAbort t nm]

def project (l : List TcpSettleEv) : List (CallsEv Msg) :=
  l.flatMap TcpSettleEv.toBase

@[simp] theorem project_nil : project [] = [] := rfl
@[simp] theorem project_cons (e : TcpSettleEv) (rest : List TcpSettleEv) :
    project (e :: rest) = e.toBase ++ project rest := rfl
@[simp] theorem project_append (l₁ l₂ : List TcpSettleEv) :
    project (l₁ ++ l₂) = project l₁ ++ project l₂ := List.flatMap_append
@[simp] theorem project_map_base (l : List (CallsEv Msg)) :
    project (l.map TcpSettleEv.base) = l := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, project_cons, ih]; rfl
theorem project_settleNoop (slot : Nat) : project [.settleNoop slot] = [] := rfl
theorem project_settleClean (slot : Nat) : project [.settleClean slot] = [] := rfl
theorem project_settleFlush (slot t nm : Nat) :
    project [.settleFlush slot t nm] = [.flushAbort t nm] := rfl

/-- Latest timed base event in an extended settle log. -/
def settleLatest : List TcpSettleEv → Nat
  | [] => 0
  | .base e :: rest => max ((CallsEv.time e).getD 0) (settleLatest rest)
  | .settleNoop _ :: rest | .settleClean _ :: rest | .settleFlush _ _ _ :: rest
  | .pullReport _ :: rest =>
      settleLatest rest

/-- Timestamp invariant ensuring every `.settleFlush` carries a timestamp at or
below the latest base timestamp seen before it. -/
def SettleFlushTimeOkFrom (seen : Nat) : List TcpSettleEv → Prop
  | [] => True
  | .base e :: rest => SettleFlushTimeOkFrom (max ((CallsEv.time e).getD 0) seen) rest
  | .settleNoop _ :: rest | .settleClean _ :: rest | .pullReport _ :: rest => SettleFlushTimeOkFrom seen rest
  | .settleFlush _ t _ :: rest => t ≤ seen ∧ SettleFlushTimeOkFrom seen rest

def SettleFlushTimeOk (l : List TcpSettleEv) : Prop := SettleFlushTimeOkFrom 0 l
@[simp] theorem settleFlushTimeOk_nil : SettleFlushTimeOk [] := trivial

/-- The slot a settlement cleared. -/
def TcpSettleEv.cleared : TcpSettleEv → Option Nat
  | .settleClean slot | .settleFlush slot _ _ => some slot
  | _ => none

/-- Before entry `i` of the base log of `l`, a settlement cleared the row of
the record `nm`: its caller gave the name up, with what the row still held. -/
def SettledBefore (l : List TcpSettleEv) (i nm : Nat) : Prop :=
  ∃ before e after, l = before ++ e :: after ∧ e.cleared = some (nameRow nm) ∧
    (project before).length ≤ i ∧ nm ∈ HostForm.names (toHostLog (project before))

/-- Extended RFC specification over `TcpSettleEv`, keeping `below` and `down`
types identical to `openResolutionForm`. -/
noncomputable def openResolutionFormWithSettle
    (config : memory.Config) (deviceMtu : U32)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) :
    Rfc TcpSettleEv (CallsBelow Msg) TcpSettleUp TcpSettleAbove HostForm.Down :=
  let base := openResolutionForm config deviceMtu key cookieKey
  let settled := fun l => openResolutionForm config deviceMtu key cookieKey (SettledBefore l)
  { Allowed := fun l => (settled l).Allowed (project l) ∧ SettleFlushTimeOk l
    Finished := fun l => (settled l).Finished (project l) ∧ SettleFlushTimeOk l
    below := fun | .base e => base.below e | _ => []
    above := fun
      | .base e => (base.above e).map TcpSettleAbove.base
      | .settleNoop s | .settleClean s | .settleFlush s _ _ => [.settle s]
      | .pullReport _ => [.pullReport]
    up := fun
      | .base e => (base.up e).map TcpSettleUp.base
      | .settleNoop _ => [.settled false]
      | .settleClean _ | .settleFlush _ _ _ => [.settled true]
      | .pullReport empty => empty.toList.map TcpSettleUp.emptyReport
    down := fun | .base e => base.down e | _ => []
    time := fun | .base e => base.time e | _ => none
    Due := fun l t => base.Due (project l) t
    controlOnly := fun l b => base.controlOnly (project l) b
    Defers := fun | .base e => base.Defers e | _ => False
    Waits := fun | .base d, .base e => base.Waits d e | _, _ => False }

/-- Extended `Reading` matching `tcpReading` identically on `below`, `waiting`,
`failed`, and `down`, while lifting `above` and `up` across `Sum`. -/
def tcpReadingWithSettle :
    Reading (CallsBelow Msg) TcpSettleUp TcpSettleAbove HostForm.Down
      (Took Bl Nr) (Told Ab TcpSettleAnswer Nr)
      (Asked fictionet_core.layer.NoUnit Ur TcpSettleCall) (Item Rd Rf) where
  below := tcpReading.below
  above := fun _ w =>
    match w with
    | .unit rq _ => nomatch rq | .request rq => nomatch rq
    | .call (.inl q) => .base (tcpReading.above [] (.call q))
    | .call (.inr (.inl at_)) => .settle at_.val
    | .call (.inr (.inr ())) => .pullReport
    | .refusal why => .base (tcpReading.above [] (.refusal why))
  up := fun t u =>
    match t, u with
    | .record r, .base u₀ => tcpReading.up (.record r) u₀
    | .answer (.inl a), .base u₀ => tcpReading.up (.answer a) u₀
    | .answer (.inr (.inl did)), .settled did' => did = did'
    | .answer (.inr (.inr (.Up record))), .base u₀ => tcpReading.up (.record record) u₀
    | .answer (.inr (.inr .Nothing)), .emptyReport taken => taken = false
    | .answer (.inr (.inr .Taken)), .emptyReport taken => taken = true
    | _, _ => False
  down := tcpReading.down
  waiting := tcpReading.waiting
  failed := tcpReading.failed

def liftTold : Told Ab HostA Nr → Told Ab TcpSettleAnswer Nr
  | .record r => .record r | .answer a => .answer (.inl a) | .never f => .never f

def liftAsked : Asked fictionet_core.layer.NoUnit Ur HostQ →
    Asked fictionet_core.layer.NoUnit Ur TcpSettleCall
  | .unit rq bs => .unit rq bs | .request rq => .request rq
  | .call q => .call (.inl q) | .refusal w => .refusal w

def liftEv : LayerEv → LayerEvSettle
  | .below b => .below b | .offered b => .offered b | .unsent f => .unsent f
  | .up t => .up (liftTold t) | .above w => .above (liftAsked w) | .down d => .down d
  | .deferred t => .deferred t | .lost t => .lost (liftTold t) | .released => .released
  | .failedUp t => .failedUp t | .failed t => .failed t | .resolving t => .resolving t
  | .waiting t => .waiting t

section TimeAndProjection

variable {config : memory.Config} {deviceMtu : U32}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}

theorem openResolutionFormWithSettle_latest (l : List TcpSettleEv) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).latest l = settleLatest l := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | base e₀ =>
      rw [Rfc.latest, ih]
      rfl
    | settleNoop _ | settleClean _ | settleFlush _ _ _ | pullReport _ =>
      rw [Rfc.latest, ih]
      change max 0 (settleLatest rest) = settleLatest rest
      exact Nat.zero_max _

theorem settleFlushTimeOkFrom_append (seen : Nat) (l₁ l₂ : List TcpSettleEv) :
    SettleFlushTimeOkFrom seen (l₁ ++ l₂) ↔
      SettleFlushTimeOkFrom seen l₁ ∧
      SettleFlushTimeOkFrom (max (settleLatest l₁) seen) l₂ := by
  induction l₁ generalizing seen with
  | nil => simp [SettleFlushTimeOkFrom, settleLatest]
  | cons e tail ih =>
    cases e with
    | base e₀ =>
      simp only [List.cons_append, SettleFlushTimeOkFrom, ih, settleLatest]
      have hEq : max (settleLatest tail) (max ((CallsEv.time e₀).getD 0) seen) =
          max (max ((CallsEv.time e₀).getD 0) (settleLatest tail)) seen := by omega
      rw [hEq]
    | settleNoop _ | settleClean _ | pullReport _ =>
      simp only [List.cons_append, SettleFlushTimeOkFrom, ih, settleLatest]
    | settleFlush _ _ _ =>
      simp only [List.cons_append, SettleFlushTimeOkFrom, ih, settleLatest, and_assoc]

theorem settleFlushTimeOk_append_iff (l₁ l₂ : List TcpSettleEv) :
    SettleFlushTimeOk (l₁ ++ l₂) ↔
      SettleFlushTimeOk l₁ ∧ SettleFlushTimeOkFrom (settleLatest l₁) l₂ := by
  simpa [SettleFlushTimeOk] using settleFlushTimeOkFrom_append 0 l₁ l₂

theorem settleFlushTimeOkFrom_map_base (seen : Nat) (es : List (CallsEv Msg)) :
    SettleFlushTimeOkFrom seen (es.map TcpSettleEv.base) := by
  induction es generalizing seen with | nil => trivial | cons _ _ ih => exact ih _

theorem settleFlushTimeOk_append_map_base (l : List TcpSettleEv) (es : List (CallsEv Msg)) :
    SettleFlushTimeOk (l ++ es.map TcpSettleEv.base) ↔ SettleFlushTimeOk l := by
  rw [settleFlushTimeOk_append_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, settleFlushTimeOkFrom_map_base _ es⟩⟩

theorem settleFlushTimeOk_append_settleNoop (l : List TcpSettleEv) (slot : Nat) :
    SettleFlushTimeOk (l ++ [.settleNoop slot]) ↔ SettleFlushTimeOk l := by
  rw [settleFlushTimeOk_append_iff]; simp [SettleFlushTimeOkFrom]

theorem settleFlushTimeOk_append_settleClean (l : List TcpSettleEv) (slot : Nat) :
    SettleFlushTimeOk (l ++ [.settleClean slot]) ↔ SettleFlushTimeOk l := by
  rw [settleFlushTimeOk_append_iff]; simp [SettleFlushTimeOkFrom]

theorem settleFlushTimeOk_append_settleFlush (l : List TcpSettleEv) (slot t nm : Nat) :
    SettleFlushTimeOk (l ++ [.settleFlush slot t nm]) ↔
      SettleFlushTimeOk l ∧ t ≤ settleLatest l := by
  rw [settleFlushTimeOk_append_iff]; simp [SettleFlushTimeOkFrom]

private theorem baseLatest_eq_settleLatest_max (settled : Nat → Nat → Prop) (seen : Nat) (l : List TcpSettleEv)
    (hok : SettleFlushTimeOkFrom seen l) :
    max ((openResolutionForm config deviceMtu key cookieKey settled).latest (project l)) seen =
      max (settleLatest l) seen := by
  induction l generalizing seen with
  | nil => rfl
  | cons e tail ih =>
    cases e with
    | base e₀ =>
      have hih := ih (max ((CallsEv.time e₀).getD 0) seen) hok
      simp only [project_cons, TcpSettleEv.toBase, List.singleton_append, Rfc.latest, settleLatest]
      change max (max ((CallsEv.time e₀).getD 0)
        ((openResolutionForm config deviceMtu key cookieKey settled).latest (project tail))) seen = _
      omega
    | settleNoop _ | settleClean _ | pullReport _ =>
      simpa [project_cons, TcpSettleEv.toBase, settleLatest] using ih seen hok
    | settleFlush _ t _ =>
      obtain ⟨hle, hrest⟩ := hok
      have hih := ih seen hrest
      simp only [project_cons, TcpSettleEv.toBase, List.singleton_append, Rfc.latest, settleLatest]
      change max (max t
        ((openResolutionForm config deviceMtu key cookieKey settled).latest (project tail))) seen = _
      omega

theorem settle_latest_eq {l : List TcpSettleEv} (hok : SettleFlushTimeOk l) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).latest l =
      (openResolutionForm config deviceMtu key cookieKey (SettledBefore l)).latest (project l) := by
  rw [openResolutionFormWithSettle_latest]
  simpa using (baseLatest_eq_settleLatest_max (config := config) (deviceMtu := deviceMtu)
    (key := key) (cookieKey := cookieKey) (SettledBefore l) 0 l hok).symm

theorem settle_clock_eq {l : List TcpSettleEv} (hok : SettleFlushTimeOk l) (now : U64) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).clock l now =
      (openResolutionForm config deviceMtu key cookieKey (SettledBefore l)).clock (project l) now := by
  rw [Rfc.clock, Rfc.clock, settle_latest_eq hok]

/-- The clock of the open form does not read which names are settled. -/
theorem open_clock_settled (settled' : Nat → Nat → Prop) {settled : Nat → Nat → Prop}
    (l : List (CallsEv Msg)) (now : U64) :
    (openResolutionForm config deviceMtu key cookieKey settled).clock l now =
      (openResolutionForm config deviceMtu key cookieKey settled').clock l now :=
  ((resolution_clock l now).trans (strict_clock l now)).trans
    ((resolution_clock l now).trans (strict_clock l now)).symm

theorem settle_at_map_base {settled : Nat → Nat → Prop} {t : Nat} {es : List (CallsEv Msg)}
    (hat : (openResolutionForm config deviceMtu key cookieKey settled).At t es) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).At t (es.map TcpSettleEv.base) := by
  intro _ hmem t' ht'; obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hmem; exact hat e₀ he₀ t' ht'

theorem settle_at_settleNoop (t slot : Nat) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).At t [.settleNoop slot] :=
  fun _ h _ ht => by obtain rfl := List.mem_singleton.mp h; cases ht

theorem settle_at_settleClean (t slot : Nat) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).At t [.settleClean slot] :=
  fun _ h _ ht => by obtain rfl := List.mem_singleton.mp h; cases ht

theorem settle_at_settleFlush (t slot t₀ nm : Nat) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).At t [.settleFlush slot t₀ nm] :=
  fun _ h _ ht => by obtain rfl := List.mem_singleton.mp h; cases ht

theorem settle_own_iff (e : TcpSettleEv) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).Own e ↔
      ∃ e₀, e = .base e₀ ∧ (openResolutionForm config deviceMtu key cookieKey).Own e₀ := by
  cases e <;> simp [Rfc.Own, openResolutionFormWithSettle]

theorem settle_from_map_base (t : Nat) (ext : List (CallsEv Msg)) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).From t (ext.map TcpSettleEv.base) ↔
      (openResolutionForm config deviceMtu key cookieKey).From t ext :=
  ⟨fun h e he t' ht' => h (.base e) (List.mem_map_of_mem he) t' ht',
   fun h _ he t' ht' => by obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he; exact h e₀ he₀ t' ht'⟩

theorem settle_due_iff (l : List TcpSettleEv) (t : Nat) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).Due l t ↔
      (openResolutionForm config deviceMtu key cookieKey (SettledBefore l)).Due (project l) t := Iff.rfl

theorem settle_controlOnly_iff (l : List TcpSettleEv) (b : CallsBelow Msg) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).controlOnly l b ↔
      (openResolutionForm config deviceMtu key cookieKey).controlOnly (project l) b := Iff.rfl

theorem settle_allowed_iff (l : List TcpSettleEv) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).Allowed l ↔
      (openResolutionForm config deviceMtu key cookieKey (SettledBefore l)).Allowed (project l) ∧
      SettleFlushTimeOk l := Iff.rfl

theorem settle_finished_iff (l : List TcpSettleEv) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).Finished l ↔
      (openResolutionForm config deviceMtu key cookieKey (SettledBefore l)).Finished (project l) ∧
      SettleFlushTimeOk l := Iff.rfl

private theorem refused_mono {l : List (CallsEv Msg)} {s₁ s₂ : Nat → Nat → Prop}
    (more : ∀ i nm, s₁ i nm → s₂ i nm)
    (ok : HostReceiveRefusedOk l s₁) :
    HostReceiveRefusedOk l s₂ :=
  fun i t nm why found => (ok i t nm why found).imp id (Or.imp (more i nm) id)

/-- What is allowed with no name settled is allowed with any settled. -/
theorem allowed_settled {l : List (CallsEv Msg)} {settled : Nat → Nat → Prop}
    (allowed : (openResolutionForm config deviceMtu key cookieKey).Allowed l) :
    (openResolutionForm config deviceMtu key cookieKey settled).Allowed l := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, trace⟩ := allowed
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, refused_mono (fun _ _ => False.elim) h8⟩, trace⟩

/-- Names once settled stay settled. -/
theorem settledBefore_append {l : List TcpSettleEv} (m : List TcpSettleEv) (i nm : Nat)
    (settled : SettledBefore l i nm) : SettledBefore (l ++ m) i nm := by
  obtain ⟨before, e, after, rfl, rest⟩ := settled
  exact ⟨before, e, after ++ m, by simp only [List.append_assoc, List.cons_append], rest⟩

theorem lasting_settledBefore (l : List TcpSettleEv) : Lasting (SettledBefore l) := by
  rintro i j nm le ⟨before, e, after, split, cleared, early, rest⟩
  exact ⟨before, e, after, split, cleared, early.trans le, rest⟩

/-- Entries that clear no row settle no name. -/
theorem settledBefore_append_quiet (l : List TcpSettleEv) {m : List TcpSettleEv}
    (quiet : ∀ e ∈ m, e.cleared = none) : SettledBefore (l ++ m) = SettledBefore l := by
  funext i nm
  refine propext ⟨?_, settledBefore_append m i nm⟩
  rintro ⟨before, e, after, split, cleared, rest⟩
  rcases List.append_eq_append_iff.mp split with ⟨old, rfl, tail⟩ | ⟨new, left, right⟩
  · have := quiet e (by rw [tail]; simp)
    rw [this] at cleared; cases cleared
  · cases new with
    | nil =>
      have := quiet e (by rw [← List.nil_append m, ← right]; exact List.mem_cons_self ..)
      rw [this] at cleared; cases cleared
    | cons first more =>
      obtain ⟨rfl, _⟩ := List.cons.inj right
      exact ⟨before, _, more, left, cleared, rest⟩

theorem settledBefore_append_base (l : List TcpSettleEv) (es : List (CallsEv Msg)) :
    SettledBefore (l ++ es.map TcpSettleEv.base) = SettledBefore l :=
  settledBefore_append_quiet l fun e member => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; rfl

/-- What a settlement adds to the settled names: the names of its place. -/
theorem settledBefore_of_clear {l : List TcpSettleEv} {e : TcpSettleEv} {at_ : Usize}
    (cleared : e.cleared = some at_.val) (i nm : Nat)
    (settled : SettledFrom (SettledBefore l) (project l) at_ i nm) : SettledBefore (l ++ [e]) i nm := by
  rcases settled with old | ⟨early, row, named⟩
  · exact settledBefore_append _ i nm old
  · exact ⟨l, e, [], rfl, by rw [cleared, row], early, named⟩

private theorem allowed_settled_append {l : List TcpSettleEv} {l₀ : List (CallsEv Msg)}
    (m : List TcpSettleEv)
    (allowed : (openResolutionForm config deviceMtu key cookieKey (SettledBefore l)).Allowed l₀) :
    (openResolutionForm config deviceMtu key cookieKey (SettledBefore (l ++ m))).Allowed l₀ := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, trace⟩ := allowed
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, refused_mono (settledBefore_append m) h8⟩, trace⟩

private theorem finished_mono {l : List (CallsEv Msg)} {s₁ s₂ : Nat → Nat → Prop}
    (more : ∀ i nm, s₁ i nm → s₂ i nm)
    (finished : (openResolutionForm config deviceMtu key cookieKey s₁).Finished l) :
    (openResolutionForm config deviceMtu key cookieKey s₂).Finished l := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, trace⟩ := finished
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, refused_mono more h8⟩, trace⟩

/-- What can be finished stays so when more names are settled. -/
theorem recoverable_mono {l : List (CallsEv Msg)} {s₁ s₂ : Nat → Nat → Prop} {t : Nat}
    (more : ∀ i nm, s₁ i nm → s₂ i nm)
    (recoverable : (openResolutionForm config deviceMtu key cookieKey s₁).Recoverable l t) :
    (openResolutionForm config deviceMtu key cookieKey s₂).Recoverable l t := by
  obtain ⟨ext, own, later, finished⟩ := recoverable
  exact ⟨ext, own, later, finished_mono more finished⟩

/-- What is finished with no name settled is finished with any settled. -/
theorem finished_of_base {l : List (CallsEv Msg)} {settled : Nat → Nat → Prop}
    (finished : (openResolutionForm config deviceMtu key cookieKey).Finished l) :
    (openResolutionForm config deviceMtu key cookieKey settled).Finished l :=
  finished_mono (fun _ _ => False.elim) finished

private theorem own_list_eq_map_base {ext : List TcpSettleEv}
    (hown : ∀ e ∈ ext, (openResolutionFormWithSettle config deviceMtu key cookieKey).Own e) :
    ∃ ext₀ : List (CallsEv Msg), ext = ext₀.map TcpSettleEv.base ∧
      ∀ e ∈ ext₀, (openResolutionForm config deviceMtu key cookieKey).Own e := by
  induction ext with
  | nil => exact ⟨[], rfl, fun _ h => by cases h⟩
  | cons e rest ih =>
    obtain ⟨e₀, rfl, he₀⟩ := (settle_own_iff (config := config) (deviceMtu := deviceMtu)
      (key := key) (cookieKey := cookieKey) e).mp (hown e (List.mem_cons_self ..))
    obtain ⟨rest₀, rfl, hrest₀⟩ := ih (fun x hx => hown x (List.mem_cons_of_mem _ hx))
    exact ⟨e₀ :: rest₀, rfl, fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ he₀) (hrest₀ x)⟩

/-- A log with settled rows can be finished as its base log can, with the names it settled. -/
theorem settle_recoverable_iff {l : List TcpSettleEv} (hok : SettleFlushTimeOk l) (t : Nat) :
    (openResolutionFormWithSettle config deviceMtu key cookieKey).Recoverable l t ↔
      (openResolutionForm config deviceMtu key cookieKey (SettledBefore l)).Recoverable (project l) t := by
  constructor
  · rintro ⟨ext, hown, hfrom, hfin⟩
    obtain ⟨ext₀, rfl, hown₀⟩ := own_list_eq_map_base hown
    refine ⟨ext₀, hown₀, (settle_from_map_base t ext₀).mp hfrom, ?_⟩
    have base := hfin.1
    rw [project_append, project_map_base] at base
    dsimp only at base
    rwa [settledBefore_append_base] at base
  · rintro ⟨ext₀, hown₀, hfrom₀, hfin₀⟩
    refine ⟨ext₀.map TcpSettleEv.base, ?_, (settle_from_map_base t ext₀).mpr hfrom₀, ?_,
      (settleFlushTimeOk_append_map_base l ext₀).mpr hok⟩
    · intro _ he; obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      exact (settle_own_iff (.base e₀)).mpr ⟨e₀, rfl, hown₀ e₀ he₀⟩
    · rw [project_append, project_map_base]
      dsimp only
      rwa [settledBefore_append_base]

theorem settle_onTime_of_base {l : List TcpSettleEv} {es : List (CallsEv Msg)} {t t' : Nat}
    (hok : SettleFlushTimeOk l)
    (hon : OnTime (openResolutionForm config deviceMtu key cookieKey (SettledBefore l)) (project l) es t t') :
    OnTime (openResolutionFormWithSettle config deviceMtu key cookieKey) l
      (es.map TcpSettleEv.base) t t' := fun hrec => by
  rw [settle_recoverable_iff ((settleFlushTimeOk_append_map_base l es).mpr hok),
    project_append, project_map_base, settledBefore_append_base]
  exact hon ((settle_recoverable_iff hok t').mp hrec)

theorem settle_onTime_settleNoop {l : List TcpSettleEv} (hok : SettleFlushTimeOk l) (slot t : Nat) :
    OnTime (openResolutionFormWithSettle config deviceMtu key cookieKey) l [.settleNoop slot] t t :=
  fun hrec => by
    rw [settle_recoverable_iff ((settleFlushTimeOk_append_settleNoop l slot).mpr hok),
      project_append, project_settleNoop, List.append_nil]
    exact recoverable_mono (settledBefore_append _) ((settle_recoverable_iff hok t).mp hrec)

theorem settle_onTime_settleClean {l : List TcpSettleEv} (hok : SettleFlushTimeOk l) (slot t : Nat) :
    OnTime (openResolutionFormWithSettle config deviceMtu key cookieKey) l [.settleClean slot] t t :=
  fun hrec => by
    rw [settle_recoverable_iff ((settleFlushTimeOk_append_settleClean l slot).mpr hok),
      project_append, project_settleClean, List.append_nil]
    exact recoverable_mono (settledBefore_append _) ((settle_recoverable_iff hok t).mp hrec)

theorem settle_onTime_settleFlush {l : List TcpSettleEv} (hok : SettleFlushTimeOk l)
    {slot t₀ nm t t' : Nat}
    (hle : t₀ ≤ (openResolutionFormWithSettle config deviceMtu key cookieKey).latest l)
    (hon : OnTime (openResolutionForm config deviceMtu key cookieKey (SettledBefore l)) (project l)
      [.flushAbort t₀ nm] t t') :
    OnTime (openResolutionFormWithSettle config deviceMtu key cookieKey) l
      [.settleFlush slot t₀ nm] t t' := fun hrec => by
  rw [openResolutionFormWithSettle_latest] at hle
  rw [settle_recoverable_iff ((settleFlushTimeOk_append_settleFlush l slot t₀ nm).mpr ⟨hok, hle⟩),
    project_append, project_settleFlush]
  exact recoverable_mono (settledBefore_append _) (hon ((settle_recoverable_iff hok t').mp hrec))

theorem settle_asks_base {settled : Nat → Nat → Prop} {q : Rd} {e : CallsEv Msg}
    (h : Asks (openResolutionForm config deviceMtu key cookieKey settled) tcpReading q e) :
    Asks (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle q
      (.base e) := h

end TimeAndProjection

section ReadingAndKept

variable {config : memory.Config} {deviceMtu : U32}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with | nil => exact h₂ | cons hr _ ih => exact List.Forall₂.cons hr ih

theorem tcpReadingWithSettle_down_len
    (rq : fictionet_interface_datagrams.IpSend U32 Unit) (octets : List U8)
    (o : TcpProtoSpec.HostForm.Down)
    (h : tcpReadingWithSettle.down (.unit rq octets) o) :
    octets.length = rq.payload.val := by
  cases o with
  | reply _ _ _ => exact h.2.2.2.1.symm
  | conn _ _ seg =>
    cases seg with
    | segment _ _ _ _ => exact h.2.2.2.2.2.2.2.1.symm
    | negativeAdvice => exact h.elim

@[simp] theorem liftEv_pulled (p : fictionet_core.layer.Pulled Ab) :
    (pulled p : List LayerEv).map liftEv = (pulled p : List LayerEvSettle) := by
  cases p <;> rfl

private theorem tookBelow_liftEv_eq (done₁ : List LayerEvSettle) (done₂ : List LayerEv)
    (xs : List LayerEv) :
    tookBelow tcpReadingWithSettle done₁ (xs.map liftEv) = tookBelow tcpReading done₂ xs := by
  induction xs generalizing done₁ done₂ with
  | nil => rfl
  | cons x _ ih =>
    rw [List.map_cons]
    cases x <;> dsimp only [liftEv, tookBelow, tcpReadingWithSettle] <;>
      exact congrArg (_ ++ ·) (ih _ _)

private theorem tookAbove_liftEv_eq (done₁ : List LayerEvSettle) (done₂ : List LayerEv)
    (xs : List LayerEv) :
    tookAbove tcpReadingWithSettle done₁ (xs.map liftEv) =
      (tookAbove tcpReading done₂ xs).map TcpSettleAbove.base := by
  induction xs generalizing done₁ done₂ with
  | nil => rfl
  | cons x _ ih =>
    rw [List.map_cons]
    cases x with
    | above w =>
      cases w with
      | unit rq _ => nomatch rq | request rq => nomatch rq
      | call q =>
        dsimp only [liftEv, liftAsked, tookAbove, tcpReadingWithSettle]
        rw [List.map_append, ← ih]; rfl
      | refusal why =>
        dsimp only [liftEv, liftAsked, tookAbove, tcpReadingWithSettle]
        rw [List.map_append, ← ih]; rfl
    | released =>
      change tcpReadingWithSettle.released.toList ++
          tookAbove tcpReadingWithSettle (done₁ ++ [.released]) _ =
        (tcpReading.released.toList ++
          tookAbove tcpReading (done₂ ++ [.released]) _).map TcpSettleAbove.base
      have h1 : tcpReadingWithSettle.released = none := rfl
      have h2 : tcpReading.released = none := rfl
      rw [h1, h2, Option.toList_none, Option.toList_none, List.nil_append, List.nil_append]
      exact ih _ _
    | below _ | offered _ | unsent _ | deferred _ | failed _ | waiting _ | down _
    | up _ | lost _ | failedUp _ | resolving _ =>
      dsimp only [liftEv, tookAbove]
      rw [List.nil_append, List.nil_append]; exact ih _ _

private theorem ups_liftEv_forall₂ {xs : List LayerEv} {us : List HostForm.Up}
    (h : List.Forall₂ tcpReading.up (ups xs) us) :
    List.Forall₂ tcpReadingWithSettle.up (ups (xs.map liftEv)) (us.map TcpSettleUp.base) := by
  induction xs generalizing us with
  | nil => cases h; exact List.Forall₂.nil
  | cons x rest ih =>
    rw [List.map_cons]
    cases x with
    | up t =>
      cases t with
      | record _ | answer _ =>
        cases h with | cons hhd htl => exact List.Forall₂.cons hhd (ih htl)
      | never _ => cases h with | cons hhd _ => cases hhd
    | below _ | offered _ | unsent _ | deferred _ | failed _ | waiting _ | released
    | down _ | above _ | lost _ | failedUp _ | resolving _ =>
      exact ih h

private theorem downs_liftEv_eq (xs : List LayerEv) : downs (xs.map liftEv) = downs xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih =>
    rw [List.map_cons]
    cases x <;> dsimp only [liftEv, downs, List.filterMap_cons, Ev.asDown]
    · exact ih
    · exact ih
    · exact ih
    · exact ih
    · exact ih
    · exact congrArg (_ :: ·) ih
    · exact ih
    · exact ih
    · exact ih
    · exact ih
    · exact ih
    · exact ih
    · exact ih

theorem kept_empty_with_settle
    (hAllowed : (openResolutionForm config deviceMtu key cookieKey).Allowed []) :
    Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle [] [] :=
  ⟨⟨allowed_settled hAllowed, trivial⟩, rfl, rfl, List.Forall₂.nil, List.Forall₂.nil⟩

private theorem flatMap_map_comp {α β γ} (l : List α) (f : α → List β) (g : β → γ) :
    l.flatMap (fun a => (f a).map g) = (l.flatMap f).map g := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

theorem kept_append_base
    {l : List TcpSettleEv} {es : List (CallsEv Msg)}
    {h : List LayerEvSettle} {hBase xs : List LayerEv}
    (before : Kept (openResolutionFormWithSettle config deviceMtu key cookieKey)
      tcpReadingWithSettle l h)
    (baseBefore : Kept (openResolutionForm config deviceMtu key cookieKey (SettledBefore l))
      tcpReading (project l) hBase)
    (baseAfter : Kept (openResolutionForm config deviceMtu key cookieKey (SettledBefore l))
      tcpReading (project l ++ es) (hBase ++ xs)) :
    Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle
      (l ++ es.map TcpSettleEv.base) (h ++ xs.map liftEv) := by
  obtain ⟨hB, hA, hU, hD⟩ := Kept.step baseBefore baseAfter
  refine ⟨⟨by
    rw [project_append, project_map_base]
    dsimp only
    rw [settledBefore_append_base]
    exact baseAfter.allowed,
    (settleFlushTimeOk_append_map_base l es).mpr before.allowed.2⟩, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, before.below, tookBelow_append, List.nil_append,
      tookBelow_liftEv_eq h hBase xs, ← hB, List.flatMap_map]; rfl
  · rw [List.flatMap_append, before.above, tookAbove_append, List.nil_append,
      tookAbove_liftEv_eq h hBase xs, ← hA, List.flatMap_map]
    exact congrArg (_ ++ ·) (flatMap_map_comp es
      (openResolutionForm config deviceMtu key cookieKey).above TcpSettleAbove.base)
  · rw [ups_append, Rfc.madeUp, List.flatMap_append, List.flatMap_map]
    refine forall₂_append before.up ?_
    have hMap : es.flatMap (fun a => (openResolutionFormWithSettle config deviceMtu key cookieKey).up
        (TcpSettleEv.base a)) =
      (es.flatMap (openResolutionForm config deviceMtu key cookieKey).up).map TcpSettleUp.base :=
      flatMap_map_comp es
        (openResolutionForm config deviceMtu key cookieKey).up TcpSettleUp.base
    rw [hMap]
    exact ups_liftEv_forall₂ hU
  · rw [downs_append, downs_liftEv_eq, Rfc.madeDown, List.flatMap_append, List.flatMap_map]
    exact forall₂_append before.down hD

private theorem kept_append_settle_ev {l : List TcpSettleEv} {h : List LayerEvSettle}
    (slot : Usize) (did : Bool) (ev : TcpSettleEv)
    (before : Kept (openResolutionFormWithSettle config deviceMtu key cookieKey)
      tcpReadingWithSettle l h)
    (hAllow : (openResolutionFormWithSettle config deviceMtu key cookieKey).Allowed (l ++ [ev]))
    (hBelow : (openResolutionFormWithSettle config deviceMtu key cookieKey).below ev = [])
    (hAbove : (openResolutionFormWithSettle config deviceMtu key cookieKey).above ev = [.settle slot.val])
    (hUp : (openResolutionFormWithSettle config deviceMtu key cookieKey).up ev = [.settled did])
    (hDown : (openResolutionFormWithSettle config deviceMtu key cookieKey).down ev = []) :
    Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle
      (l ++ [ev]) (h ++ [.above (.call (.inr (.inl slot))), .up (.answer (.inr (.inl did)))]) :=
  ⟨hAllow,
   by simp [before.below, tookBelow_append, tookBelow, hBelow],
   by simp [before.above, tookAbove_append, tookAbove, hAbove, tcpReadingWithSettle],
   by rw [ups_append, Rfc.madeUp, List.flatMap_append, List.flatMap_singleton, hUp]
      exact forall₂_append before.up (List.Forall₂.cons rfl List.Forall₂.nil),
   by rw [downs_append, Rfc.madeDown, List.flatMap_append, List.flatMap_singleton, hDown]
      change List.Forall₂ tcpReadingWithSettle.down (downs h ++ []) (_ ++ [])
      rw [List.append_nil, List.append_nil]
      exact before.down⟩

theorem kept_append_settle_noop {l : List TcpSettleEv} {h : List LayerEvSettle} (slot : Usize)
    (before : Kept (openResolutionFormWithSettle config deviceMtu key cookieKey)
      tcpReadingWithSettle l h) :
    Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle
      (l ++ [.settleNoop slot.val])
      (h ++ [.above (.call (.inr (.inl slot))), .up (.answer (.inr (.inl false)))]) :=
  kept_append_settle_ev slot false (.settleNoop slot.val) before
    ⟨by
      rw [project_append, project_settleNoop, List.append_nil]
      exact allowed_settled_append _ before.allowed.1,
     (settleFlushTimeOk_append_settleNoop l slot.val).mpr before.allowed.2⟩ rfl rfl rfl rfl

theorem kept_append_settle_clean {l : List TcpSettleEv} {h : List LayerEvSettle} (slot : Usize)
    (before : Kept (openResolutionFormWithSettle config deviceMtu key cookieKey)
      tcpReadingWithSettle l h) :
    Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle
      (l ++ [.settleClean slot.val])
      (h ++ [.above (.call (.inr (.inl slot))), .up (.answer (.inr (.inl true)))]) :=
  kept_append_settle_ev slot true (.settleClean slot.val) before
    ⟨by
      rw [project_append, project_settleClean, List.append_nil]
      exact allowed_settled_append _ before.allowed.1,
     (settleFlushTimeOk_append_settleClean l slot.val).mpr before.allowed.2⟩ rfl rfl rfl rfl

theorem kept_append_settle_flush {l : List TcpSettleEv} {h : List LayerEvSettle}
    (slot : Usize) (t nm : Nat)
    (before : Kept (openResolutionFormWithSettle config deviceMtu key cookieKey)
      tcpReadingWithSettle l h)
    (allowedAfter : (openResolutionForm config deviceMtu key cookieKey (SettledBefore l)).Allowed
      (project l ++ [.flushAbort t nm]))
    (tLe : t ≤ (openResolutionFormWithSettle config deviceMtu key cookieKey).latest l) :
    Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle
      (l ++ [.settleFlush slot.val t nm])
      (h ++ [.above (.call (.inr (.inl slot))), .up (.answer (.inr (.inl true)))]) :=
  kept_append_settle_ev slot true (.settleFlush slot.val t nm) before
    ⟨by rw [project_append, project_settleFlush]; exact allowed_settled_append _ allowedAfter,
     (settleFlushTimeOk_append_settleFlush l slot.val t nm).mpr
       ⟨before.allowed.2, by rwa [← openResolutionFormWithSettle_latest]⟩⟩ rfl rfl rfl rfl

/-- Preserve the ordinary pull events and record which call asked for them. -/
def addressedReportEvents (report : layer.Pulled Ab) (events : List (CallsEv Msg)) :
    List TcpSettleEv :=
  .pullReport (match report with
    | .Up _ => none
    | .Nothing => some false
    | .Taken => some true) :: events.map TcpSettleEv.base

@[simp] theorem project_addressedReportEvents (report : layer.Pulled Ab) (events : List (CallsEv Msg)) :
    project (addressedReportEvents report events) = events := by
  simp [addressedReportEvents, TcpSettleEv.toBase]

theorem settledBefore_append_report (l : List TcpSettleEv) (report : layer.Pulled Ab)
    (events : List (CallsEv Msg)) :
    SettledBefore (l ++ addressedReportEvents report events) = SettledBefore l :=
  settledBefore_append_quiet l fun e member => by
    rcases List.mem_cons.mp member with rfl | later
    · rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp later; rfl

theorem settleFlushTimeOk_addressedReportEvents {l : List TcpSettleEv}
    (hok : SettleFlushTimeOk l) (report : layer.Pulled Ab) (events : List (CallsEv Msg)) :
    SettleFlushTimeOk (l ++ addressedReportEvents report events) :=
  (settleFlushTimeOk_append_iff l _).mpr ⟨hok, settleFlushTimeOkFrom_map_base _ events⟩

/-- The report's existing RFC events read back as the response to the addressed
call. An empty native answer records one response even though it has no
TCP report to put on the boundary. -/
theorem kept_append_addressed_pull
    {l : List TcpSettleEv} {events : List (CallsEv Msg)}
    {h : List LayerEvSettle} {base : List LayerEv} {report : layer.Pulled Ab}
    (before : Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle l h)
    (baseBefore : Kept (openResolutionForm config deviceMtu key cookieKey (SettledBefore l)) tcpReading (project l) base)
    (baseAfter : Kept (openResolutionForm config deviceMtu key cookieKey (SettledBefore l)) tcpReading
      (project l ++ events) (base ++ pulled report)) :
    Kept (openResolutionFormWithSettle config deviceMtu key cookieKey) tcpReadingWithSettle
      (l ++ addressedReportEvents report events)
      (h ++ [.above (.call (.inr (.inr ()))), .up (.answer (.inr (.inr report)))]) := by
  let r := openResolutionFormWithSettle config deviceMtu key cookieKey
  have unsplit : Kept r tcpReadingWithSettle (l ++ events.map TcpSettleEv.base) (h ++ pulled report) := by
    simpa only [liftEv_pulled] using kept_append_base before baseBefore baseAfter
  obtain ⟨below, above, up, down⟩ := Kept.step before unsplit
  have noBelow : (events.map TcpSettleEv.base).flatMap r.below = [] := by
    cases report <;> exact below
  have noAbove : (events.map TcpSettleEv.base).flatMap r.above = [] := by
    cases report <;> exact above
  have noDown : r.madeDown (events.map TcpSettleEv.base) = [] := by
    cases report <;> exact List.forall₂_nil_left_iff.mp down
  refine ⟨⟨by
      rw [project_append, project_addressedReportEvents]
      exact allowed_settled_append _ baseAfter.allowed,
    settleFlushTimeOk_addressedReportEvents before.allowed.2 _ _⟩, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, before.below, tookBelow_append]
    change _ ++ ([] ++ (events.map TcpSettleEv.base).flatMap r.below) = _
    rw [List.nil_append, noBelow]
    rfl
  · rw [List.flatMap_append, before.above, tookAbove_append]
    change _ ++ ([.pullReport] ++ (events.map TcpSettleEv.base).flatMap r.above) = _
    rw [noAbove]
    rfl
  · rw [ups_append, Rfc.madeUp, List.flatMap_append]
    apply forall₂_append before.up
    cases report with
    | Nothing | Taken =>
      have nil : (events.map TcpSettleEv.base).flatMap r.up = [] :=
        List.forall₂_nil_left_iff.mp up
      change List.Forall₂ tcpReadingWithSettle.up
        [.answer (.inr (.inr _))] ([.emptyReport _] ++ (events.map TcpSettleEv.base).flatMap r.up)
      rw [nil]
      exact .cons rfl .nil
    | Up record =>
      change List.Forall₂ tcpReadingWithSettle.up [.record record] _ at up
      change List.Forall₂ tcpReadingWithSettle.up
        [.answer (.inr (.inr (.Up record)))] ((events.map TcpSettleEv.base).flatMap r.up)
      obtain ⟨answer, tail, read, rest, eq⟩ := List.forall₂_cons_left_iff.mp up
      rw [eq]
      have same : tcpReadingWithSettle.up (.answer (.inr (.inr (.Up record)))) answer := by
        cases answer <;> exact read
      exact .cons same rest
  · rw [downs_append, Rfc.madeDown, List.flatMap_append]
    change List.Forall₂ tcpReadingWithSettle.down (downs h ++ [])
      (r.madeDown l ++ ([] ++ r.madeDown (events.map TcpSettleEv.base)))
    simpa only [noDown, List.nil_append, List.append_nil] using before.down

end ReadingAndKept

#print axioms kept_append_addressed_pull

end TcpLayerTopJoin
