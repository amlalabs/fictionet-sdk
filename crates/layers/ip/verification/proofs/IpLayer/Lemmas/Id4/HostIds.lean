import Ip.Facts.Machines
import IpLayer.Effect.Identification4
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.Id4.IdsStep
import IpLayer.Top.HostSettings

/-! # The counters of IPv4 Identifications the host `Host` keeps

`hostIds` reads them as the rules of the draws do (`Whole.Ids4`), `IdsStep` is what an event does to them
(`Whole.Ids4.Step`), and `IdsRun` is a run of events with the counters after each. One draw of `take` (`Issue`) is a
draw of the rules (`Issue.drawn`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerId4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The time the host clock never reaches. -/
abbrev clockCap : Nat := U64.max

/-- The counter a host configured by `c` picks for a datagram. -/
noncomputable abbrev counterOf (c : Config) : BitVec 32 → BitVec 32 → Nat → Nat :=
  EndpointsProofs.ipv4IdCounter (EndpointsProofs.foldKey c.ipv4_id_key) 64

/-- The counters of the host, and its clock. -/
def hostIds (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Whole.Ids4 :=
  ⟨counters host.ident4, leftUntil host.ident4, host.now.val⟩

/-- A host with the same table and a clock that did not go back. -/
theorem hostIds_idle {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : host'.ident4 = host.ident4)
    (later : host.now.val ≤ host'.now.val) : (hostIds host).Idle (hostIds host') :=
  ⟨later, congrArg counters same, congrArg leftUntil same⟩

/-- A host with the same table and the same clock. -/
theorem hostIds_same {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : host'.ident4 = host.ident4)
    (clock : host'.now = host.now) : hostIds host' = hostIds host := by
  simp only [hostIds, same, clock]

/-- A host with the same table, at the clock `t`. -/
theorem hostIds_at {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {t : Nat} (same : host'.ident4 = host.ident4)
    (clock : host'.now.val = t) : hostIds host' = { hostIds host with now := t } := by
  simp only [hostIds, same, clock]

/-- What the event `e` from `q` to `q'` does to the counters, which it takes from `i` to `i'`. -/
abbrev IdsStep (c : Config) (q : Whole.State) (i : Whole.Ids4) (e : Whole.Ev) (q' : Whole.State) (i' : Whole.Ids4) :
    Prop :=
  i.Step clockCap (counterOf c) ipChoices (q.owed ≠ []) (q'.sent4.drop q.sent4.length) e i'

/-- The messages `owe` became owed behind `owed`, and took the counters from `i` to `i'`. It is what `IdsStep` says of an
event that owes them. -/
abbrev IdsOwe (c : Config) (owed : List StackBoundary.Frame) (i : Whole.Ids4) (owe : List StackBoundary.Frame)
    (i' : Whole.Ids4) : Prop :=
  i.now ≤ i'.now ∧ i'.left = i.left ∧ i.Owes clockCap (counterOf c) ipChoices (owed ≠ []) i' owe

/-- A step of IP with the memory `mem` under the configuration `cfg`. Only one that grows loses a message. -/
abbrev _root_.IpLayerHost.IpStep (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig) :
    Whole.State → Whole.Ev → Whole.State → Prop :=
  Whole.LossyStep (mem.MESSAGE_BYTES_GROW = ok true) cfg ipChoices

/-- The events `es` run from `q` to `q'` under the configuration `cfg`, and take the counters from `i` to `i'`. -/
def IdsRun (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig) (c : Config) (q : Whole.State) (i : Whole.Ids4) (es : List Whole.Ev) (q' : Whole.State)
    (i' : Whole.Ids4) : Prop :=
  Machines.Rfc.Runs (· = (q, i))
    (fun p e p' => IpStep mem cfg p.1 e p'.1 ∧ IdsStep c p.1 p.2 e p'.1 p'.2) es (q', i')

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig} {c : Config} {q q₁ q' : Whole.State} {i i₁ i' : Whole.Ids4} {es : List Whole.Ev}

/-- No event. -/
theorem IdsRun.nil : IdsRun mem cfg c q i [] q i := Machines.Rfc.Runs.nil rfl

/-- One more event. -/
theorem IdsRun.snoc {e : Whole.Ev} (run : IdsRun mem cfg c q i es q₁ i₁) (step : IpStep mem cfg q₁ e q')
    (ids : IdsStep c q₁ i₁ e q' i') : IdsRun mem cfg c q i (es ++ [e]) q' i' :=
  Machines.Rfc.Runs.snoc run ⟨step, ids⟩

/-- The run without the counters. -/
theorem IdsRun.runs (run : IdsRun mem cfg c q i es q' i') :
    Machines.Rfc.Runs (· = q) (IpStep mem cfg) es q' := by
  unfold IdsRun at run
  generalize last : (q', i') = p at run
  obtain rfl : p.1 = q' := last ▸ rfl
  clear last
  induction run with
  | nil start => exact .nil (congrArg Prod.fst start)
  | snoc _ step ih => exact .snoc ih step.1

/-- A run of events that owe no message and let none leave keeps the counters. -/
theorem IdsRun.silent (run : Machines.Rfc.Runs (· = q) (Whole.Step cfg ipChoices) es q')
    (silent : ∀ e ∈ es, e.Silent4) (idle : i.Idle i') (none_ : es = [] → i' = i) : IdsRun mem cfg c q i es q' i' := by
  cases run with
  | nil start => rw [start, none_ rfl]; exact .nil
  | snoc before step =>
    refine .snoc (i₁ := i) ?_ (.inl step) (.silent (silent _ (List.mem_append_right _ List.mem_cons_self)) idle)
    replace silent := fun e m => silent e (List.mem_append_left _ m)
    clear step none_
    induction before with
    | nil start => rw [start]; exact .nil
    | snoc _ step ih =>
      exact .snoc (ih fun e m => silent e (List.mem_append_left _ m)) (.inl step)
        (.silent (silent _ (List.mem_append_right _ List.mem_cons_self)) (.refl _))

/-- The counter the rules read for `d` is the one its tuple draws from. -/
theorem counterOf_eq {table : id4.Identifications} {tuple : id4.Tuple} {d : Ipv4Datagram}
    (keyed : table.key = EndpointsProofs.foldKey c.ipv4_id_key)
    (key : Ipv4IdKey d = (tuple.source.val, tuple.destination.val, tuple.protocol.val)) :
    ipv4IdCounterOf (counterOf c) d = bucketOf table tuple := by
  simp only [Ipv4IdKey, Prod.mk.injEq] at key
  obtain ⟨src, dst, protocol⟩ := key
  have source : d.header.src = tuple.source.bv := BitVec.eq_of_toNat_eq src
  have destination : d.header.dst = tuple.destination.bv := BitVec.eq_of_toNat_eq dst
  simp only [ipv4IdCounterOf, bucketOf, source, destination, protocol, keyed]

/-- `take` draws the Identification of the datagram `d`, sent or owed while messages wait (`waits`) only when it is
told so. -/
theorem Issue.drawn {before after : id4.Identifications} {tuple : id4.Tuple} {now life : U64} {waiting : Bool} {id : U16}
    {d : Ipv4Datagram} {waits : Prop} (issue : Issue before after tuple now life waiting id)
    (keyed : before.key = EndpointsProofs.foldKey c.ipv4_id_key)
    (key : Ipv4IdKey d = (tuple.source.val, tuple.destination.val, tuple.protocol.val))
    (read : d.header.identification.toNat = id.val) (alive : 0 < life.val) (nonAtomic : ¬ Ipv4Atomic d)
    (told : waits → waiting = true) :
    Ipv4IdDrawn (counterOf c) now.val (leftUntil before) waits (counters before) (counters after) d := by
  have counter := counterOf_eq keyed key
  have bound : id.val < 65536 := by scalar_tac
  refine ⟨fun atomic => absurd atomic nonAtomic, fun _ used held => ?_, fun _ => ?_, fun _ => ?_, fun b => ?_,
    fun _ b other => ?_⟩
  · rw [counter] at used held ⊢
    rw [read, ← issue.given used (held.imp_left told), Nat.mod_eq_of_lt bound]
  · rw [counter, issue.written, read, Nat.mod_mod]
  · rw [counter, issue.held]
    scalar_tac
  · by_cases own : b = bucketOf before tuple
    · rw [own, issue.held]
      exact Nat.le_max_left _ _
    · rw [issue.other b own]
  · rw [counter] at other
    exact issue.other b other

end IpLayerId4
