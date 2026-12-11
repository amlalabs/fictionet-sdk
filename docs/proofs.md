# Writing proofs

How the hand-written Lean of every package is laid out and written. Every
proof package (link, IP, UDP, TCP, DNS, DHCP, the stack and `net`, and any
new one) follows it, so a reader of one package can read them all, a script
can find and fix every instance of a form, and a review can check a file
against one page.

The aim is one property: **a change to the Rust code breaks the one lemma
that states what the changed function does, and the proofs that really read
the fact that changed, and nothing else.** When proofs walked through the
translated code, a batch of 225 Rust fixes broke 836 proof modules at once.
On TCP, a Rust change that moved one `let` in `take_general` broke 33 files
before its callers read it through an effect lemma, and 3 after (the effect
file and two files not yet converted).

The fragile-proof lint (`tools/lean/lint`) refuses some of what this page
forbids. Where it does, the rule says so. The lint is a floor, not the
rule: a file can pass it and still break this page.

## Contents

1. [The folders of a proof package](#1-the-folders-of-a-proof-package)
2. [Small files and a wide import graph](#2-small-files-and-a-wide-import-graph)
3. [Effect files](#3-effect-files)
4. [Parts of a native record](#4-parts-of-a-native-record)
5. [Named facts](#5-named-facts)
6. [Invariants and their frames](#6-invariants-and-their-frames)
7. [Builders](#7-builders)
8. [What a reader may do](#8-what-a-reader-may-do)
9. [Canonical proof shapes](#9-canonical-proof-shapes)
10. [Names](#10-names)
11. [Nothing left behind](#11-nothing-left-behind)
12. [Adding a field to a native record](#12-adding-a-field-to-a-native-record)
13. [The deliberate-change test](#13-the-deliberate-change-test)
14. [Day to day](#14-day-to-day)

Paths below are under the package's proof folder (`layers/link/verification/`
and so on) unless they start at the repository root.

## 1. The folders of a proof package

A package's hand-written proofs live in one folder named for the package
(`LinkLayer/`, `DhcpEngine/`), next to `generated/` (the Aeneas translation)
and the acceptance file. Inside it, six folders, and nothing else:

| Folder | Holds | Never holds |
|---|---|---|
| `Record/` | `Part` and `Part.Same` for each native record, `Keeps`, the `frame_same` tactic, named views of RFC-spec clauses (`Record/Clause/`), builders of native values (`Record/Build.lean` or `Record/Build/`) | proofs about translated functions |
| `Effect/` | one file per translated function: what a call does | invariants, RFC statements, top theorems |
| `Inv/` | each invariant as a structure, its frame lemma, its builders | step proofs |
| `Lemmas/` | facts that read no translated function body: about the spec, about invariants, about values | `unfold` of translated code, `*_loop` names |
| `Step/` | one call keeps the invariant and meets its spec clause | imports of other `Step/` files |
| `Top/` | the package's top theorems, as the acceptance file checks them | anything a `Step/` file needs |

The package root (`LinkLayer.lean`) imports what the acceptance file needs.
`generated/` is written by `cargo xtask aeneas` and never edited.

Why: each kind of change has one place to land. A Rust change lands in
`Effect/`, an RFC-spec change in `Record/Clause/` and the step that reads
the clause, a new invariant fact in `Inv/` and the steps that write what it
reads.

Example: `layers/link/verification/LinkLayer/` has all six folders.
Not this: an invariant declared in a lemma file
(`IpLayer/Lemmas/Send/Ipv4BuiltOfWrite.lean:139`, `structure IpInv`).

## 2. Small files and a wide import graph

Lake builds a file once everything it imports is built, and builds files
that do not depend on each other at the same time. So the build is as fast
as the longest chain of imports, and a file is as easy to edit as it is
short. The rules:

- **One topic per file.** A topic is one function's effect, one invariant,
  one step, one group of lemmas about one thing. The file's name says the
  topic.
- **A few hundred lines.** Aim for under 500. Past 1,000 the lint refuses
  the file (`length`); split it by topic, not by line count.
- **Import only what the file uses.** Never import a module to reach what
  it imports. An unused import lengthens the chain for nothing.
- **Shallow and wide.** `Effect/` files import only the translation (its
  `Groups.*` module where it has one), `Record/`, the effect files of the
  functions they call, and the core files whose definitions they state
  facts with. `Step/` files never import another `Step/`
  file (the lint refuses it, `step-import`); a lemma two steps share moves
  to a small `Lemmas/` file. No file inside the tree only re-exports other
  files; the package root is the one umbrella.
- **Find by name.** A function's effect file is found from its Rust name:
  `Effect/<module>/<Function>.lean` (`Effect/Tcp/StepClock.lean` for
  `Tcp::step_clock`). An invariant's frame is `Inv/<Invariant>/Frame.lean`.
- **One place per fact.** If two files need a lemma, it lives in one small
  lemma file both import, never in both.

Why: a 3,000-line file is rebuilt whole for a one-line change and holds
many topics that should break separately. A chain of 50 files builds one
after another even on many cores.

```lean
-- This: Effect/Tcp/StepClock.lean
import FictionetLayerTcp
import RfcRefines
```

Not this: a step file that imports another step to reuse one lemma
(`TcpLayer/Step/Data/OnTime/HostFinishLiveRecords.lean` imports
`Step/Data/OnTime/HostReadsAppendFinish`).

How to measure: the lint's site inventory (`cargo xtask lint sites`)
lists long files and step imports. The import chain of a file is its
`import` lines followed down the tree.

## 3. Effect files

The stack organizes effects under `StackProofs/Effect/Stack`, `Ingress`,
`Tx`, and `Transports`. Each translated operation has its own equation or
result lemmas. Shared record and cross-operation composition facts belong
in `StackProofs/Lemmas`; acceptance imports the effect owners directly,
not a differential-testing proof bundle.

An effect file states what one translated function does, so that no other
proof reads the function's body. It is the only file that unfolds the
function, names its `match_N` matchers, or names its `*_loop`s.

### The two forms

**One outcome** (the function always answers the same shape): an exact
equation, `<fn>_eq`, with the result written as definitions in the same
file.

```lean
-- Effect/Tcp/StepClock.lean:79
def effNow (s : Tcp M Bf Rn Rw Ow) (now : U64) : U64 := …
def stepped (s : Tcp M Bf Rn Rw Ow) (now : U64) : Tcp M Bf Rn Rw Ow := …

theorem step_clock_eq (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    Tcp.step_clock mem s now = ok (effNow s now, stepped s now) := by
  unfold Tcp.step_clock effNow stepped
  rw [clock_at_eq, bind_ok]
  split <;> rfl
```

Facts about the result (`effNow_val`, `stepped_eq : stepped s now = { s with
clock := effNow s now }`) are lemmas in the same file, proved from the
definitions, not from the function.

**Several outcomes**: an inductive `<Fn>Run` with one constructor per
outcome, and one iff, `<fn>_effect`.

```lean
-- DnsEngine/Effect/Tick/Unreachable.lean:23, :114
/-- What server `j` does to the mask. -/
inductive UnreachableStep (c : Config P X) (request : Lookup S) : Usize → U64 → U64 → Prop
  /-- A source reaches the server: kept. -/
  | reach {j mask wanted remote src} (small : j.val < 64)
      (want : Array.index_usize request.sources j = ok wanted)
      (toward : Array.index_usize request.servers j = ok remote)
      (source : tick.Config.source_to c remote wanted = ok src)
      (below : src.val < c.source_count.val) : UnreachableStep c request j mask mask
  /-- No source reaches the server: its bit is set. -/
  | unreach … (past : c.source_count.val ≤ src.val) (shift : (1#u64 <<< j) = ok bit) :
      UnreachableStep c request j mask (mask ||| bit)
  …

theorem unreachable_effect (c : Config P X) (request : Lookup S) (r : U64) :
    tick.Config.unreachable c request = ok r ↔ UnreachableRun c request r
```

A constructor's premises are the calls the run made, each stated with the
other translated function it calls and what that answered
(`(source : tick.Config.source_to c remote wanted = ok src)`), never with
the body's own `let`s, matches or tuples. Every premise has a name, the name of the call it
states (`clock`, `decode`, `find`), so a reader takes it by name.

Not this:

```lean
-- an existential post: states some facts and hides the rest, so the next
-- caller that needs another fact opens the function again
theorem clear_offers_spec … : ∃ offers', Client.clear_offers self = ok { self with offers := offers' } ∧ …
-- unnamed premises: a reader can only take them by position
| owed {…} : PrepareSettle mem s now s1 s2 s3 ready → ready ≠ s3.owed_len → … → PrepareRun s now … s3
```

Why: the iff gives both directions with nothing lost. A proof that has a
run reads it with `cases (f_effect …).mp run`; a proof that needs a run
builds it with `(f_effect …).mpr (.ctor …)`. A change to how the body is
written changes only this file; a change to what it does changes one
constructor and the proofs that build or read it.

### What else goes in the file

- A value the body computes inline gets a short definition here
  (`stampEcr sg`, the TSval a reset echoes), so no constructor names the
  body's locals.
- A part the translation repeats (Aeneas inlines a tail once per branch)
  is one sub-relation (`AtRow`, `Arrive` in `Effect/Tcp/TakeGeneral.lean`),
  stated once.
- An equation over the whole `Result`, failures included, that the iff over
  `ok` cannot give (`take_general_step`: the call reads `now` only through
  `step_clock`).
- Nothing else: no invariant, no RFC statement, no restated `Result`
  helpers (section 11).

### The module doc

Every effect file starts with a doc that says, in plain words, what the
function does and names its effect lemma and that it is the one proof that
unfolds the function:

```lean
/-! # `Client::apply`, the one place proofs read it

`apply` runs one command. `Boot` boots a stopped client; … Every other case
refuses the command and leaves the client as it was.

`apply_effect` states a run as `ApplyRun`. It is the only proof that
unfolds `Client.apply`. -/
```

### Loops

Aeneas writes a Rust loop as a recursive `*_loop` function. Read it through
the loop lemmas in `base/core/verification/CoreProofs/Lemmas/Loop/`: a
search (stops at the first index that hits) through `Loop.loopSearch_iff`
and `LoopFirst`; a fold (carries a value through every index) through
`Loop.loopFold_iff` and `LoopFold` (`For.lean`); a `while` loop
(`Std.loop body`) through `Loop.loopWhile_iff` and `LoopWhile`
(`While.lean`); a loop over `chunks_exact` through `Loop.loopChunks_iff`
and `LoopChunks` (`Chunks.lean`). These runs carry no step count; work
bounds read the counted twins (section 9.6). A proof that needs fixpoint
induction itself takes its
admissibility from `Loop.answers_admissible` (`Admissible.lean`), never
from a copy of the `csup_ret_mem` argument. The effect file proves only one
iteration, `done` (past the bound) and `step` (one index), and states the
loop's run with the iteration's relation:

```lean
-- DnsEngine/Effect/Tick/Unreachable.lean:23, :47
inductive UnreachableStep (c : Config P X) (request : Lookup S) : Usize → U64 → U64 → Prop
  | …                                       -- what one index does to the value
private theorem unreachable_loop_iff … :
    tick.Config.unreachable_loop c request n mask i = ok r ↔ LoopFold n (UnreachableStep c request) i mask r := by
  apply loopFold_iff (fun mask i => tick.Config.unreachable_loop c request n mask i)
  · …                                       -- done
  · …                                       -- step
```

Not this: a hand-rolled induction on `count - at_` per loop, with the
loop's body unfolded in each case (`LinkLayer/Effect/NdDefaultRouter.lean:88`),
or a loop lemma in a step file (`UdpLayer/Step/Boot.lean:100`,
`permit_loop_spec`).

Why: every loop reads the same way, and the induction is written once.

## 4. Parts of a native record

Each native record a proof changes gets, in `Record/<Record>.lean`, an
enum `Part` with one constructor per field, named as the Rust field in
lower camel case (a nested record's fields split out: `nd.cache` is
`ndCache`), and `Part.Same p s s'`, which says `s'` keeps
field `p` of `s`. `Keeps changed s s'` says every part outside `changed`
is kept.

```lean
-- LinkLayer/Record/Link.lean:22, :37; Record/Keeps.lean:22
inductive Part where
  | medium | address | addresses | owedLen | now | due | ndCache | …
def Part.Same : Part → Link … → Link … → Prop
  | .now, s, s' => s'.now = s.now
  | .ndCache, s, s' => s'.nd.cache = s.nd.cache
  …
def Keeps (changed : List Part) (s s' : Link …) : Prop := ∀ p, p ∉ changed → p.Same s s'
```

The `frame_same [e₁, …]` tactic (`LinkLayer/Record/SameTactic.lean:20`)
closes a `Keeps` goal: a part in `changed` by `decide`, every other part by
`rfl` or by rewriting with the step's equations. A package has one
`frame_same`; a step never writes the case split by hand.

When an invariant also reads the RFC spec's state, that state gets its own
enum, `SpecPart`, with `SpecPart.Same`, in `Record/Spec.lean`.

Not this: the same case split pasted at each step,
`(by intro p hp; cases p <;> first | exact absurd (by decide) hp | rfl)`
(`DhcpEngine/Step/Client/Stage/Clock.lean:121`), or a part enum declared in
an invariant's frame file (`DnsEngine/Inv/Resolver/Frame.lean:19`).

Why: a new Rust field costs one `Part` constructor and one `Same` arm. No
step changes unless it writes the field.

## 5. Named facts

A proposition with more than four facts is a structure with one named field
per fact. Readers read fields by name; producers build with `{ … }` or
`{ h with … }`.

```lean
-- UdpLayer/Step/Wake.lean:22
structure WakeDeferred (s : Udp X M P R AD) (n : Usize) (w : U64) : Prop where
  /-- The wake is at `U64.MAX - 1`. -/
  at_deferral : w.val = U64.max - 1
  /-- A deferral is set. -/
  deferred : s.deferred_at ≠ core.num.U64.MAX
  /-- Some row's send queue is not empty. -/
  busy : ∃ i sock, i.val < n.val ∧ … ∧ sock.tx.len ≠ 0#usize
```

- A field states one fact. Not `groups4 : a ∧ b` (`IpLayer/Lemmas/Send/Ipv4BuiltOfWrite.lean`,
  `IpInv0`): two fields.
- A field's name says what it states, in snake case: `una_le_ack`,
  `owed_len_le`, not `h3` or `part2`.
- A result with a witness is a structure that carries the witness as a
  field, not `∃ x, A ∧ B ∧ C ∧ D ∧ E`.

Not this: `h.2.2.2.1` (lint: `projection`), `obtain ⟨a, b, c, d, e, f⟩ := h`
(lint: `slots`), a 30-conjunct `def` (lint: `conjunction`).

Why: a fact added or removed shifts every position after it. Read by name,
a proof breaks only when the fact it names changes.

### Views of RFC-spec clauses

The RFC specs under `rfc/` are written as the RFC is written, often as long
conjunctions. Never edit a spec to suit a proof. Instead,
`Record/Clause/<Spec>.lean` restates each clause with more than four facts
as a structure, with one `<clause>_iff` that says it is the clause:

```lean
-- LinkLayer/Record/Clause/Station.lean:16, :30
structure ArpReceive (c : Link.Station.Config) (q : Link.Station.State) … (q' : Link.Station.State) : Prop where
  receives : Eth.Receives b (.ok f)
  recognized : c.recog.Recognizes f.dst
  …
  next : q' = { q with … }

theorem arp_iff : Link.Station.Step c q (.arp b f t chk p) q' ↔ ArpReceive c q b f t chk p q'
```

The `_iff` proof is the one proof that reads the clause in order. Every
other proof goes through the structure.

## 6. Invariants and their frames

Each invariant is a structure in `Inv/<Invariant>.lean`, one fact per
field (section 5). Its frame lemma, in `Inv/<Invariant>/Frame.lean`,
lets a step state only what it changed.

The frame file has, in namespace `<Package><Invariant>Frame`
(`LinkStateFrame` for `StateInv`):

| Name | What it is |
|---|---|
| `Fld` | one constructor per field of the invariant, named as the field in lower camel case (`due_bound` is `dueBound`) |
| `Fld.holds` | each field's statement, word for word |
| `Fld.reads` | the `Part`s (and `SpecPart`s) each field reads |
| `Fld.Touched f changed` | whether `f` reads a part in `changed` |
| `inv_iff` | the invariant holds exactly when every `Fld` holds |
| `Fld.frame` | a field holds after a step that keeps every part it reads |
| `inv_frame` | the frame theorem |
| tactic `<inv>_frame_rest` | opens the `rest` premise: one goal per touched field, `case <fld> =>` |

```lean
-- LinkLayer/Inv/State/Frame.lean:182
theorem inv_frame (h : StateInv c s q) (changed : List Part) (specChanged : List SpecPart)
    (same : ∀ p, p ∉ changed → p.Same s s')
    (specSame : ∀ p, p ∉ specChanged → p.Same q q')
    (rest : ∀ f : Fld, f.Touched changed specChanged = true → f.holds c s' q') :
    StateInv c s' q'
```

`inv_iff` is checked by Lean in both directions, so `Fld.holds` cannot
drift from the structure. `Fld.reads` is the one table a person writes by
hand; `Fld.frame` checks it (a field that reads a part not listed fails to
prove).

Not this: a step that rebuilds every field,
`exact { slot_wf := …, unique_tcb := hinv.unique_tcb, unique_listen := hinv.unique_listen, … }`.

Why: with the frame, a new invariant field costs one `Fld` constructor,
its `holds` and `reads` lines, and a proof at each step that writes what
it reads. Every other step is untouched.

## 7. Builders

Two kinds, both so that a new field is written once.

**Invariant builders**, in `Inv/<Invariant>/Builders.lean`: a step that
changes one field in a way many steps share, named `<Inv>.with_<field>`.

```lean
-- LinkLayer/Inv/State/Builders.lean:16
theorem StateInv.with_due (inv : StateInv c s q) (hdb : dueBound { s with due := d }) :
    StateInv c { s with due := d } q :=
  LinkStateFrame.inv_frame inv [.due] [] (by frame_same) (by frame_same) (by
    state_frame_rest
    case dueBoundFld => exact hdb)
```

**Value builders**, in `Record/Build.lean` or a topic file under
`Record/Build/`: one function per native record
that checks and examples need, taking the fields that matter, with a
default for every other field.

```lean
-- DhcpEngine/Record/Build.lean:29
def hostContext (ethernet : Bool := false) (tcp_keepalive : Bool := false) … : HostContext :=
  { ethernet, tcp_keepalive, … }
```

Not this: a full literal of a native record in a proof or check
(lint: `literal`). Build with `{ s with … }` or a builder.

## 8. What a reader may do

A reader is any proof outside the effect file of the function it reads.

| A reader may | A reader may not |
|---|---|
| `cases (f_effect …).mp run with \| ctor x y => …` | `unfold f`, `delta f`, `simp [f]`, `rw [f]` (lint: `unfold`) |
| `rw [f_eq]`, `simp only [f_eq]` | close a goal naming `f` with `rfl` or `decide`, which evaluates the body (lint: `unfold`, shape `rfl`) |
| `(f_effect …).mpr (.ctor x y)` | name `f_loop` or `f.match_3` (lint: `loop`) |
| read a field: `h.owed_len_le`, `run.clock` | read by position: `h.2.2.1`, `⟨a, b, c, d, e⟩` (lint: `projection`, `slots`) |
| build `{ h with due_bound := hd }` | write every field of a native record (lint: `literal`) |
| `inv_frame inv [changed] …` | restate fields a frame carries |

Why: each "may not" makes the proof depend on how the Rust body or a
structure is written, so it breaks when that changes even if the fact it
needs did not.

## 9. Canonical proof shapes

The same kind of proof has the same shape in every package: the same
steps, in the same order, with the same names for the same roles. A reader
of one package then reads all; a script can find every instance; a review
checks a proof against its template.

### 9.1 An effect lemma (several outcomes)

```lean
theorem <fn>_to_run (h : f args = ok r) : <Fn>Run args r := by
  unfold f at h
  -- one branch per outcome; split each bind with bind_eq_ok, name each fact
  …
theorem <fn>_of_run (run : <Fn>Run args r) : f args = ok r := by
  cases run with
  | ctor x y => unfold f; simp only [x, y, bind_ok, …]
theorem <fn>_effect : f args = ok r ↔ <Fn>Run args r := ⟨<fn>_to_run, <fn>_of_run⟩
```

Instance: `TcpLayer/Effect/Tcp/TakeGeneral.lean` (`to_run` :511, `of_run`
:343, `take_general_effect` :547). Inside, rewrite an `if` with
`simp only [eq_true h, ↓reduceIte]` (a plain `simp only [h]` rewrites the
field inside the result too), and rewrite the translation's enum matches
with a small lemma over the matcher proved by `cases st <;> rfl`.

### 9.2 A frame lemma

```lean
theorem inv_frame (h : Inv s) (changed : List Part)
    (same : ∀ p, p ∉ changed → p.Same s s')
    (rest : ∀ f : Fld, f.Touched changed = true → f.holds s') : Inv s' := by
  refine (inv_iff s').2 fun f => ?_
  cases ht : f.Touched changed with
  | true => exact rest f ht
  | false => exact f.frame (fun p hp => same p (untouched ht p hp)) ((inv_iff s).1 h f)
```

Instance: `LinkLayer/Inv/State/Frame.lean:182`.

### 9.3 A step keeps the invariant

Three moves, in this order: read the call with its effect lemma, apply the
frame with the parts the call changed, prove only the touched fields.

```lean
theorem <call>_keeps (inv : Inv c s q) (run : f s x = ok s') : Inv c s' q := by
  cases (f_effect …).mp run with               -- 1. the effect
  | ctor clock write =>
    exact inv_frame inv [.now] (by frame_same [clock])   -- 2. the frame, naming what changed
      (by inv_frame_rest                          -- 3. only the touched fields
          case clockLe => exact …)
```

Instance: `LinkLayer/Inv/State/NewTick.lean:457` (`StateInv.tick`).

### 9.4 A call meets its RFC clause

Read the call with its effect, then build the spec's event from the clause
view, by name; carry the invariant with the frame.

```lean
theorem <call>_meets (inv : Inv c s q) (run : f s x = ok (r, s')) :
    ∃ q', Spec.Step c q (.ev …) q' ∧ Inv c s' q' := by
  cases (f_effect …).mp run with               -- 1. the effect
  | ctor decode write =>
    refine ⟨_, (Clause.ev_iff).mpr                -- 2. the clause, by name
      { receives := …, recognized := …, next := rfl }, ?_⟩
    exact inv_frame inv […] (by frame_same) (by inv_frame_rest …)   -- 3. the invariant
```

For the other direction (the spec requires the call to act), invert the
clause first, `obtain h := (Clause.ev_iff).mp hs`, read its fields by name,
then build the run with `(f_effect …).mpr (.ctor …)`.

Instance: `LinkLayer/Top/Deps/Macros.lean:297` (inversion through
`LinkStationStep.arp_iff`).

### 9.5 A loop

`loopSearch_iff` or `loopFold_iff` (section 3), with `done` and `step`
proved from the loop's one unfolding each:

```lean
private theorem <fn>_loop_iff … : f_loop … i acc = ok r ↔ LoopFold n <Fn>Step i acc r := by
  apply loopFold_iff (fun acc i => f_loop … acc i)
  · intro acc i r past; rw [f_loop]; simp [past]          -- done
  · intro acc i i1 r below inc; rw [f_loop]; simp [below, inc]   -- step
```

Instance: `DnsEngine/Effect/Tick/Unreachable.lean:47`.

The run says what the loop answers, not how long it took. The work of a
loop is a bound on its counted twin (9.6): `<loop>_rounds_le` in the
package's `work/` folder bounds the rounds, from what the loop scans
(`CodecWork/Loops.lean`, `checksum.add_words_loop_rounds_le`).

### 9.6 No hang, and work per call

`base/core/verification/LayerNoHangs.lean` states what no-hang means for a
layer (`NoHangs`: the moves keep a predicate, no more than `ticks` silent
moves in a row, a measure of work that each move lowers, a rank that wakes
do not raise). UDP proves it (`layers/udp/verification/UdpLayer/Top/NoHangs.lean`,
measures in `Lemmas/NoHangs/`, one lemma per move in `Step/NoHangs/`). A move
that lowers the measure takes the shape of 9.3: one lemma per call, read
through the call's effect lemma, over a state the invariant holds of.

```lean
-- a move lowers the measure
theorem <call>_lowers (inv : Inv c s q) (run : f s now = ok s') : work now s' < work now s := by
  cases (f_effect …).mp run with
  | ctor … => …            -- read the run; compare the measure by named fields
```

The work one call does has one source: the call's counted twin. A work
bound is never written any other way.

- **The twin.** `cargo xtask counted` writes a counted twin of every
  translated function that the entrances in `<crate>/verification/counted.roots`
  reach. A twin is the function's own text in the monad `Counted.C`, a
  `Result` that also carries a count. The function's entry is one step
  (`Counted.tick`), and so is each round of a loop. A caller callback
  (storage) is one step. A copy or a fill is one step plus one per element.
  Twins are generated files in `<crate>/verification/counted/`, library
  `<Module>Counted`. Never edit them.
- **The link to the translation.** Each twin has a generated `.erase`
  lemma: the twin returns `ok (r, c)` for some `c` exactly when the
  translated function returns `ok r`. A proof about the function (an effect
  lemma, an invariant) gives the twin's run through `.erase`.
- **The bound.** `Counted.Bounded t K` says every `ok` run of the twin `t`
  counts at most `K` steps (`CoreProofs/Lemmas/CountedBound.lean`).
  `bound_walk` bounds a twin's body from the bounds of the twins it calls.
  `counted_cost f` declares `f.cost` and `f.bounded` for a twin whose work
  is the same for every input. `counted_work f` declares `f.work` from
  premises, for a twin whose work depends on its input. A loop needs its
  rounds bounded first (9.5).
- **The call.** One theorem per call, `<layer>_<call>_work`, in
  `stack/verification/work/StackWork/<Layer>/`. Under the layer's
  invariant, the call returns and its twin counts at most the bound:

```lean
-- StackWork/Udp/Arrive.lean
theorem udp_arrive_work … (hs : Sim mem c s q ups n) (now : U64) (b : Bl) … :
    ∃ out w, (Counted.….arrive mem s now b).run = ok (out, w) ∧
      w ≤ arriveBound n.val (addrLen c) (Counted.belowLen b)
```

  The bound (`arriveBound`) is a definition in `StackWork/<Layer>/Bounds.lean`,
  written in the configured table sizes and the input lengths only.

`cargo xtask counted --check`, part of `cargo xtask verify`, fails when a
twin is missing, stale or left over. A change to the Rust code then moves
the counts with it.

Not this: a step count in an effect file's run (`<Fn>Run args r w`), a
`<fn>Steps` chosen with `Classical.choose`, or a loop lemma that counts
rounds by hand. These were the old way. They sat beside the twins as a
second source, and a change to the Rust code did not move them.

Why: the twin is the translation, counted. There is one count per
function, and it is generated.

## 10. Names

Plain words, from the RFC or the Rust code. A name says what the thing is
or states.

| Thing | Name | Example |
|---|---|---|
| effect file | `Effect/<rust module>/<Function>.lean` | `Effect/Tcp/StepClock.lean` |
| effect namespace | `<Package>Effect`, plus the Rust type when two functions share a name | `LinkEffect`, `DhcpEffect.Server` |
| one-outcome effect | `<fn>_eq` | `step_clock_eq` |
| run relation | `<Fn>Run`, constructors named for the outcome, in lower camel case | `UnreachableStep.unreach` |
| several-outcome effect | `<fn>_effect`, directions `<fn>_to_run`, `<fn>_of_run` | `unreachable_effect` |
| run premise | the call it states | `(source : tick.Config.source_to … = ok src)` |
| part enum | `Part`, constructors the Rust field names in lower camel case | `Part.owedLen`, `Part.ndCache` |
| frame namespace | `<Package><Invariant>Frame` | `LinkStateFrame` |
| invariant field enum | `Fld`, constructors the invariant's field names in lower camel case | `Fld.dueBound` |
| frame theorem, its iff, its tactic | `inv_frame`, `inv_iff`, `<inv>_frame_rest` | `state_frame_rest` |
| invariant builder | `<Inv>.with_<field>` | `StateInv.with_due` |
| step lemma | `<call>_keeps`, `<call>_meets` | `tick_keeps` |
| spec clause view | `<Clause>` structure, `<clause>_iff` | `ArpReceive`, `arp_iff` |
| hypothesis | what it states | `hdue`, `full`, `inv` |

A name never carries a lane, an issue, a round or a version (`Plus`,
`Aux2`, `New`, `V2`, `Phase3`). Type parameters a whole file uses are one
`variable` line per section, not repeated on each theorem:

```lean
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
```

Why: a reader finds a fact by guessing its name, and a script finds every
instance by its name.

## 11. Nothing left behind

- **One lemma per fact.** No lemma restated in a second file, privately or
  not. The `Result` and scalar facts every effect proof uses
  (`bind_eq_ok`, `bind_ok_inv`, `ok_inj`, `ok_of_spec`, the pair and
  triple binds, the `add`/`sub` value lemmas) live once, in
  `base/codec/verification/Library.lean`. The effect lemmas of core's own
  functions (`Piece`, `Octets`, `Queue`, `Address`) live once, in
  `base/core/verification/CoreProofs/Effect/`; no package keeps an effect
  file for a `fictionet_core` function. Not this: a `private theorem
  bind_inv` at the top of each effect file.
- **No copied proof text.** A block that appears twice is a lemma, or a
  tactic in `Record/` or `Inv/` (`frame_same`, `<inv>_frame_rest`). A `local
  macro` only inside an effect file, for a tail the translation itself
  repeats.
- **No switches.** No `set_option linter.<name> false`: fix what the linter
  reports (an unused `simp` argument, an unused variable). No raised
  `maxHeartbeats`, `maxRecDepth` or `synthInstance.*` (lint: `limit`, always
  on): split the proof.
- **No stray commands.** No `#print axioms`, `#eval` or `#check` in a proof
  file. The acceptance file checks the top theorems' axioms.
- **No `sorry`, `admit`, `axiom`, `native_decide`.** Nothing dead: a lemma
  nothing uses, or a file nothing imports, is deleted.

## 12. Adding a field to a native record

The whole path, for a new Rust field `ttl_ms` in a record an invariant
reads:

1. Rust: add the field, with a test that fails before the change.
2. Regenerate: `cargo xtask aeneas <crate>`.
3. `Record/<Record>.lean`: one `Part.ttl_ms` constructor and one `Same` arm.
   Nothing else in `Record/` changes; `frame_same` covers the new part.
4. Each effect file of a function that writes the field: the `_eq` result
   definition or the `Run` constructor that writes it.
5. If an invariant gains a fact about the field: one structure field, one
   `Fld` constructor, its `holds` line, its `reads` entry. `inv_iff`
   gets one line.
6. Each step whose call writes the field: add `.ttl_ms` to `changed` and
   prove the touched fields. No other step changes.
7. `Record/Build.lean`: one default argument.
8. Build the package (`lake build <library>`), then run the whole check
   (`cargo xtask verify`) before landing.

Steps 3, 5 and 6 are the same edit at many sites: make them with one script
over every site, then one build, then fix the few failures by hand.

## 13. The deliberate-change test

A package's proofs meet this page when a Rust change breaks only the
effect lemma of the changed function and the proofs that read the fact
that changed. Test it:

1. On a scratch commit (never landed), change one translated function
   without changing what it does: move a `let` past a check, reorder two
   independent reads.
2. Regenerate (`cargo xtask aeneas <crate>`) and check the diff touches
   only that function.
3. Build the package with warnings as errors off. Lake skips every module
   that imports a failed one, so one build shows only the first failures:
   put `sorry` in each failing declaration and build again, until it
   builds. Count every file that failed in any round.
4. Pass: the function's effect file only. Then change what the function
   does (one outcome's answer): pass is the effect file and the proofs
   that build or read that one constructor.

`cargo xtask lint sites --against <ref>` lists, before any build, the
sites that name each translated definition the change altered.

Example: moving one `let` in TCP's `take_general` broke 33 files before its
readers went through `take_general_effect`, and 3 after.

## 14. Day to day

- **Try the cheap tactic first.** In the Lean REPL, try `grind`, then
  `simp`/`omega`, before writing steps by hand.
- **State the helper before the step.** Write the lemma you need as a
  statement with `sorry`, check the step goes through with it, then prove
  it.
- **Check a new statement against the code first.** Before proving a new
  invariant field or helper, run it on the native code (a witness or a
  check value) to see it is true. A false statement costs a day of proof.
- **Frame, don't restate.** If a goal lists fields the call did not touch,
  a frame lemma is missing or unused.
- **Name intermediate facts.** `have hlen : owed.length ≤ cap := …`, not
  a chain of anonymous terms. A reader follows the names.
- **A long proof is a missing lemma.** Past about 40 lines, look for the
  lemma inside it.
- **Build little.** While working, build only what you changed:
  `lake build +<Module>`. Use `sorry` freely while working so one build
  shows every error; finished work has none.
- **Reading a failing build.** Take the first error of each module; later
  errors in the same declaration usually follow from it. "dependency
  failed" means an import failed: fix that module first. A changed
  translated function shows up first in its effect file; if it shows up
  elsewhere, that file reads the body and is the thing to fix.
