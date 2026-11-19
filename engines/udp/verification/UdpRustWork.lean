import UdpWork
import UdpObligations

/-! # Work over translated UDP calls

`rust_work_bound` applies the engine's work-labelled relation to the
observations and final projection of actual public Rust calls.
`ip_loop_work` additionally counts recursive source polls in the actual
translated batch loop. `ephemeral_loop_work` counts calls of the actual
translated conflict test, including the final free or exhausted probe.
These loop traces erase to execution equalities, rather than merely
counting observations after execution.

The lifted work labels are specification costs. Functional refinement
alone does not prove cost preservation for arbitrary implementations.
The operational traces here cover UDP's source, table and port loops;
they do not yet count the shared translated checksum/parser kernels.
Closing that implementation cost join requires the shared-codec lane's
costed primitive theorems. In particular `rust_work_bound` must not be
reported as a complete Rust operational-cost certificate on its own.

Trusted base for the Rust connection: Charon, Aeneas, rustc and the Lean
kernel. Trusted host calls and source implementations are atomic in this
work model; their internal algorithms are not bounded by these theorems.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine UdpMachine

namespace UdpClosed

/-- The specification cost bound on every finite schedule of translated calls.
The queue charge uses the actual physical queue size, not its occupancy;
`n` bounds the length of every address list the host gives. -/
theorem rust_work_bound (N M : Usize) (room : 0 < M.val) (c : UdpSpec.Config)
    (addresses : List UdpSpec.Address) (ip : UdpSpec.IpServices) (st : Udp Host Buf N M)
    (hs : (rust N M).start c addresses ip = some st) (acts : List UdpSpec.Action)
    (taken : ∀ a ∈ acts, a.Carries Usize.max) {n : Nat}
    (within : UdpSpec.HostWithin n ⟨addresses, ip⟩ acts) :
    ∃ w, UdpSpec.WorkRun M.val (c.start addresses ip) acts ((rust N M).run st acts).1
      ((rust N M).view ((rust N M).run st acts).2) w ∧
      w ≤ acts.length * (UdpSpec.eventBudget M.val (c.start addresses ip) + 17 * n) +
        16 * (acts.map UdpSpec.Action.workOctets).sum :=
  UdpSpec.run_work_bound M.val c addresses ip (rust_runs N M room c addresses ip st hs acts taken)
    within

end UdpClosed

namespace UdpRustWork

variable {P B I : Type} {N M : Usize}

/-- One constructor per actual translated table-loop invocation. This
counts vacant rows as well as occupied rows and the terminal test. -/
inductive TableTrace {T : Type} (inst : fictionet_core.table.Matches T Binding)
    (table : fictionet_core.table.Table Binding Counts N) (wanted : T) :
    Usize → Option Usize → Nat → Prop where
  | done {i r} (call : fictionet_core.table.Table.find_loop.body inst table wanted i =
      ok (.done r)) : TableTrace inst table wanted i r 1
  | next {i j r n} (call : fictionet_core.table.Table.find_loop.body inst table wanted i =
      ok (.cont j)) (tail : TableTrace inst table wanted j r n) :
      TableTrace inst table wanted i r (n + 1)

theorem TableTrace.exec {T : Type} {inst : fictionet_core.table.Matches T Binding}
    {table : fictionet_core.table.Table Binding Counts N} {wanted i r n}
    (h : TableTrace inst table wanted i r n) :
    fictionet_core.table.Table.find_loop inst table wanted i = ok r := by
  change loop _ i = ok r
  induction h with
  | done call => rw [loop]; simp [call]
  | next call _ ih => rw [loop]; simpa [call] using ih

/-- UDP's exact and overlap tests both satisfy `Pure`. The bound is on
the physical array size, even for a table with no occupied rows. -/
theorem table_loop_work {T : Type} (inst : fictionet_core.table.Matches T Binding)
    (table : fictionet_core.table.Table Binding Counts N) (wanted : T)
    (test : Binding → Bool) (pure : TableProofs.Pure inst wanted test) :
    ∀ k (i : Usize), N.val - i.val = k → i.val ≤ N.val →
      ∃ r n, TableTrace inst table wanted i r n ∧ n ≤ k + 1 := by
  have body : fictionet_core.table.Table.find_loop.body inst table wanted =
      TableProofs.scanBody table (fun row => ok (TableProofs.hit test row)) := by
    funext i
    simp only [fictionet_core.table.Table.find_loop.body, TableProofs.scanBody]
    split
    · congr 1
      funext row
      cases row with
      | none => rfl
      | some e =>
        cases e with
        | mk key value =>
          simp only [Aeneas.Std.uncurry, pure key, TableProofs.hit]
    · rfl
  intro k
  induction k with
  | zero =>
    intro i hk hi
    have hn : ¬ i < N := by
      intro bad
      have := (UScalar.lt_equiv _ _).mp bad
      omega
    exact ⟨none, 1, .done (by rw [body]; simp [TableProofs.scanBody, hn]), by omega⟩
  | succ k ih =>
    intro i hk hi
    have lt : i.val < N.val := by omega
    have lt' : i < N := (UScalar.lt_equiv _ _).mpr lt
    have len : i.val < table.rows.val.length := by rw [TableProofs.rows_length]; exact lt
    have hb : fictionet_core.table.Table.find_loop.body inst table wanted i =
        (if TableProofs.hit test table.rows.val[i.val] then
          (ok (ControlFlow.done (some i)) : Result (ControlFlow Usize (Option Usize)))
        else do
          let j ← i + 1#usize
          ok (ControlFlow.cont j)) := by
      rw [body]
      simp only [TableProofs.scanBody, lt', ↓reduceIte,
        TableProofs.index_eq table i len, bind_ok]
    cases hit : TableProofs.hit test table.rows.val[i.val] with
    | true => exact ⟨some i, 1, .done (by simp [hb, hit]), by omega⟩
    | false =>
      obtain ⟨j, add, val⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have jval : j.val = i.val + 1 := val
      obtain ⟨r, n, trace, bound⟩ := ih j (by omega) (by omega)
      exact ⟨r, n + 1, .next (by simp [hb, hit, add]) trace, by omega⟩

theorem table_find_work {T : Type} (inst : fictionet_core.table.Matches T Binding)
    (table : fictionet_core.table.Table Binding Counts N) (wanted : T)
    (test : Binding → Bool) (pure : TableProofs.Pure inst wanted test) :
    ∃ r n, fictionet_core.table.Table.find inst table wanted = ok r ∧
      TableTrace inst table wanted 0#usize r n ∧ n ≤ N.val + 1 := by
  obtain ⟨r, n, trace, bound⟩ := table_loop_work inst table wanted test pure N.val 0#usize
    (by simp) (by simp)
  exact ⟨r, n, trace.exec, trace, bound⟩

theorem conflicts_work (ip : Ip P) (buf : core.convert.AsRef B (Slice U8))
    (s : Udp P B N M) (b : Binding) :
    ∃ r n, Udp.conflicts ip buf s b = ok r.isSome ∧
      TableTrace Overlapping.Insts.Fictionet_coreTableMatchesBinding s.bindings b
        0#usize r n ∧ n ≤ N.val + 1 := by
  obtain ⟨r, n, call, trace, bound⟩ := table_find_work
    Overlapping.Insts.Fictionet_coreTableMatchesBinding s.bindings b
    (fun k => UdpSpec.overlap (binding k) (binding b)) (fun k => overlaps_spec k b)
  exact ⟨r, n, by simp [Udp.conflicts, call, core.option.Option.is_some], trace, bound⟩

/-- A trace of the translated IP loop: each constructor but `busy` is one
source poll, and each nonempty poll performs precisely one translated
ip_input. The loop polls only while no verdict waits. -/
inductive IpTrace (ip : Ip P) (buf : core.convert.AsRef B (Slice U8))
    (src : fictionet_core.Source I (IpInput B)) :
    I → Udp P B N M → Bool → Udp P B N M → I → Bool → Nat → Prop where
  | busy {i s took} (full : s.verdict.isNone = false) :
      IpTrace ip buf src i s took s i took 0
  | empty {i j s took} (room : s.verdict.isNone = true) (poll : src.next i = ok (none, j)) :
      IpTrace ip buf src i s took s j took 1
  | input {i j k s u t took result x n} (room : s.verdict.isNone = true)
      (poll : src.next i = ok (some x, j)) (call : Udp.ip_input ip buf s x = ok u)
      (tail : IpTrace ip buf src j u true t k result n) :
      IpTrace ip buf src i s took t k result (n + 1)

theorem IpTrace.exec {ip : Ip P} {buf : core.convert.AsRef B (Slice U8)}
    {src : fictionet_core.Source I (IpInput B)} {i j : I} {s t : Udp P B N M}
    {took result : Bool} {n : Nat}
    (h : IpTrace ip buf src i s took t j result n) :
    Udp.Insts.Fictionet_coreSMIpInput.step_loop ip buf src s i took = ok (t, j, result) := by
  induction h with
  | busy full =>
    rw [Udp.Insts.Fictionet_coreSMIpInput.step_loop]; simp [ip_room_spec, full]
  | empty room poll =>
    rw [Udp.Insts.Fictionet_coreSMIpInput.step_loop]; simp [ip_room_spec, room, poll]
  | input room poll call _ ih =>
    rw [Udp.Insts.Fictionet_coreSMIpInput.step_loop]
    simpa [ip_room_spec, room, poll, call] using ih

/-- At most one source poll per input taken, plus one: no rescans, a poll
for the next input only while no verdict waits, and a final poll that
finds the source empty unless a verdict stopped the loop first. -/
theorem ip_loop_work (bytes : B → List UdpSpec.Octet) (ip : Ip P)
    (buf : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw buf bytes)
    (src : fictionet_core.Source I (IpInput B)) (held : I → List (IpInput B))
    (valid : I → Prop) (ordered : UdpIpSteps.Ordered src held valid)
    (xs : List (IpInput B)) :
    ∀ (s : Udp P B N M) (a : UdpSpec.State), Rel bytes s a →
      ∀ i, valid i → held i = xs → ∀ took,
        ∃ t b j k n, k ≤ xs.length ∧ n ≤ k + 1 ∧
          IpTrace ip buf src i s took t j (took || decide (0 < k)) n ∧
          Rel bytes t b ∧ UdpSpec.Run a (UdpIpSteps.actions bytes xs)
            (UdpIpSteps.shown k xs.length) b := by
  induction xs with
  | nil =>
    intro s a rel i hi hx took
    cases hroom : s.verdict.isNone with
    | false => exact ⟨s, a, i, 0, 0, le_refl _, by omega, by simpa using IpTrace.busy hroom,
        rel, .nil _⟩
    | true =>
      obtain ⟨j, -, poll, -⟩ := ordered i hi
      rw [hx] at poll
      exact ⟨s, a, j, 0, 1, le_refl _, le_refl _, by simpa using IpTrace.empty hroom poll,
        rel, .nil _⟩
  | cons x xs ih =>
    intro s a rel i hi hx took
    cases hroom : s.verdict.isNone with
    | false =>
      have busy : UdpSpec.ipRoom a = false := by
        rw [← UdpIpSteps.ip_room_rel bytes s a rel, hroom]
      refine ⟨s, a, i, 0, 0, Nat.zero_le _, by omega, by simpa using IpTrace.busy hroom, rel,
        ?_⟩
      simpa [UdpIpSteps.shown] using UdpIpSteps.refused_run bytes a busy (x :: xs)
    | true =>
      have room : UdpSpec.ipRoom a = true := by
        rw [← UdpIpSteps.ip_room_rel bytes s a rel, hroom]
      obtain ⟨j, hj, poll, rest⟩ := ordered i hi
      rw [hx] at poll rest
      obtain ⟨u, call, rel', -⟩ := UdpIpSteps.ip_input_refines bytes ip buf hasRef s a rel x
      obtain ⟨t, b, k, m, n, hm, hn, trace, rel'', run⟩ := ih u _ rel' j hj rest true
      refine ⟨t, b, k, m + 1, n + 1, by simp; omega, by omega, ?_, rel'', ?_⟩
      · simpa using IpTrace.input hroom poll call trace
      · have hobs : UdpIpSteps.shown (m + 1) (x :: xs).length =
            .stepped true :: UdpIpSteps.shown m xs.length := by
          simp [UdpIpSteps.shown, List.replicate_succ]
        rw [hobs]
        exact .cons (.ipInput a _ room) run

/-- A whole translated batch step, with a byte-linear work bound and the
cost of its source polls. Empty batches, and batches a waiting verdict
stops, are covered too. -/
theorem ip_step_work_bound (bytes : B → List UdpSpec.Octet) (ip : Ip P)
    (buf : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw buf bytes)
    (src : fictionet_core.Source I (IpInput B)) (held : I → List (IpInput B))
    (valid : I → Prop) (ordered : UdpIpSteps.Ordered src held valid)
    (s : Udp P B N M) (a : UdpSpec.State) (rel : Rel bytes s a)
    (bounded : UdpSpec.Bounded a) (i : I) (hi : valid i) (now : fictionet_core.Time) :
    ∃ t b j k n w,
      Udp.Insts.Fictionet_coreSMIpInput.step ip buf src s now i =
        ok ((if k = 0 then none else some now), t, j) ∧
      Rel bytes t b ∧
      UdpSpec.WorkRun M.val a (UdpIpSteps.actions bytes (held i))
        (UdpIpSteps.shown k (held i).length) b w ∧
      w + n ≤
        ((held i).length + 1) * (UdpSpec.eventBudget M.val a + 17 * a.addresses.length + 1) +
          16 * ((held i).map (fun x => (UdpIpSteps.ipInputOf bytes x).octets)).sum := by
  obtain ⟨t, b, j, k, n, hk, hn, trace, rel', run⟩ :=
    ip_loop_work bytes ip buf hasRef src held valid ordered (held i) s a rel i hi rfl false
  obtain ⟨w, wrun⟩ := run.with_work M.val
  have bound := wrun.bound bounded (n := a.addresses.length)
    ⟨le_refl _, fun w hw => by simp [UdpIpSteps.actions] at hw⟩
  simp only [UdpIpSteps.actions, List.length_map, List.map_map,
    Function.comp_def, UdpSpec.Action.workOctets] at bound
  generalize UdpSpec.eventBudget M.val a + 17 * a.addresses.length = K at bound ⊢
  refine ⟨t, b, j, k, n, w, ?_, rel', wrun, ?_⟩
  · simp only [Udp.Insts.Fictionet_coreSMIpInput.step, trace.exec, bind_ok, Bool.false_or]
    cases k <;> simp
  · simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- A trace of the translated port loop, counting conflict-test calls. -/
inductive ProbeTrace (ip : Ip P) (buf : core.convert.AsRef B (Slice U8))
    (s : Udp P B N M) (address : Option Address) : U16 → Option U16 → Nat → Prop where
  | free {p} (call : Udp.conflicts ip buf s ⟨address, p⟩ = ok false) :
      ProbeTrace ip buf s address p (some p) 1
  | full {p} (call : Udp.conflicts ip buf s ⟨address, p⟩ = ok true)
      (last : p ≥ s.config.ephemeral_high) : ProbeTrace ip buf s address p none 1
  | more {p q r n} (call : Udp.conflicts ip buf s ⟨address, p⟩ = ok true)
      (before : ¬ p ≥ s.config.ephemeral_high) (inc : p + 1#u16 = ok q)
      (tail : ProbeTrace ip buf s address q r n) : ProbeTrace ip buf s address p r (n + 1)

theorem ProbeTrace.exec {ip : Ip P} {buf : core.convert.AsRef B (Slice U8)}
    {s : Udp P B N M} {address p r n} (h : ProbeTrace ip buf s address p r n) :
    Udp.ephemeral_loop ip buf s.ip s.config.receive_buffer s.config.report_capacity
      s.config.ephemeral_low s.config.ephemeral_high s.config.report_unreachable
      s.config.require_checksum s.bindings s.inboxes s.answer s.pending s.verdict s.verdict_turn
      s.drops address p = ok r := by
  induction h with
  | free call => rw [Udp.ephemeral_loop]; simp [call]
  | full call last => rw [Udp.ephemeral_loop]; simp [call, last]
  | more call before inc _ ih =>
    rw [Udp.ephemeral_loop]
    simpa only [call, bind_ok, before, ↓reduceIte, inc] using ih

theorem ProbeTrace.bound {ip : Ip P} {buf : core.convert.AsRef B (Slice U8)}
    {s : Udp P B N M} {address p r n} (h : ProbeTrace ip buf s address p r n)
    (within : p.val ≤ s.config.ephemeral_high.val) :
    n ≤ s.config.ephemeral_high.val + 1 - p.val := by
  revert within
  induction h with
  | free => intro within; omega
  | full => intro within; omega
  | @more p q r n call before inc tail ih =>
    intro within
    have lt : p.val < s.config.ephemeral_high.val := by
      have : ¬ s.config.ephemeral_high.val ≤ p.val := by
        intro bad
        exact before ((UScalar.le_equiv _ _).mpr bad)
      omega
    obtain ⟨q', add, val⟩ := Library.ok_of_spec (U16.add_spec (x := p) (y := 1#u16)
      (by have := s.config.ephemeral_high.hmax; scalar_tac))
    rw [inc] at add
    have eq : q = q' := by simpa using add
    have qval : q.val = p.val + 1 := by rw [eq]; exact val
    have hb := ih (by omega)
    omega

/-- The trace exists for every related runtime table. Repeated occupied
ports strictly advance the translated u16 counter and never revisit one. -/
theorem ephemeral_loop_work (ip : Ip P) (buf : core.convert.AsRef B (Slice U8))
    (s : Udp P B N M) (a : UdpSpec.State) (rel : BoundRel s.bindings a.bound)
    (address : Option Address) :
    ∀ k (p : U16), s.config.ephemeral_high.val - p.val = k →
      p.val ≤ s.config.ephemeral_high.val →
      ∃ r n, ProbeTrace ip buf s address p r n ∧ n ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro p hk hp
    have call := conflicts_spec ip buf s a rel ⟨address, p⟩
    cases hc : UdpSpec.conflicts a (binding ⟨address, p⟩) with
    | false => exact ⟨some p, 1, .free (hc ▸ call), by omega⟩
    | true => exact ⟨none, 1, .full (hc ▸ call)
        ((UScalar.le_equiv _ _).mpr (by omega)), by omega⟩
  | succ k ih =>
    intro p hk hp
    have call := conflicts_spec ip buf s a rel ⟨address, p⟩
    cases hc : UdpSpec.conflicts a (binding ⟨address, p⟩) with
    | false => exact ⟨some p, 1, .free (hc ▸ call), by omega⟩
    | true =>
      have before : ¬ p ≥ s.config.ephemeral_high := by
        intro bad
        have := (UScalar.le_equiv _ _).mp bad
        omega
      obtain ⟨q, add, val⟩ := Library.ok_of_spec (U16.add_spec (x := p) (y := 1#u16)
        (by have := s.config.ephemeral_high.hmax; scalar_tac))
      have qval : q.val = p.val + 1 := val
      obtain ⟨r, n, trace, bound⟩ := ih q (by omega) (by omega)
      exact ⟨r, n + 1, .more (hc ▸ call) before add trace, by omega⟩

/-- At most range.count conflict calls, each of which inspects at most
N + 1 table positions. Both loops are the actual translated loops. -/
theorem ephemeral_work_bound (ip : Ip P) (buf : core.convert.AsRef B (Slice U8))
    (bytes : B → List UdpSpec.Octet)
    (s : Udp P B N M) (a : UdpSpec.State) (rel : Rel bytes s a)
    (within : s.config.ephemeral_low.val ≤ s.config.ephemeral_high.val)
    (address : Option Address) :
    ∃ r n, Udp.ephemeral ip buf s address = ok r ∧
      ProbeTrace ip buf s address s.config.ephemeral_low r n ∧
      n * (UdpSpec.tableWork N.val + 1) ≤
        UdpSpec.probeWork N.val a.ephemeralPorts.count := by
  obtain ⟨r, n, trace, bound⟩ := ephemeral_loop_work ip buf s a rel.bound address
    (s.config.ephemeral_high.val - s.config.ephemeral_low.val)
    s.config.ephemeral_low rfl within
  have count : s.config.ephemeral_high.val - s.config.ephemeral_low.val + 1 =
      a.ephemeralPorts.count := by
    simp only [UdpSpec.PortRange.count, rel.low, rel.high]
    omega
  rw [count] at bound
  exact ⟨r, n, trace.exec, trace, by rw [UdpSpec.probeWork_eq]; gcongr⟩

#print axioms UdpClosed.rust_work_bound
#print axioms ip_loop_work
#print axioms ip_step_work_bound
#print axioms ephemeral_loop_work
#print axioms table_find_work
#print axioms conflicts_work
#print axioms ephemeral_work_bound

end UdpRustWork
