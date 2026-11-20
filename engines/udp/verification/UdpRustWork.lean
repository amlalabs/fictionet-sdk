import UdpWork
import UdpObligations

/-! # Work over translated UDP calls

`rust_work_bound` applies the engine's work-labelled relation to the
observations and final projection of actual public Rust calls.
`ip_loop_work` additionally counts recursive source polls in the actual
translated batch loop. `ephemeral_work_bound` uses the shared core port
trace to count calls of the translated conflict test. These loop traces
erase to execution equalities and count the probes made by the shared
Algorithm 3 implementation.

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
open fictionet_core.net.header fictionet_core.endpoints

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

open EndpointsProofs (TableTrace table_find_work)

theorem conflicts_work (_ip : Ip P) (_buf : core.convert.AsRef B (Slice U8))
    (s : Udp P B N M) (b : Binding) :
    ∃ r n, Endpoints.conflicts s.bindings b = ok r.isSome ∧
      TableTrace Overlapping.Insts.Fictionet_coreTableMatchesBinding s.bindings.table b
        0#usize r n ∧ n ≤ N.val + 1 := by
  obtain ⟨r, n, call, trace, bound⟩ := table_find_work
    Overlapping.Insts.Fictionet_coreTableMatchesBinding s.bindings.table b
    (fun k => UdpSpec.overlap (binding k) (binding b)) (fun k => overlaps_spec k b)
  exact ⟨r, n, by simp [Endpoints.conflicts, call, core.option.Option.is_some], trace, bound⟩

/-- A trace of the translated IP loop: each constructor but `busy` is one
source poll, and each nonempty poll performs precisely one translated
ip_input. The loop polls only while it has room: no verdict waits and no
binding's reports are full. -/
inductive IpTrace (ip : Ip P) (buf : core.convert.AsRef B (Slice U8))
    (src : fictionet_core.Source I (fictionet_core.stack.Up (IpInput B))) :
    I → Udp P B N M → Bool → Udp P B N M → I → Bool → Nat → Prop where
  | busy {i s took} (full : (s.verdict.isNone && decide (s.full = 0#usize)) = false) :
      IpTrace ip buf src i s took s i took 0
  | empty {i j s took} (room : (s.verdict.isNone && decide (s.full = 0#usize)) = true)
      (poll : src.next i = ok (none, j)) :
      IpTrace ip buf src i s took s j took 1
  | input {i j k s u t took result x n} (room : (s.verdict.isNone && decide (s.full = 0#usize)) = true)
      (poll : src.next i = ok (some x, j)) (call : Udp.ip_input ip buf s x = ok u)
      (tail : IpTrace ip buf src j u true t k result n) :
      IpTrace ip buf src i s took t k result (n + 1)

theorem IpTrace.exec {ip : Ip P} {buf : core.convert.AsRef B (Slice U8)}
    {src : fictionet_core.Source I (fictionet_core.stack.Up (IpInput B))} {i j : I} {s t : Udp P B N M}
    {took result : Bool} {n : Nat}
    (h : IpTrace ip buf src i s took t j result n) :
    Udp.Insts.Fictionet_coreSMUpIpInput.step_loop ip buf src s i took = ok (t, j, result) := by
  induction h with
  | busy full =>
    rw [Udp.Insts.Fictionet_coreSMUpIpInput.step_loop, ip_room_spec, full]; simp
  | empty room poll =>
    rw [Udp.Insts.Fictionet_coreSMUpIpInput.step_loop, ip_room_spec, room]; simp [poll]
  | input room poll call _ ih =>
    rw [Udp.Insts.Fictionet_coreSMUpIpInput.step_loop, ip_room_spec, room]
    simpa [poll, call] using ih

/-- At most one source poll per input taken, plus one: no rescans, a poll
for the next input only while there is room, and a final poll that
finds the source empty unless a waiting verdict or full reports stopped the
loop first. -/
theorem ip_loop_work (bytes : B → List UdpSpec.Octet) (ip : Ip P)
    (buf : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw buf bytes)
    (src : fictionet_core.Source I (fictionet_core.stack.Up (IpInput B))) (held : I → List (IpInput B))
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
    cases hroom : (s.verdict.isNone && decide (s.full = 0#usize)) with
    | false => exact ⟨s, a, i, 0, 0, le_refl _, by omega, by simpa using IpTrace.busy hroom,
        rel, .nil _⟩
    | true =>
      obtain ⟨j, -, poll, -⟩ := ordered i hi
      rw [hx] at poll
      exact ⟨s, a, j, 0, 1, le_refl _, le_refl _, by simpa using IpTrace.empty hroom poll,
        rel, .nil _⟩
  | cons x xs ih =>
    intro s a rel i hi hx took
    cases hroom : (s.verdict.isNone && decide (s.full = 0#usize)) with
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
      obtain ⟨u, call, rel', -⟩ := UdpIpSteps.ip_input_refines bytes ip buf hasRef s a rel
        (UdpIpSteps.reports_room a room) x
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
    (src : fictionet_core.Source I (fictionet_core.stack.Up (IpInput B))) (held : I → List (IpInput B))
    (valid : I → Prop) (ordered : UdpIpSteps.Ordered src held valid)
    (s : Udp P B N M) (a : UdpSpec.State) (rel : Rel bytes s a)
    (bounded : UdpSpec.Bounded a) (i : I) (hi : valid i) (now : fictionet_core.Time) :
    ∃ t b j k n w,
      Udp.Insts.Fictionet_coreSMUpIpInput.step ip buf src s now i =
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
  · simp only [Udp.Insts.Fictionet_coreSMUpIpInput.step, trace.exec, bind_ok, Bool.false_or]
    cases k <;> simp
  · simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- At most range.count conflict calls, each of which inspects at most
N + 1 table positions. Both loops are the actual translated loops. -/
theorem ephemeral_work_bound (_ip : Ip P) (_buf : core.convert.AsRef B (Slice U8))
    (bytes : B → List UdpSpec.Octet)
    (s : Udp P B N M) (a : UdpSpec.State) (rel : Rel bytes s a)
    (within : s.config.ephemeral_low.val ≤ s.config.ephemeral_high.val)
    (address : Option Address) :
    ∃ r n, (∃ count after,
      fictionet_core.endpoints.select_port
        (Endpoints.Insts.Fictionet_coreEndpointsSuitableOptionAddress Counts N)
        ⟨s.config.ephemeral_low, s.config.ephemeral_high⟩ 0#u32 0#u32 s.bindings address =
          ok (r, after) ∧
      EndpointsProofs.PortTrace
        (Endpoints.Insts.Fictionet_coreEndpointsSuitableOptionAddress Counts N)
        s.bindings address (UScalar.cast .U32 s.config.ephemeral_low) 0#u32 count
        0#u32 count (r, after) n) ∧
      n * (UdpSpec.tableWork N.val + 1) ≤
        UdpSpec.probeWork N.val a.ephemeralPorts.count := by
  obtain ⟨count, ⟨r, after⟩, n, -, call, trace, bound⟩ :=
    EndpointsProofs.select_port_work _ s.bindings address _
      (EndpointsProofs.suitable_pure s.bindings address)
      ⟨s.config.ephemeral_low, s.config.ephemeral_high⟩ within 0#u32 0#u32
  have hcount : (EndpointsProofs.range
      ⟨s.config.ephemeral_low, s.config.ephemeral_high⟩ within).count =
      a.ephemeralPorts.count := by
    simp only [EndpointsProofs.range, EntropySpec.PortRange.count,
      UdpSpec.PortRange.count, rel.low, rel.high]
  rw [hcount] at bound
  exact ⟨r, n, ⟨count, after, call, trace⟩, by rw [UdpSpec.probeWork_eq]; gcongr⟩

#print axioms UdpClosed.rust_work_bound
#print axioms ip_loop_work
#print axioms ip_step_work_bound
#print axioms table_find_work
#print axioms conflicts_work
#print axioms ephemeral_work_bound

end UdpRustWork
