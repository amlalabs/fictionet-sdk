import IpLayer.Effect.Settled.Send
import IpLayer.Lemmas.DeferralKept
import IpLayer.Top.Rfc.AcquisitionCompletionSteps
import IpLayer.Top.Routed.Clocks
import IpLayer.Top.Settings.CallsAt

/-! # Time passes between two packets

Learned path MTUs age, messages owed that no longer fit their paths are dropped, and reassemblies end at their deadlines.
`Ip::expire` ends what is due, and `prepare` does the rest too and offers the packet that goes next. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_packets fictionet_layer_ip IpLayerWire IpLayerHost IpLayerId4 IpLayerAcceptance.Runs
open IpLayerExpire (activeSlots_length)
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {st st1 : IpEvolvedState} {call : U64} {es : List IpNativeRoutedEv}

/-- By the events `es`, none of them with a packet, the time `now` comes: from `st` and the counters `i` to `st'` and `i'`. -/
structure TimePasses (c₀ : Config) (now : Nat) (st : IpEvolvedState) (i : Whole.Ids4) (es : List IpNativeRoutedEv)
    (st' : IpEvolvedState) (i' : Whole.Ids4) : Prop where
  run : ReasonedRun c₀ st i es st' i'
  between : ∀ e ∈ es, Between now e
  /-- An event brings the clock to `now`. Without one the state is as it was (`ReasonedRun.stays`). -/
  clock : es ≠ [] → st'.q.aged = now
  /-- A reassembly that ends makes place for the message IP may owe. -/
  work : 2 * st'.q.reasm.length + st'.q.owed.length ≤ 2 * st.q.reasm.length + st.q.owed.length
  /-- Nothing else changes in the rules. -/
  rest : st' = { st with q := { st.q with
    pmtu4 := st'.q.pmtu4, paths := { st.q.paths with paths := st'.q.paths.paths }, aged := st'.q.aged
    reasm := st'.q.reasm, owed := st'.q.owed, errors6 := st'.q.errors6, refused := st'.q.refused } }

/-- What IP does between two packets, as the rules tell it: when IP's clock moved and no event brought the rules there, the
learned path MTUs age to it. -/
private theorem CallsAt.passes (here : CallsAt mem c₀ limits h k s st) (ready : Readied mem c₀ h call s st es s' st1)
    (later : s.host.now.val ≤ call.val) (fit : IpEffect.SameFit s.host s'.host) :
    ∃ es st', TimePasses c₀ call.val st k.ids es st' (hostIds s'.host) ∧
      CallsAt mem c₀ limits h ⟨hostIds s'.host, k.redirect, k.errors4, none, waitOf s'⟩ s' st' ∧
      st'.q.reasm = st1.q.reasm ∧ st'.q.owed = st1.q.owed := by
  obtain ⟨q1, rfl⟩ : ∃ q1, st1 = { st with q := q1 } := ⟨st1.q, by rw [ready.rest]⟩
  have read := fit.settled.groupsRead
  have same : IpEffect.SameFit { s.host with reports := s'.host.reports } s'.host := by
    rw [show s'.host.reports = s.host.reports from congrArg (·.2.2.2.2.2) read]; exact fit
  have work : 2 * q1.reasm.length + q1.owed.length ≤ 2 * st.q.reasm.length + st.q.owed.length := by
    obtain ⟨_, before⟩ := here.at_.inv.reasm
    obtain ⟨_, after⟩ := ready.at_.inv.reasm
    exact activeSlots_length before ▸ activeSlots_length after ▸ ready.work
  have forward : st.q.aged ≤ s'.host.now.val := by
    rw [here.aged]; rcases ready.clock with same | same <;> rw [same]; exact later
  have inForce := ready.redirect.trans here.redirect
  by_cases fresh : q1.aged = s'.host.now.val
  · exact ⟨es, _, {
        run := here.ids ▸ ready.run, between := ready.between, work, rest := ready.rest
        clock := fun some_ => fresh.trans (congrArg _ (ready.moved some_)) },
      here.moved ready.at_ same (here.reports.kept read) (congrArg (·.q.six) ready.rest) fresh (fresh ▸ forward) inForce,
      rfl, rfl⟩
  · have now_ : s'.host.now = call := by
      by_cases none_ : es = []
      · refine ready.clock.resolve_left fun same => fresh ?_
        rw [same, ← here.aged]
        exact congrArg (·.q.aged) (ready.run.stays none_)
      · exact ready.moved none_
    obtain ⟨e, q2, step, ids, between, at_, shape⟩ := ready.at_.ages
    have aged : q2.aged = s'.host.now.val := by rw [shape]
    have rest := ready.rest
    exact ⟨es ++ [e], { st with q := q2 }, {
        run := here.ids ▸ ready.run.snoc step (ids _)
        between := List.forall_mem_append.mpr ⟨ready.between, List.forall_mem_singleton.mpr (now_ ▸ between)⟩
        clock := fun _ => aged.trans (congrArg _ now_)
        work := by rw [shape]; exact work
        rest := by simp only [IpEvolvedState.mk.injEq] at rest ⊢; rw [shape]; grind },
      here.moved at_ same (here.reports.kept read) (by rw [shape]; exact congrArg (·.q.six) ready.rest) aged
        (aged ▸ forward) inForce, by rw [shape], by rw [shape]⟩

/-- The clock of IP's host moves alone, as in each of its calls. -/
theorem CallsAt.ticks (here : CallsAt mem c₀ limits h k s st) {now : U64} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (run : Host.set_now mem s.host now = ok host) :
    ∃ es st', TimePasses c₀ (st.clock now) st k.ids es st' (hostIds host) ∧
      CallsAt mem c₀ limits h { k with ids := hostIds host, offered := none } { s with host } st' := by
  obtain ⟨call, is, clock⟩ := here.clock now
  have value := set_now_now_val _ _ _ _ run
  have at_ := here.at_.set_now run
  have fit := IpEffect.set_now_fit run
  rw [set_now_route_cache_eq] at run
  cases Library.ok_inj run
  obtain ⟨es, st', time, after, -⟩ := here.passes (.still at_ (hostIds_idle rfl (value ▸ Nat.le_max_left ..)) rfl
    (.inr (UScalar.eq_of_val_eq (value.trans (is ▸ Nat.max_comm ..))))) (is ▸ Nat.le_max_right ..) fit
  exact ⟨es, st', clock ▸ time, here.wait ▸ after⟩

/-- **The clock goes on to `now`, and the first messages owed that do not fit their paths then are dropped.** IP is ready for
a packet of a transport. -/
theorem CallsAt.clocks (here : CallsAt mem c₀ limits h k s st) {now : U64}
    {ticked settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (forward : s.host.now.val ≤ now.val) (small : now.val < U64.max)
    (ticks : Host.set_now mem s.host now = ok ticked) (drops : Host.settle_owed mem ticked now = ok settled) :
    ∃ es st', TimePasses c₀ (st.clock now) st k.ids es st' (hostIds settled) ∧
      CallsAt mem c₀ limits h { k with ids := hostIds settled, offered := none } { s with host := settled } st' ∧
      settled.now = now ∧ HeadReady mem now.val settled := by
  obtain ⟨_, _, ready, reached, head⟩ := here.at_.clocks forward small ticks drops
  obtain ⟨es, st', time, after, -⟩ :=
    here.passes ready forward ((IpEffect.set_now_fit ticks).trans (IpEffect.settle_owed_fit drops))
  have clock : st.clock now = now.val := by
    rw [IpEvolvedState.clock, here.aged, Machines.callNow_of_lt small, max_eq_left forward]
  exact ⟨es, st', clock ▸ time, here.wait ▸ after, reached, head⟩

/-- **The reassemblies whose time has come end.** -/
theorem CallsAt.expire (here : CallsAt mem c₀ limits h k s st) (now : U64) :
    ∃ s' es st' i', Ip.expire mem s now = ok s' ∧ TimePasses c₀ (st.clock now) st k.ids es st' i' ∧
      CallsAt mem c₀ limits h { k with ids := i', offered := none } s' st' ∧
      ∀ e ∈ st'.q.reasm, st.clock now < e.2.deadline := by
  obtain ⟨call, is, clock⟩ := here.clock now
  obtain ⟨s', _, _, run, ended⟩ := expire_routed here.at_ now is
  obtain ⟨es, st', passes, calls, reasm, -⟩ :=
    here.passes ended.readied (is ▸ Nat.le_max_right ..) (IpEffect.expire_fit (mem := mem) run)
  have waits : waitOf s' = k.wait := by rw [here.wait, waitOf, waitOf, ended.deferral.1, ended.deferral.2]
  exact ⟨s', es, st', _, run, clock ▸ passes, waits ▸ calls, by rw [clock, reasm]; exact ended.none_due⟩

/-- The host of IP has something to send as far as the rules know of it. -/
theorem CallsAt.owes_none (here : CallsAt mem c₀ limits h k s st) :
    IpEffect.OwesNone s.host ↔ st.q.owed = [] ∧ st.due = [] := by
  have due : st.due.length = s.host.reports.len.val :=
    here.reports.reports ▸ IpLayerReports.dueOf_length here.reports.tables.places
  rw [IpEffect.owes_none_val, here.at_.inv.owed.nil_iff, ← List.length_eq_zero_iff (l := st.due), due]
  exact and_comm

/-- **IP offers the layer below what goes next**: a report due or the first message owed, which its path takes. -/
theorem CallsAt.prepare (here : CallsAt mem c₀ limits h k s st) (now : U64) :
    ∃ o s' es st' i' wait, (ipCompletionNativeLayer mem).LayerInst.prepare s now = ok (o, s') ∧
      TimePasses c₀ (st.clock now) st k.ids es st' i' ∧
      CallsAt mem c₀ limits h { k with ids := i', offered := o, wait } s' st' ∧
      (wait = k.wait ∨ wait = none) ∧
      (∀ e ∈ st'.q.reasm, st.clock now < e.2.deadline) ∧
      (∀ f rest, st'.q.owed = f :: rest → decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
        f.bytes.length ≤ (st'.q.cfg6 (st'.hostConfig c₀)).mtu6 ∧
        f.bytes.length ≤ st'.q.paths.sendLimit (st'.q.cfg6 (st'.hostConfig c₀)) (Whole.key6 f.bytes)) ∧
      (st'.q.owed = [] → st'.due = [] → o = none) ∧
      (o = none → st'.q.owed ≠ [] ∨ st'.due ≠ [] → wait = k.wait ∧ (k.wait = some none ∨
        ∃ hop retry, k.wait = some (some (hop, retry)) ∧ ∀ until_, retry = .At until_ → st.clock now < until_.val)) := by
  obtain ⟨call, is, clock⟩ := here.clock now
  obtain ⟨o, s', _, _, run, prepared⟩ := here.at_.prepares is
  obtain ⟨es, st', passes, calls, reasm, owed⟩ :=
    here.passes prepared.toReadied (is ▸ Nat.le_max_right ..) (IpEffect.prepare_fit (mem := mem) run)
  have same (deferral : s'.deferred_at = s.deferred_at ∧ s'.retry = s.retry) : waitOf s' = k.wait := by
    rw [here.wait, waitOf, waitOf, deferral.1, deferral.2]
  refine ⟨o, s', es, st', _, waitOf s', run, clock ▸ passes, { calls with offered := fun _ (is : o = _) => .of_prepare (is ▸ run) },
    (IpLayerMoves.prepare_deferral here.at_.inv.memLaws run).1.imp same fun ⟨at_, retry⟩ => by simp [waitOf, at_, retry],
    by rw [clock, reasm]; exact prepared.none_due, fun f rest first six => ?_,
    fun owed due => prepared.offers (calls.owes_none.mpr ⟨owed, due⟩), fun none_ some_ => ?_⟩
  · rw [calls.at_.host]
    exact Nat.le_min.mp (IpLayerFrontFitting.fits_of_not_outgrown (calls.at_.inv.owed_fits (fun _ => calls.aged)
      (first ▸ List.mem_cons_self) (prepared.fits f rest (owed ▸ first))) six)
  · obtain ⟨deferral, why⟩ := prepared.waits none_ fun empty => by
      have ⟨owed, due⟩ := calls.owes_none.mp empty
      exact some_.elim (· owed) (· due)
    refine ⟨same deferral, ?_⟩
    rw [here.wait, clock]
    rcases why with ⟨free, at_⟩ | ⟨hop, retry, held, later⟩
    · have early : s.deferred_at ≠ core.num.U64.MAX := fun never => by
        have below := here.at_.inv.nowBelowMax
        rw [← at_, never, IpLayerReassemble.u64_max_val, Machines.callNow_val] at is
        omega
      exact .inl (by simp [waitOf, free, early])
    · exact .inr ⟨hop, retry, by simp [waitOf, held], later⟩

end IpLayerTop
