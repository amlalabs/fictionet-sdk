import IpRustValid
import IpRustStep
import IpRustQueries
import IpRustEncode
import IpIcmpEncodable
import IpRustProbe
import IpRustSizes

/-! # The refinement's hypotheses are met by a run of the translated engine

A concrete host (192.0.2.1/24 with default gateway 192.0.2.254, and
2001:db8::1; UDP has a transport in both families; Path MTU discovery on for
IPv4), buffers that are slices (`slice_laws`: they meet `BufferLaws`),
and the translated constructor at time 0 give an engine (`started`) related
to the spec's start state; the configuration meets every RFC limit
(`host_valid`). From that engine (`run`) a translated `set_ttl 7` is the
spec step `setTtl 7`; `set_ttl 0` is `setTtl 0` with the refusal queued, so
the related spec state's upper queue holds it; and `take_received` hands up
that refusal, the spec queue's head, as the spec's `takeReceived`. Then
`source_for4` for 8.8.8.8 queues the host's IPv4 address as the spec's
`sourceFor`, and `take_received` hands it up; `source_for6` does the same
with the host's IPv6 address. Each call goes through its step theorem, and
`Rel` holds at every state reached; `run` states the whole chain, and states
it again as a `CallRun` from the constructor: seven `CallStep`s, each the
translated `step` (through its dispatch lemma, `step_set_ttl`,
`step_source_for4/6`) or `take_received`. That run takes no packet and
puts no row in the delivery table, so it does not exercise `release_issued`:
its other hypothesis, `HandleIssued s0 (.Deliver d h)`, has no witness yet.
No exhibited state meets it (at the constructor the delivery chain is empty,
and no theorem concludes `HandleIssued`), and neither do the premises of
`CallStep.of_release`, of `CallStep.of_take_transmitted`, or the `Deliver`
case of `CallStep.of_take_received`. They wait for `packet4_refines`, which
concludes `HandleIssued` for each delivery it queues, and the witness run
(b) of `HANDOFF.md` (a UDP packet in, `take_received`, a taken release,
then a refused one).

Closed messages of every kind the engine queues meet `OutgoingIn`
(`waiting_in`), and for one of them, an IPv4 Echo Reply, `request_of` hands
up the spec's refused request with the message's one encoding, given as
octets (`echo4_refused`).

`run_probe_refused` extends `run` by one call: a transport's confirmation
of a probe for 1400 octets, taken through `CallStep.of_probe_succeeded` as
the spec's `probeSucceededRefused` (no probe is pending, since the engine
holds no Path MTU entry), the upper queue growing by the `RefusedSetting`
notice. The taken confirmation needs a pending probe, which only `probe`
writes; the spec's own witness of it, on a run from the spec's start state,
is `IpProbeRuns`.

`run_max_sizes` extends `run` by GET_MAXSIZES for 192.0.2.1 to 8.8.8.8,
taken through `CallStep.of_max_sizes4` as the spec's `maxSizes`
(`Sizes 1480 1480`), and `take_received` handing that answer up.

Still open: runs that put a delivery, a frame, a reassembly or a history row
into a table, or an ICMP message into the queue, which need the packet and
send step theorems. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

/-- Buffers that are slices of octets, read as they are; a draft is a slice
written in place. -/
def sliceBuffer : buffer.Buffer (Slice U8) (Slice U8) where
  coreconvertAsRefSelfSliceU8Inst := { as_ref := fun b => ok b }
  corecloneCloneInst := { clone := fun b => ok b }
  draft := fun n => ok (Slice.from (List.replicate n.val 0#u8) (by simp; scalar_tac))
  write := fun d pos bytes => ok (Slice.setSlice! d pos.val bytes.val)
  «seal» := fun d => ok d

/-- Slices meet the buffer law, so the hypothesis every step theorem takes
is met by a real buffer type. -/
theorem slice_laws : BufferLaws Slice.val sliceBuffer Slice.val where
  read b := ⟨b, rfl, rfl⟩
  clone b := ⟨b, rfl, rfl⟩
  fresh n _ := ⟨_, rfl, by simp [Slice.from_val]⟩
  write d at_ xs h := by
    refine ⟨_, rfl, ?_⟩
    have hx : xs.val.length = xs.length := rfl
    have hd : d.val.length = d.length := rfl
    simp only [Slice.setSlice!, Slice.from_val, List.setSlice!]
    rw [show min xs.val.length (d.val.length - at_.val) = xs.length by
      simp only [hx, hd] at h ⊢; omega]
    rw [List.take_of_length_le (show xs.val.length ≤ xs.length by rw [hx])]
  finish d := ⟨d, rfl, rfl⟩

def list32 (xs : List U32) (h : xs.length = 8) (n : Usize) : config.List U32 :=
  { items := Array.make 8#usize xs (by simp [h]), len := n }

def none32 : config.List U32 := list32 (List.replicate 8 0#u32) (by simp) 0#usize

def none128 : config.List U128 := { items := Array.make 8#usize (List.replicate 8 0#u128), len := 0#usize }

/-- 2001:db8::1. -/
def own : U128 := 42540766411282592856903984951653826561#u128

def host : config.Config where
  local4 := { items :=
      Array.make 8#usize (⟨3221225985#u32, 4294967040#u32⟩ :: List.replicate 7 ⟨0#u32, 0#u32⟩), len := 1#usize }
  broadcast4 := none32
  groups4 := none32
  own6 := { items := Array.make 8#usize (own :: List.replicate 7 0#u128), len := 1#usize }
  anycast6 := none128
  groups6 := none128
  on_link6 := { items := Array.make 8#usize (List.replicate 8 ⟨0#u128, 0#u8⟩), len := 0#usize }
  gateways4 := list32 (3221226238#u32 :: List.replicate 7 0#u32) (by simp) 1#usize
  gateways6 := none128
  upper4 := { words := Array.make 4#usize (131072#u64 :: List.replicate 3 0#u64) }
  upper6 := { words := Array.make 4#usize (131072#u64 :: List.replicate 3 0#u64) }
  known_option6 := { words := Array.make 4#usize (List.replicate 4 0#u64) }
  mtu4 := 1500#u32
  mtu6 := 1500#u32
  emtu4 := 1500#u32
  emtu6 := 1500#u32
  timeout4 := 30000#u32
  slots := 4#u32
  mdl_beyond_minute := 60000#u32
  default_ttl := 64#u8
  default_hop_limit := 64#u8
  error_rate := 10#u32
  error_burst := 4#u32
  probe_interval := 600000#u32
  unreachable6 := true
  discover4 := true
  discover6 := false
  pmtu_age := none
  state_budget := 1000000#u64
  id_seed := Array.make 32#usize (List.replicate 32 7#u8)

/-- Each number check of the concrete host, read off its fields. -/
macro "num" : term => `(by simp [host, own])

-- `num` names both definitions for every check; each check reads only one.
set_option linter.unusedSimpArgs false in
theorem host_checks : Checks host 4#usize 2#usize 70#usize 4#usize := by
  refine ⟨num, num, num, num, num, num, num, num, num, num, num, num, num, num, num, ?_, ?_, ?_, ?_,
    by simp [Tables]⟩
  · intro age h; simp [host] at h
  · intro l hl
    simp [listed, host, Array.make_val] at hl
    subst hl
    refine ⟨num, num, num, ?_⟩
    simp [listed, host, none32, list32, Array.make_val]
  · intro x hx
    simp [listed, host, Array.make_val] at hx
    subst hx
    exact ⟨num, num⟩
  · refine ⟨own, by simp [listed, host, Array.make_val], num, num, num, ?_⟩
    simp [listed, host, none128, Array.make_val]

theorem host_valid : (conf host 4#usize 2#usize 70#usize 4#usize).Valid :=
  (checks_valid host 4#usize 2#usize 70#usize 4#usize).mp host_checks

/-- The translated constructor, run on the concrete host at time 0, gives an
engine related to the spec's start state. -/
theorem started : ∃ s, engine.Ip.new 4#usize 2#usize 70#usize 4#usize sliceBuffer host 0#u64 =
    ok (some s) ∧ s.config = host ∧
    IpSpec.Initial (conf host 4#usize 2#usize 70#usize 4#usize) (IpSpec.Interface.start (conf host 4#usize 2#usize 70#usize 4#usize) 0) ∧
    Rel Slice.val s (IpSpec.Interface.start (conf host 4#usize 2#usize 70#usize 4#usize) 0) := by
  obtain ⟨r, hr, out⟩ := new_starts Slice.val sliceBuffer 4#usize 2#usize 70#usize 4#usize host 0#u64
  cases r with
  | none =>
    exact absurd ⟨host_valid, by simp [endRow], by simp [endRow], by simp [endRow]⟩ out
  | some s => exact ⟨s, hr, out⟩

/-- The engine host at time 0, the spec's start state. -/
abbrev cfg0 : IpSpec.Config := conf host 4#usize 2#usize 70#usize 4#usize

abbrev start0 : IpSpec.Machine := IpSpec.Interface.start cfg0 0

/-- The only admitted `setTtl v` for an in-range value sets the TTL. -/
theorem admitted_setTtl {cfg : IpSpec.Config} {m m' : IpSpec.Machine} {v : Nat}
    (ok : 0 < v ∧ v ≤ 255) (adm : IpSpec.Admitted cfg m (.setTtl v) m') :
    m' = { m with ttl := v } := by
  cases adm with
  | accept t _ =>
    cases t with
    | setTtl _ _ => rfl
    | setTtlRefused _ bad => exact absurd ok bad
  | congested lower => exact lower.elim

/-- The only admitted `setTtl v` for an out-of-range value queues its refusal. -/
theorem admitted_setTtl_refused {cfg : IpSpec.Config} {m m' : IpSpec.Machine} {v : Nat}
    (bad : ¬ (0 < v ∧ v ≤ 255)) (adm : IpSpec.Admitted cfg m (.setTtl v) m') :
    m' = m.emit (.refusedSetting v) := by
  cases adm with
  | accept t _ =>
    cases t with
    | setTtl _ ok => exact absurd ok bad
    | setTtlRefused _ _ => rfl
  | congested lower => exact lower.elim

/-- The only admitted `takeReceived` takes the head off the upper queue. -/
theorem admitted_take {cfg : IpSpec.Config} {m m' : IpSpec.Machine} {o : IpSpec.Output}
    {rest : List IpSpec.Output} (head : m.received = o :: rest)
    (adm : IpSpec.Admitted cfg m .takeReceived m') : m' = { m with received := rest } := by
  cases adm with
  | accept t _ =>
    cases t with
    | receive o' rest' head' => rw [head] at head'; cases head'; rfl
  | congested lower => exact lower.elim

/-- A run of the translated engine through four calls, each through its step
theorem: the constructor; `set_ttl 7`, taken as `setTtl 7`; `set_ttl 0`,
out of range, taken as `setTtl 0` with the refusal queued, so the related
spec state holds one output; `take_received`, which hands up that refusal,
the spec queue's head, and is the spec's `takeReceived`, emptying it again.
`Rel` holds at every state, including one whose upper queue is not empty. -/
theorem run_settings : ∃ (s s1 s2 s3 : engine.Ip (Slice U8) 4#usize 2#usize 70#usize 4#usize)
      (m1 m2 m3 : IpSpec.Machine) (o : engine.Output (Slice U8)),
      engine.Ip.new 4#usize 2#usize 70#usize 4#usize sliceBuffer host 0#u64 = ok (some s) ∧
      Rel Slice.val s start0 ∧
      engine.Ip.set_ttl sliceBuffer s 7#u32 = ok (true, s1) ∧
      IpSpec.Admitted cfg0 start0 (.setTtl 7) m1 ∧ Rel Slice.val s1 m1 ∧ m1.ttl = 7 ∧
      engine.Ip.set_ttl sliceBuffer s1 0#u32 = ok (true, s2) ∧
      IpSpec.Admitted cfg0 m1 (.setTtl 0) m2 ∧ Rel Slice.val s2 m2 ∧
      m2.received = [.refusedSetting 0] ∧
      engine.Ip.take_received sliceBuffer s2 = ok (some o, s3) ∧
      output Slice.val o = .refusedSetting 0 ∧ m2.received.head? = some (output Slice.val o) ∧
      IpSpec.Admitted cfg0 m2 .takeReceived m3 ∧ Rel Slice.val s3 m3 ∧ m3.received = [] ∧
      m3 = { start0 with ttl := 7 } ∧ s3.config = host ∧
      CallRun Slice.val sliceBuffer s start0 s3 m3 := by
  obtain ⟨s, hs, hcfg, _, rel⟩ := started
  -- `set_ttl 7`.
  obtain ⟨r1, s1, step1, cfg1, hs1, out1⟩ := set_ttl_refines Slice.val sliceBuffer s _ rel 7#u32
  obtain ⟨c7, hc7, hc7v⟩ :=
    ok_of_spec (UScalar.cast_inBounds_spec .U8 (7#u32) (by scalar_tac))
  have direct : engine.Ip.set_ttl sliceBuffer s 7#u32 = ok (true, { s with ttl := c7 }) := by
    unfold engine.Ip.set_ttl
    have pos : (7#u32) > 0#u32 := by decide
    have small : (7#u32) ≤ 255#u32 := by decide
    simp only [pos, small, ↓reduceIte, hc7, bind_ok]
  rw [direct] at step1
  have taken1 : r1 = true := by
    simp only [ok.injEq, Prod.mk.injEq] at step1
    exact step1.1.symm
  subst taken1
  simp only [↓reduceIte] at out1
  obtain ⟨m1, adm1, rel1⟩ := out1
  rw [hcfg] at adm1
  have m1e : m1 = { start0 with ttl := 7 } :=
    admitted_setTtl (by decide) (by simpa using adm1)
  have ttl1 : m1.ttl = 7 := by rw [m1e]
  -- `set_ttl 0`: refused, the refusal queued.
  obtain ⟨r2, s2, step2, cfg2, hs2, out2⟩ := set_ttl_refines Slice.val sliceBuffer s1 _ rel1 0#u32
  have c1 : s1.config = host := by rw [cfg1, hcfg]
  rw [c1] at out2
  have bad : ¬ (0 < (0#u32).val ∧ (0#u32).val ≤ 255) := by simp
  have fit2 : (m1.emit (.refusedSetting 0)).Fits cfg0 := by
    rw [m1e]
    simp [IpSpec.Machine.Fits, IpSpec.Machine.emit, IpSpec.Interface.start,
      IpSpec.Machine.storage, IpSpec.storageList, Admission.charge, IpSpec.Output.storage, conf,
      host]
  have taken2 : r2 = true := by
    cases r2 with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out2
      exact absurd ⟨_, .accept (.setTtlRefused m1 0 (by simp)) fit2⟩ out2.2
  subst taken2
  simp only [↓reduceIte] at out2
  obtain ⟨m2, adm2, rel2⟩ := out2
  have m2e : m2 = m1.emit (.refusedSetting 0) :=
    admitted_setTtl_refused (by simp) (by simpa using adm2)
  have recv2 : m2.received = [.refusedSetting 0] := by
    rw [m2e, m1e]; simp [IpSpec.Machine.emit, IpSpec.Interface.start]
  -- `take_received`: hands up the refusal.
  obtain ⟨r3, s3, step3, ⟨cfg3, hs3, out3⟩, head3⟩ :=
    take_received_refines Slice.val slice_laws s2 m2 rel2
  have c2 : s2.config = host := by rw [cfg2, c1]
  rw [c2] at out3
  cases r3 with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at out3
    have fit3 : ({ m2 with received := [] } : IpSpec.Machine).Fits cfg0 := by
      have f := rel2.fits
      rw [c2] at f
      unfold IpSpec.Machine.Fits at f ⊢
      simp only [recv2, List.length_nil, List.length_singleton] at f ⊢
      refine ⟨le_trans ?_ f.1, by omega, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.1,
        f.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2⟩
      have := storage_received m2 _ [] recv2
      omega
    exact absurd ⟨_, .accept (.receive m2 _ [] recv2) fit3⟩ out3.2
  | some o =>
    simp only [Option.isSome_some, ↓reduceIte] at out3
    obtain ⟨m3, adm3, rel3⟩ := out3
    obtain ⟨hd, -⟩ := head3 o rfl
    have oe : output Slice.val o = .refusedSetting 0 := by
      rw [recv2] at hd; simp only [List.head?_cons, Option.some.injEq] at hd; exact hd.symm
    have m3e : m3 = { m2 with received := [] } := admitted_take recv2 adm3
    have cs1 : CallStep Slice.val sliceBuffer (.step (.SetTtl 7#u32)) (.setTtl 7) s start0 s1 m1 :=
      ⟨Call.next_step (by rw [step_set_ttl]; exact direct.trans step1), cfg1, rel, rel1,
        by rw [hcfg]; exact adm1, hs1⟩
    have cs2 : CallStep Slice.val sliceBuffer (.step (.SetTtl 0#u32)) (.setTtl 0) s1 m1 s2 m2 :=
      ⟨Call.next_step (by rw [step_set_ttl]; simpa using step2), cfg2, rel1, rel2,
        by rw [c1]; simpa using adm2, hs2⟩
    have cs3 : CallStep Slice.val sliceBuffer .takeReceived .takeReceived s2 m2 s3 m3 :=
      ⟨by simp [Call.next, step3], cfg3, rel2, rel3, by rw [c2]; exact adm3, hs3⟩
    refine ⟨s, s1, s2, s3, m1, m2, m3, o, hs, rel, direct.trans step1, adm1, rel1, ttl1, ?_,
      by simpa using adm2, rel2, recv2, step3, oe, hd, adm3, rel3, by rw [m3e], ?_,
      by rw [cfg3, c2], .step _ _ cs1 (.step _ _ cs2 (.step _ _ cs3 (.refl _ _ rel3)))⟩
    · simpa using step2
    · rw [m3e, m2e, m1e]
      simp [IpSpec.Machine.emit, IpSpec.Interface.start]

/-- The host's IPv4 address, 192.0.2.1, is the source the engine picks for
an IPv4 remote. -/
theorem source_host4 {Q S F H : Usize} (s : engine.Ip (Slice U8) Q S F H)
    (hc : s.config = host) (r : U32) (t : U8) :
    engine.Ip.source sliceBuffer s (.V4 r) t = ok (some (.V4 3221225985#u32)) := by
  obtain ⟨n, hn, hnv⟩ := count_spec config.Local4.Insts.CoreMarkerCopy host.local4
  have one : n = 1#usize := UScalar.eq_of_val_eq (by rw [hnv]; simp [host])
  unfold engine.Ip.source engine.Config.first_local4
  rw [hc, hn, one]
  simp [host, Array.index_usize, Array.make]

/-- The host's IPv6 address, 2001:db8::1, is the source the engine picks for
an IPv6 remote. -/
theorem source_host6 {Q S F H : Usize} (s : engine.Ip (Slice U8) Q S F H)
    (hc : s.config = host) (r : U128) (t : U8) :
    engine.Ip.source sliceBuffer s (.V6 r) t = ok (some (.V6 own)) := by
  obtain ⟨n, hn, hnv⟩ := count_spec core.marker.CopyU128 host.own6
  have n1 : n.val = 1 := by rw [hnv]; simp [host]
  obtain ⟨o, ho, out⟩ := first_assignable6_loop_spec host.own6 n (by omega) _ 0#usize rfl
  have fa : engine.first_assignable6 host = ok o := by
    unfold engine.first_assignable6; rw [hn, bind_ok]; exact ho
  unfold engine.Ip.source
  rw [hc, fa, bind_ok]
  cases o with
  | some a =>
    obtain ⟨mem, -⟩ := out
    rw [n1] at mem
    have e : a = own := by simpa [host, Array.make] using mem
    rw [e]
  | none =>
    have := out 0 (le_refl _) (by omega) own (by simp [host, Array.make])
    simp [own] at this

/-- The engine output a spec `source` output with an address comes from. -/
theorem output_source {o : engine.Output (Slice U8)} {a : fictionet_core.net.header.Address}
    (h : output Slice.val o = .source (some (addr a))) : o = .Source (some a) := by
  cases o <;> simp only [output, reduceCtorEq, IpSpec.Output.source.injEq] at h
  rename_i c
  cases c with
  | none => simp [optAddr] at h
  | some b =>
    simp only [optAddr, Option.some.injEq] at h
    cases a <;> cases b <;> simp only [addr] at h
    · rw [a4_inj h]
    · have := congrArg List.length h; simp [length_a4, length_a16] at this
    · have := congrArg List.length h; simp [length_a4, length_a16] at this
    · rw [a16_inj h]

/-- From an empty upper queue with room for the answer: GET_SRCADDR queues
the engine's source `a` for `remote`, the spec's `sourceFor`, and
`take_received` hands up exactly `Source a` as the spec's `takeReceived`,
back to the spec state the run started from. -/
theorem source_then_take {Q S F H : Usize} (s : engine.Ip (Slice U8) Q S F H)
    (m : IpSpec.Machine) (rel : Rel Slice.val s m) (empty : m.received = [])
    (remote : fictionet_core.net.header.Address) (tos : U8) (a : fictionet_core.net.header.Address)
    (src : engine.Ip.source sliceBuffer s remote tos = ok (some a))
    (room : (m.emit (.source (some (addr a)))).Fits (conf s.config Q S F H)) :
    ∃ s1 s2, (do let c ← engine.Ip.source sliceBuffer s remote tos
                 engine.Ip.emit sliceBuffer s (engine.Output.Source c)) = ok (true, s1) ∧
      IpSpec.Admitted (conf s.config Q S F H) m (.sourceFor (addr remote) tos.val (isV6 remote))
        (m.emit (.source (some (addr a)))) ∧
      Rel Slice.val s1 (m.emit (.source (some (addr a)))) ∧ s1.config = s.config ∧
      engine.Ip.take_received sliceBuffer s1 = ok (some (.Source (some a)), s2) ∧
      IpSpec.Admitted (conf s.config Q S F H) (m.emit (.source (some (addr a)))) .takeReceived m ∧
      Rel Slice.val s2 m ∧ s2.config = s.config ∧ HandlesStep s s1 ∧ HandlesStep s1 s2 := by
  obtain ⟨o, ho, choice⟩ := source_spec sliceBuffer s rel.valid remote tos
  rw [src] at ho
  simp only [ok.injEq] at ho
  subst ho
  -- The step theorem: taken, since the spec admits the step.
  obtain ⟨r, s1, run, cfg1, -, out⟩ :=
    source_choice_refines Slice.val sliceBuffer s m rel remote tos
  have adm : IpSpec.Admitted (conf s.config Q S F H) m
      (.sourceFor (addr remote) tos.val (isV6 remote)) (m.emit (.source (some (addr a)))) :=
    .accept (.sourceFor m _ _ _ _ choice) room
  have taken : r = true := by
    cases r with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out
      exact absurd ⟨_, adm⟩ out.2
  subst taken
  -- The exact successor, from the emit the step makes.
  obtain ⟨c, hc, hcv⟩ := spec_storage_addr (some a)
  have charge : engine.output_storage sliceBuffer.coreconvertAsRefSelfSliceU8Inst
      (.Source (some a)) = ok c := by
    simp [engine.output_storage, hc]
  have small : c.val < 2 ^ 32 := by
    rw [hcv]
    cases a <;> simp [optAddr, addr, IpSpec.storageAddress, length_a4, length_a16]
  obtain ⟨r', s1', run', -, hs1, out'⟩ := emit_spec Slice.val sliceBuffer s m rel (.Source (some a)) c
    charge (by simp only [output, IpSpec.Output.storage]; exact hcv) (by omega) trivial trivial
  rw [src, bind_ok, run'] at run
  simp only [ok.injEq, Prod.mk.injEq] at run
  obtain ⟨rt, rs⟩ := run
  subst rt rs
  simp only [↓reduceIte] at out'
  have rel1 : Rel Slice.val s1' (m.emit (.source (some (addr a)))) := out'.2
  -- `take_received`: hands up the source.
  have recv1 : (m.emit (.source (some (addr a)))).received = [.source (some (addr a))] := by
    simp [IpSpec.Machine.emit, empty]
  have back : ({ m.emit (.source (some (addr a))) with received := [] } : IpSpec.Machine) = m := by
    simp only [IpSpec.Machine.emit]; rw [← empty]
  obtain ⟨r2, s2, step2, ⟨cfg2, hs2, out2⟩, head2⟩ :=
    take_received_refines Slice.val slice_laws s1' _ rel1
  cases r2 with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at out2
    have fit : m.Fits (conf s1'.config Q S F H) := by
      have f := rel.fits; rw [cfg1]; exact f
    exact absurd ⟨_, .accept (.receive _ _ [] recv1) (by rw [back]; exact fit)⟩ out2.2
  | some o =>
    simp only [Option.isSome_some, ↓reduceIte] at out2
    obtain ⟨m2, adm2, rel2⟩ := out2
    obtain ⟨hd, -⟩ := head2 o rfl
    rw [recv1] at hd
    have oe : o = .Source (some a) := by
      simp only [List.head?_cons, Option.some.injEq] at hd; exact output_source hd.symm
    subst oe
    have m2e : m2 = m := (admitted_take recv1 adm2).trans back
    subst m2e
    refine ⟨s1', s2, by rw [src, bind_ok]; exact run', adm, rel1, cfg1, step2, ?_, rel2,
      by rw [cfg2, cfg1], hs1, hs2⟩
    rw [cfg1] at adm2
    exact adm2

set_option maxHeartbeats 400000 in
/-- One run of the translated engine from its constructor through eight
calls, each through its step theorem, with `Rel` at every state: `set_ttl 7`
(the spec's `setTtl 7`); `set_ttl 0`, out of range, queued as the spec's
refusal; `take_received`, handing up that refusal (the spec's head) and
ending at the start state with TTL 7; then (Fable round 9, finding 4)
`source_for4` for 8.8.8.8, the spec's `sourceFor`, and `take_received`
handing up `Source 192.0.2.1`, the host's one IPv4 address; then
`source_for6` for 2001:db8::2 and `take_received` handing up
`Source 2001:db8::1`, the host's IPv6 address. Each state is reached from the
one before it by the named engine call. -/
theorem run : ∃ (s s1 s2 s3 s4 s5 s6 s7 : engine.Ip (Slice U8) 4#usize 2#usize 70#usize 4#usize)
      (m1 m2 m3 : IpSpec.Machine) (o : engine.Output (Slice U8)),
      engine.Ip.new 4#usize 2#usize 70#usize 4#usize sliceBuffer host 0#u64 = ok (some s) ∧
      Rel Slice.val s start0 ∧
      -- `set_ttl 7`.
      engine.Ip.set_ttl sliceBuffer s 7#u32 = ok (true, s1) ∧
      IpSpec.Admitted cfg0 start0 (.setTtl 7) m1 ∧ Rel Slice.val s1 m1 ∧ m1.ttl = 7 ∧
      -- `set_ttl 0`, refused and the refusal queued.
      engine.Ip.set_ttl sliceBuffer s1 0#u32 = ok (true, s2) ∧
      IpSpec.Admitted cfg0 m1 (.setTtl 0) m2 ∧ Rel Slice.val s2 m2 ∧
      m2.received = [.refusedSetting 0] ∧
      -- `take_received` hands up the refusal.
      engine.Ip.take_received sliceBuffer s2 = ok (some o, s3) ∧
      output Slice.val o = .refusedSetting 0 ∧ m2.received.head? = some (output Slice.val o) ∧
      IpSpec.Admitted cfg0 m2 .takeReceived m3 ∧ Rel Slice.val s3 m3 ∧
      m3 = { start0 with ttl := 7 } ∧ m3.received = [] ∧ s3.config = host ∧
      -- GET_SRCADDR for 8.8.8.8, then the answer taken.
      engine.Ip.source_for4 sliceBuffer s3 134744072#u32 0#u8 = ok (true, s4) ∧
      IpSpec.Admitted cfg0 m3 (.sourceFor (a4 134744072#u32) 0 false)
        (m3.emit (.source (some (a4 3221225985#u32)))) ∧
      Rel Slice.val s4 (m3.emit (.source (some (a4 3221225985#u32)))) ∧
      engine.Ip.take_received sliceBuffer s4 =
        ok (some (.Source (some (.V4 3221225985#u32))), s5) ∧
      IpSpec.Admitted cfg0 (m3.emit (.source (some (a4 3221225985#u32)))) .takeReceived m3 ∧
      Rel Slice.val s5 m3 ∧
      -- GET_SRCADDR for 2001:db8::2, then the answer taken.
      engine.Ip.source_for6 sliceBuffer s5 42540766411282592856903984951653826562#u128 0#u8 =
        ok (true, s6) ∧
      IpSpec.Admitted cfg0 m3 (.sourceFor (a16 42540766411282592856903984951653826562#u128) 0 true)
        (m3.emit (.source (some (a16 own)))) ∧
      Rel Slice.val s6 (m3.emit (.source (some (a16 own)))) ∧
      engine.Ip.take_received sliceBuffer s6 = ok (some (.Source (some (.V6 own))), s7) ∧
      IpSpec.Admitted cfg0 (m3.emit (.source (some (a16 own)))) .takeReceived m3 ∧
      Rel Slice.val s7 m3 ∧
      -- The whole chain as a run of engine calls (`CallRun`), from the constructor.
      CallRun Slice.val sliceBuffer s start0 s7 m3 := by
  obtain ⟨s, s1, s2, s3, m1, m2, m3, o, hs, rel, step1, adm1, rel1, ttl1, step2, adm2, rel2,
    recv2, step3, oe, hd, adm3, rel3, empty3, m3e, c3, runA⟩ := run_settings
  have room : ∀ x : List UInt8, x.length ≤ 16 →
      (m3.emit (.source (some x))).Fits (conf s3.config 4#usize 2#usize 70#usize 4#usize) := by
    intro x hx
    rw [c3, m3e]
    simp [IpSpec.Machine.Fits, IpSpec.Machine.emit, IpSpec.Interface.start,
      IpSpec.Machine.storage, IpSpec.storageList, Admission.charge, IpSpec.Output.storage,
      IpSpec.storageAddress, conf, host]
    omega
  obtain ⟨s4, s5, run4, adm4, rel4, c4, take4, adm5, rel5, c5, hs4, hs5⟩ :=
    source_then_take s3 m3 rel3 empty3 (.V4 134744072#u32) 0#u8 _
      (source_host4 s3 c3 _ _) (room _ (by simp [addr, length_a4]))
  obtain ⟨s6, s7, run6, adm6, rel6, c6, take6, adm7, rel7, c7, hs6, hs7⟩ :=
    source_then_take s5 m3 rel5 empty3 (.V6 42540766411282592856903984951653826562#u128) 0#u8 _
      (source_host6 s5 (by rw [c5, c3]) _ _) (by rw [c5]; exact room _ (by simp [addr, length_a16]))
  have for4 : engine.Ip.source_for4 sliceBuffer s3 134744072#u32 0#u8 = ok (true, s4) := by
    unfold engine.Ip.source_for4; exact run4
  have for6 : engine.Ip.source_for6 sliceBuffer s5 42540766411282592856903984951653826562#u128
      0#u8 = ok (true, s6) := by
    unfold engine.Ip.source_for6; exact run6
  -- The four source calls as calls of the run.
  have cs4 : CallStep Slice.val sliceBuffer (.step (.SourceFor4 134744072#u32 0#u8)) _ s3 m3 s4 _ :=
    ⟨Call.next_step (by rw [step_source_for4]; exact for4), c4, rel3, rel4, adm4, hs4⟩
  have cs5 : CallStep Slice.val sliceBuffer .takeReceived .takeReceived s4 _ s5 m3 :=
    ⟨by simp [Call.next, take4], by rw [c5, c4], rel4, rel5, by rw [c4]; exact adm5, hs5⟩
  have cs6 : CallStep Slice.val sliceBuffer
      (.step (.SourceFor6 42540766411282592856903984951653826562#u128 0#u8)) _ s5 m3 s6 _ :=
    ⟨Call.next_step (by rw [step_source_for6]; exact for6), c6, rel5, rel6, adm6, hs6⟩
  have cs7 : CallStep Slice.val sliceBuffer .takeReceived .takeReceived s6 _ s7 m3 :=
    ⟨by simp [Call.next, take6], by rw [c7, c6], rel6, rel7, by rw [c6]; exact adm7, hs7⟩
  have runB : CallRun Slice.val sliceBuffer s3 m3 s7 m3 :=
    .step _ _ cs4 (.step _ _ cs5 (.step _ _ cs6 (.step _ _ cs7 (.refl _ _ rel7))))
  rw [c3] at adm4 adm5
  rw [c5, c3] at adm6 adm7
  exact ⟨s, s1, s2, s3, s4, s5, s6, s7, m1, m2, m3, o, hs, rel, step1, adm1, rel1, ttl1,
    step2, adm2, rel2, recv2, step3, oe, hd, adm3, rel3, m3e, empty3, c3, for4, adm4, rel4, take4,
    adm5, rel5, for6, adm6, rel6, take6, adm7, rel7, runA.trans Slice.val runB⟩

/-! ## Waiting ICMP messages of every kind the engine queues

`Rel.icmp` states `OutgoingIn` of every waiting message, and so far every run
has an empty ICMP queue. These closed messages, one of each kind the engine
queues (IPv4 types 0, 3, 11, 12; IPv6 types 1, 3, 4, 129), meet it, so the
predicate is met by real messages. For the IPv4 Echo Reply, `request_of`
hands up exactly the spec's refused request, whose payload is the one
encoding of the message (`icmpEncoded_unique`), given here as octets. -/

/-- A slice of the octets `xs`, held whole. -/
def wholeHeld (xs : List U8) (small : xs.length ≤ 8) (n : Usize) : types.Held (Slice U8) :=
  { buf := Slice.from xs (by scalar_tac), span := { start := 0#usize, «end» := n } }

/-- A waiting message with no options: type `kind`, code `code`, second word
`rest`, data `data` (`n` octets). -/
def waiting (src dst : fictionet_core.net.header.Address) (kind code : U8) (rest : U32) (data : List U8)
    (small : data.length ≤ 8) (n : Usize) :
    engine.IcmpOutgoing (Slice U8) :=
  { source := src, destination := dst, tos := 0#u8, hop_limit := 64#u8
    options := wholeHeld [] (by simp) 0#usize
    message := { kind := kind, code := code, rest := rest, data := wholeHeld data small n }
    fragment := false }

/-- 198.51.100.7 and 2001:db8::7. -/
def peer4 : fictionet_core.net.header.Address := .V4 3325256711#u32
def peer6 : fictionet_core.net.header.Address := .V6 42540766411282592856903984951653826567#u128

/-- Echo Reply, identifier 0x1234, sequence 1, data 1 2 3 4 (RFC 792). -/
def echo4 : engine.IcmpOutgoing (Slice U8) :=
  waiting (.V4 3221225985#u32) peer4 0#u8 0#u8 305397761#u32 [1#u8, 2#u8, 3#u8, 4#u8] (by simp) 4#usize

/-- One message of each kind the engine queues, with a 4-octet quote:
Fragmentation Needed with next-hop MTU 1400 (RFC 1191 4), Port Unreachable,
reassembly Time Exceeded, Parameter Problem with pointer 20 (RFC 792), and
the ICMPv6 Destination Unreachable (port), Time Exceeded, Parameter Problem
with pointer 6, and Echo Reply (RFC 4443). -/
def quote4 : List U8 := [69#u8, 0#u8, 0#u8, 28#u8]

def fragNeeded4 := waiting (.V4 3221225985#u32) peer4 3#u8 4#u8 1400#u32 quote4 (by simp [quote4]) 4#usize
def portUnreachable4 := waiting (.V4 3221225985#u32) peer4 3#u8 3#u8 0#u32 quote4 (by simp [quote4]) 4#usize
def timeExceeded4 := waiting (.V4 3221225985#u32) peer4 11#u8 1#u8 0#u32 quote4 (by simp [quote4]) 4#usize
def problem4 := waiting (.V4 3221225985#u32) peer4 12#u8 0#u8 335544320#u32 quote4 (by simp [quote4]) 4#usize
def unreachable6 := waiting (.V6 own) peer6 1#u8 4#u8 0#u32 quote4 (by simp [quote4]) 4#usize
def timeExceeded6 := waiting (.V6 own) peer6 3#u8 1#u8 0#u32 quote4 (by simp [quote4]) 4#usize
def problem6 := waiting (.V6 own) peer6 4#u8 0#u8 6#u32 quote4 (by simp [quote4]) 4#usize
def echo6 := waiting (.V6 own) peer6 129#u8 0#u8 305397761#u32 [1#u8, 2#u8, 3#u8, 4#u8] (by simp) 4#usize

/-- `OutgoingIn` holds of a real message of every queued kind. -/
theorem waiting_in : OutgoingIn Slice.val echo4 ∧ OutgoingIn Slice.val fragNeeded4 ∧
    OutgoingIn Slice.val portUnreachable4 ∧ OutgoingIn Slice.val timeExceeded4 ∧
    OutgoingIn Slice.val problem4 ∧ OutgoingIn Slice.val unreachable6 ∧
    OutgoingIn Slice.val timeExceeded6 ∧ OutgoingIn Slice.val problem6 ∧
    OutgoingIn Slice.val echo6 := by
  simp [OutgoingIn, HeldIn, QueuedKind, RestOk, isV6, held, octets, maxDraft, waiting, wholeHeld,
    echo4, fragNeeded4, portUnreachable4, timeExceeded4, problem4, unreachable6, timeExceeded6,
    problem6, echo6, peer4, peer6, quote4, Slice.from_val]

/-- The Echo Reply's one encoding: type 0, code 0, checksum 0xE9C4, the
second word 0x1234 0x0001, and the data. -/
def echo4Payload : List UInt8 := [0, 0, 233, 196, 18, 52, 0, 1, 1, 2, 3, 4]

theorem echo4_encoded : IpSpec.IcmpEncoded (outgoing Slice.val echo4) echo4Payload := by
  have hm : (outgoing Slice.val echo4).message =
      .v4 (.echoReply 0 (BitVec.ofNat 16 4660) 1 [1, 2, 3, 4]) := by decide +kernel
  have h6 : (outgoing Slice.val echo4).ipv6 = false := by
    simp only [IpSpec.IcmpOutgoing.ipv6, hm]
  rw [IpSpec.Interface.icmpEncoded_iff]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · unfold IpSpec.Interface.Decodes
    rw [hm]
    decide +kernel
  · unfold IpSpec.Interface.control IpSpec.Control.checksumBytes
    rw [h6]
    decide +kernel
  · rw [h6]
    unfold IpSpec.Interface.Reserved
    decide +kernel

/-- With no route for it, the Echo Reply goes back up refused
(`Transition.emitIcmpNoRoute`): `request_of` gives the spec's refused
request, whose payload is the message's one encoding, these octets. -/
theorem echo4_refused : ∃ r, send.request_of sliceBuffer echo4 = ok r ∧
    send Slice.val r = (outgoing Slice.val echo4).request echo4Payload ∧ SendIn Slice.val r := by
  obtain ⟨r, hr, payload, enc, hs, hin⟩ := request_of_spec Slice.val slice_laws echo4 waiting_in.1
  have queued : IpSpec.Interface.Queued (outgoing Slice.val echo4).message := trivial
  have same := IpSpec.Interface.icmpEncoded_unique queued enc echo4_encoded
  subst same
  exact ⟨r, hr, hs, hin⟩


/-- A run keeps the configuration. -/
theorem CallRun.config {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {bytes : B → List U8} {s s' : engine.Ip B Q S F H} {m m' : IpSpec.Machine}
    (run : CallRun bytes inst s m s' m') : s'.config = s.config := by
  induction run with
  | refl _ _ _ => rfl
  | step _ _ now _ ih => exact ih.trans now.config

/-- With no Path MTU entry no confirmation holds: it needs a pending probe. -/
theorem no_paths_not_succeeded {cfg : IpSpec.Config} {m : IpSpec.Machine} {v : Bool}
    {src dst : List UInt8} {t mtu : Nat} (empty : m.pathMtu = []) :
    ¬ IpSpec.ProbeSucceeded cfg m v src dst t mtu := by
  rintro ⟨-, e, he, -⟩
  rw [empty] at he
  simp at he

/-- When the confirmation does not hold, the only admitted step queues the
refusal. -/
theorem admitted_probe_refused {cfg : IpSpec.Config} {m m' : IpSpec.Machine} {v : Bool}
    {src dst : List UInt8} {t mtu : Nat} (bad : ¬ IpSpec.ProbeSucceeded cfg m v src dst t mtu)
    (adm : IpSpec.Admitted cfg m (.probeSucceeded v src dst t mtu) m') :
    m' = m.emit (.refusedSetting mtu) := by
  cases adm with
  | accept t _ =>
    cases t with
    | probeSucceeded _ _ _ _ _ ok => exact absurd ok bad
    | probeSucceededRefused _ _ _ _ _ _ => rfl
  | congested lower => exact lower.elim

set_option maxHeartbeats 400000 in
/-- The run of `run`, then one more call (Fable round-15 finding 3): a
transport's confirmation of a probe for 1400 octets on the path 192.0.2.1 →
198.51.100.7. No probe is pending (the engine holds no Path MTU entry), so
the confirmation does not hold; the translated `step` takes it, the spec's
`probeSucceededRefused`, and the upper queue grows by the `RefusedSetting`
notice. The whole is one `CallRun` from the constructor, the last call
through `CallStep.of_probe_succeeded`. -/
theorem run_probe_refused : ∃ (s s7 s8 : engine.Ip (Slice U8) 4#usize 2#usize 70#usize 4#usize)
      (m3 : IpSpec.Machine),
      engine.Ip.new 4#usize 2#usize 70#usize 4#usize sliceBuffer host 0#u64 = ok (some s) ∧
      CallRun Slice.val sliceBuffer s start0 s7 m3 ∧ m3 = { start0 with ttl := 7 } ∧
      engine.Ip.step sliceBuffer s7 (.ProbeSucceeded (.V4 3221225985#u32) peer4 0#u8 1400#u32) =
        ok (true, s8) ∧
      ¬ IpSpec.ProbeSucceeded cfg0 m3 false (a4 3221225985#u32) (a4 3325256711#u32) 0 1400 ∧
      IpSpec.Admitted cfg0 m3 (.probeSucceeded false (a4 3221225985#u32) (a4 3325256711#u32) 0 1400)
        (m3.emit (.refusedSetting 1400)) ∧
      (m3.emit (.refusedSetting 1400)).received = m3.received ++ [.refusedSetting 1400] ∧
      Rel Slice.val s8 (m3.emit (.refusedSetting 1400)) ∧
      CallRun Slice.val sliceBuffer s start0 s8 (m3.emit (.refusedSetting 1400)) := by
  obtain ⟨s, _s1, _s2, _s3, _s4, _s5, _s6, s7, _m1, _m2, m3, _o, hs, _rel, _step1, _adm1, _rel1,
    _ttl1, _step2, _adm2, _rel2, _recv2, _step3, _oe, _hd, _adm3, _rel3, m3e, _empty3, _c3, _for4,
    _adm4, _rel4, _take4, _adm5, _rel5, _for6, _adm6, _rel6, _take6, _adm7, rel7, runA⟩ := run
  obtain ⟨s0, hs0, hcfg, -, -⟩ := started
  have e : s = s0 := by rw [hs] at hs0; simpa using hs0
  have c7 : s7.config = host := by rw [runA.config, e, hcfg]
  have bad : ¬ IpSpec.ProbeSucceeded cfg0 m3 false (a4 3221225985#u32) (a4 3325256711#u32) 0 1400 :=
    no_paths_not_succeeded (by rw [m3e]; rfl)
  have fit : (m3.emit (.refusedSetting 1400)).Fits cfg0 := by
    rw [m3e]
    simp [IpSpec.Machine.Fits, IpSpec.Machine.emit, IpSpec.Interface.start,
      IpSpec.Machine.storage, IpSpec.storageList, Admission.charge, IpSpec.Output.storage, conf,
      host]
  have adm : IpSpec.Admitted cfg0 m3
      (.probeSucceeded false (a4 3221225985#u32) (a4 3325256711#u32) 0 1400)
      (m3.emit (.refusedSetting 1400)) :=
    .accept (.probeSucceededRefused _ _ _ _ _ _ bad) fit
  obtain ⟨r, s8, go, cfg8, -, out⟩ :=
    probe_succeeded_refines sliceBuffer Slice.val s7 m3 rel7 (.V4 3221225985#u32) peer4 0#u8 1400#u32
  have hmsg : IpSpec.Message.probeSucceeded (isV6 peer4) (addr (.V4 3221225985#u32)) (addr peer4)
      (0#u8).val (1400#u32).val =
      .probeSucceeded false (a4 3221225985#u32) (a4 3325256711#u32) 0 1400 := by
    simp [isV6, peer4, addr]
  rw [c7, hmsg] at out
  cases r with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at out
    exact absurd ⟨_, adm⟩ out.2
  | true =>
    obtain ⟨m', cs⟩ := CallStep.of_probe_succeeded rel7 go
    have cadm := cs.admitted
    rw [c7, hmsg] at cadm
    have me : m' = m3.emit (.refusedSetting 1400) := admitted_probe_refused bad cadm
    subst me
    exact ⟨s, s7, s8, m3, hs, runA, m3e, by rw [step_probe_succeeded]; exact go, bad, adm, rfl,
      cs.after, runA.trans Slice.val (.step _ _ cs (.refl _ _ cs.after))⟩

/-- GET_MAXSIZES from 192.0.2.1 to 8.8.8.8 on the host at the end of `run`:
1480 octets either way (discovery is on, so EMTU_S is the 1500-octet MTU, and
EMTU_R is 1500). -/
theorem sizes_host : IpSpec.maxSizes cfg0 { start0 with ttl := 7 } (a4 3221225985#u32)
    (a4 134744072#u32) 0 false = .sizes 1480 1480 := by
  unfold IpSpec.maxSizes
  simp only [Bool.false_eq_true, ↓reduceIte, IpSpec.Output.sizes.injEq]
  constructor <;> decide +kernel

/-- The engine output a spec `sizes` output comes from. -/
theorem output_sizes {o : engine.Output (Slice U8)} {r t : Nat}
    (h : output Slice.val o = .sizes r t) : ∃ r' t' : U64, o = .Sizes r' t' ∧ r'.val = r ∧ t'.val = t := by
  cases o <;> simp only [output, reduceCtorEq, IpSpec.Output.sizes.injEq] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

set_option maxHeartbeats 400000 in
/-- The run of `run`, then GET_MAXSIZES (HANDOFF round-16 leftover): the
translated `step` on `MaxSizes4 192.0.2.1 8.8.8.8 0`, taken through
`CallStep.of_max_sizes4` as the spec's `maxSizes`, queues `Sizes 1480 1480`;
`take_received` hands it up as the spec queue's head, back to the state `run`
ended in. The whole is one `CallRun` from the constructor. -/
theorem run_max_sizes : ∃ (s s7 s8 s9 : engine.Ip (Slice U8) 4#usize 2#usize 70#usize 4#usize)
      (m3 : IpSpec.Machine),
      engine.Ip.new 4#usize 2#usize 70#usize 4#usize sliceBuffer host 0#u64 = ok (some s) ∧
      CallRun Slice.val sliceBuffer s start0 s7 m3 ∧ m3 = { start0 with ttl := 7 } ∧
      engine.Ip.step sliceBuffer s7 (.MaxSizes4 3221225985#u32 134744072#u32 0#u8) =
        ok (true, s8) ∧
      IpSpec.Admitted cfg0 m3 (.maxSizes (a4 3221225985#u32) (a4 134744072#u32) 0 false)
        (m3.emit (.sizes 1480 1480)) ∧
      Rel Slice.val s8 (m3.emit (.sizes 1480 1480)) ∧
      engine.Ip.take_received sliceBuffer s8 = ok (some (.Sizes 1480#u64 1480#u64), s9) ∧
      IpSpec.Admitted cfg0 (m3.emit (.sizes 1480 1480)) .takeReceived m3 ∧
      Rel Slice.val s9 m3 ∧
      CallRun Slice.val sliceBuffer s start0 s9 m3 := by
  obtain ⟨s, _s1, _s2, _s3, _s4, _s5, _s6, s7, _m1, _m2, m3, _o, hs, _rel, _step1, _adm1, _rel1,
    _ttl1, _step2, _adm2, _rel2, _recv2, _step3, _oe, _hd, _adm3, _rel3, m3e, empty3, _c3, _for4,
    _adm4, _rel4, _take4, _adm5, _rel5, _for6, _adm6, _rel6, _take6, _adm7, rel7, runA⟩ := run
  obtain ⟨s0, hs0, hcfg, -, -⟩ := started
  have e : s = s0 := by rw [hs] at hs0; simpa using hs0
  have c7 : s7.config = host := by rw [runA.config, e, hcfg]
  have sizes : IpSpec.maxSizes cfg0 m3 (a4 3221225985#u32) (a4 134744072#u32) 0 false =
      .sizes 1480 1480 := by rw [m3e]; exact sizes_host
  have fit : (m3.emit (.sizes 1480 1480)).Fits cfg0 := by
    rw [m3e]
    simp [IpSpec.Machine.Fits, IpSpec.Machine.emit, IpSpec.Interface.start,
      IpSpec.Machine.storage, IpSpec.storageList, Admission.charge, IpSpec.Output.storage, conf,
      host]
  have adm : IpSpec.Admitted cfg0 m3 (.maxSizes (a4 3221225985#u32) (a4 134744072#u32) 0 false)
      (m3.emit (.sizes 1480 1480)) := by
    have t := IpSpec.Transition.maxSizes (cfg := cfg0) m3 (a4 3221225985#u32) (a4 134744072#u32) 0
      false
    rw [sizes] at t
    exact .accept t fit
  obtain ⟨r, s8, go, _, _, out⟩ :=
    max_sizes4_refines sliceBuffer Slice.val s7 m3 rel7 3221225985#u32 134744072#u32 0#u8
  rw [c7] at out
  cases r with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at out
    exact absurd ⟨_, adm⟩ out.2
  | true =>
    obtain ⟨m', cs⟩ := CallStep.of_max_sizes4 rel7 go
    have cadm := cs.admitted
    rw [c7] at cadm
    have me : m' = m3.emit (.sizes 1480 1480) := by
      cases cadm with
      | accept t _ =>
        cases t with
        | maxSizes => exact congrArg m3.emit sizes
      | congested lower => exact lower.elim
    subst me
    have rel8 := cs.after
    have c8 : s8.config = host := by rw [cs.config, c7]
    -- `take_received` hands up the sizes.
    have recv8 : (m3.emit (.sizes 1480 1480)).received = [.sizes 1480 1480] := by
      simp [IpSpec.Machine.emit, empty3]
    have back : ({ m3.emit (.sizes 1480 1480) with received := [] } : IpSpec.Machine) = m3 := by
      simp only [IpSpec.Machine.emit]; rw [← empty3]
    obtain ⟨r2, s9, step9, ⟨cfg9, hs9, out9⟩, head9⟩ :=
      take_received_refines Slice.val slice_laws s8 _ rel8
    rw [c8] at out9
    cases r2 with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at out9
      have fit3 : m3.Fits cfg0 := by
        rw [m3e]
        simp [IpSpec.Machine.Fits, IpSpec.Interface.start, IpSpec.Machine.storage,
          IpSpec.storageList, Admission.charge, conf, host]
      exact absurd ⟨_, .accept (.receive _ _ [] recv8) (by rw [back]; exact fit3)⟩ out9.2
    | some o =>
      simp only [Option.isSome_some, ↓reduceIte] at out9
      obtain ⟨m9, adm9, rel9⟩ := out9
      obtain ⟨hd, -⟩ := head9 o rfl
      rw [recv8] at hd
      simp only [List.head?_cons, Option.some.injEq] at hd
      obtain ⟨r', t', oe, hr, ht⟩ := output_sizes hd.symm
      have hr' : r' = 1480#u64 := by scalar_tac
      have ht' : t' = 1480#u64 := by scalar_tac
      subst oe hr' ht'
      have m9e : m9 = m3 := (admitted_take recv8 adm9).trans back
      rw [m9e] at adm9 rel9
      have cs9 : CallStep Slice.val sliceBuffer .takeReceived .takeReceived s8 _ s9 m3 :=
        ⟨by simp [Call.next, step9], by rw [cfg9], rel8, rel9, by rw [c8]; exact adm9, hs9⟩
      exact ⟨s, s7, s8, s9, m3, hs, runA, m3e, by rw [step_max_sizes4]; exact go, adm, rel8,
        step9, adm9, rel9,
        runA.trans Slice.val (.step _ _ cs (.step _ _ cs9 (.refl _ _ rel9)))⟩

end IpRust
