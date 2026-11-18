import IpRustValid
import IpRustStep

/-! # The refinement's hypotheses are met by a run of the translated engine

A concrete host (192.0.2.1/24 with default gateway 192.0.2.254, and
2001:db8::1; UDP has a transport in both families; Path MTU discovery on for
IPv4), buffers that are slices (`slice_laws`: they meet `BufferLaws`),
and the translated constructor at time 0 give an engine (`started`) related
to the spec's start state; the configuration meets every RFC limit
(`host_valid`). From that engine (`run`) a translated `set_ttl 7` is the
spec step `setTtl 7`; `set_ttl 0` is `setTtl 0` with the refusal queued, so
the related spec state's upper queue holds it; and `take_received` hands up
that refusal, the spec queue's head, as the spec's `takeReceived`. Each call
goes through its step theorem, and `Rel` holds at every state reached.

Still open: runs that put a delivery, a frame, a reassembly or a history row
into a table, which need the packet and send step theorems. -/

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

/-- Each number check of the concrete host, read off its fields. -/
macro "num" : term => `(by simp [host, own])

-- `num` names both definitions for every check; each check reads only one.
set_option linter.unusedSimpArgs false in
theorem host_checks : Checks host 4#usize 2#usize 70#usize 4#usize := by
  refine ⟨num, num, num, num, num, num, num, num, num, num, num, num, num, num, ?_, ?_, ?_, ?_,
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
    exact absurd ⟨host_valid, by decide, by simp [endRow], by simp [endRow], by simp [endRow]⟩ out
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
theorem run : ∃ (s s1 s2 s3 : engine.Ip (Slice U8) 4#usize 2#usize 70#usize 4#usize)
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
      IpSpec.Admitted cfg0 m2 .takeReceived m3 ∧ Rel Slice.val s3 m3 ∧ m3.received = [] := by
  obtain ⟨s, hs, hcfg, _, rel⟩ := started
  -- `set_ttl 7`.
  obtain ⟨r1, s1, step1, cfg1, -, out1⟩ := set_ttl_refines Slice.val sliceBuffer s _ rel 7#u32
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
  obtain ⟨r2, s2, step2, cfg2, -, out2⟩ := set_ttl_refines Slice.val sliceBuffer s1 _ rel1 0#u32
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
  obtain ⟨r3, s3, step3, ⟨cfg3, -, out3⟩, head3⟩ :=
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
    refine ⟨s, s1, s2, s3, m1, m2, m3, o, hs, rel, direct.trans step1, adm1, rel1, ttl1, ?_,
      by simpa using adm2, rel2, recv2, step3, oe, hd, adm3, rel3, by rw [m3e]⟩
    simpa using step2

end IpRust
