import IpRustValid

/-! # The refinement's hypotheses are met by a run of the translated engine

A concrete host (192.0.2.1/24 with default gateway 192.0.2.254, and
2001:db8::1; UDP has a transport in both families; Path MTU discovery on for
IPv4), buffers that are slices (`slice_laws`: they meet `BufferLaws`),
and the translated constructor at time 0 give an engine (`started`) related
to the spec's start state; the configuration meets every RFC limit
(`host_valid`). From that engine a translated `set_ttl 7` returns normally,
takes the value, and is the spec step `setTtl 7` to a related state
(`run`). So `Rel` is not an empty relation: the theorems of
`IpRustSettings` apply to states the translated code reaches. -/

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
  fresh n := ⟨_, rfl, by simp [Slice.from_val]⟩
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
theorem host_checks : Checks host 4#usize 2#usize 2#usize 4#usize := by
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

theorem host_valid : (conf host 4#usize 2#usize 2#usize 4#usize).Valid :=
  (checks_valid host 4#usize 2#usize 2#usize 4#usize).mp host_checks

/-- The translated constructor, run on the concrete host at time 0, gives an
engine related to the spec's start state. -/
theorem started : ∃ s, engine.Ip.new 4#usize 2#usize 2#usize 4#usize sliceBuffer host 0#u64 =
    ok (some s) ∧ s.config = host ∧
    IpSpec.Initial (conf host 4#usize 2#usize 2#usize 4#usize) (IpSpec.Interface.start (conf host 4#usize 2#usize 2#usize 4#usize) 0) ∧
    Rel Slice.val s (IpSpec.Interface.start (conf host 4#usize 2#usize 2#usize 4#usize) 0) := by
  obtain ⟨r, hr, out⟩ := new_starts Slice.val sliceBuffer 4#usize 2#usize 2#usize 4#usize host 0#u64
  cases r with
  | none =>
    exact absurd ⟨host_valid, by decide, by simp [endRow], by simp [endRow], by simp [endRow]⟩ out
  | some s => exact ⟨s, hr, out⟩

/-- A two-call run of the translated engine: the constructor, then
`set_ttl 7`, which the spec takes as `setTtl 7` from the start state. -/
theorem run : ∃ s s' m', engine.Ip.new 4#usize 2#usize 2#usize 4#usize sliceBuffer host 0#u64 =
      ok (some s) ∧ engine.Ip.set_ttl sliceBuffer s 7#u32 = ok (true, s') ∧
      IpSpec.Admitted (conf host 4#usize 2#usize 2#usize 4#usize)
        (IpSpec.Interface.start (conf host 4#usize 2#usize 2#usize 4#usize) 0)
        (.setTtl 7) m' ∧ Rel Slice.val s' m' ∧ m'.ttl = 7 := by
  obtain ⟨s, hs, hcfg, _, rel⟩ := started
  obtain ⟨r, s', step, cfg, out⟩ := set_ttl_refines Slice.val sliceBuffer s _ rel 7#u32
  obtain ⟨c7, hc7, hc7v⟩ :=
    ok_of_spec (UScalar.cast_inBounds_spec .U8 (7#u32) (by scalar_tac))
  have direct : engine.Ip.set_ttl sliceBuffer s 7#u32 = ok (true, { s with ttl := c7 }) := by
    unfold engine.Ip.set_ttl
    have pos : (7#u32) > 0#u32 := by decide
    have small : (7#u32) ≤ 255#u32 := by decide
    simp only [pos, small, ↓reduceIte, hc7, bind_ok]
  rw [direct] at step
  have taken : r = true := by
    simp only [ok.injEq, Prod.mk.injEq] at step
    exact step.1.symm
  subst taken
  simp only [↓reduceIte] at out
  obtain ⟨m', adm, rel'⟩ := out
  rw [hcfg] at adm
  refine ⟨s, s', m', hs, direct.trans step, adm, rel', ?_⟩
  rw [rel'.ttl]
  simp only [ok.injEq, Prod.mk.injEq] at step
  obtain ⟨-, rfl⟩ := step
  simpa using hc7v

end IpRust
