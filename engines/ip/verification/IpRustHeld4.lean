import IpRustWhole4
import IpRustFreesIcmp
import IpRustIcmpArms4

/-! # `dispatch4` from the spec start state `Frees` names

`Receive4.whole` (its flush) and `Receive4.finish` dispatch from
`m.put k none`; `dispatch4` is then given the row of that reassembly
(`release`). `dispatch4_frees` lifts any arm proved from a related state
with `END` to the held row: the engine runs `dispatch4` from `s`, and the
result is `Dispatched` from `s` against the start state `m1` that
`Frees s m release m1` names. A refusal leaves `s` as it was (the spec's
congested case from `m1`). The five arms proved so far are restated in that
form (`dispatch4_*_frees`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

section Held

variable {B : Type} (bytes : B → List U8)

/-- The freed engine keeps every handle of `s`: a handle step from it is a
handle step from `s`. -/
theorem handlesStep_freed {Q S F H : Usize} (s t : engine.Ip B Q S F H)
    (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (v : U64)
    (h : HandlesStep (freedOf s l ch f v) t) : HandlesStep s t := h

/-- What `dispatch4` gives from `s`, for every row `Frees` names and every
input of one datagram: `Dispatched` against that row's start state. The
whole datagram (`packet4_whole`), its retry and the reassembled datagram
(`fragment4`'s finish) take this. -/
def Dispatch4Arms {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) : Prop :=
  ∀ release m1, Frees s m release m1 →
    ∀ (src dst : U32) (proto : U8) (header payload invoking : types.Held B)
      (rep fragmented : Bool),
    Input4 bytes src dst proto header payload invoking →
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        release = ok (r, s') ∧
      Dispatched bytes s m1 (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s'

/-- Any arm from the freed engine with `END` is the arm with the held row:
`dispatch4` from `s` with `release` is `Dispatched` from `s` against `m1`. -/
theorem dispatch4_frees {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (release : Usize)
    (m1 : IpSpec.Machine) (fr : Frees s m release m1)
    (src dst : U32) (proto : U8) (header payload invoking : types.Held B) (rep fragmented : Bool)
    (arm : ∀ s1, FreedAt inst s release s1 → Rel bytes s1 m1 →
      ∃ r s', receive.Ip.dispatch4 inst s1 src dst proto header payload invoking rep fragmented
          types.END = ok (r, s') ∧
        Dispatched bytes s1 m1 (held bytes header) (held bytes payload) fragmented rep
          (held bytes invoking) r s') :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        release = ok (r, s') ∧
      Dispatched bytes s m1 (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' := by
  obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel release m1 fr
  obtain ⟨r, s', run, cfg, hs, out⟩ := arm s1 freed rel1
  have comm := dispatch4_freed bytes inst s s1 m m1 rel rel1 release freed src dst proto header
    payload invoking rep fragmented
  rw [run, fromFreed_ok] at comm
  obtain ⟨c, l, ch, f, v, -, -, -, rfl, -⟩ := freed
  refine ⟨r, if r then s' else s, comm, ?_⟩
  cases r with
  | true =>
    simp only [↓reduceIte] at out ⊢
    exact ⟨cfg, handlesStep_freed s s' l ch f v hs, out⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
    exact ⟨rfl, HandlesStep.refl s, rfl, out.2.1, out.2.2⟩

/-- `dispatch4_upper` with the held row `Frees` names. -/
theorem dispatch4_upper_frees {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (release : Usize)
    (m1 : IpSpec.Machine) (fr : Frees s m release m1)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (np : proto.val ≠ 1 ∧ proto.val ≠ 50 ∧ proto.val ≠ 51)
    (known : (conf s.config Q S F H).upper4 proto.val = true)
    (serial : s.next_serial.val + 1 < 2 ^ 64) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        release = ok (r, s') ∧
      Dispatched bytes s m1 (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' :=
  dispatch4_frees bytes inst s m rel release m1 fr src dst proto header payload invoking rep
    fragmented fun s1 freed rel1 => by
      obtain ⟨c, l, ch, f, v, -, -, -, rfl, -⟩ := freed
      exact dispatch4_upper bytes laws _ m1 rel1 inp fragmented rep np known serial

/-- `dispatch4_ipsec` with the held row `Frees` names. -/
theorem dispatch4_ipsec_frees {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (release : Usize)
    (m1 : IpSpec.Machine) (fr : Frees s m release m1)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (security : proto.val = 50 ∨ proto.val = 51) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        release = ok (r, s') ∧
      Dispatched bytes s m1 (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' :=
  dispatch4_frees bytes inst s m rel release m1 fr src dst proto header payload invoking rep
    fragmented fun s1 freed rel1 => by
      obtain ⟨c, l, ch, f, v, -, -, -, rfl, -⟩ := freed
      exact dispatch4_ipsec bytes laws _ m1 rel1 inp fragmented rep security

/-- `dispatch4_unknown` with the held row `Frees` names. -/
theorem dispatch4_unknown_frees {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (release : Usize)
    (m1 : IpSpec.Machine) (fr : Frees s m release m1)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (np : proto.val ≠ 1 ∧ proto.val ≠ 50 ∧ proto.val ≠ 51)
    (unknown : (conf s.config Q S F H).upper4 proto.val = false) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        release = ok (r, s') ∧
      Dispatched bytes s m1 (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' :=
  dispatch4_frees bytes inst s m rel release m1 fr src dst proto header payload invoking rep
    fragmented fun s1 freed rel1 => by
      obtain ⟨c, l, ch, f, v, -, -, -, rfl, -⟩ := freed
      exact dispatch4_unknown bytes laws _ m1 rel1 inp fragmented rep np unknown

/-- `dispatch4_echo_group` with the held row `Frees` names. -/
theorem dispatch4_echo_group_frees {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (release : Usize)
    (m1 : IpSpec.Machine) (fr : Frees s m release m1)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1)
    (group : (IpSpec.broadcastTo4 (conf s.config Q S F H) (a4 dst) ||
      IpSpec.multicast4 (a4 dst)) = true)
    (echo : FictionetSpec.Ip.byteAt (held bytes payload) 0 = 8) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        release = ok (r, s') ∧
      Dispatched bytes s m1 (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' :=
  dispatch4_frees bytes inst s m rel release m1 fr src dst proto header payload invoking rep
    fragmented fun s1 freed rel1 => by
      obtain ⟨c, l, ch, f, v, -, -, -, rfl, -⟩ := freed
      exact ⟨true, _, dispatch4_echo_group bytes laws _ m1 rel1 inp fragmented rep icmp group echo⟩

/-- `dispatch4_icmp_bad` with the held row `Frees` names; the ICMP checks
read the header stamped with `m1`'s clock, which is `m`'s. -/
theorem dispatch4_icmp_bad_frees {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (release : Usize)
    (m1 : IpSpec.Machine) (fr : Frees s m release m1)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1)
    (notEcho : ¬ ((IpSpec.broadcastTo4 (conf s.config Q S F H) (a4 dst) ||
      IpSpec.multicast4 (a4 dst)) = true ∧ FictionetSpec.Ip.byteAt (held bytes payload) 0 = 8))
    (bad : ∀ spec, ¬ IpSpec.ValidIcmp (IpSpec.control4
      (IpSpec.stampHeader4 m1.now spec (held bytes header)) (held bytes payload) fragmented spec)) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        release = ok (r, s') ∧
      Dispatched bytes s m1 (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' :=
  dispatch4_frees bytes inst s m rel release m1 fr src dst proto header payload invoking rep
    fragmented fun s1 freed rel1 => by
      obtain ⟨c, l, ch, f, v, -, -, -, rfl, -⟩ := freed
      exact ⟨true, _, dispatch4_icmp_bad bytes laws _ m1 rel1 inp fragmented rep icmp notEcho bad⟩

/-- `dispatch4_user4` with the held row `Frees` names. -/
theorem dispatch4_user4_frees {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (release : Usize)
    (m1 : IpSpec.Machine) (fr : Frees s m release m1)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1)
    (kind : FictionetSpec.Ip.byteAt (held bytes payload) 0 = 0 ∨
      FictionetSpec.Ip.byteAt (held bytes payload) 0 = 14)
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control4
      (IpSpec.stampHeader4 m1.now spec (held bytes header)) (held bytes payload) fragmented spec)) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        release = ok (r, s') ∧
      Dispatched bytes s m1 (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' :=
  dispatch4_frees bytes inst s m rel release m1 fr src dst proto header payload invoking rep
    fragmented fun s1 freed rel1 => by
      obtain ⟨c, l, ch, f, v, -, -, -, rfl, -⟩ := freed
      exact dispatch4_user4 bytes laws _ m1 rel1 inp fragmented rep icmp kind valid

/-- `dispatch4_icmp_silent` with the held row `Frees` names. -/
theorem dispatch4_icmp_silent_frees {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (release : Usize)
    (m1 : IpSpec.Machine) (fr : Frees s m release m1)
    {src dst : U32} {proto : U8} {header payload invoking : types.Held B}
    (inp : Input4 bytes src dst proto header payload invoking) (fragmented rep : Bool)
    (icmp : proto.val = 1)
    (kind : FictionetSpec.Ip.byteAt (held bytes payload) 0 = 13 ∨
      FictionetSpec.Ip.byteAt (held bytes payload) 0 = 17 ∨
      FictionetSpec.Ip.byteAt (held bytes payload) 0 = 18)
    (valid : ∀ spec, IpSpec.ValidIcmp (IpSpec.control4
      (IpSpec.stampHeader4 m1.now spec (held bytes header)) (held bytes payload) fragmented spec)) :
    ∃ r s', receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented
        release = ok (r, s') ∧
      Dispatched bytes s m1 (held bytes header) (held bytes payload) fragmented rep
        (held bytes invoking) r s' :=
  dispatch4_frees bytes inst s m rel release m1 fr src dst proto header payload invoking rep
    fragmented fun s1 freed rel1 => by
      obtain ⟨c, l, ch, f, v, -, -, -, rfl, -⟩ := freed
      exact ⟨true, _, dispatch4_icmp_silent bytes laws _ m1 rel1 inp fragmented rep icmp kind valid⟩

end Held

end IpRust

#print axioms IpRust.handlesStep_freed
#print axioms IpRust.dispatch4_frees
#print axioms IpRust.dispatch4_upper_frees
#print axioms IpRust.dispatch4_ipsec_frees
#print axioms IpRust.dispatch4_unknown_frees
#print axioms IpRust.dispatch4_echo_group_frees
#print axioms IpRust.dispatch4_icmp_bad_frees
#print axioms IpRust.dispatch4_user4_frees
#print axioms IpRust.dispatch4_icmp_silent_frees
