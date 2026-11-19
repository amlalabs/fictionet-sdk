import Validate

/-! # IP steps

`step_refines`: one `SM<IpInput>::step` over any ordered, finite source of
datagrams and ICMP errors takes every input, in order, and its spec
transitions; it reports progress exactly when it took one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpIpSteps

variable {P B I : Type} {N M : Usize}

/-- An input from IP as the spec's. -/
def ipInputOf (bytes : B → List UdpSpec.Octet) : IpInput B → UdpSpec.IpInput
  | .Datagram p => .datagram (datagram bytes p)
  | .Icmp e => .icmp (icmpError bytes e)

/-- An ordered, finite source of IP inputs. Its representation is owned by
the caller; each `next` removes its first input or reports empty. -/
def Ordered (src : fictionet_core.Source I (fictionet_core.stack.Up (IpInput B)))
    (held : I → List (IpInput B)) (valid : I → Prop) : Prop :=
  ∀ i, valid i → ∃ i', valid i' ∧
    src.next i = ok ((held i).head?, i') ∧ held i' = (held i).drop 1

def actions (bytes : B → List UdpSpec.Octet) (xs : List (IpInput B)) : List UdpSpec.Action :=
  xs.map (fun x => .ipStep (some (ipInputOf bytes x)))

/-- Every input from IP, as the spec's `ipInput`. -/
theorem ip_input_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a) (x : IpInput B) :
    ∃ s', Udp.ip_input ipI asRef s x = ok s' ∧
      Rel bytes s' (UdpSpec.ipInput a (ipInputOf bytes x)) ∧ s'.ip = s.ip := by
  cases x with
  | Datagram p => exact UdpValidate.receive_refines bytes ipI asRef hasRef s a h p
  | Icmp e => exact receive_icmp_refines bytes ipI asRef hasRef s a h e

/-- The translated input loop terminates, takes every queued input in order,
and takes exactly their spec transitions. -/
theorem loop_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (src : fictionet_core.Source I (fictionet_core.stack.Up (IpInput B))) (held : I → List (IpInput B))
    (valid : I → Prop) (hs : Ordered src held valid) (xs : List (IpInput B)) :
    ∀ (s : Udp P B N M) (a : UdpSpec.State), Rel bytes s a →
    ∀ i, valid i → held i = xs → ∀ took,
      ∃ s' a' i', Udp.Insts.Fictionet_coreSMUpIpInput.step_loop ipI asRef src i s took =
          ok (s', i', took || !xs.isEmpty) ∧
        valid i' ∧ held i' = [] ∧ Rel bytes s' a' ∧
        UdpSpec.Run a (actions bytes xs) (List.replicate xs.length (.stepped true)) a' ∧
        s'.ip = s.ip := by
  induction xs with
  | nil =>
    intro s a h i hi hx took
    obtain ⟨i', hi', hn, hh⟩ := hs i hi
    rw [hx] at hn hh
    refine ⟨s, a, i', ?_, hi', hh, h, .nil a, rfl⟩
    rw [Udp.Insts.Fictionet_coreSMUpIpInput.step_loop]
    simp [hn]
  | cons x xs ih =>
    intro s a h i hi hx took
    obtain ⟨i1, hi1, hn, hh⟩ := hs i hi
    rw [hx] at hn hh
    obtain ⟨s1, hstep, hrel, hip1⟩ := ip_input_refines bytes ipI asRef hasRef s a h x
    obtain ⟨s', a', i', hloop, hi', he, hrel', hrun, hip'⟩ :=
      ih s1 _ hrel i1 hi1 hh true
    refine ⟨s', a', i', ?_, hi', he, hrel', ?_, hip'.trans hip1⟩
    · rw [Udp.Insts.Fictionet_coreSMUpIpInput.step_loop]
      simpa [hn, hstep] using hloop
    · exact .cons (.ipInput a (ipInputOf bytes x)) hrun

/-- A whole IP step is total and reports progress exactly when it took an
input. Its final state refines the finite spec run of those inputs. -/
theorem step_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (src : fictionet_core.Source I (fictionet_core.stack.Up (IpInput B))) (held : I → List (IpInput B))
    (valid : I → Prop) (hs : Ordered src held valid)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (now : fictionet_core.Time) (i : I) (hi : valid i) :
    ∃ s' a' i', Udp.Insts.Fictionet_coreSMUpIpInput.step ipI asRef src s now i =
        ok ((if (held i).isEmpty then none else some now), s', i') ∧
      valid i' ∧ held i' = [] ∧ Rel bytes s' a' ∧
      UdpSpec.Run a (actions bytes (held i))
        (List.replicate (held i).length (.stepped true)) a' ∧ s'.ip = s.ip := by
  obtain ⟨s', a', i', hl, hi', he, hrel, hrun, hip'⟩ :=
    loop_refines bytes ipI asRef hasRef src held valid hs (held i) s a h i hi rfl false
  refine ⟨s', a', i', ?_, hi', he, hrel, hrun, hip'⟩
  simp only [Udp.Insts.Fictionet_coreSMUpIpInput.step, hl, bind_ok, Bool.false_or]
  cases (held i).isEmpty <;> rfl

#print axioms ip_input_refines
#print axioms loop_refines
#print axioms step_refines

end UdpIpSteps
