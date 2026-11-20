import Validate

/-! # IP steps

`step_refines`: one `SM<IpInput>::step` over any ordered, finite source of
datagrams and ICMP errors takes inputs in order while no verdict waits and no
endpoint's reports are full, and leaves the rest with the source. Each input
it takes is the spec's `ipInput`; each it leaves is the spec's `ipFull`,
refused with nothing changed. It reports progress exactly when it took
one. -/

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

/-- What a step over `n` inputs shows when it takes the first `k`: taken,
then refused. -/
def shown (k n : Nat) : List UdpSpec.Observation :=
  List.replicate k (.stepped true) ++ List.replicate (n - k) (.stepped false)

/-- The engine's room for an input from IP is the spec's. -/
theorem ip_room_rel (bytes : B → List UdpSpec.Octet) (s : Udp P B N M) (a : UdpSpec.State)
    (h : Rel bytes s a) :
    (s.verdict.isNone && decide (s.full = 0#usize)) = UdpSpec.ipRoom a := by
  have hv := h.ip.2.1
  have hf : decide (s.full = 0#usize) = !UdpSpec.reportsFull a := by
    cases hr : UdpSpec.reportsFull a
    · have hz := (fullCount_eq_zero a).mpr hr
      have : s.full = 0#usize := UScalar.eq_of_val_eq (by rw [h.full, hz]; rfl)
      simp [this]
    · have hz : fullCount a ≠ 0 := fun e => by rw [(fullCount_eq_zero a).mp e] at hr; cases hr
      have : s.full ≠ 0#usize := fun e => hz (by rw [← h.full, e]; rfl)
      simp [this]
  unfold UdpSpec.ipRoom
  rw [← hv, hf]
  cases s.verdict <;> rfl

/-- Room for an input from IP means no endpoint's reports are full. -/
theorem reports_room (a : UdpSpec.State) (room : UdpSpec.ipRoom a = true) :
    UdpSpec.reportsFull a = false := by
  simp only [UdpSpec.ipRoom, Bool.and_eq_true, Bool.not_eq_true'] at room
  exact room.2

/-- With no room, every input from IP is refused and nothing changes. -/
theorem refused_run (bytes : B → List UdpSpec.Octet) (a : UdpSpec.State)
    (busy : UdpSpec.ipRoom a = false) :
    ∀ xs : List (IpInput B), UdpSpec.Run a (actions bytes xs)
      (List.replicate xs.length (.stepped false)) a
  | [] => .nil a
  | x :: xs => .cons (.ipFull a (ipInputOf bytes x) busy) (refused_run bytes a busy xs)

/-- Every input from IP, as the spec's `ipInput`. -/
theorem ip_input_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (room : UdpSpec.reportsFull a = false) (x : IpInput B) :
    ∃ s', Udp.ip_input ipI asRef s x = ok s' ∧
      Rel bytes s' (UdpSpec.ipInput a (ipInputOf bytes x)) ∧ s'.ip = s.ip := by
  cases x with
  | Datagram p =>
    obtain ⟨v, s', hr, hrel, hip⟩ := UdpValidate.receive_refines bytes ipI asRef hasRef s a h p
    exact ⟨_, by simp [Udp.ip_input, hr], hrel, hip⟩
  | Icmp e => exact receive_icmp_refines bytes ipI asRef hasRef s a h room e

/-- The translated input loop terminates. It takes the first `k` queued
inputs, in order, as their spec transitions, and leaves the rest with the
source, refused: it stops only when the source is empty, a verdict waits, or
an endpoint's reports are full. -/
theorem loop_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (src : fictionet_core.Source I (fictionet_core.stack.Up (IpInput B))) (held : I → List (IpInput B))
    (valid : I → Prop) (hs : Ordered src held valid) (xs : List (IpInput B)) :
    ∀ (s : Udp P B N M) (a : UdpSpec.State), Rel bytes s a →
    ∀ i, valid i → held i = xs → ∀ took,
      ∃ s' a' i' k, k ≤ xs.length ∧
        Udp.Insts.Fictionet_coreSMUpIpInput.step_loop ipI asRef src s i took =
          ok (s', i', took || decide (0 < k)) ∧
        valid i' ∧ held i' = xs.drop k ∧ Rel bytes s' a' ∧
        UdpSpec.Run a (actions bytes xs) (shown k xs.length) a' ∧
        (k < xs.length → UdpSpec.ipRoom a' = false) ∧ s'.ip = s.ip := by
  induction xs with
  | nil =>
    intro s a h i hi hx took
    cases hroom : (s.verdict.isNone && decide (s.full = 0#usize)) with
    | false =>
      refine ⟨s, a, i, 0, le_refl _, ?_, hi, by rw [hx]; rfl, h, .nil a,
        fun hk => absurd hk (by simp), rfl⟩
      rw [Udp.Insts.Fictionet_coreSMUpIpInput.step_loop, ip_room_spec, hroom]
      simp
    | true =>
      obtain ⟨i', hi', hn, hh⟩ := hs i hi
      rw [hx] at hn hh
      refine ⟨s, a, i', 0, le_refl _, ?_, hi', hh, h, .nil a, fun hk => absurd hk (by simp), rfl⟩
      rw [Udp.Insts.Fictionet_coreSMUpIpInput.step_loop, ip_room_spec, hroom]
      simp [hn]
  | cons x xs ih =>
    intro s a h i hi hx took
    cases hroom : (s.verdict.isNone && decide (s.full = 0#usize)) with
    | false =>
      have busy : UdpSpec.ipRoom a = false := by rw [← ip_room_rel bytes s a h, hroom]
      refine ⟨s, a, i, 0, Nat.zero_le _, ?_, hi, by rw [hx]; rfl, h, ?_, fun _ => busy, rfl⟩
      · rw [Udp.Insts.Fictionet_coreSMUpIpInput.step_loop, ip_room_spec, hroom]
        simp
      · simpa [shown] using refused_run bytes a busy (x :: xs)
    | true =>
      have room : UdpSpec.ipRoom a = true := by rw [← ip_room_rel bytes s a h, hroom]
      obtain ⟨i1, hi1, hn, hh⟩ := hs i hi
      rw [hx] at hn hh
      obtain ⟨s1, hstep, hrel, hip1⟩ := ip_input_refines bytes ipI asRef hasRef s a h
        (reports_room a room) x
      obtain ⟨s', a', i', k, hk, hloop, hi', he, hrel', hrun, hstop, hip'⟩ :=
        ih s1 _ hrel i1 hi1 hh true
      refine ⟨s', a', i', k + 1, by simp; omega, ?_, hi', by simpa using he, hrel', ?_,
        fun hlt => hstop (by simp at hlt; omega), hip'.trans hip1⟩
      · rw [Udp.Insts.Fictionet_coreSMUpIpInput.step_loop, ip_room_spec, hroom]
        simpa [hn, hstep] using hloop
      · have hobs : shown (k + 1) (x :: xs).length = .stepped true :: shown k xs.length := by
          simp [shown, List.replicate_succ]
        rw [hobs]
        exact .cons (.ipInput a (ipInputOf bytes x) room) hrun

/-- A whole IP step is total and reports progress exactly when it took an
input. It takes the first `k` inputs and leaves the rest with the source,
refused, only when a verdict waits or an endpoint's reports are full; its
final state refines the spec run of all of them. -/
theorem step_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (src : fictionet_core.Source I (fictionet_core.stack.Up (IpInput B))) (held : I → List (IpInput B))
    (valid : I → Prop) (hs : Ordered src held valid)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a)
    (now : fictionet_core.Time) (i : I) (hi : valid i) :
    ∃ s' a' i' k, k ≤ (held i).length ∧
      Udp.Insts.Fictionet_coreSMUpIpInput.step ipI asRef src s now i =
        ok ((if k = 0 then none else some now), s', i') ∧
      valid i' ∧ held i' = (held i).drop k ∧ Rel bytes s' a' ∧
      UdpSpec.Run a (actions bytes (held i)) (shown k (held i).length) a' ∧
      (k < (held i).length → UdpSpec.ipRoom a' = false) ∧ s'.ip = s.ip := by
  obtain ⟨s', a', i', k, hk, hl, hi', he, hrel, hrun, hstop, hip'⟩ :=
    loop_refines bytes ipI asRef hasRef src held valid hs (held i) s a h i hi rfl false
  refine ⟨s', a', i', k, hk, ?_, hi', he, hrel, hrun, hstop, hip'⟩
  simp only [Udp.Insts.Fictionet_coreSMUpIpInput.step, hl, bind_ok, Bool.false_or]
  cases k <;> simp

#print axioms ip_room_rel
#print axioms refused_run
#print axioms ip_input_refines
#print axioms loop_refines
#print axioms step_refines

end UdpIpSteps
