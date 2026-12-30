import IpLayer.Top.LocalCall
import StackProofs.Effect.Tx.EmitLocal
import StackProofs.Effect.Tx.TxIpHeader
import FictionetStack.Groups.tx_Stack_deliver_local_scratch
import FictionetStack.Groups.tx_Stack_drain_local_icmp_loop
import FictionetStack.Groups.tx_Stack_first_owed_inside_loop
import FictionetStack.Groups.tx_Stack_owed_inside
import FictionetStack.Groups.tx_Stack_settle_inside
import FictionetStack.Groups.tx_Stack_inside_due
import StackProofs.Lemmas.StackMemory
import Library

/-! # The calls of the layers when a packet stays inside the host

A packet to an address of the host goes from IP straight back to IP, and what IP hands up goes to the sockets. The link
sees none of it. `InsideRun` is the run of calls: a fact that every call keeps holds after it. -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect (StackIp)

set_option autoImplicit false

namespace StackEffect.Tx

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory} {U : Type}

/-- One call to IP or to the sockets on the way of a packet that stays inside, at the time `now`. The packet stands in the
octets of IP's reassembly. -/
inductive InsideCall (above : Upper U) (now : U64) : StackIp im × U → StackIp im × U → Prop
  | host {ip : StackIp im} {upper : U} {host memory} (call : IpLayerTop.LocalCall (ipMem im) now ip.host host) :
      InsideCall above now (ip, upper) ({ ip with host := host, reasm := { ip.reasm with memory := memory } }, upper)
  | passes {ip : StackIp im} {upper upper' : U} {handed refusal}
      (run : above.arrive upper now handed = ok (refusal, upper')) : InsideCall above now (ip, upper) (ip, upper')
  | unblocks {ip : StackIp im} {upper upper' : U}
      (run : above.unblocked upper = ok upper') : InsideCall above now (ip, upper) (ip, upper')
  | tells {ip : StackIp im} {upper upper' : U} {told}
      (run : above.too_big_taken upper = ok (told, upper')) : InsideCall above now (ip, upper) (ip, upper')

/-- Any number of such calls, one after another. -/
abbrev InsideRun (above : Upper U) (now : U64) : StackIp im × U → StackIp im × U → Prop :=
  Relation.ReflTransGen (InsideCall above now)

variable {above : Upper U} {now : U64} {s s' : stackOn! lm im} {upper upper' : U}

/-- What every call keeps, the run keeps. -/
theorem InsideRun.keeps {a b : StackIp im × U} (Kept : StackIp im × U → Prop)
    (each : ∀ {a b}, InsideCall above now a b → Kept a → Kept b) (run : InsideRun above now a b) (holds : Kept a) :
    Kept b := by
  induction run with
  | refl => exact holds
  | tail _ call kept => exact each call kept

/-- What every call of the host keeps of IP, the run keeps. -/
theorem InsideRun.keeps_ip {a b : StackIp im × U} {Kept : StackIp im → Prop}
    (inside : ∀ {ip : StackIp im} {host memory}, IpLayerTop.LocalCall (ipMem im) now ip.host host → Kept ip →
      Kept { ip with host := host, reasm := { ip.reasm with memory := memory } })
    (run : InsideRun above now a b) (holds : Kept a.1) : Kept b.1 :=
  run.keeps (fun at_ => Kept at_.1) (fun call kept => by
    cases call with
    | host call => exact inside call kept
    | _ => exact kept) holds

/-- IP takes a packet of its own, and the sockets take what IP hands up. -/
theorem deliver_local_packet_run {ip : StackIp im} {packet : Slice U8} {host}
    (run : tx.deliver_local_packet above im.mem ip.host upper now packet = ok (host, upper')) :
    InsideRun above now (ip, upper) ({ ip with host := host }, upper') := by
  unfold tx.deliver_local_packet at run
  obtain ⟨⟨answer, taken⟩, arrive, run⟩ := Library.bind_ok_inv run
  have first := Relation.ReflTransGen.single
    (InsideCall.host (above := above) (ip := ip) (upper := upper) (memory := ip.reasm.memory) (.arrives arrive))
  simp only [uncurry_apply_pair] at run
  cases answer with
  | Held | Refused => cases Library.ok_inj run; exact first
  | Done =>
    obtain ⟨_, unblock, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact first.tail (.unblocks unblock)
  | Up handed =>
    obtain ⟨error, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨refusal, got⟩, pass, run⟩ := Library.bind_ok_inv run
    obtain ⟨told, answered, run⟩ := Library.bind_ok_inv run
    have second := first.tail (.passes pass)
    have third : InsideRun above now (ip, upper) ({ ip with host := told }, got) := by
      unfold tx.answer_local_refusal at answered
      cases refusal with
      | none => cases Library.ok_inj answered; exact second
      | some why => exact second.tail (.host (ip := { ip with host := taken }) (.refuses answered))
    split at run
    · unfold tx.error_taken_local at run
      obtain ⟨⟨lesson, _⟩, tell, run⟩ := Library.bind_ok_inv run
      have fourth := third.tail (.tells tell)
      cases lesson with
      | none => cases Library.ok_inj run; exact fourth
      | some lesson =>
        obtain ⟨_, learn, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact fourth.tail (.host (ip := { ip with host := told }) (.learns learn))
    · cases Library.ok_inj run; exact third

/-- The messages IP owes the host itself, taken in one after another: at most as many as the first number, and while the
first of them has a place to stand in. -/
inductive Drained (above : Upper U) (s : stackOn! lm im) : Nat → StackIp im × U → StackIp im × U → Prop
  | spent {at_} : Drained above s 0 at_ at_
  | none {more ip upper} (first : tx.Stack.first_owed_inside lm.mem im.mem { s with ip } = ok ip.host.icmp.len) :
      Drained above s (more + 1) (ip, upper) (ip, upper)
  | full {more ip upper place bytes} (first : tx.Stack.first_owed_inside lm.mem im.mem { s with ip } = ok place)
      (owed : place ≠ ip.host.icmp.len) (read : fictionet_layer_ip.icmp.Icmp.bytes_at (ipMem im) ip.host.icmp place = ok bytes)
      (room : fictionet_layer_ip.reasm.Reassembly.local_scratch (ipMem im) ip.reasm bytes.len = ok Option.none) :
      Drained above s (more + 1) (ip, upper) (ip, upper)
  | takes {more ip upper place bytes out packet host memory host' upper' last}
      (first : tx.Stack.first_owed_inside lm.mem im.mem { s with ip } = ok place) (owed : place ≠ ip.host.icmp.len)
      (read : fictionet_layer_ip.icmp.Icmp.bytes_at (ipMem im) ip.host.icmp place = ok bytes) (length : out.length = bytes.length)
      (leaves : fictionet_layer_ip.Host.emit_icmp_at (ipMem im) ip.host s.last_now place out = ok (host, packet))
      (written : WroteScratch ip memory)
      (delivered : tx.deliver_local_packet above im.mem host upper s.last_now packet = ok (host', upper'))
      (rest : Drained above s more ({ ip with host := host', reasm := { ip.reasm with memory := memory } }, upper') last) :
      Drained above s (more + 1) (ip, upper) last

theorem Drained.run {more : Nat} {a b : StackIp im × U} (drained : Drained above s more a b) :
    InsideRun above s.last_now a b := by
  induction drained with
  | spent | none | full => exact .refl
  | takes _ _ _ _ leaves _ delivered _ ih =>
    exact ((Relation.ReflTransGen.single (.host (.leaves leaves))).trans (deliver_local_packet_run delivered)).trans ih

/-- It reads of the stack what stands beside IP. -/
private theorem Drained.beside {ip : StackIp im} {more : Nat} {a b : StackIp im × U}
    (drained : Drained above { s with ip } more a b) : Drained above s more a b := by
  induction drained with
  | spent => exact .spent
  | none first => exact .none first
  | full first owed read room => exact .full first owed read room
  | takes first owed read length leaves written delivered _ rest =>
    exact .takes first owed read length leaves written delivered rest

private theorem drain_local_icmp_loop_run {ip : StackIp im} {host reasm} {places steps : Usize}
    (run : tx.Stack.drain_local_icmp_loop lm.mem im.mem above s.last_now s.link_due s.config_gen s.generation s.sources s.addresses
        s.sizes
      s.link ip.host ip.reasm ip.deferred_at ip.retry ip.failed_v6 s.turn s.lookups upper s.last_now places steps =
        ok (host, reasm, upper')) :
    Drained above s (places.val - steps.val) (ip, upper) ({ ip with host, reasm }, upper') := by
  generalize left : places.val - steps.val = n
  induction n generalizing ip upper steps with
  | zero =>
    rw [tx.Stack.drain_local_icmp_loop.eq_def, ite_eq_right (by change ¬ steps.val < _; omega)] at run
    cases Library.ok_inj run; exact .spent
  | succ n ih =>
    rw [tx.Stack.drain_local_icmp_loop.eq_def, ite_eq_left (by change steps.val < _; omega)] at run
    obtain ⟨place, first, run⟩ := Library.bind_ok_inv run
    split at run
    · subst ‹place = _›; cases Library.ok_inj run; exact .none first
    rename_i owed
    obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨room, asked, run⟩ := Library.bind_ok_inv run
    cases room with
    | none => cases Library.ok_inj run; exact .full first owed read asked
    | some start =>
      obtain ⟨⟨_, _⟩, lends, run⟩ := Library.bind_ok_inv run
      obtain ⟨stop, reach, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, opened, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, leaves, run⟩ := Library.bind_ok_inv run
      have length := StackGlue.Poll.slice_range_length opened reach
      obtain ⟨written, reads, stands⟩ := scratch_written asked lends opened (IpLayerTop.emit_icmp_at_length leaves)
      simp only [uncurry_apply_pair] at run
      rw [reads, bind_ok, stands, bind_ok] at run
      obtain ⟨⟨_, _⟩, delivered, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, added, run⟩ := Library.bind_ok_inv run
      have more := UScalar.add_equiv steps 1#usize
      rw [added] at more
      have one : (1#usize : Usize).val = 1 := rfl
      have := more.2.1
      exact .takes first owed read length leaves written delivered
        (ih (ip := { ip with host := _, reasm := _ }) run (by omega))

/-- The messages IP owes the host itself are taken in, one after another. -/
theorem drain_local_icmp_run (run : tx.Stack.drain_local_icmp lm.mem im.mem above s upper = ok (s', upper')) :
    s' = { s with ip := s'.ip } ∧ Drained above s s.ip.host.icmp.count.val (s.ip, upper) (s'.ip, upper') := by
  obtain ⟨⟨_, _, _⟩, loop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact ⟨rfl, drain_local_icmp_loop_run loop⟩

/-- The packet that stands in the scratch space is taken in, and then the messages IP owes the host itself for it. -/
theorem deliver_local_scratch_run {place total stop : Usize} {packet : Slice U8} (reach : place + total = ok stop)
    (stands : Stands s place stop packet) (run : tx.Stack.deliver_local_scratch lm.mem im.mem above s upper place total = ok
        (s', upper')) :
    s' = { s with ip := s'.ip } ∧ ∃ host heard,
      tx.deliver_local_packet above im.mem s.ip.host upper s.last_now packet = ok (host, heard) ∧
      Drained above s host.icmp.count.val ({ s.ip with host := host }, heard) (s'.ip, upper') := by
  unfold tx.Stack.deliver_local_scratch at run
  obtain ⟨_, reads, stands⟩ := stands
  rw [reads, bind_ok, reach, bind_ok, stands, bind_ok] at run
  obtain ⟨⟨_, _⟩, deliver, run⟩ := Library.bind_ok_inv run
  obtain ⟨same, rest⟩ := drain_local_icmp_run run
  exact ⟨same, _, _, deliver, rest.beside⟩

/-- What IP owes the host itself at a poll: nothing, or its clock moves, the reassemblies whose time is over end, and the
messages for the host are taken in. -/
inductive SettlesInside (above : Upper U) (s : stackOn! lm im) (upper : U) : stackOn! lm im → U → Prop
  | none (idle : tx.Stack.inside_due lm.mem im.mem s = ok false) : SettlesInside above s upper s upper
  | settles {host ended ip upper'} (clock : fictionet_layer_ip.Host.set_now (ipMem im) s.ip.host s.last_now = ok host)
      (ends : fictionet_layer_ip.Ip.expire (ipMem im) { s.ip with host := host } s.last_now = ok ended)
      (inside : Drained above s ended.host.icmp.count.val (ended, upper) (ip, upper')) :
      SettlesInside above s upper { s with ip := ip } upper'

theorem SettlesInside.of_run (run : tx.Stack.settle_inside lm.mem im.mem above s upper = ok (s', upper')) :
    SettlesInside above s upper s' upper' := by
  unfold tx.Stack.settle_inside at run
  obtain ⟨_, clock, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, ends, run⟩ := Library.bind_ok_inv run
  obtain ⟨same, rest⟩ := drain_local_icmp_run run
  rw [same]
  exact .settles clock ends rest.beside

/-- What a phase of egress starts with: when IP owes the host something, or a reassembly is over, that is settled. -/
abbrev settleDue (above : Upper U) (s : stackOn! lm im) (upper : U) : Result (stackOn! lm im × U) := do
  let due ← tx.Stack.inside_due lm.mem im.mem s
  if due then tx.Stack.settle_inside lm.mem im.mem above s upper else ok (s, upper)

theorem SettlesInside.of_due (run : settleDue above s upper = ok (s', upper')) : SettlesInside above s upper s' upper' := by
  obtain ⟨due, asked, run⟩ := Library.bind_ok_inv run
  cases due with
  | false => cases Library.ok_inj run; exact .none asked
  | true => exact .of_run run

/-- It changes only IP and what is above. -/
theorem SettlesInside.beside (settles : SettlesInside above s upper s' upper') : s' = { s with ip := s'.ip } := by
  cases settles <;> rfl

/-- As a run of calls: the clock moves, the reassemblies end, and what follows is inside. -/
@[elab_as_elim]
theorem SettlesInside.keeps {Kept : StackIp im × U → Prop} (settles : SettlesInside above s upper s' upper')
    (each : ∀ {a b}, InsideCall above s.last_now a b → Kept a → Kept b)
    (ends : ∀ {ip ended upper}, fictionet_layer_ip.Ip.expire (ipMem im) ip s.last_now = ok ended → Kept (ip, upper) → Kept
        (ended, upper))
    (holds : Kept (s.ip, upper)) : Kept (s'.ip, upper') := by
  cases settles with
  | none => exact holds
  | settles clock over inside => exact inside.run.keeps Kept each (ends over (each (.host (.ticks clock)) holds))

/-- The same for a fact of IP alone. -/
theorem SettlesInside.keeps_ip {Kept : StackIp im → Prop} (settles : SettlesInside above s upper s' upper')
    (host : ∀ {ip host memory}, IpLayerTop.LocalCall (ipMem im) s.last_now ip.host host → Kept ip →
      Kept { ip with host := host, reasm := { ip.reasm with memory := memory } })
    (ends : ∀ {ip ended}, fictionet_layer_ip.Ip.expire (ipMem im) ip s.last_now = ok ended → Kept ip → Kept ended)
    (holds : Kept s.ip) : Kept s'.ip :=
  settles.keeps (Kept := fun c => Kept c.1) (fun call held => by
    cases call with
    | host call => exact host call held
    | _ => exact held) ends holds

section Link

variable {t : stackOn! lm im}

/-- Which message owed is the first for the host itself depends on IP and on what the link carries. -/
theorem first_owed_inside_link (ip : t.ip = s.ip) (medium : t.link.medium = s.link.medium) (i : Usize) :
    tx.Stack.first_owed_inside_loop lm.mem im.mem t i = tx.Stack.first_owed_inside_loop lm.mem im.mem s i := by
  have owed (i : Usize) : tx.Stack.owed_inside lm.mem im.mem t i = tx.Stack.owed_inside lm.mem im.mem s i := by
    unfold tx.Stack.owed_inside; simp only [ip, turns_back_reads ip medium]
  generalize left : s.ip.host.icmp.len.val - i.val = n
  induction n using Nat.strongRecOn generalizing i with | ind n ih =>
  rw [tx.Stack.first_owed_inside_loop.eq_def, tx.Stack.first_owed_inside_loop.eq_def (self := s), ip]
  split
  · rename_i inside
    rw [owed]
    refine Library.bind_congr_of_ok fun yes _ => ?_
    split
    · rfl
    · refine Library.bind_congr_of_ok fun next added => ih _ ?_ _ rfl
      have more := UScalar.add_equiv i 1#usize
      rw [added] at more
      have := more.2.1
      scalar_tac
  · rfl

variable (change : type_of% s.link → type_of% s.link) (gen : U64)

private theorem drain_local_icmp_loop_link (medium : (change s.link).medium = s.link.medium) (ip : StackIp im) (upper : U)
    (places steps : Usize) :
    tx.Stack.drain_local_icmp_loop lm.mem im.mem above s.last_now s.link_due gen s.generation s.sources s.addresses s.sizes
        (change s.link) ip.host ip.reasm ip.deferred_at ip.retry ip.failed_v6 s.turn s.lookups upper s.last_now places steps =
      tx.Stack.drain_local_icmp_loop lm.mem im.mem above s.last_now s.link_due s.config_gen s.generation s.sources s.addresses
          s.sizes
        s.link ip.host ip.reasm ip.deferred_at ip.retry ip.failed_v6 s.turn s.lookups upper s.last_now places steps := by
  generalize left : places.val - steps.val = n
  induction n using Nat.strongRecOn generalizing ip upper steps with | ind n ih =>
  rw [tx.Stack.drain_local_icmp_loop.eq_def, tx.Stack.drain_local_icmp_loop.eq_def (l := s.link)]
  split
  · simp only [tx.Stack.first_owed_inside]
    rw [first_owed_inside_link (s := { s with ip }) (t := { s with ip, link := change s.link, config_gen := gen }) rfl medium]
    refine Library.bind_congr_of_ok fun _ _ => ?_
    split
    · rfl
    refine Library.bind_congr_of_ok fun _ _ => Library.bind_congr_of_ok fun room _ => ?_
    cases room with
    | none => rfl
    | some =>
      iterate 7 refine Library.bind_congr_of_ok fun _ _ => ?_
      refine Library.bind_congr_of_ok fun next added =>
        ih _ ?_ { ip with host := _, reasm := { ip.reasm with memory := _ } } _ _ rfl
      have more := UScalar.add_equiv steps 1#usize
      rw [added] at more
      have := more.2.1
      scalar_tac
  · rfl

/-- The messages for the host itself are taken in with the link read for its medium only: a change of the link that
leaves it that, and another generation, go through the call. -/
theorem drain_local_icmp_link (medium : (change s.link).medium = s.link.medium) (upper : U) :
    tx.Stack.drain_local_icmp lm.mem im.mem above { s with link := change s.link, config_gen := gen } upper =
      (tx.Stack.drain_local_icmp lm.mem im.mem above s upper >>= fun r =>
        ok ({ r.1 with link := change r.1.link, config_gen := gen }, r.2)) := by
  unfold tx.Stack.drain_local_icmp
  simp only [drain_local_icmp_loop_link change gen medium, bind_tc_eq, Std.bind_assoc]
  exact Library.bind_congr_of_ok fun ⟨_, _, _⟩ _ => by simp only [uncurry_apply_pair, bind_ok]

theorem deliver_local_scratch_link (medium : (change s.link).medium = s.link.medium) (upper : U) (place total : Usize) :
    tx.Stack.deliver_local_scratch lm.mem im.mem above { s with link := change s.link, config_gen := gen } upper place total =
      (tx.Stack.deliver_local_scratch lm.mem im.mem above s upper place total >>= fun r =>
        ok ({ r.1 with link := change r.1.link, config_gen := gen }, r.2)) := by
  unfold tx.Stack.deliver_local_scratch
  simp only [bind_tc_eq, Std.bind_assoc]
  refine Library.bind_congr_of_ok fun _ _ => Library.bind_congr_of_ok fun _ _ => Library.bind_congr_of_ok fun _ _ =>
    Library.bind_congr_of_ok fun ⟨host, _⟩ _ => ?_
  exact drain_local_icmp_link (s := { s with ip := { s.ip with host } }) change gen medium _

end Link

end StackEffect.Tx
