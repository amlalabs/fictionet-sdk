import FictionetProtoDnsCounted.dns_message_rdata_walk
import FictionetProtoDnsCounted.dns_message_rdata_check
import ProtoDnsWork.Expand
import ProtoDnsWork.Taken

/-! # The work to walk over a record's data -/

open Aeneas Aeneas.Std Result Counted fictionet_proto_dns

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

/-- A step over plain octets takes one at least, and adds them to the size. -/
theorem dns_message.Walk.run.gives (self : dns_message.Walk) (bytes : Slice U8) (stop : Usize) :
    Gives (dns_message.Walk.run self bytes stop) fun answer c => c ≤ dns_message.Walk.run.cost ∧ (answer.1 = .Ok () →
      self.at.val < answer.2.at.val ∧ answer.2.at.val ≤ stop.val ∧
        answer.2.size.val = min Usize.max (self.size.val + (answer.2.at.val - self.at.val))) := by
  refine .both (dns_message.Walk.run.bounded ..) ?_
  unfold dns_message.Walk.run
  gives_walk
  · simp
  · simp
  · rintro -
    have := min_ok ‹_›
    have := saturating_add_ok ‹_›
    bound_sat
    scalar_tac
  · simp

theorem dns_message.Walk.octets_loop.failed (self : dns_message.Walk) (bytes : Slice U8) (stop : Usize) (error : dns_message.Error) :
    Gives (dns_message.Walk.octets_loop self bytes stop (some error)) fun answer _ => answer.2.2.2.2.2 = some error := by
  rw [dns_message.Walk.octets_loop]
  gives_walk

/-- Plain octets pay for their own steps, and are added to the size. -/
theorem dns_message.Walk.octets_loop.gives (self : dns_message.Walk) (bytes : Slice U8) (stop : Usize) :
    Gives (dns_message.Walk.octets_loop self bytes stop none) fun (_, _, size, _, after, failed) c => failed = none →
      self.at.val ≤ after.val ∧ size.val = min Usize.max (self.size.val + (after.val - self.at.val)) ∧
        c ≤ (dns_message.Walk.run.cost + 2) * (after.val - self.at.val) + 2 := by
  generalize left : stop.val - self.at.val = n
  induction n using Nat.strongRecOn generalizing self with
  | ind n ih =>
  have failed := dns_message.Walk.octets_loop.failed (bytes := bytes) (stop := stop)
  have run := dns_message.Walk.run.gives self bytes stop
  rw [dns_message.Walk.octets_loop]
  gives_walk
  case h_1 =>
    have moved := ‹_ ∧ (_ → _)›.2 rfl
    dsimp only at moved
    refine (ih _ (by omega) _ rfl).mono ?_
    rintro ⟨_, _, _, _, _, _⟩ c rest good
    have := rest good
    simp only [dns_message.Walk.run.cost, dns_message.DataRule.at_name.cost] at *
    omega
  case h_2 => simp_all
  all_goals
    simp only [dns_message.DataRule.at_name.cost] at *
    scalar_tac

theorem dns_message.Walk.octets.gives (self : dns_message.Walk) (bytes : Slice U8) (stop : Usize) :
    Gives (dns_message.Walk.octets self bytes stop) fun answer c => answer.1 = .Ok () → answer.2.size.val < Usize.max →
      self.at.val ≤ answer.2.at.val ∧ self.size.val ≤ answer.2.size.val ∧
        c ≤ (dns_message.Walk.run.cost + 2) * (answer.2.size.val - self.size.val) + 3 := by
  have loop := dns_message.Walk.octets_loop.gives self bytes stop
  unfold dns_message.Walk.octets
  gives_walk
  · rintro - less
    have := ‹_ = none → _› rfl
    simp only [dns_message.Walk.run.cost] at *
    omega
  · simp

theorem dns_message.Walk.take_name.gives (self : dns_message.Walk) (size after : Usize) :
    Gives (dns_message.Walk.take_name self size after) fun walk c =>
      c ≤ dns_message.Walk.take_name.cost ∧ walk.at = after ∧ walk.size.val = min Usize.max (self.size.val + size.val) := by
  refine .both (dns_message.Walk.take_name.bounded ..) ?_
  unfold dns_message.Walk.take_name
  gives_walk
  all_goals exact ⟨trivial, saturating_add_ok ‹_›⟩

theorem dns_message.Walk.new.gives (record : dns_message.Record) (bytes : Slice U8) :
    Gives (dns_message.Walk.new record bytes) fun answer c => c ≤ dns_message.Walk.new.cost ∧ ∀ walk, answer = .Ok walk →
      walk.at = record.data.start ∧ walk.size.val = 0 := by
  refine .both (dns_message.Walk.new.bounded ..) ?_
  unfold dns_message.Walk.new
  gives_walk
  all_goals simp

/-- The size of the data, plain octets and names alike, pays for the steps. -/
theorem dns_message.rdata_walk.gives (record : dns_message.Record) (bytes : Slice U8) (chains : dns_message.Chains) :
    Gives (dns_message.rdata_walk record bytes chains) fun answer c => ∀ walk, answer = .Ok walk → walk.size.val < Usize.max →
      c ≤ (dns_message.Walk.run.cost + 2) * walk.size.val + 100 := by
  have octets := dns_message.Walk.octets.gives
  have names := dns_message.name_size.gives
  have taken := dns_message.Walk.take_name.gives
  have new := dns_message.Walk.new.gives
  unfold dns_message.rdata_walk
  gives_walk
  all_goals
    clear octets names taken new
    grind [dns_message.Walk.run.cost, dns_message.Walk.new.cost, dns_message.Walk.done.cost, dns_message.Walk.take_name.cost,
      dns_message.DataRule.at_name.cost]

/-- The same for the check, when no name in the data asks more of the chain table. -/
theorem dns_message.rdata_check.gives (record : dns_message.Record) (bytes : Slice U8) (chains : dns_message.Chains) :
    Gives (dns_message.rdata_check record bytes chains) fun answer c => ∀ walk, answer = (.Ok walk, chains) → walk.size.val < Usize.max →
      c ≤ (dns_message.Walk.run.cost + 2) * walk.size.val + 2 * (record.data.end.val - record.data.start.val) + 120 := by
  have octets := dns_message.Walk.octets.gives
  have names := dns_message.expand.gives
  have taken := dns_message.Walk.take_name.gives
  have new := dns_message.Walk.new.gives
  unfold dns_message.rdata_check
  gives_walk
  all_goals
    clear octets names taken new
    grind [dns_message.Walk.run.cost, dns_message.Walk.new.cost, dns_message.Walk.done.cost, dns_message.Walk.take_name.cost,
      dns_message.DataRule.at_name.cost]

end fictionet_proto_dns.Counted
