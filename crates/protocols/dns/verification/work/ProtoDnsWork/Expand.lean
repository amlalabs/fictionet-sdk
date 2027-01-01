import FictionetProtoDnsCounted.dns_message_expand
import FictionetProtoDnsCounted.dns_message_expand_field
import ProtoDnsWork.FieldEnd
import ProtoDnsWork.NameSize

/-! # The work to check a name

A name that holds on to the chain table as it was is measured once. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

/-- The table stays as it is, or holds more. -/
theorem dns_message.Chains.extend.gives (chains : dns_message.Chains) (bytes : Slice U8) (stop : Usize) :
    Gives (dns_message.Chains.extend chains bytes stop) fun answer _ => answer = chains ∨ chains.stop.val < answer.stop.val := by
  have any (a at' b s n) : Gives (dns_message.Chains.extend_loop a at' b s n) fun _ _ => True := .of fun _ _ _ => trivial
  unfold dns_message.Chains.extend
  gives_walk
  all_goals first | exact .inr (by scalar_tac) | simp

theorem dns_message.sized.gives (bytes : Slice U8) (chains : dns_message.Chains) (start limit target : Usize) :
    Gives (dns_message.sized bytes chains start limit target) fun answer c => ∀ size after, answer.1 = .Ok (size, after) →
      start.val ≤ after.val ∧ (answer.2 = chains ∧ c ≤ 8 * size.val + 5 ∨ chains.stop.val < answer.2.stop.val) := by
  have names := fun chains => (Gives.plain (dns_message.name_size.erase bytes chains start limit)).and
    (dns_message.name_size.gives bytes chains start limit)
  have extend := dns_message.Chains.extend.gives
  unfold dns_message.sized dns_message.extended
  gives_walk
  all_goals
    clear names extend
    grind

theorem dns_message.expand.gives (bytes : Slice U8) (chains : dns_message.Chains) (start limit : Usize) :
    Gives (dns_message.expand bytes chains start limit) fun answer c => ∀ size after, answer.1 = .Ok (size, after) →
      start.val ≤ after.val ∧
        (answer.2 = chains ∧ c ≤ 8 * size.val + (limit.val - start.val) + 9 ∨ chains.stop.val < answer.2.stop.val) := by
  have sized := dns_message.sized.gives bytes chains start limit
  have field := dns_message.field_end.work bytes start limit
  unfold dns_message.expand
  gives_walk
  all_goals
    clear sized field
    grind

theorem dns_message.expand_field.gives (name' : dns_message.Name) (bytes : Slice U8) (chains : dns_message.Chains) :
    Gives (dns_message.expand_field name' bytes chains) fun answer c => ∀ size, answer = (.Ok size, chains) →
      c ≤ 8 * size.val + (name'.wire.end.val - name'.wire.start.val) + 20 := by
  have sized := dns_message.sized.gives bytes chains name'.wire.start name'.wire.end
  have field := dns_message.field_end.work bytes name'.wire.start name'.wire.end
  unfold dns_message.expand_field dns_message.name_field
  gives_walk
  all_goals
    clear sized field
    grind [fictionet_codec.Counted.parse.Span.of.cost]

end fictionet_proto_dns.Counted
