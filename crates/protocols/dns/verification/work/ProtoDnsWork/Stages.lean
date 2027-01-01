import FictionetProtoDnsCounted.dns_message_ReadMessage_run_stage
import ProtoDnsWork.Names
import ProtoDnsWork.Octet

/-! # The octets that one stage of the reader takes at once -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

variable (reader : dns_message.ReadMessage) (bytes : Slice U8)

theorem dns_message.ReadMessage.run_name.takes : Takes 136 5 0 bytes.len.val (dns_message.ReadMessage.run_name reader bytes) := by
  have scanned scan offset lengths labels := dns_message.NameScan.run.takes scan bytes offset lengths labels
  unfold dns_message.ReadMessage.run_name
  takes_walk
  all_goals bound_prep
  all_goals scalar_tac

theorem dns_message.ReadMessage.run_fixed.takes : Takes 136 25 0 bytes.len.val (dns_message.ReadMessage.run_fixed reader bytes) := by
  unfold dns_message.ReadMessage.run_fixed
  takes_walk
  all_goals try have := get_to_ok (by assumption)
  all_goals bound_prep
  all_goals scalar_tac

theorem dns_message.ReadMessage.run_data.takes : Takes 136 165 0 bytes.len.val (dns_message.ReadMessage.run_data reader bytes) := by
  have named rule part offset lengths labels := dns_message.DataRule.run_name.takes rule part offset lengths labels
  unfold dns_message.ReadMessage.run_data
  takes_walk
  all_goals try have := get_to_ok (by assumption)
  all_goals bound_prep
  all_goals scalar_tac

theorem dns_message.ReadMessage.run_stage.takes : Takes 136 325 0 bytes.len.val (dns_message.ReadMessage.run_stage reader bytes) := by
  have named := dns_message.ReadMessage.run_name.takes reader bytes
  have fixed := dns_message.ReadMessage.run_fixed.takes reader bytes
  have data := dns_message.ReadMessage.run_data.takes reader bytes
  unfold dns_message.ReadMessage.run_stage
  takes_walk
  all_goals try have := get_ok (by assumption)
  all_goals bound_prep
  all_goals scalar_tac

end fictionet_proto_dns.Counted
