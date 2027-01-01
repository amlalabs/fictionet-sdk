import DnsEncWrite
import FictionetProtoDnsCounted.dns_message_check_record
import ProtoDnsWork.Rdata
import ProtoDnsWork.Taken

/-! # The work to check one record before it is written

The record's name and data are written in full, so the chain table stays as it is and the octets of the two pay for reading them. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

/-- Each option has at least four octets. -/
theorem dns_message.check_options_loop.work (bytes : Slice U8) (stop at' : Usize) :
    Bounded (dns_message.check_options_loop bytes stop at') (2 * (stop.val - at'.val)) := by
  generalize left : stop.val - at'.val = n
  induction n using Nat.strongRecOn generalizing at' with
  | ind n ih =>
  have moves : ∀ {length data next : Usize}, Std.lift (core.num.Usize.saturating_add at' 4#usize) = ok data →
      Std.lift (core.num.Usize.saturating_add data length) = ok next → at' < stop → at'.val < next.val ∧ at'.val < stop.val := by
    intro _ _ _ data next _
    have := saturating_add_ok data
    have := saturating_add_ok next
    scalar_tac
  rw [dns_message.check_options_loop]
  bound_walk
  all_goals
    clear ih
    grind [dns_message.check_option_code.cost]

theorem dns_message.sender_record.work (record : dns_message.Record) («section» : dns_message.Section) (seen : dns_message.Seen) (bytes : Slice U8) :
    Bounded (dns_message.sender_record record «section» seen bytes) (2 * (record.data.end.val - record.data.start.val) + 3) := by
  have options := dns_message.check_options_loop.work bytes record.data.end record.data.start
  unfold dns_message.sender_record dns_message.check_options
  bound_walk
  all_goals grind [dns_message.check_type.cost, dns_message.sig0.cost]

theorem dns_message.check_record.gives {record : dns_message.Record} {bytes : Slice U8} {entry : Dns.AdditionalRecord}
    (means : DnsEncAccept.AMean bytes record entry) (most : bytes.length + 65600 ≤ Usize.max)
    («section» : dns_message.Section) (seen : dns_message.Seen) (chains : dns_message.Chains) :
    Gives (dns_message.check_record record «section» seen bytes chains) fun answer c => answer.2.2 = chains ∧
      c + 1 ≤ 16 * (Dns.Encode.additional entry).length := by
  obtain ⟨inside, ⟨name', _, read⟩, _, _, data⟩ := DnsEncAccept.amean_flat means most
  obtain ⟨size, sized, expanded⟩ := DnsEncName.expand_field_flat record.name bytes chains read inside
  obtain ⟨_, long⟩ := DnsEncAccept.flat_length read inside
  have paid : (Dns.Encode.additional entry).length = size.val + 10 + (record.data.end.val - record.data.start.val) := by
    simp only [DnsEncAccept.amean_encode means, List.length_append, Dns.beBytes]
    rw [DnsEncAccept.slice_length _ _ _ (by rw [DnsEncAccept.spec_length]; omega),
      DnsEncAccept.slice_length _ _ _ (by rw [DnsEncAccept.spec_length]; omega)]
    simp [sized, long]
  have owner := (dns_message.expand_field.gives record.name bytes chains).known (fun _ => dns_message.expand_field.erase ..) expanded
  obtain ⟨walk, checked, -, long, -⟩ := data chains
  have check := (dns_message.rdata_check.gives record bytes chains).known (fun _ => dns_message.rdata_check.erase ..) checked
  have sender := dns_message.sender_record.work record «section»
  unfold dns_message.check_record
  refine .after .tick fun _ _ _ => .bind owner ?_
  rintro _ c ⟨rfl, pays⟩
  gives_walk
  all_goals grind [dns_message.Walk.run.cost]

end fictionet_proto_dns.Counted
