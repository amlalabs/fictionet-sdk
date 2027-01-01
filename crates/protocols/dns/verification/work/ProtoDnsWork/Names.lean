import FictionetProtoDnsCounted.dns_message_DataRule_run_name
import ProtoDnsWork.NameOctet

/-! # The octets of a name, many at once -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_proto_dns.Counted

theorem dns_message.NameScan.run_loop.takes (bytes : Slice U8) (offset taken : Usize) (fits : taken.val ≤ bytes.len.val) (scan : dns_message.NameScan)
    (lengths : Array U8 16384#usize) (labels : Array (U16 × U8) 128#usize) :
    Takes 136 1 taken.val bytes.len.val (dns_message.NameScan.run_loop scan bytes offset lengths labels taken) := by
  generalize left : bytes.len.val - taken.val = n
  induction n using Nat.strongRecOn generalizing scan taken lengths labels with
  | ind n ih =>
  have rest (next : Usize) (more : taken.val < next.val) (fits : next.val ≤ bytes.len.val) scan lengths labels :
      Takes 136 1 (taken.val + 1) bytes.len.val (dns_message.NameScan.run_loop scan bytes offset lengths labels next) := by
    exact (ih _ (by omega) next fits scan lengths labels rfl).mono more le_rfl
  clear ih
  have wide {count} (run : Std.lift (core.convert.num.FromUsizeU8.from scan.left) = ok count) : count.val = scan.left.val := by
    simp only [Std.lift, ok.injEq] at run
    simp [← run]
  rw [dns_message.NameScan.run_loop]
  takes_walk
  all_goals try refine (rest _ ?_ ?_ _ _ _).mono le_rfl ?_
  all_goals try have := min_ok (by assumption)
  all_goals try have := wide (by assumption)
  all_goals bound_prep
  all_goals scalar_tac

theorem dns_message.NameScan.run.takes (scan : dns_message.NameScan) (bytes : Slice U8) (offset : Usize)
    (lengths : Array U8 16384#usize) (labels : Array (U16 × U8) 128#usize) :
    Takes 136 2 0 bytes.len.val (dns_message.NameScan.run scan bytes offset lengths labels) := by
  have loop := dns_message.NameScan.run_loop.takes bytes offset 0#usize (Nat.zero_le _) scan lengths labels
  rw [dns_message.NameScan.run]
  takes_walk
  all_goals scalar_tac

theorem dns_message.DataRule.run_name.takes (rule : dns_message.DataRule) (bytes : Slice U8) (offset : Usize)
    (lengths : Array U8 16384#usize) (labels : Array (U16 × U8) 128#usize) :
    Takes 136 5 0 bytes.len.val (dns_message.DataRule.run_name rule bytes offset lengths labels) := by
  have scanned scan := dns_message.NameScan.run.takes scan bytes offset lengths labels
  unfold dns_message.DataRule.run_name
  takes_walk
  all_goals bound_prep
  all_goals scalar_tac

end fictionet_proto_dns.Counted
