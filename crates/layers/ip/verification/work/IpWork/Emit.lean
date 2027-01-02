import FictionetLayerIpCounted.Ip_Insts_Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal_emit
import FictionetLayerIpCounted.icmp_Icmp_pop_into
import IpWork.FixedWrites
import IpWork.Loops.GroupReports
import IpWork.ReadV4
import IpWork.ReadV6Helpers
import IpWork.HostKept
import IpWork.WriteReport

/-! # Work of copying from the queue to a caller buffer -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

/-- A fragment is written with its headers, which are read in the message `whole`, and its share of the data. -/
theorem icmp.write_fragment.work (m : icmp.Message) (whole out : Slice U8) :
    Bounded (icmp.write_fragment m whole out) (2500 + 20 * whole.length + out.length) := by
  unfold icmp.write_fragment
  bound_done

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The first message is no longer than an IP datagram. -/
theorem icmp.Icmp.first_bytes_length (waits : icmp.Icmp.Waits mem self) {out : Slice U8} {cost : Nat}
    (run : (icmp.Icmp.first_bytes mem self).run = ok (out, cost)) : out.length ≤ icmp.Icmp.messageMax := by
  unfold icmp.Icmp.first_bytes at run
  run_walk run
  exact icmp.Icmp.message_bytes_length waits run

theorem icmp.Icmp.pop_into.work (waits : icmp.Icmp.Waits mem self) (out : Slice U8) :
    Bounded (icmp.Icmp.pop_into mem self out) (2600 + 20 * icmp.Icmp.messageMax + out.length) := by
  have first := fun out cost => icmp.Icmp.first_bytes_length (out := out) (cost := cost) waits
  unfold icmp.Icmp.pop_into
  bound_done_split

theorem Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit.work
    (self : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (out : Slice U8)
    (waits : icmp.Icmp.Waits mem self.host.icmp) :
    Bounded (Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit mem self now out)
      (12000 + 20 * icmp.Icmp.messageMax + out.length + 2 * self.host.v6_len.val) := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.emit
  bound_walk_split
  bound_prep
  all_goals first
    | exact (Host.tick_clocked (by assumption)).queue.waits waits
    | have ticked := Host.tick_clocked (by assumption)
      simp only [ticked.v6]
      scalar_tac
    | scalar_tac

end fictionet_layer_ip.Counted
