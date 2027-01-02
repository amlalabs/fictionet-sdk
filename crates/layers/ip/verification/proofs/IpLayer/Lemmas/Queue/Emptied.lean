import FictionetLayerIp.Groups.Host_revalidate_owed_loop
import FictionetLayerIp.Groups.icmp_Icmp_drop_to_loop

/-! # A queue that owes nothing stays empty

The calls that let some of the messages owed go (`Icmp::drop_to`, `Host::revalidate_owed`) leave a queue without any as it was, and
its octets begin at zero again. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerQueue

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem drop_to_empty {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (empty : q.len = 0#usize)
    (hop : fictionet_core.addresses.Address) : icmp.Icmp.drop_to mem q hop = ok { q with tail := 0#usize } := by
  unfold icmp.Icmp.drop_to icmp.Icmp.head icmp.Icmp.keep
  simp only [empty, ↓reduceIte, bind_ok]
  rw [icmp.Icmp.drop_to_loop.eq_def]
  simp [empty]

theorem revalidate_empty {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (empty : host.icmp.len = 0#usize) (now : U64)
    (family : reasm.Version) :
    Host.revalidate_owed mem host now family = ok { host with icmp := { host.icmp with tail := 0#usize } } := by
  unfold Host.revalidate_owed icmp.Icmp.head icmp.Icmp.keep
  simp only [empty, ↓reduceIte, bind_ok, lift]
  rw [Host.revalidate_owed_loop.eq_def]
  simp [empty]

end IpLayerQueue
