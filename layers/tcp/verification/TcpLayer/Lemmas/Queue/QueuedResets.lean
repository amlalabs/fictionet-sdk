import TcpLayer.Inv.TopInv.TcpTopRel

/-! # The owed queue holds resets

Under the relation every queued item matches an owed reply
(`HostOwedMatch`), and an item that matches a reply carries no MSS option
(`OwedItemMatches.syn_mss_eq`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- Every queued item is a reset: `syn_mss = 0`. -/
theorem HostQueueInv.syn_mss_at {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (hq : HostQueueInv mem laws s l) {k : Nat} (hk : k < s.owed_len.val) {i : Nat}
    (hi : i = (s.owed_start.val + k) % ((owedLaw laws).view s.owed).length)
    (hlt : i < ((owedLaw laws).view s.owed).length) :
    (((owedLaw laws).view s.owed).val[i]'hlt).syn_mss = 0#u16 := by
  obtain ⟨ost, -, -, host_rep, -⟩ := hq.owed_match
  obtain ⟨item, entry, hitem, -, hmatch⟩ := host_rep k hk
  rw [← hi, List.getElem?_eq_getElem hlt] at hitem
  obtain rfl := Option.some.inj hitem
  exact hmatch.syn_mss_eq

/-- The first queued item is a reset: `syn_mss = 0`. -/
theorem HostQueueInv.head_syn_mss {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (hq : HostQueueInv mem laws s l) (hpos : 0 < s.owed_len.val)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length) :
    (((owedLaw laws).view s.owed).val[s.owed_start.val]'hstart).syn_mss = 0#u16 :=
  hq.syn_mss_at hpos (by rw [Nat.add_zero, Nat.mod_eq_of_lt hstart]) hstart

end TcpLayerTopInv
