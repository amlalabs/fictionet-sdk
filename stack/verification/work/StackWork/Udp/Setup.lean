import UdpWork.New
import UdpWork.CheckSources
import UdpWork.Revoke
import FictionetLayerUdpCounted.Udp_end_bootstrap
import StackWork.Udp.Bounds
import StackWork.Udp.Addresses

/-! # The work of UDP's setting-up calls: `new`, `check_sources` and the
bootstrap calls

Each call's counted run takes at most its bound: `n` rows, `A` the longest
of the host's address lists, `E` the longest send queue of the state's rows. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_udp UdpLayerSim

set_option autoImplicit false

namespace StackWork.Udp

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem udp_new_work (config : memory.Config) (host : memory.HostConfig)
    (arenas : memory.Arenas X M P R AD) {n : Usize} {A : Nat}
    (hc : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok n)
    (hA4 : ∀ s, mem.AddressListInst.ipv4 arenas.addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, mem.AddressListInst.ipv6 arenas.addresses = ok s → (Slice.len s).val ≤ A) :
    Bounded (fictionet_layer_udp.Counted.Udp.new mem config host arenas) (newBound n.val A) := by
  refine (fictionet_layer_udp.Counted.Udp.new.work mem config host arenas hc hA4 hA6).mono ?_
  unfold newBound
  bound_le

theorem udp_check_sources_work (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) {E : Nat}
    (hE : ∀ j sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
      sk.tx.len.val ≤ E) :
    Bounded (fictionet_layer_udp.Counted.Udp.check_sources mem s)
      (checkSourcesBound n.val (addrLen c) E) := by
  refine (fictionet_layer_udp.Counted.Udp.check_sources.work mem s hRows hs.count
    (addr4_le mem hs) (addr6_le mem hs) hE).mono ?_
  unfold checkSourcesBound
  bound_le

theorem udp_permit_bootstrap_work (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n) (at_ : Usize) {E : Nat}
    (hE : ∀ j sk, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sk) →
      sk.tx.len.val ≤ E) :
    Bounded (fictionet_layer_udp.Counted.Udp.permit_bootstrap mem s at_)
      (permitBootstrapBound n.val E) := by
  refine (fictionet_layer_udp.Counted.Udp.permit_bootstrap.work mem s at_ hRows hs.count hE).mono ?_
  unfold permitBootstrapBound
  bound_le

theorem udp_end_bootstrap_work (s : Udp X M P R AD) (at_ : Usize) :
    Bounded (fictionet_layer_udp.Counted.Udp.end_bootstrap mem s at_) endBootstrapBound :=
  (fictionet_layer_udp.Counted.Udp.end_bootstrap.bounded mem s at_).mono
    (by unfold endBootstrapBound; bound_le)

end StackWork.Udp
