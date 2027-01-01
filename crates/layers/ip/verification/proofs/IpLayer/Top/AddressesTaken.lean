import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Top.Configure6.Assignable

/-! # `Ip::addrs_valid` answers `rfc/ip`'s rule for the addresses of an interface

`addrs_valid_taken`: it answers yes exactly for lists that are `AddressesTaken` by the host `rfc/ip`
reads from them. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The addresses `addrs4` and `addrs6` this stack takes together, `host` being the host that has
them.

`interface4` and `unicast6` are `rfc/ip`'s rules. The prefix bounds say what a prefix length is.
`limited4` is this stack's own: it refuses an IPv4 subnet of a prefix below 31 whose directed
broadcast is 255.255.255.255 (192.0.2.1/2, say). No RFC asks for it. -/
structure AddressesTaken (host : HostConfig) (addrs4 : List Cidr4) (addrs6 : List Cidr6) : Prop where
  /-- The condition of `HostConfig.Valid.local4` on every IPv4 address of the host. -/
  interface4 : type_of% (HostConfig.Valid.local4 (cfg := host) _)
  /-- Each IPv6 address is one the host may use as its own. -/
  unicast6 : ∀ cidr ∈ addrs6, Assignable host true (natBytes 16 cidr.address.val)
  prefix4 : ∀ cidr ∈ addrs4, cidr.«prefix».val ≤ 32
  prefix6 : ∀ cidr ∈ addrs6, cidr.«prefix».val ≤ 128
  limited4 : host.broadcast4 [255, 255, 255, 255] = false

private theorem broadcast4_false {config : Config} {addrs4 : List Cidr4} {addrs6 : Addresses6}
    {groups4 : List U32} {groups6 : List U128} {address : Nat} (small : address < 2 ^ 32) :
    (hostOf config addrs4 addrs6 groups4 groups6).broadcast4 (natBytes 4 address) = false ↔
      ∀ net ∈ addrs4, net.«prefix».val < 31 → address ≠ (directed net).toNat := by
  rw [hostOf_broadcast4, List.any_eq_false]
  refine forall₂_congr fun net _ => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
  exact imp_congr_right fun _ =>
    not_congr ⟨natBytes4_inj _ _ small (directed net).isLt, congrArg (natBytes 4)⟩

private theorem addressesTaken_iff {config : Config} {addrs4 : List Cidr4} {addrs6 configured : List Cidr6}
    {groups4 : List U32} {groups6 : List U128} :
    AddressesTaken (hostOf config addrs4 ⟨addrs6, configured, []⟩ groups4 groups6) addrs4 addrs6 ↔
      (∀ cidr ∈ addrs4, Addr4Ok addrs4 cidr) ∧ ∀ cidr ∈ addrs6, Addr6Ok cidr := by
  have limited : natBytes 4 4294967295 = [255, 255, 255, 255] := by decide
  constructor
  · intro taken
    refine ⟨fun cidr inside => ?_, fun cidr inside =>
      addr6Ok_of_assignable (taken.prefix6 cidr inside) (taken.unicast6 cidr inside)⟩
    have small : cidr.address.val < 2 ^ 32 := cidr.address.hBounds
    have own : (hostOf config addrs4 ⟨addrs6, configured, []⟩ groups4 groups6).local4 (natBytes 4 cidr.address.val) = true := by
      rw [hostOf_local4, List.any_eq_true]
      exact ⟨cidr, inside, beq_self_eq_true _⟩
    obtain ⟨-, zero, loopback, below, broadcast, linkLocal⟩ := taken.interface4 _ own
    rw [byte0_natBytes4 _ small] at zero loopback below
    have none := taken.limited4
    rw [← limited, broadcast4_false (by norm_num)] at none
    exact ⟨taken.prefix4 cidr inside, zero, loopback, below,
      fun is => Bool.false_ne_true (linkLocal.symm.trans ((IpLayerV4.linkLocalBroadcast4_natBytes _).mpr is)),
      fun short => (none cidr inside short).symm, (broadcast4_false small).mp broadcast⟩
  · rintro ⟨four, six⟩
    refine ⟨fun address own => ?_, fun cidr inside => (assignable_of_held inside (six cidr inside)).2,
      fun cidr inside => (four cidr inside).prefix_le, fun cidr inside => (six cidr inside).1, ?_⟩
    · rw [hostOf_local4, List.any_eq_true] at own
      obtain ⟨cidr, inside, same⟩ := own
      obtain rfl := eq_of_beq same
      have small : cidr.address.val < 2 ^ 32 := cidr.address.hBounds
      have fits := four cidr inside
      rw [byte0_natBytes4 _ small]
      exact ⟨length_natBytes _ _, fits.net_ne_zero, fits.net_ne_loopback, fits.net_below_multicast,
        (broadcast4_false small).mpr fits.not_directed,
        Bool.eq_false_iff.mpr (mt (IpLayerV4.linkLocalBroadcast4_natBytes _).mp fits.not_link_local_broadcast)⟩
    · rw [← limited, broadcast4_false (by norm_num)]
      exact fun net inside short => ((four net inside).directed_ne_max short).symm

/-- `Ip::addrs_valid` answers yes exactly for addresses `AddressesTaken` by the host `rfc/ip` reads
from the two lists, whatever its configuration, the other networks on its link and its groups. -/
theorem addrs_valid_taken {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {addrs4 : Slice Cidr4} {addrs6 : Slice Cidr6} {answer : Bool}
    (ran : Ip.addrs_valid mem addrs4 addrs6 = ok answer)
    (config : Config) (configured : List Cidr6) (groups4 : List U32) (groups6 : List U128) :
    answer = true ↔
      AddressesTaken (hostOf config addrs4.val ⟨addrs6.val, configured, []⟩ groups4 groups6) addrs4.val addrs6.val := by
  obtain ⟨said, run, reads⟩ := ok_of_spec (addrs_valid_spec mem addrs4 addrs6)
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  exact reads.trans addressesTaken_iff.symm

end IpLayerHost
