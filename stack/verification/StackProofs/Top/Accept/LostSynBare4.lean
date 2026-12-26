import StackProofs.Top.Accept.HeldBack
import StackProofs.Top.Accept.LostHop
import StackProofs.Top.Accept.RecordedSyns
import TcpLayer.Top.Calls.LiveIpv6Device

/-! # A withheld SYN needs Ethernet -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open TcpLayerTopJoin (project)

/-- The last SYN on a live IPv4 dial's record was held back. -/
def LastIpv4SynWithheld (s : Settings) (r : Records) (d : Dial) : Prop :=
  ∃ address : Std.Array U8 4#usize, d.remote.address = .V4 address ∧
    ∃ tx, ConnectionNow codeOffsets s r d.nm fun _ log =>
      ended (proj (entries log)) = false ∧ (recordedSyns log).getLast? = some tx ∧
        Withheld (tcpNameId d.nm) d.toFlow.pair tx r.tcpLog

/-- A withheld IPv4 SYN requires a failed lookup on Ethernet. -/
theorem lost_unsent_bare4 {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State}
    {m : PublicModel p} {g : Program} {r : Records} {d : Dial} {clock : Int}
    (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    (dialled : d ∈ g.dials) (bare : s.medium = .Ip) (held : LastIpv4SynWithheld s r d) : False := by
  obtain ⟨_, four, _, cs, c, log, named, reads, now, took, live, last, withheld⟩ := held
  obtain ⟨sent, syn⟩ := List.mem_filter.mp (List.mem_of_getLast? last)
  obtain ⟨_, lost⟩ := held_syn4 stood dialled four syn ⟨cs, c, log, named, reads, now, took, live, sent, withheld⟩
  obtain ⟨_, _, unanswered, _⟩ := lost_hop stood rest four lost
  cases bare.symm.trans unanswered.1

/-- A live bare IPv6 dial's recorded SYN could not have been withheld by a lower-layer refusal. -/
theorem lost_unsent_bare6 {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State}
    {m : PublicModel p} {g : Program} {r : Records} {d : Dial} {x : Tx}
    (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials) (bare : s.medium = .Ip)
    (runs : ¬ Over codeOffsets s r d.nm)
    {a : Std.Array U8 16#usize} (six : d.remote.address = .V6 a)
    (held : ConnectionNow codeOffsets s r d.nm fun _ log =>
      ended (proj (entries log)) = false ∧ (recordedSyns log).getLast? = some x ∧
        Withheld (tcpNameId d.nm) d.toFlow.pair x r.tcpLog) : False := by
  obtain ⟨_, _, _, named, reads, now, took, live, last, withheld⟩ := held
  obtain ⟨sent, syn⟩ := List.mem_filter.mp (List.mem_of_getLast? last)
  have heldNow : HeldNow s r d x := ⟨_, _, _, named, reads, now, took, live, sent, withheld⟩
  have plain := held_syn_plain stood dialled syn heldNow
  have remote : d.toFlow.pair.remoteSocket.address = .v6 (core.num.U128.from_be_bytes a).bv := by
    change tcpToAddr d.remote.address = _
    rw [six]
    rfl
  obtain ⟨cs, c, log, dn, dr, dq, dt, over | ⟨ends, begun⟩⟩ := stood.with_.dial_now dialled
  · exact runs ⟨cs, c, log, dn, dr, dq, dt, over⟩
  have live' := Bool.eq_false_iff.mpr (fun over => runs ⟨cs, c, log, dn, dr, dq, dt, over⟩)
  obtain ⟨dn, dr, dq⟩ := reads_at_model stood.with_.holds stood.with_.records dn dr dq
  have mtu := TcpTop.live_ipv6_device stood.with_.reached.tcp.1 dr dn dq live' begun (ends.symm ▸ remote)
  have wide : 1280 ≤ s.ip.mtu.val := by
    rw [stood.with_.holds.ip, m.base.ipMtu]
    exact mtu.resolve_left (fun zero => by
      have least := stood.ip_mtu_least
      rw [stood.with_.holds.ip, m.base.ipMtu, zero] at least
      contradiction)
  have bareFlag : s.link.bareIp = true := by
    rw [stood.with_.holds.link, stood.with_.reached.bareIp, ← stood.with_.holds.medium, bare]
  have can {e} (there : e ∈ project r.tcpLog) :=
    stood.lost.bare6 bareFlag wide e there d.toFlow.pair x ⟨_, remote⟩
  have fits : ∀ e ∈ project r.tcpLog,
      HeldBack (tcpNameId d.nm) d.toFlow.pair x e → ¬ TooLarge d.toFlow.pair x e := by
    intro e there back large
    obtain ⟨_, _, over, floor⟩ := (can there).1 large
    have short := withheld_syn_size stood syn there back large
    omega
  obtain ⟨more, lost⟩ := held_back4 stood dialled plain fits heldNow
  exact (can lost).2 _ _ _ rfl

#print axioms lost_unsent_bare4
#print axioms lost_unsent_bare6

end StackAccept
