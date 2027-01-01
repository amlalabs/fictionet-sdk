import StackProofs.Acceptance.WholeStack

/-! # Stacks that let a datagram go that is too long for its destination, or don't tell of it right

UDP's own rules bound a datagram only by what its Length field can say, and allow a send of any length up to that
(`udp_lets_it_go`). UDP has no fragments here (`UdpFactsOf.noFragments`). So these are refused by what their records say,
whatever the program called:

* one that sends a datagram in parts (`in_parts_refuted`), or whole though the path takes less (`too_long_refuted`);
* one whose IP refuses a datagram as too long and that tells no socket (`silent_refuted`), or that tells a socket so and IP refused
  nothing (`made_up_refuted`);
* one that names another length than the one that goes (`other_length_refuted`): the MTU, say, with IP's header not taken off
  (`whole_mtu_refuted`). Both are about the first datagram, before IP has heard of any path. -/

open Aeneas Aeneas.Std fictionet_core
open IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackAccept.WrongSizes

variable {o : Offsets} {s : Settings} {r : Records} {e : IpNativeRoutedEv}

/-- UDP's rules let every datagram go that its Length field can say, whatever its path takes. -/
theorem udp_lets_it_go {c : UdpLayerSim.Cfg} {ports boots : List Udp.Host.ReceivePort} {req : Udp.Host.SendRequest}
    (plain : req.options = []) (named : req.srcPort < 65536 ∧ req.dstPort < 65536)
    (short : 8 + req.data.length ≤ Udp.Host.lengthLimit req.destination.isV4 0) :
    Udp.Host.SendFits (UdpLayerSim.sendFactsOf c ports boots req) req := by
  have most : Udp.Host.lengthLimit req.destination.isV4 0 ≤ 65535 := by unfold Udp.Host.lengthLimit; split <;> omega
  simp_all [Udp.Host.SendFits, UdpLayerSim.sendFactsOf, Udp.Host.effectiveOptionLen, Udp.Host.paddedOptionLen,
    Udp.Host.routingHeaderLen, Udp.Datagram.Fits, Udp.headerLen, Udp.maxLength]
  omega

theorem in_parts_refuted {req : Send} {first second : StackBoundary.Frame} {more : List StackBoundary.Frame}
    (whole : s.udpFacts.localFragmentation = false) (sent : e ∈ r.ipLog)
        (parts : udpFrames e = some (req, first :: second :: more)) :
    ¬ RecordsHold o s r := by
  intro holds
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp sent
  have one := (holds.udpSizes.1 i e req _ at_ parts (.inl whole)).1
  simp at one

theorem too_long_refuted {i : Nat} {req : Send} {frame : StackBoundary.Frame} (whole : s.udpFacts.localFragmentation = false)
    (at_ : r.ipLog[i]? = some e) (sent : udpFrames e = some (req, [frame]))
    (long : ¬ IpBefore s r i fun st => frame.bytes.length ≤ takes s st e (sendKey req)) : ¬ RecordsHold o s r := by
  intro holds
  have ⟨_, st, run, fits⟩ := holds.udpSizes.1 i e req _ at_ sent (.inl whole)
  exact long ⟨st, run, fits frame List.mem_cons_self⟩

theorem silent_refuted {req : SendRequest} (sent : e ∈ r.ipLog) (refused : udpTooLong e = some req)
    (silent : toldTooLarge r.ended = []) :
    ¬ RecordsHold o s r := by
  intro holds
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp sent
  have told := holds.udpSizes.2
  rw [EachTold, silent, List.forall₂_nil_right_iff] at told
  have here : (i, e, req) ∈ tooLong r.ipLog :=
    List.mem_filterMap.mpr ⟨(e, i), List.mem_zipIdx_iff_getElem?.mpr at_, by simp [refused]⟩
  simp [told] at here

theorem made_up_refuted (none_ : ∀ e ∈ r.ipLog, udpTooLong e = none) (told : toldTooLarge r.ended ≠ []) : ¬ RecordsHold o s r := by
  intro holds
  have each := holds.udpSizes.2
  have nothing : tooLong r.ipLog = [] := List.filterMap_eq_nil_iff.mpr fun (e, i) here => by
    simp [none_ e (List.fst_mem_of_mem_zipIdx here)]
  rw [EachTold, nothing, List.forall₂_nil_left_iff] at each
  exact told each

private theorem start_of_nil {c : fictionet_layer_ip.Config} {start : IpEvolvedState → Prop} {st : IpEvolvedState}
    (run : ControlRun c start [] st) : start st := by
  generalize is : ([] : List IpNativeRoutedEv) = log at run
  cases run with
  | nil made => exact made
  | next => simp at is

/-- Before the first event of IP no path has an estimate, so the link's MTU counts. -/
theorem takes_at_start {st : IpEvolvedState} {path : PathKey} (run : ControlRun s.ip (ipStart s) [] st) (leaves : insideOnly e = false)
    (v4 : path.ipv6 = false) : takes s st e path = s.ip.mtu.val := by
  obtain ⟨-, -, -, -, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, empty, -⟩, -⟩ := start_of_nil run
  simp only [takes, leaves, Bool.false_eq_true, ite_false, pathTakes]
  rw [empty]
  simp [v4, HostPaths.sendLimit, discovers, Pmtu4Cache.limit, Pmtu4Cache.empty, State.cfg6, HostConfig.withLinkMtu6,
    IpEvolvedState.hostConfig, IpEvolvedState.hosts, hostsOfConfig, Hosts.now, RfcFormIpReading.ipHostAt]

/-- The first datagram, to an IPv4 address on the link: what goes is the MTU without IP's header and options. -/
theorem other_length_refuted {req : SendRequest} {n : Nat} {most : U32} (first : r.ipLog = [e]) (refused : udpTooLong e = some req)
    (v4 : req.ipv6 = false) (leaves : insideOnly e = false) (told : toldTooLarge r.ended = [(n, most)])
    (other : most.val ≠ s.ip.mtu.val - 20 - req.optionLength) : ¬ RecordsHold o s r := by
  intro holds
  have each := holds.udpSizes.2
  rw [EachTold, told, first, show tooLong [e] = [(0, e, req)] by simp [tooLong, refused], List.forall₂_cons] at each
  obtain ⟨⟨-, st, run, names⟩, -⟩ := each
  rw [takes_at_start run leaves v4, v4] at names
  exact other names

theorem whole_mtu_refuted {req : SendRequest} {n : Nat} {most : U32} (first : r.ipLog = [e]) (refused : udpTooLong e = some req)
    (v4 : req.ipv6 = false) (leaves : insideOnly e = false) (told : toldTooLarge r.ended = [(n, most)])
    (some_ : 0 < s.ip.mtu.val) (mtu : most.val = s.ip.mtu.val) : ¬ RecordsHold o s r :=
  other_length_refuted first refused v4 leaves told (by omega)

end StackAccept.WrongSizes
