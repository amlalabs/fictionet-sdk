import StackProofs.Acceptance.WrongKept

/-! # A datagram taken without a way

A host at 10.0.0.1/24, with no route, router or Redirect, is asked to send to 192.0.2.1 and answers Ok. The datagram has no
first hop, so it can only be dropped at the next poll: `QueuedAs` does not allow the answer. It is said of the records alone:
no theorem carries it to a whole run of the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

def far1 : addresses.Address := .V4 (Array.make 4#usize [192#u8, 0#u8, 2#u8, 1#u8])

variable {s : Settings} {r : Records} {g : Program} {addressing : iface.Addressing} {now : Nat} {h : sockets.UdpHandle}
  {options data : List U8} {to_ : sockets.udp.UdpTo} {sent : Datagram}

theorem without_way_refuted (host : ∀ st, ControlRun s.ip (ipStart s) r.ipLog st → OneAddress st)
    (from_ : sent.source = ten1) (remote : to_.remote.address = far1) :
    ¬ QueuedAs s r sent g addressing now h options data to_ := by
  intro queued
  obtain ⟨st, run, clock, -, hop, first⟩ := queued.way
  rw [from_, remote] at first
  have one := host st run
  have unTaken : st.takenFrom4 clock 0x0A000001#u32 0xC0000201#u32 = {} := by
    simp [IpEvolvedState.takenFrom4, one.addrs]
  change OrderedFirstHopWithStatic (hostConfigTaking _ (st.takenFrom4 clock 0x0A000001#u32 0xC0000201#u32)) .. at first
  rw [unTaken, hostConfigTaking_none] at first
  have off : direct (st.hostConfig s.ip) false [10, 0, 0, 1] [192, 0, 2, 1] = false := by
    simp only [direct, direct4, connected4, sameNet4, broadcastTo4, IpEvolvedState.hostConfig, IpEvolvedState.hosts,
      hostsOfConfig, Whole.Hosts.now, RfcFormIpReading.ipHostAt, one.addrs, List.map, List.any]
    rfl
  cases first with
  | onLink near => exact absurd (off.symm.trans near) nofun
  | cached _ _ found => simp [HostPaths.route, one.redirects] at found
  | static4 _ _ _ _ matched =>
    rw [IpEvolvedState.tried4, one.routes, triedOrder_nil] at matched
    obtain ⟨_, _, won, -⟩ := matched
    exact absurd won.idx_lt (Nat.not_lt_zero _)
  | static6 _ six => cases six
  | byDefault _ _ _ _ listed =>
    simp [defaultGateways, IpEvolvedState.hostConfig, IpEvolvedState.hosts, hostsOfConfig, Whole.Hosts.now,
      RfcFormIpReading.ipHostAt, pathOf, far1, one.router] at listed
    exact absurd listed.1 (by decide)

end StackAccept
