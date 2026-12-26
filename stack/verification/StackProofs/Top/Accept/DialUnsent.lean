import IpLayer.Top.OnLink
import StackProofs.Top.Accept.DialOnLink6
import StackProofs.Top.Accept.FinalOpenSyns
import StackProofs.Top.Accept.IpHeld
import StackProofs.Top.Accept.IpRecord
import StackProofs.Top.Accept.PutOffAtRest
import StackProofs.Top.Accept.SynInFrame
import TcpLayer.Top.Calls.OpenNow

/-! # What was put off of a dial is `Unsent`

`put_off_unsent`: in a stack at rest, what TCP put off of a dial is held for a reason that the program can tell. The
interface does not show the source or tests it (`source_unsent`); or no route leads to the remote, which is on no network of
the source then (`no_hop_unsent`); or the next hop was asked for.

NOT PROVED: `PublicReached.assigned6`, which `put_off_held` reads, and `waiting_hop6_asked`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip FictionetSpec.Ip.Host TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {d : Dial} {now : Nat}

private theorem octets4 (a : Std.Array U8 4#usize) :
    RfcFormIpReading.ipAddrOf (.V4 a) = natBytes 4 (core.num.U32.from_be_bytes a).val :=
  (IpLayerWire.u32_from_be_bytes_wire a).symm

/-- The path of a dial is that of its connection. -/
private theorem dial_path {c : Inc fictionet_interface_datagrams.IcmpMessage} (ends : c.pair = d.toFlow.pair) :
    connectionPath r d.nm c = d.path r := by
  have wire (a : addresses.Address) : wireOf (tcpToAddr a) = RfcFormIpReading.ipAddrOf a := by
    cases a with
    | V4 a => exact IpLayerWire.u32_from_be_bytes_wire a
    | V6 a => exact IpLayerWire.u128_from_be_bytes_wire a
  unfold connectionPath Dial.path
  rw [ends]
  exact congrArg₂ (pathOf · · _) (wire _) (wire _)

/-- Every run of IP's record ends with the IPv4 addresses the interface shows. -/
private theorem Stood.addresses4 (stood : Stood codeOffsets s n state m g r) {st : IpEvolvedState}
    (run : ControlRun s.ip (ipStart s) r.ipLog st) : st.addrs4 = requested4 state.ifaceState.cx.addressing := by
  rw [stood.with_.records.ipLog] at run
  rw [(StackAcceptJoin.settings_read stood.with_.reached stood.with_.holds.ip run).addresses4,
    stood.with_.reached.lower.held.addrs4, stood.with_.reached.lower.held.addresses]
  rfl

/-- **A source that IP does not have** is not shown by the interface, or is under test. -/
theorem source_unsent (stood : Stood codeOffsets s n state m g r) (no : NotHeld s r (d.path r).source) :
    ¬ HoldsNow state.ifaceState.cx.addressing d.source ∨ Tentative s r state.ifaceState.cx.addressing d.source := by
  refine or_iff_not_imp_left.mpr fun shown => ?_
  have shown := not_not.mp shown
  change NotHeld s r (RfcFormIpReading.ipAddrOf d.source) at no
  cases is : d.source with
  | V6 a => exact is ▸ ⟨by rw [is]; rfl, shown, no⟩
  | V4 a =>
    rw [is] at shown no
    obtain ⟨_, held, same⟩ := shown
    obtain ⟨cidr, among, rfl⟩ := List.mem_map.mp held
    obtain ⟨st, run, none_⟩ := no
    rw [octets4, ite_eq_right (by simp)] at none_
    have local_ := (IpLayerV4.local4_hostOf_iff s.ip st.addrs4 ⟨[], []⟩ [] [] (core.num.U32.from_be_bytes a)).mpr
      ⟨cidr, stood.addresses4 run ▸ among, same⟩
    exact (Bool.false_ne_true (none_.symm.trans local_)).elim

/-- **A remote with no first hop** is on no network of the source: there it is its own first hop. -/
theorem no_hop_unsent (stood : Stood codeOffsets s n state m g r) (family : isV6 d.source = isV6 d.remote.address)
    (no : ¬ ∃ hop, GoesTo s r now (d.path r) hop) :
    ¬ OnNetworkFrom state.ifaceState.cx.addressing d.source d.remote.address := by
  obtain ⟨st, run, -⟩ := StackAcceptJoin.ip_controlled stood.with_.reached stood.with_.records stood.with_.holds
  refine fun near => no ⟨(d.path r).destination, st, run, .onLink ?_⟩
  cases remote : d.remote.address with
  | V6 b =>
    have six : (d.path r).ipv6 = true := by
      simp [Dial.path, pathOf, remote, RfcFormIpReading.ipAddrOf, RfcFormIpReading.ipWire]
    rw [six]
    exact Bool.or_eq_true_iff.mpr (.inr (FinalOpen.on_link6 stood run (by rw [remote]; rfl) near))
  | V4 b =>
    cases source : d.source with
    | V6 a => rw [source, remote] at family; cases family
    | V4 a =>
      rw [source, remote] at near
      obtain ⟨_, held, own, shares⟩ := near
      obtain ⟨cidr, among, rfl⟩ := List.mem_map.mp held
      have sizes : ∀ e ∈ st.addrs4, e.«prefix».val ≤ 32 := fun e there => Nat.le_of_not_lt fun long =>
        stood.with_.reached.lower.held.context.valid e (stood.addresses4 run ▸ there) (.inl long)
      rw [Dial.path, source, remote, octets4, octets4]
      exact (direct4_iff s.ip sizes _ _).mpr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨cidr, stood.addresses4 run ▸ among, own rfl, shares⟩))))))

/-- The ends of a connection on record are of one family. -/
private theorem dial_family {c : Inc fictionet_interface_datagrams.IcmpMessage} (ends : c.pair = d.toFlow.pair)
    (current : ConnectionNow codeOffsets s r d.nm fun c' _ => c' = c) : isV6 d.source = isV6 d.remote.address := by
  obtain ⟨_, _, _, named, reads, now_, -, rfl⟩ := current
  obtain ⟨_, _, _, _, _, _, _, _, each⟩ := reads.1 _ named
  obtain ⟨_, is, -⟩ := each _ (TcpTop.open_now reads named now_).1
  rw [ends] at is
  unfold Flow.pair TcpProtoSpec.HostForm.network at is
  cases source : d.source <;> cases remote : d.remote.address <;> rw [source, remote] at is <;>
    first | rfl | cases is

/-- A hop that Link waits for was asked for in a frame that went out. -/
private theorem waiting_hop_asked {t : Nat} (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t)
    {hop : List UInt8} (waits : LinkWaits s r hop) : ∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop := by
  by_cases four : hop.length = 4
  · exact stood.with_.made.asked stood.with_.reached stood.with_.records stood.with_.holds waits four
  · exact FinalOpen.waiting_hop6_asked stood rest waits four

/-- What is held of a dial is `Unsent`. -/
theorem held_unsent {clock : Int} (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    {c : Inc fictionet_interface_datagrams.IcmpMessage} (ends : c.pair = d.toFlow.pair)
    (current : ConnectionNow codeOffsets s r d.nm fun c' _ => c' = c)
    (held : Held s r False (msOf clock) (connectionPath r d.nm c)) :
    Unsent codeOffsets s r g False state.ifaceState.cx.addressing clock d := by
  rw [dial_path ends] at held
  cases held with
  | source no => exact (source_unsent stood no).elim .source .tentative
  | noHop no => exact .noRoute (no_hop_unsent stood (dial_family ends current) no) no
  | waits no =>
    obtain ⟨hop, goes, waits⟩ := no
    exact waits.elim (fun waits => .asked hop goes (waiting_hop_asked stood rest waits) (.inl waits)) (.spaced hop goes)
  | refused no => exact no.elim

/-- **What was put off of a dial is `Unsent`.** -/
theorem put_off_unsent {clock : Int} (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    {c : Inc fictionet_interface_datagrams.IcmpMessage} (ends : c.pair = d.toFlow.pair)
    (current : ConnectionNow codeOffsets s r d.nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
      (tcpNameId d.nm)) : Unsent codeOffsets s r g False state.ifaceState.cx.addressing clock d :=
  held_unsent stood rest ends current (put_off_held stood rest current put)

end StackAccept
