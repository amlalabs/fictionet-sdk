import LayerLinkAcceptance.InUse
import LinkLayer.Effect.Told
import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Top.AtLimit
import LinkLayer.Top.Called

/-! # What the proof takes of each kind of link

The rules hold of three kinds of link: Ethernet with IPv6, Ethernet under 1280 octets, and bare IP. Each
has its own relation. `Kind` is what the proof of `LinkInUse.Meets` takes of one, for a link with no
receive limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerForm LinkLayerTop LinkCalls

set_option autoImplicit false

namespace LinkInUse

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `Base` is the relation of a link whose caller is at its clock, `Behind` that of one whose caller is at
a later one. -/
structure Kind (medium : Medium) (mtu : U32) (c₀ : _root_.Link.Calls.Config)
    (Base : lm.State → List LinkConfigEv → LinkCrossed → Prop)
    (Behind : lm.State → U64 → List LinkConfigEv → LinkCrossed → Prop) : Prop where
  meets : Machines.Calls.MeetsRfc lm.takes linkApi (linkConfigRfc c₀) _root_.Link.Calls.linkReading
    (_root_.Link.Calls.linkMaxFrameFor mtu) (fun _ _ => True) (fun _ _ => True) (LinkReceiveLimit.Unlimited Base)
    _root_.Link.Calls.linkSized (_root_.Link.Calls.linkSizedDownFor mtu)
  medium_eq : ∀ {s l h}, Base s l h → s.medium = medium
  /-- A state the rules allow agrees with the link on what the stack reads. -/
  agrees : ∀ {s l h}, Base s l h → ∃ cs, After c₀ l cs ∧
    ((s.addresses.val.take s.addresses_len.val).Nodup ∧
      cs.state.addrs4.Perm ((s.addresses.val.take s.addresses_len.val).map (fun a => (0x0800, bytes4 a)))) ∧
    (medium = .Ethernet → macOf s.address = (linkAddress c₀ l).mac) ∧
    ∀ {request token}, lm.takes.LayerInst.resolving_v6 s request = ok (token, s) →
      (token.isSome ↔ Resolving cs request)
  resolving : ∀ {s l h} (request : Request), Base s l h → ∃ token,
    lm.takes.LayerInst.resolving_v6 s request = ok (token, s) ∧
    Base s l (h ++ token.toList.map fun t => .resolving t.val)
  offered : ∀ {s l h} (frame : Received), Base s l h → Base s l (h ++ [.offered frame])
  here : ∀ {s l h}, Base s l h → Behind s s.now l h
  clock : ∀ {s t l h}, Behind s t l h → s.now.val ≤ t.val
  behind_medium : ∀ {s t l h}, Behind s t l h → s.medium = medium
  later : ∀ {s t l h} (now : U64), Behind s t l h → t.val ≤ now.val → now.val < U64.max →
    ∃ ticks, OnlyTime now.val ticks ∧ Behind s now (l ++ ticks.map .normal) h
  advance : ∀ {s t l h} (now : U64), Behind s t l h → t.val ≤ (Machines.callNow now).val →
    ∃ ticks, OnlyTime (Machines.callNow now).val ticks ∧
      Base (LinkEffect.told s now) (l ++ ticks.map .normal) h
  bare : ∀ {s t l h}, medium = .Ip → Behind s t l h → Base s l h
  address4 : ∀ {s t l h} (request : fictionet_interface_packets.Address4Request), Behind s t l h →
    ∃ s', Link.address4 lm.mem s request = ok s' ∧ s'.now = s.now ∧
      Behind s' t (l ++ [.directAddress4 (readAddress4Request request)]) h
  broadcasts : ∀ {config s t l h} (broadcasts : Slice U32), Behind s t l h → LinkCalled config True s →
    ∃ s', Link.set_ipv4_broadcasts lm.mem s broadcasts = ok s' ∧ s'.now = s.now ∧
      Behind s' t (l ++ [.directSetIpv4Broadcasts
        ((broadcasts.val.take (min s.broadcasts_capacity.val 4)).map bytes4)]) h
  request : ∀ {s t l h} (request : fictionet_interface_packets.AddressRequest), Behind s t l h →
    ∃ s' time own reports events, discovery.Link.request lm.mem s t request = ok s' ∧ s'.now = s.now ∧
      CallStarts c₀ l t events ∧ time ≤ t.val ∧ (medium = .Ethernet → 1280 ≤ mtu.val → time = t.val) ∧
      Behind s' t (l ++ events ++
        [.directRequest6 time (readAddressRequest request) own reports]) h
  station : ∀ {s t l h} (mac : Std.Array U8 6#usize) (individual : _root_.Link.Eth.isGroup (macOf mac) = false),
    medium = .Ethernet → Behind s t l h →
    Behind { s with address := mac } t (l ++ [.directSetAddress (.ofMac (macOf mac) individual)]) h
  learn : ∀ {s s' t l h} {address : U32} {mac : Std.Array U8 6#usize} {merged : Bool}, Behind s t l h → t.val < U64.max →
    Link.learn lm.mem s address mac t .Yes .Told = ok (merged, s') →
    match medium with
    | .Ethernet => s' = s ∨ ∃ forgot : List _root_.Link.Calls.Ev, (∀ e ∈ forgot, ArpForgetShown { s with now := t } e) ∧
        Behind s' t (l ++ forgot.map .normal ++ [.directLearn4 address mac t]) h
    | .Ip => Behind s' t l h

/-- Events at one time not past `t` are `JustTime t`. -/
theorem justTime_of_only {u : Nat} {t : U64} {ticks : List _root_.Link.Calls.Ev} (one_time : OnlyTime u ticks)
    (le : u ≤ t.val) : JustTime t (ticks.map .normal) := by
  intro e mapped
  obtain ⟨tick, member, rfl⟩ := List.mem_map.mp mapped
  rcases one_time tick member with rfl | ⟨table, after, rfl⟩
  · exact .inl ⟨u, le, rfl⟩
  · exact .inr ⟨u, table, after, le, rfl⟩

theorem justTime_nil (t : U64) : JustTime t [] := fun _ member => nomatch member

/-- A record left untaken is no event of what crossed. -/
theorem kept_offered {c₀ : _root_.Link.Calls.Config} {reading} {l : List LinkConfigEv} {h : LinkCrossed}
    (kept : Machines.Calls.Kept (linkConfigRfc c₀) reading l h) (frame : Received) :
    Machines.Calls.Kept (linkConfigRfc c₀) reading l (h ++ [.offered frame]) where
  allowed := kept.allowed
  below := by simpa [Machines.Calls.tookBelow_append, Machines.Calls.tookBelow] using kept.below
  above := by simpa [Machines.Calls.tookAbove_append, Machines.Calls.tookAbove] using kept.above
  up := by simpa using kept.up
  down := by simpa using kept.down

end LinkInUse
