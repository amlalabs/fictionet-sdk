import LinkLayer.Top.Mtu.Off
import RfcFormLinkReading
import LayerJoin.ChainIngress

/-! # The link hands IPv6 up only on a device MTU of 1280 or more

RFC 8200 section 5: "IPv6 requires that every link in the Internet have an
MTU of 1280 octets or greater." In a log `rfc/link` allows, an IPv6 packet
goes up only from a state with IPv6 enabled: a station's frame of type
86DD while IPv6 is not disabled (`Step`'s `.station` rule), a bare IP
packet of version 6 while it is not (`bareIpIn`), and never from what is
owed up (`Off`). A link of device MTU below 1280 starts and stays with IPv6
disabled (`runs_off`). So every IPv6 packet a log hands up was handed up
on a configuration of device MTU at least 1280 (`ipv6_up_needs_mtu`), and
every relation that keeps its history and log to `rfc/link` hands only such
packets to IP (`link_hands_ipv6_mtu`, in the form of
`Machines.Calls.HandsOff`). -/

open Machines Machines.Calls Aeneas.Std

set_option autoImplicit false

namespace LinkMtu

open _root_.Link.Calls

/-- A station hand-up of an IPv6 packet is of a frame of type 86DD. -/
theorem handsUp_ipv6 {r : _root_.Link.Eth.Recognition} {f : _root_.Link.Eth.Frame}
    {b : _root_.Link.Bytes} {m : Bool}
    (hh : _root_.Link.Eth.HandsUp r f (some (.ipv6 b m))) :
    ∃ data, f.payload = .typed _root_.Link.Eth.etherTypeIPv6 data := by
  unfold _root_.Link.Eth.HandsUp at hh
  split at hh
  · unfold _root_.Link.Eth.HandsUpClient at hh
    split at hh
    · rename_i et data hp
      split at hh
      · simp at hh
      · split at hh
        · rename_i he
          exact ⟨data, by rw [hp, he]⟩
        · simp at hh
    · split at hh
      · split at hh
        · simp at hh
        · simp at hh
      · simp at hh
  · simp at hh

/-- No event of a state that is `Off` hands an IPv6 packet up. -/
theorem no_ipv6_up {c : Config} {q q' : State} {e : Ev} (st : Step c q e q') (h : Off q.nd)
    {b : _root_.Link.Bytes} {m : Bool} (hu : Up.ip (.ipv6 b m) ∈ (rfc c).up e) : False := by
  have hd := h.1
  cases e with
  | station se =>
    cases se with
    | ip b' f out =>
      change Up.ip (.ipv6 b m) ∈ out.toList.map Up.ip at hu
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hu
      cases hxe
      have hout : out = some (.ipv6 b m) := by simpa using hx
      subst hout
      obtain ⟨arp', m', hS, -, -, hip, -⟩ := st
      obtain ⟨-, -, hh, -⟩ := hS
      rcases (hip _ _ _ rfl).2 with h6 | h6
      · simp [hd] at h6
      · exact h6 (handsUp_ipv6 hh)
    | _ => simp [rfc, Rfc.ofSteps] at hu
  | bareIpIn b' out =>
    change Up.ip (.ipv6 b m) ∈ out.toList.map Up.ip at hu
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hu
    cases hxe
    have hout : out = some (.ipv6 b m) := by simpa using hx
    subst hout
    obtain ⟨-, -, hm⟩ := st
    rcases b' with _ | ⟨b0, rest⟩
    · simp at hm
    · simp only [hd, ↓reduceIte] at hm
      split at hm
      · simp at hm
      · split at hm <;> simp at hm
  | up u selected =>
    change Up.ip (.ipv6 b m) ∈ [u] at hu
    rw [List.mem_singleton] at hu
    subst hu
    obtain ⟨pre, post, hq, -⟩ := st
    exact h.2 _ (by rw [hq]; exact List.mem_append_right _ List.mem_cons_self) _ rfl
  | _ => simp [rfc, Rfc.ofSteps] at hu

/-- Every event of a run is taken from a state some run reaches. -/
theorem runs_mem {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {l : List E} {q : Q}
    (run : Rfc.Runs init step l q) {e : E} (he : e ∈ l) :
    ∃ l₁ q₁ q₂, Rfc.Runs init step l₁ q₁ ∧ step q₁ e q₂ := by
  induction run with
  | nil _ => cases he
  | @snoc log q₁ q₂ e' run₁ st ih =>
    rcases List.mem_append.mp he with h | h
    · exact ih h
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨log, q₁, q₂, run₁, st⟩

/-- **IPv6 goes up only on a device MTU of 1280 or more** (RFC 8200
section 5): every IPv6 packet a run of `rfc/link` hands up was handed up on a
configuration of device MTU at least 1280. -/
theorem ipv6_up_needs_mtu {c : Config} {l : List Ev} {q : State}
    (run : Rfc.Runs (fun q₀ => q₀ = State.initial c) (Step c) l q)
    {b : _root_.Link.Bytes} {m : Bool} (hu : Up.ip (.ipv6 b m) ∈ (rfc c).madeUp l) :
    1280 ≤ c.deviceMtu := by
  refine Nat.le_of_not_lt fun hc => ?_
  obtain ⟨e, he, hue⟩ := List.mem_flatMap.mp hu
  obtain ⟨l₁, q₁, q₂, run₁, st⟩ := runs_mem run he
  exact no_ipv6_up st (runs_off hc run₁) hue

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {a : α} (ha : a ∈ xs) : ∃ b ∈ ys, R a b := by
  induction h with
  | nil => cases ha
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y, List.mem_cons_self, hxy⟩
    · obtain ⟨b, hb, hr⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- What crossed the link's sides. -/
abbrev Crossed := List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
  (fictionet_interface_packets.ToIp (Slice U8))
  (fictionet_interface_packets.Frame U32)
  fictionet_interface_packets.Taken
  fictionet_interface_frames.Device
  fictionet_interface_frames.Device
  fictionet_interface_packets.LinkCall
  fictionet_interface_packets.LinkAnswer
  fictionet_interface_datagrams.SendRefusal)

/-- **The link hands IPv6 up only on a device MTU of 1280 or more.** For
every relation that keeps the link's log and what crossed its sides to
`rfc/link` at configuration `c` (a `MeetsRfc`'s `kept`): in every state it
relates, every IPv6 packet the link has handed IP (`ToIp.Packet
(IpInput.Ipv6 …)`) was handed up on a device MTU, `c.deviceMtu`, of 1280 or
more (RFC 8200 section 5). -/
theorem link_hands_ipv6_mtu {S : Type} {c : Config}
    {Rel : S → List Ev → Crossed → Prop}
    (kept : ∀ ⦃s l h⦄, Rel s l h → Kept (rfc c) _root_.Link.Calls.linkReading l h) :
    HandsOff (fun s h => ∃ l, Rel s l h)
      (fun x => ∀ b m, x = .Packet (.Ipv6 b m) → 1280 ≤ c.deviceMtu) := by
  rintro s h x ⟨l, rel⟩ mem b m rfl
  have k := kept rel
  obtain ⟨q, run⟩ := k.allowed
  have hx : Told.record (fictionet_interface_packets.ToIp.Packet
      (fictionet_interface_packets.IpInput.Ipv6 b m)) ∈ ups h :=
    List.mem_filterMap.mpr ⟨_, mem, rfl⟩
  obtain ⟨u, hu, hr⟩ := forall₂_mem_left k.up hx
  change u = _ at hr
  subst hr
  exact ipv6_up_needs_mtu run hu

/-- `link_hands_ipv6_mtu` at the configuration `Link.new` builds from the
device MTU `deviceMtu` (`linkLayerConfig`): the packets were handed up on a
device MTU of 1280 or more. -/
theorem link_hands_ipv6_device_mtu {S : Type}
    (address : Aeneas.Std.Array U8 6#usize) (source : fictionet_core.entropy.NdSource) (bareIp : Bool)
    (sample : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 → Aeneas.Std.U64 →
      Aeneas.Std.Result (Aeneas.Std.U64 × fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20))
    (keepMs unreachableMs : Aeneas.Std.U64) (upwardNotices : Aeneas.Std.Usize) (reachableBase : Aeneas.Std.U64)
    (routerPlaces noticePlaces : Nat) (deviceMtu : Aeneas.Std.U32)
    {Rel : S → List Ev → Crossed → Prop}
    (kept : ∀ ⦃s l h⦄, Rel s l h →
      Kept (rfc (linkLayerConfig address source bareIp sample keepMs unreachableMs upwardNotices
        reachableBase routerPlaces noticePlaces deviceMtu)) _root_.Link.Calls.linkReading l h) :
    HandsOff (fun s h => ∃ l, Rel s l h)
      (fun x => ∀ b m, x = .Packet (.Ipv6 b m) → 1280 ≤ deviceMtu.val) :=
  link_hands_ipv6_mtu kept

end LinkMtu
