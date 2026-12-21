import DatagramsInterface.Effect.ErroredCoherence
import Ipv6Walk
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Redirect
import IpLayer.Lemmas.V4.Base.Taken
import IpLayer.Lemmas.SpecFields.HostRules

/-! # IPv6 receive, rejection, ICMPv6, and refusal of the IP layer against `rfc/ip`

This file: `v6_step_bind`, `v6_if_t`, `v6_if_f`, `v6_dif_t`, `v6_dif_f`, `v6_bytes_strong_rec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## Small bind / branch / induction helpers -/

theorem v6_step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

theorem v6_if_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split <;> [rfl; exact absurd h ‹_›]

theorem v6_if_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by split <;> [exact absurd ‹_› h; rfl]

theorem v6_dif_t {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by split <;> [rfl; exact absurd h ‹_›]

theorem v6_dif_f {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := by split <;> [exact absurd ‹_› h; rfl]

theorem v6_bytes_strong_rec {P : Bytes → Prop}
    (step : ∀ l : Bytes, (∀ l', l'.length < l.length → P l') → P l) (l : Bytes) : P l := by
  have h : ∀ n (l : Bytes), l.length ≤ n → P l := by
    intro n; induction n with
    | zero => intro l hl; exact step l (fun l' hlt => by omega)
    | succ n ih => intro l hl; exact step l (fun l' hlt => ih l' (by omega))
  exact h l.length l (le_refl _)

/-! ## Upward reading for IPv6 -/

/-- How an IPv6 `Datagram (Slice U8)` stands for `rfc/ip`'s `Received`. -/
def ReadDatagram6 (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (r : FictionetSpec.Ip.Host.Received) : Prop :=
  let w := wire d.packet.val
  r.source = source6 w ∧
  r.destination = destination6 w ∧
  r.specificDestination = specOf (destination6 w) d.specific ∧
  r.bytes = slice w d.start.val (d.end.val - d.start.val) ∧
  r.options = extensionHeaders6 w d.start.val ∧
  r.tos = UInt8.ofNat (trafficClass6 w) ∧
  r.replyAllowed = d.reply_allowed ∧
  r.directedBroadcast = d.directed_broadcast ∧
  r.link = (if d.link != .Unicast then .multicast else .unicast) ∧
  r.sourceDirectedBroadcast = d.source_directed_broadcast ∧
  r.fromOutside = d.from_outside ∧
  r.sourceAnycast = d.source_anycast ∧
  d.directed_broadcast = false ∧
  d.endpoints.delivery d.link d.directed_broadcast = ok d.delivery ∧
  RfcFormIpReading.ipDatagramWire d

/-- How an IPv6 `Errored (Slice U8)` stands for `rfc/ip`'s `Error`. -/
def ReadError6 (e : fictionet_interface_datagrams.Errored (Slice U8))
    (r : FictionetSpec.Ip.Host.Error) : Prop :=
  let w := wire e.packet.val
  let bytes := slice w e.start.val (e.end.val - e.start.val)
  40 ≤ e.start.val ∧
  e.start.val + 8 ≤ e.upper.val ∧
  e.upper.val ≤ e.end.val ∧
  e.end.val = e.packet.length ∧
  byteAt w 0 / 16 = 6 ∧
  r.control.ipv6 = true ∧
  r.control.source = source6 w ∧
  r.control.destination = destination6 w ∧
  r.control.hopLimit = e.hop_limit.val ∧
  r.control.fragmentHeader = e.fragment_header ∧
  r.control.header = slice w 0 e.start.val ∧
  r.control.specDest = specOf (destination6 w) e.specific ∧
  r.control.bytes = bytes ∧
  r.protocol = e.protocol.val ∧
  r.originalHeader = slice w (e.start.val + 8) (e.upper.val - (e.start.val + 8)) ∧
  r.quoted = slice w e.upper.val (e.end.val - e.upper.val) ∧
  r.message = .v6 (icmp6Message bytes) ∧
  RfcFormIpReading.ipCoherentError e ∧
  RfcFormIpReading.ipErroredWire e

/-- `ReadDatagram6 d r`, by name. -/
structure ReadDatagram6Fields (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (r : FictionetSpec.Ip.Host.Received) : Prop where
  source_eq : r.source = source6 (wire d.packet.val)
  destination_eq : r.destination = destination6 (wire d.packet.val)
  specific_eq : r.specificDestination = specOf (destination6 (wire d.packet.val)) d.specific
  bytes_eq : r.bytes = slice (wire d.packet.val) d.start.val (d.end.val - d.start.val)
  options_eq : r.options = extensionHeaders6 (wire d.packet.val) d.start.val
  tos_eq : r.tos = UInt8.ofNat (trafficClass6 (wire d.packet.val))
  reply_allowed_eq : r.replyAllowed = d.reply_allowed
  directed_broadcast_eq : r.directedBroadcast = d.directed_broadcast
  link_eq : r.link = (if d.link != .Unicast then .multicast else .unicast)
  source_directed_broadcast_eq : r.sourceDirectedBroadcast = d.source_directed_broadcast
  from_outside_eq : r.fromOutside = d.from_outside
  source_anycast_eq : r.sourceAnycast = d.source_anycast
  no_directed_broadcast : d.directed_broadcast = false
  classified : d.endpoints.delivery d.link d.directed_broadcast = ok d.delivery
  wire : RfcFormIpReading.ipDatagramWire d

theorem ReadDatagram6.fields {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {r : FictionetSpec.Ip.Host.Received}
    (h : ReadDatagram6 d r) : ReadDatagram6Fields d r := by
  obtain ⟨x_source_eq, x_destination_eq, x_specific_eq, x_bytes_eq, x_options_eq, x_tos_eq,
      x_reply_allowed_eq, x_directed_broadcast_eq, x_link_eq, x_source_directed_broadcast_eq,
      x_from_outside_eq, x_source_anycast_eq, x_no_directed_broadcast, x_classified, x_wire⟩ := h
  exact { source_eq := x_source_eq,
          destination_eq := x_destination_eq,
          specific_eq := x_specific_eq,
          bytes_eq := x_bytes_eq,
          options_eq := x_options_eq,
          tos_eq := x_tos_eq,
          reply_allowed_eq := x_reply_allowed_eq,
          directed_broadcast_eq := x_directed_broadcast_eq,
          link_eq := x_link_eq,
          source_directed_broadcast_eq := x_source_directed_broadcast_eq,
          from_outside_eq := x_from_outside_eq,
          source_anycast_eq := x_source_anycast_eq
          no_directed_broadcast := x_no_directed_broadcast
          classified := x_classified
          wire := x_wire }

theorem ReadDatagram6Fields.spec {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {r : FictionetSpec.Ip.Host.Received}
    (h : ReadDatagram6Fields d r) : ReadDatagram6 d r :=
  ⟨h.source_eq, h.destination_eq, h.specific_eq, h.bytes_eq, h.options_eq, h.tos_eq,
      h.reply_allowed_eq, h.directed_broadcast_eq, h.link_eq, h.source_directed_broadcast_eq,
      h.from_outside_eq, h.source_anycast_eq, h.no_directed_broadcast, h.classified, h.wire⟩

/-- `ReadError6 e r`, by name. -/
structure ReadError6Fields (e : fictionet_interface_datagrams.Errored (Slice U8))
    (r : FictionetSpec.Ip.Host.Error) : Prop where
  start_ge_40 : 40 ≤ e.start.val
  upper_ge : e.start.val + 8 ≤ e.upper.val
  upper_le_end : e.upper.val ≤ e.end.val
  end_eq : e.end.val = e.packet.length
  version_6 : byteAt (wire e.packet.val) 0 / 16 = 6
  ipv6_eq : r.control.ipv6 = true
  source_eq : r.control.source = source6 (wire e.packet.val)
  destination_eq : r.control.destination = destination6 (wire e.packet.val)
  hop_limit_eq : r.control.hopLimit = e.hop_limit.val
  fragment_header_eq : r.control.fragmentHeader = e.fragment_header
  header_eq : r.control.header = slice (wire e.packet.val) 0 e.start.val
  spec_dest_eq : r.control.specDest = specOf (destination6 (wire e.packet.val)) e.specific
  bytes_eq : r.control.bytes = (slice (wire e.packet.val) e.start.val (e.end.val - e.start.val))
  protocol_eq : r.protocol = e.protocol.val
  original_header_eq : r.originalHeader = slice (wire e.packet.val) (e.start.val + 8) (e.upper.val - (e.start.val + 8))
  quoted_eq : r.quoted = slice (wire e.packet.val) e.upper.val (e.end.val - e.upper.val)
  message_eq : r.message = .v6 (icmp6Message (slice (wire e.packet.val) e.start.val (e.end.val - e.start.val)))
  coherent : RfcFormIpReading.ipCoherentError e
  wire : RfcFormIpReading.ipErroredWire e

theorem ReadError6.fields {e : fictionet_interface_datagrams.Errored (Slice U8)}
    {r : FictionetSpec.Ip.Host.Error}
    (h : ReadError6 e r) : ReadError6Fields e r := by
  obtain ⟨x_start_ge_40, x_upper_ge, x_upper_le_end, x_end_eq, x_version_6, x_ipv6_eq, x_source_eq,
      x_destination_eq, x_hop_limit_eq, x_fragment_header_eq, x_header_eq, x_spec_dest_eq,
      x_bytes_eq, x_protocol_eq, x_original_header_eq, x_quoted_eq, x_message_eq, x_coherent, x_wire⟩ := h
  exact { start_ge_40 := x_start_ge_40,
          upper_ge := x_upper_ge,
          upper_le_end := x_upper_le_end,
          end_eq := x_end_eq,
          version_6 := x_version_6,
          ipv6_eq := x_ipv6_eq,
          source_eq := x_source_eq,
          destination_eq := x_destination_eq,
          hop_limit_eq := x_hop_limit_eq,
          fragment_header_eq := x_fragment_header_eq,
          header_eq := x_header_eq,
          spec_dest_eq := x_spec_dest_eq,
          bytes_eq := x_bytes_eq,
          protocol_eq := x_protocol_eq,
          original_header_eq := x_original_header_eq,
          quoted_eq := x_quoted_eq,
          message_eq := x_message_eq
          coherent := x_coherent
          wire := x_wire }

theorem ReadError6Fields.spec {e : fictionet_interface_datagrams.Errored (Slice U8)}
    {r : FictionetSpec.Ip.Host.Error}
    (h : ReadError6Fields e r) : ReadError6 e r :=
  ⟨h.start_ge_40, h.upper_ge, h.upper_le_end, h.end_eq, h.version_6, h.ipv6_eq, h.source_eq,
      h.destination_eq, h.hop_limit_eq, h.fragment_header_eq, h.header_eq, h.spec_dest_eq,
      h.bytes_eq, h.protocol_eq, h.original_header_eq, h.quoted_eq, h.message_eq, h.coherent, h.wire⟩

/-- How an IPv6 `Up` record stands for `Whole.Up`. -/
def ReadUp6 :
    fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) →
    Whole.Up → Prop
  | .Upward (.Transport pr d), .upward (.transport pr' r) =>
      pr.val = pr' ∧ ReadDatagram6 d r
  | .Upward (.Error pr e), .upward (.error pr' r) =>
      pr.val = pr' ∧ ReadError6 e r
  | _, _ => False

/-! ## IPv6 address helpers and `Addressed6` -/

theorem multicast6_natBytes (x : Nat) (h : x < 2 ^ 128) :
    multicast6 (natBytes 16 x) = decide (x / 2 ^ 120 = 255) := by
  unfold multicast6
  rw [byte0_natBytes16 x h, Bool.eq_iff_iff]
  simp

theorem loopback6_natBytes (x : Nat) (h : x < 2 ^ 128) :
    loopback6 (natBytes 16 x) = decide (x = 1) := by
  have h1 : List.replicate 15 (0 : UInt8) ++ [1] = natBytes 16 1 := by decide
  unfold loopback6
  rw [h1]
  by_cases e : x = 1
  · subst e; simp
  · have hne : natBytes 16 x ≠ natBytes 16 1 := fun h' => e (natBytes16_inj x 1 h (by norm_num) h')
    simp [hne, e]

theorem unspecified6_natBytes (x : Nat) (h : x < 2 ^ 128) :
    unspecified6 (natBytes 16 x) = decide (x = 0) := by
  have h0 : List.replicate 16 (0 : UInt8) = natBytes 16 0 := by decide
  by_cases e : x = 0
  · subst e; simp only [unspecified6, decide_true]; decide
  · have hne : natBytes 16 x ≠ List.replicate 16 0 := by
      rw [h0]; exact fun h' => e (natBytes16_inj x 0 h (by norm_num) h')
    simp only [unspecified6, e, decide_false]
    rw [Bool.eq_false_iff]
    intro hall
    apply hne
    rw [List.eq_replicate_iff]
    refine ⟨length_natBytes 16 x, fun b hb => ?_⟩
    simpa using List.all_eq_true.mp hall b hb

theorem scopeZero6_natBytes (x : Nat) (h : x < 2 ^ 128) :
    scopeZero6 (natBytes 16 x) = (decide (x / 2 ^ 120 = 255) && decide (x / 2 ^ 112 % 256 % 16 = 0)) := by
  unfold scopeZero6
  rw [multicast6_natBytes x h, byte1_natBytes16 x h, Bool.eq_iff_iff]
  simp

private theorem natBytes_allNodes1 :
    natBytes 16 338958331222012082418099330867817086977 = allNodes1 := by decide

private theorem natBytes_allNodes2 :
    natBytes 16 338963523518870617245727861364146307073 = allNodes2 := by decide

theorem solicited_node_spec (a : U128) :
    v6.solicited_node a ⦃ r =>
      r.val = 338963523518870617245727861372719464448 + a.val % 2 ^ 24 ∧
      natBytes 16 r.val = solicitedOf a ⦄ := by
  unfold v6.solicited_node
  simp only [lift, bind_ok, WP.spec_ok]
  set r : U128 := 338963523518870617245727861372719464448#u128 ||| (a &&& 16777215#u128)
  have hm : (a &&& 16777215#u128).val = a.val % 2 ^ 24 := by
    rw [UScalar.val_and, show (16777215#u128 : U128).val = 2 ^ 24 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hrv : r.val = 338963523518870617245727861372719464448 + a.val % 2 ^ 24 := by
    rw [UScalar.val_or, hm]
    exact Ipv6Walk.lor_eq_add _ _ 24 (by norm_num) (Nat.mod_lt _ (by norm_num))
  refine ⟨hrv, ?_⟩
  apply List.ext_getElem
  · simp [solicitedOf]
  · intro i hi1 hi2
    have hi : i < 16 := by simpa using hi1
    have hgi : (natBytes 16 r.val)[i].toNat = byteAt (natBytes 16 r.val) i := by
      unfold byteAt; rw [List.getElem?_eq_getElem hi1]; rfl
    have hgs : (solicitedOf a)[i].toNat = byteAt (solicitedOf a) i := by
      unfold byteAt; rw [List.getElem?_eq_getElem hi2]; rfl
    apply UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq ?_)
    change (natBytes 16 r.val)[i].toNat = (solicitedOf a)[i].toNat
    rw [hgi, hgs, byteAt_natBytes 16 r.val i hi]
    by_cases h13 : i < 13
    · have hdiv : r.val / 256 ^ (15 - i) % 256 =
          338963523518870617245727861372719464448 / 256 ^ (15 - i) % 256 := by
        rw [hrv]
        have h24 : 2 ^ 24 ∣ 256 ^ (15 - i) := by
          have : 256 ^ (15 - i) = 2 ^ (8 * (15 - i)) := by
            rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← Nat.pow_mul]
          rw [this]; exact Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨k, hk⟩ := h24
        have hq : 338963523518870617245727861372719464448 =
            (338963523518870617245727861372719464448 / 2 ^ 24) * 2 ^ 24 := by norm_num
        have hlt : a.val % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by norm_num)
        have hpos : 0 < k := by
          cases k with
          | zero => simp at hk
          | succ k' => omega
        have : (338963523518870617245727861372719464448 + a.val % 2 ^ 24) / (2 ^ 24 * k) =
            338963523518870617245727861372719464448 / (2 ^ 24 * k) := by
          rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          congr 1; omega
        rw [hk, this]
      rw [hdiv]
      unfold solicitedOf
      rw [byteAt_append_left _ _ i (by simp; omega)]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
          i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · unfold solicitedOf
      have hge : 13 ≤ i := by omega
      have hba : byteAt ([255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] ++ (natBytes 16 a.val).drop 13) i =
          byteAt (natBytes 16 a.val) i := by
        unfold byteAt
        rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
        simp [show 13 + (i - 13) = i by omega]
      rw [hba, byteAt_natBytes 16 a.val i hi, hrv]
      have h13_cases : i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases h13_cases with rfl | rfl | rfl <;> omega

theorem multicast_spec (a : U128) :
    v6.multicast a ⦃ b => b = multicast6 (natBytes 16 a.val) ⦄ := by
  unfold v6.multicast
  step as ⟨sh, hsh, _⟩
  rw [multicast6_natBytes a.val (u128_lt a)]
  have hshv : sh.val = a.val / 2 ^ 120 := by rw [hsh, Nat.shiftRight_eq_div_pow]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact ⟨fun e => by rw [← hshv, e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [hshv, e]; rfl)⟩

theorem source_ok_spec (s : U128) :
    v6.source_ok s ⦃ b =>
      (b = true ↔ multicast6 (natBytes 16 s.val) = false ∧ loopback6 (natBytes 16 s.val) = false) ⦄ := by
  unfold v6.source_ok
  step as ⟨sh, hsh, _⟩
  rw [multicast6_natBytes s.val (u128_lt s), loopback6_natBytes s.val (u128_lt s)]
  have hshv : sh.val = s.val / 2 ^ 120 := by rw [hsh, Nat.shiftRight_eq_div_pow]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => h1 (UScalar.eq_of_val_eq (by rw [hshv, e]; rfl)),
      fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun e => h1 (by rw [← hshv, e]; rfl), fun e => h2 (by rw [e]; rfl)⟩

private theorem for_us6_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (none6 : ∀ a, v6.Host.any_ip_ours6 mem host a = ok false)
    (hg6_le : host.groups6_len.val ≤ 8)
    (d : U128) (s : Slice Cidr6) (hle : host.v6_len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), host.v6_len.val - k.val ≤ n →
      v6.Host.for_us6_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max
        host.routes4_len host.routes6_len host.now host.last4_until host.last6_until
        host.routes4 host.routes6 host.want_wake host.redirect4_src host.redirect4_dst
        host.redirect4_tos host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
        host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident4_wake host.link_mtu6 host.six host.acquiring4 host.pmtu4 host.address_limits host.route_limits d s k ⦃ b =>
        b = (((s.val.take host.v6_len.val).drop k.val).any
              (fun c => (natBytes 16 d.val == natBytes 16 c.address.val) ||
                (natBytes 16 d.val == solicitedOf c.address)) ||
             (decide (d.val / 2 ^ 120 = 255) &&
              (host.groups6.val.take host.groups6_len.val).any (fun g => decide (g = d)))) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [v6.Host.for_us6_loop]
    have hge : ¬ k < host.v6_len := by scalar_tac
    simp only [hge, ↓reduceIte]
    have hnil : (s.val.take host.v6_len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    step as ⟨sh, hsh, _⟩
    have hshv : sh.val = d.val / 2 ^ 120 := by rw [hsh, Nat.shiftRight_eq_div_pow]
    by_cases h255 : sh = 255#u128
    · simp only [h255, ↓reduceIte]
      have hd255 : d.val / 2 ^ 120 = 255 := by rw [← hshv, h255]; rfl
      obtain ⟨b2, hb2_ok, hb2⟩ := ok_of_spec (host_has_group6_spec mem host d hg6_le)
      change (do let b2 ← Host.has_group6 mem host d; if b2 then ok true else if host.config.any_ip then v6.Host.any_ip_ours6 mem host d else ok false) ⦃ _ ⦄
      rw [hb2_ok, bind_ok]
      by_cases hb2t : b2 = true
      · simp only [hb2t, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or, hd255, decide_true, Bool.true_and]
        rw [← hb2, hb2t]
      · simp only [hb2t, Bool.false_eq_true, none6 d, ite_self, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or, hd255, decide_true, Bool.true_and]
        rw [← hb2]; exact (Bool.eq_false_iff.mpr hb2t).symm
    · simp only [h255, none6 d, ite_self, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or]
      have hne255 : d.val / 2 ^ 120 ≠ 255 := fun e => h255 (UScalar.eq_of_val_eq (by rw [hshv, e]; rfl))
      simp only [hne255, decide_false, Bool.false_and]
  | succ n ih =>
    intro k hk
    rw [v6.Host.for_us6_loop]
    by_cases hlt : k < host.v6_len
    · simp only [hlt, ↓reduceIte]
      have hkv : k.val < host.v6_len.val := by scalar_tac
      have hks : k.val < s.length := by omega
      step with Slice.index_usize_spec s k hks as ⟨c, hc⟩
      step with solicited_node_spec c.address as ⟨sol, hsolv, hsolb⟩
      have hdrop : (s.val.take host.v6_len.val).drop k.val =
          c :: (s.val.take host.v6_len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [List.length_take]; simp only [Slice.length] at hle; omega)]
        congr 1; rw [List.getElem_take, hc]
      have hmatch : ((c.address = d) || (sol = d)) =
          ((natBytes 16 d.val == natBytes 16 c.address.val) || (natBytes 16 d.val == solicitedOf c.address)) := by
        rw [← hsolb, Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (h1 | h2)
          · exact Or.inl (UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) h1).symm)
          · exact Or.inr (UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) h2).symm)
      by_cases hhit : ((c.address = d) || (sol = d)) = true
      · simp only [hhit, ↓reduceIte, WP.spec_ok, hdrop, List.any_cons]
        rw [← hmatch, hhit]; rfl
      · simp only [hhit]
        have hf : ((c.address = d) || (sol = d)) = false := Bool.eq_false_iff.mpr hhit
        obtain ⟨k1, hk1_ok, hk1⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have hk1' : k1.val = k.val + 1 := by simpa [show (1#usize : Usize).val = 1 from rfl] using hk1
        rw [hk1_ok, bind_ok]
        refine WP.spec_mono (ih k1 (by omega)) ?_
        intro b hb
        rw [hb, hdrop, List.any_cons, ← hmatch, hf, Bool.false_or, hk1']
    · simp only [hlt, ↓reduceIte]
      have hge : host.v6_len.val ≤ k.val := by scalar_tac
      have hnil : (s.val.take host.v6_len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
      step as ⟨sh, hsh, _⟩
      have hshv : sh.val = d.val / 2 ^ 120 := by rw [hsh, Nat.shiftRight_eq_div_pow]
      by_cases h255 : sh = 255#u128
      · simp only [h255, ↓reduceIte]
        have hd255 : d.val / 2 ^ 120 = 255 := by rw [← hshv, h255]; rfl
        obtain ⟨b2, hb2_ok, hb2⟩ := ok_of_spec (host_has_group6_spec mem host d hg6_le)
        change (do let b2 ← Host.has_group6 mem host d; if b2 then ok true else if host.config.any_ip then v6.Host.any_ip_ours6 mem host d else ok false) ⦃ _ ⦄
        rw [hb2_ok, bind_ok]
        by_cases hb2t : b2 = true
        · simp only [hb2t, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or, hd255, decide_true, Bool.true_and]
          rw [← hb2, hb2t]
        · simp only [hb2t, Bool.false_eq_true, none6 d, ite_self, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or, hd255, decide_true, Bool.true_and]
          rw [← hb2]; exact (Bool.eq_false_iff.mpr hb2t).symm
      · simp only [h255, none6 d, ite_self, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or]
        have hne255 : d.val / 2 ^ 120 ≠ 255 := fun e => h255 (UScalar.eq_of_val_eq (by rw [hshv, e]; rfl))
        simp only [hne255, decide_false, Bool.false_and]

theorem for_us6_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (d : U128) :
    v6.Host.for_us6 mem s.host d ⦃ b =>
      b = ((hostOf c e4 e6 g4 g6).own6 (natBytes 16 d.val) || (hostOf c e4 e6 g4 g6).groups6 (natBytes 16 d.val)) ⦄ := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  have hg6_le := hinv.groups6Len
  have hg6_eq := hinv.groups6Take
  unfold v6.Host.for_us6
  have hall1 : (d = v6.ALL_NODES_1) ↔ natBytes 16 d.val = allNodes1 := by
    rw [← natBytes_allNodes1]
    have hc1 : v6.ALL_NODES_1.val = 338958331222012082418099330867817086977 := by unfold v6.ALL_NODES_1; rfl
    exact ⟨fun e => by rw [e, hc1], fun e => UScalar.eq_of_val_eq (by
      rw [hc1]; exact natBytes16_inj _ _ (u128_lt d) (by norm_num) e)⟩
  have hall2 : (d = v6.ALL_NODES_2) ↔ natBytes 16 d.val = allNodes2 := by
    rw [← natBytes_allNodes2]
    have hc2 : v6.ALL_NODES_2.val = 338963523518870617245727861364146307073 := by unfold v6.ALL_NODES_2; rfl
    exact ⟨fun e => by rw [e, hc2], fun e => UScalar.eq_of_val_eq (by
      rw [hc2]; exact natBytes16_inj _ _ (u128_lt d) (by norm_num) e)⟩
  by_cases ha : ((d = v6.ALL_NODES_1) || (d = v6.ALL_NODES_2)) = true
  · simp only [ha, ↓reduceIte, WP.spec_ok, hostOf_own6, hostOf_groups6]
    simp only [Bool.or_eq_true, decide_eq_true_eq, hall1, hall2] at ha
    rcases ha with h1 | h2
    · simp [h1]
    · simp [h2]
  · simp only [ha, hs6, bind_ok]
    have hna : natBytes 16 d.val ≠ allNodes1 ∧ natBytes 16 d.val ≠ allNodes2 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, hall1, hall2, not_or] at ha
      exact ha
    refine WP.spec_mono (for_us6_loop_spec mem s.host hinv.none_taken6
      hg6_le d s6 hs6le s.host.v6_len.val 0#usize (by simp)) ?_
    intro b hb
    rw [hb, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, hs6eq, hg6_eq, hostOf_own6, hostOf_groups6]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq, hna.1, hna.2, false_or]
    constructor
    · rintro (⟨x, hx, h1 | h2⟩ | ⟨_, g, hg, rfl⟩)
      · exact Or.inl ⟨x, hx, h1⟩
      · exact Or.inr (Or.inl ⟨x, hx, h2⟩)
      · exact Or.inr (Or.inr ⟨g, hg, rfl⟩)
    · rintro (⟨x, hx, h1⟩ | (⟨x, hx, h2⟩ | ⟨g, hg, hgd⟩))
      · exact Or.inl ⟨x, hx, Or.inl h1⟩
      · exact Or.inl ⟨x, hx, Or.inr h2⟩
      · have hgd' : g = d := UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) hgd).symm
        subst hgd'
        exact Or.inr ⟨(hinv.cfgOk.groups6_ok g hg).1, g, hg, rfl⟩

theorem addressed6_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6) (P : List UInt8) :
    Addressed6 (hostOf c e4 e6 g4 g6) P ↔
      (multicast6 (source6 P) = false ∧ loopback6 (source6 P) = false) ∧
      ((hostOf c e4 e6 g4 g6).own6 (destination6 P) || (hostOf c e4 e6 g4 g6).groups6 (destination6 P)) = true := by
  have hv6 := hok.addrs6_ok
  have hg6 := hok.groups6_ok
  constructor
  · intro haddr
    have hf := haddr.fields
    have hdg := hf.dst_ours; have hms := hf.src_not_multicast; have hls := hf.src_not_loopback
    refine ⟨⟨hms, hls⟩, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hdg ⊢
    rcases hdg with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨⟨hms, hls⟩, hdg⟩
    simp only [Bool.or_eq_true] at hdg
    rcases hdg with hown | hgrp
    · rw [hostOf_own6] at hown
      simp only [List.any_eq_true, beq_iff_eq] at hown
      obtain ⟨e, he, hde⟩ := hown
      obtain ⟨_, hnm, _, hnl⟩ := hv6 e he
      have hnlb : loopback6 (destination6 P) = false := by
        rw [hde, loopback6_natBytes _ (u128_lt _)]; simp [hnl]
      have hnmc : multicast6 (destination6 P) = false := by
        rw [hde, multicast6_natBytes _ (u128_lt _)]; exact decide_eq_false hnm
      have hnsz : scopeZero6 (destination6 P) = false := by
        unfold scopeZero6; rw [hnmc]; rfl
      refine Addressed6Fields.spec
        { dst_not_loopback := hnlb, dst_ours := ?_, src_not_multicast := hms,
          src_not_loopback := hls, dst_scope_nonzero := hnsz }
      rw [hostOf_own6]; simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact Or.inl ⟨e, he, hde⟩
    · rw [hostOf_groups6] at hgrp
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hgrp
      rcases hgrp with ((h1 | h2) | ⟨e, he, hs⟩) | ⟨g, hg, hgd⟩
      · refine Addressed6Fields.spec
          { dst_not_loopback := by rw [h1]; decide, dst_ours := ?_, src_not_multicast := hms,
            src_not_loopback := hls, dst_scope_nonzero := by rw [h1]; decide }
        rw [h1, hostOf_groups6]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact Or.inr ⟨by decide, Or.inl (Or.inl (Or.inl trivial))⟩
      · refine Addressed6Fields.spec
          { dst_not_loopback := by rw [h2]; decide, dst_ours := ?_, src_not_multicast := hms,
            src_not_loopback := hls, dst_scope_nonzero := by rw [h2]; decide }
        rw [h2, hostOf_groups6]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact Or.inr ⟨by decide, Or.inl (Or.inl (Or.inr trivial))⟩
      · have hsol_b0 : byteAt (solicitedOf e.address) 0 = 255 := rfl
        have hsol_b1 : byteAt (solicitedOf e.address) 1 = 2 := rfl
        have hsol_mc : multicast6 (solicitedOf e.address) = true := by unfold multicast6; rw [hsol_b0]; rfl
        have hsol_sz : scopeZero6 (solicitedOf e.address) = false := by unfold scopeZero6; rw [hsol_mc, hsol_b1]; rfl
        have hsol_lb : loopback6 (solicitedOf e.address) = false := by
          unfold loopback6; rw [beq_eq_false_iff_ne]; intro heq
          have hb0 := congrArg (fun l => byteAt l 0) heq; rw [hsol_b0] at hb0
          have : byteAt (List.replicate 15 (0 : UInt8) ++ [1]) 0 = 0 := rfl; omega
        refine Addressed6Fields.spec
          { dst_not_loopback := by rw [hs]; exact hsol_lb, dst_ours := ?_, src_not_multicast := hms,
            src_not_loopback := hls, dst_scope_nonzero := by rw [hs]; exact hsol_sz }
        rw [hs, hostOf_groups6]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
        exact Or.inr ⟨hsol_mc, Or.inl (Or.inr ⟨e, he, rfl⟩)⟩
      · obtain ⟨hg_mc, hg_sc, _⟩ := hg6 g hg
        have hmc_g : multicast6 (natBytes 16 g.val) = true := by
          rw [multicast6_natBytes _ (u128_lt _)]; exact decide_eq_true hg_mc
        have hlb_g : loopback6 (natBytes 16 g.val) = false := by
          rw [loopback6_natBytes _ (u128_lt _)]; exact decide_eq_false (by omega)
        have hsz_g : scopeZero6 (natBytes 16 g.val) = false := by
          rw [scopeZero6_natBytes _ (u128_lt _)]
          have h1 : g.val / 2 ^ 112 % 256 % 16 ≠ 0 := by omega
          simp only [hg_mc, decide_true, Bool.true_and, h1, decide_false]
        refine Addressed6Fields.spec
          { dst_not_loopback := by rw [hgd]; exact hlb_g, dst_ours := ?_, src_not_multicast := hms,
            src_not_loopback := hls, dst_scope_nonzero := by rw [hgd]; exact hsz_g }
        rw [hgd, hostOf_groups6]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
        exact Or.inr ⟨hmc_g, Or.inr ⟨g, hg, rfl⟩⟩

/-- A stored packet's source legality is unchanged by configuration.
Current destination admission can be supplied by a newly admitted packet
with the same destination. -/
theorem addressed6_of_source_and_current_destination (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (hok : ConfigOk c e4 e6 g4 g6)
    (stored current : Bytes)
    (sourceLegal : multicast6 (source6 stored) = false ∧ loopback6 (source6 stored) = false)
    (isAdmitted : Addressed6 (hostOf c e4 e6 g4 g6) current)
    (sameDestination : destination6 stored = destination6 current) :
    Addressed6 (hostOf c e4 e6 g4 g6) stored := by
  apply (addressed6_iff c e4 e6 g4 g6 hok stored).mpr
  refine ⟨sourceLegal, ?_⟩
  rw [sameDestination]
  have currentDestination := isAdmitted.fields.dst_ours
  simp only [Bool.or_eq_true, Bool.and_eq_true] at currentDestination ⊢
  rcases currentDestination with own | ⟨_, group⟩
  · exact Or.inl own
  · exact Or.inr group


theorem addressed6_of_current_destination (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (hok : ConfigOk c e4 e6 g4 g6)
    (storedCfg : HostConfig) (stored current : Bytes)
    (wasAdmitted : Addressed6 storedCfg stored)
    (isAdmitted : Addressed6 (hostOf c e4 e6 g4 g6) current)
    (sameDestination : destination6 stored = destination6 current) :
    Addressed6 (hostOf c e4 e6 g4 g6) stored :=
  addressed6_of_source_and_current_destination c e4 e6 g4 g6 hok stored current
    ⟨wasAdmitted.fields.src_not_multicast, wasAdmitted.fields.src_not_loopback⟩ isAdmitted sameDestination


/-- Address admission implies these packet facts independently of later
address or route changes. No current ownership is concluded here. -/
theorem addressed6_static_dst_props (cfg : HostConfig) (p : Bytes) (h40 : 40 ≤ p.length)
    (haddr : Addressed6 cfg p) :
    v6Dst p ≠ 1 ∧ ¬ (v6IsMulticast (v6Dst p) = true ∧ v6MulticastScope (v6Dst p) = 0) := by
  have hdst_eq : destination6 p = natBytes 16 (v6Dst p) := destination6_eq p h40
  have hdst_lt : v6Dst p < 2 ^ 128 := by unfold v6Dst; exact IpLayerWire.beNat_lt p 24 16
  have hnlb_d := haddr.fields.dst_not_loopback; have hnsc0_d := haddr.fields.dst_scope_nonzero
  constructor
  · rw [hdst_eq, loopback6_natBytes _ hdst_lt] at hnlb_d
    exact of_decide_eq_false hnlb_d
  · rw [hdst_eq, scopeZero6_natBytes _ hdst_lt] at hnsc0_d
    rintro ⟨hm, h0⟩
    unfold v6IsMulticast at hm
    unfold v6MulticastScope at h0
    simp only [decide_eq_true_eq] at hm
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnsc0_d
    rcases hnsc0_d with h1 | h2
    · exact h1 hm
    · exact h2 (by omega)


theorem addressed6_dst_props (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6) (p : Bytes) (h40 : 40 ≤ p.length)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) p) :
    v6Dst p ≠ 1 ∧
    ¬ (v6IsMulticast (v6Dst p) = true ∧ v6MulticastScope (v6Dst p) = 0) ∧
    Ipv6DestinedForNode (nodeAddresses (hostOf c e4 e6 g4 g6)) true (BitVec.ofNat 128 (v6Dst p)) := by
  have hdst_eq : destination6 p = natBytes 16 (v6Dst p) := destination6_eq p h40
  have hdst_lt : v6Dst p < 2 ^ 128 := by unfold v6Dst; exact IpLayerWire.beNat_lt p 24 16
  have hbv_nat : (BitVec.ofNat 128 (v6Dst p)).toNat = v6Dst p := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdst_lt]
  obtain ⟨hne1, hnsc0⟩ := addressed6_static_dst_props (hostOf c e4 e6 g4 g6) p h40 haddr
  have hd := haddr.fields.dst_ours
  refine ⟨hne1, hnsc0, ?_⟩
  unfold Ipv6DestinedForNode; dsimp only; rw [hbv_nat]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hd
  have hne0 : v6Dst p ≠ v6Unspecified := by
    rcases hd with hown | ⟨hmc, _⟩
    · rw [hostOf_own6] at hown; simp only [List.any_eq_true, beq_iff_eq] at hown
      obtain ⟨e, he, hde⟩ := hown
      have hnz := (hok.addrs6_ok e he).2.2.1
      intro h0; rw [hdst_eq, h0] at hde
      exact hnz (natBytes16_inj e.address.val 0 (u128_lt _) (by norm_num) hde.symm)
    · rw [hdst_eq, multicast6_natBytes _ hdst_lt] at hmc
      have h255 := of_decide_eq_true hmc
      intro h0; rw [h0] at h255; simp [v6Unspecified] at h255
  refine ⟨hne0, fun ⟨_, h1⟩ => hne1 h1, hnsc0, ?_⟩
  rcases hd with hown | ⟨hmc, hgrp⟩
  · left
    show (hostOf c e4 e6 g4 g6).own6 (natBytes 16 (BitVec.ofNat 128 (v6Dst p)).toNat) = true
    rw [hbv_nat, ← hdst_eq]; exact hown
  · right; right
    refine ⟨?_, Or.inl ?_⟩
    · rw [hdst_eq, multicast6_natBytes _ hdst_lt] at hmc; exact hmc
    · show (hostOf c e4 e6 g4 g6).groups6 (natBytes 16 (BitVec.ofNat 128 (v6Dst p)).toNat) = true
      rw [hbv_nat, ← hdst_eq]; exact hgrp

/-! ## `protocolConfig6` = `Ipv6Walk.C`, `quotedUpper` = `chainUpperAt`, `walkChain` ↔ `walkFrom` -/

theorem upperHeaderSize_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (nh : Nat) (b : Bytes) :
    upperHeaderSize (protocolConfig6 (hostOf c e4 e6 g4 g6)) nh b = upperHeaderSize Ipv6Walk.C nh b := by
  unfold upperHeaderSize protocolConfig6 hostOf RfcFormIpReading.ipHostOf Ipv6Walk.C
  dsimp only
  split_ifs <;> first | rfl | omega

theorem chainHeaderSize_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (nh : Nat) (b : Bytes) :
    chainHeaderSize (protocolConfig6 (hostOf c e4 e6 g4 g6)) nh b = chainHeaderSize Ipv6Walk.C nh b := by
  refine v6_bytes_strong_rec (P := fun b => ∀ nh,
    chainHeaderSize (protocolConfig6 (hostOf c e4 e6 g4 g6)) nh b = chainHeaderSize Ipv6Walk.C nh b) (fun b ih => ?_) b nh
  intro nh
  conv_lhs => rw [chainHeaderSize.eq_def]
  conv_rhs => rw [chainHeaderSize.eq_def]
  by_cases h59 : nh = nhNoNext
  · rw [v6_if_t h59, v6_if_t h59]
  · rw [v6_if_f h59]; try rw [v6_if_f h59]
    by_cases hext : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth
    · rw [v6_if_t hext]; try rw [v6_if_t hext]
      by_cases hl2 : b.length < 2
      · rw [v6_if_t hl2]; try rw [v6_if_t hl2]
      · rw [v6_if_f hl2]; try rw [v6_if_f hl2]
        by_cases hah : nh = nhAuth ∧ (extSize nh (byteAt b 1) < 12 ∨ extSize nh (byteAt b 1) % 8 ≠ 0)
        · rw [v6_if_t hah]; try rw [v6_if_t hah]
        · rw [v6_if_f hah]; try rw [v6_if_f hah]
          by_cases hfit : extSize nh (byteAt b 1) ≤ b.length
          · rw [v6_dif_t hfit]; try rw [v6_dif_t hfit]
            have hpos := extSize_pos nh (byteAt b 1)
            rw [ih (b.drop (extSize nh (byteAt b 1))) (by simp [List.length_drop]; omega)]
          · rw [v6_dif_f hfit]; try rw [v6_dif_f hfit]
    · rw [v6_if_f hext, v6_if_f hext, upperHeaderSize_hostOf]

theorem chainComplete_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (nh : Nat) (b : Bytes) :
    chainComplete (protocolConfig6 (hostOf c e4 e6 g4 g6)) nh b = chainComplete Ipv6Walk.C nh b := by
  unfold chainComplete
  rw [chainHeaderSize_hostOf]

theorem walkOptions_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (isHbh : Bool) (hdrPos basePl pos : Nat) (b : Bytes) :
    walkOptions (protocolConfig6 (hostOf c e4 e6 g4 g6)) isHbh hdrPos basePl pos b =
      walkOptions Ipv6Walk.C isHbh hdrPos basePl pos b := by
  refine v6_bytes_strong_rec (P := fun b => ∀ pos,
    walkOptions (protocolConfig6 (hostOf c e4 e6 g4 g6)) isHbh hdrPos basePl pos b =
      walkOptions Ipv6Walk.C isHbh hdrPos basePl pos b) (fun b ih => ?_) b pos
  intro pos
  rw [walkOptions.eq_def, walkOptions.eq_def]
  cases b with
  | nil => rfl
  | cons t rest =>
    dsimp only
    by_cases ht0 : t.toNat = 0
    · simp only [ht0, ↓reduceIte]; rw [ih rest (by simp)]
    · simp only [ht0, ↓reduceIte]
      cases rest with
      | nil => rfl
      | cons len data =>
        dsimp only
        by_cases hgt : len.toNat > data.length
        · simp only [hgt, ↓reduceIte]
        · simp only [hgt, ↓reduceIte]
          have hrec := ih (data.drop len.toNat) (by simp; omega) (pos + 2 + len.toNat)
          have hopt : (protocolConfig6 (hostOf c e4 e6 g4 g6)).recognizesOption t.toNat =
              Ipv6Walk.C.recognizesOption t.toNat := rfl
          simp only [hrec, hopt]

theorem walkChain_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (pl nh nhPos : Nat) (fromHdr : Bool) (pos : Nat) (l : Bytes) (basePl : Nat) :
    walkChain (protocolConfig6 (hostOf c e4 e6 g4 g6)) pl nh nhPos fromHdr pos l basePl =
      walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl := by
  refine v6_bytes_strong_rec (P := fun l => ∀ nh nhPos fromHdr pos,
    walkChain (protocolConfig6 (hostOf c e4 e6 g4 g6)) pl nh nhPos fromHdr pos l basePl =
      walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl) (fun l ih => ?_) l nh nhPos fromHdr pos
  intro nh nhPos fromHdr pos
  conv_lhs => rw [walkChain.eq_def]
  conv_rhs => rw [walkChain.eq_def]
  by_cases h59 : nh = nhNoNext
  · rw [v6_if_t h59, v6_if_t h59]
  · rw [v6_if_f h59, v6_if_f h59]
    by_cases h0f : nh = nhHopByHop ∧ ¬ fromHdr
    · rw [v6_if_t h0f, v6_if_t h0f]
    · rw [v6_if_f h0f, v6_if_f h0f]
      by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
      · rw [v6_if_t hext, v6_if_t hext]
        by_cases hl2 : l.length < 2
        · rw [v6_if_t hl2, v6_if_t hl2]
        · rw [v6_if_f hl2, v6_if_f hl2]
          by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
          · rw [v6_dif_t hfit, v6_dif_t hfit]
            have hrec := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
              (byteAt l 0) pos false (pos + (8 + 8 * byteAt l 1))
            dsimp only; rw [hrec, walkOptions_hostOf]
          · rw [v6_dif_f hfit, v6_dif_f hfit]
      · rw [v6_if_f hext, v6_if_f hext]
        by_cases h44 : nh = nhFragment
        · rw [v6_if_t h44, v6_if_t h44]
          by_cases hpl : pl > 65535
          · rw [v6_if_t hpl, v6_if_t hpl]
          · rw [v6_if_f hpl, v6_if_f hpl]
            by_cases hl8 : l.length < 8
            · rw [v6_dif_t hl8, v6_dif_t hl8]
            · rw [v6_dif_f hl8, v6_dif_f hl8]
              by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
              · rw [v6_if_t h00, v6_if_t h00]
              · rw [v6_if_f h00, v6_if_f h00]
                by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ (be16 l 2 % 2 = 1)
                · rw [v6_if_t hatom, v6_if_t hatom]
                  have hrec := ih (l.drop 8) (by simp [List.length_drop]; omega)
                    (byteAt l 0) pos false (pos + 8)
                  dsimp only; rw [hrec]
                · rw [v6_if_f hatom, v6_if_f hatom]
                  simp only [chainComplete_hostOf]
        · rw [v6_if_f h44, v6_if_f h44]
          by_cases h51 : nh = nhAuth
          · rw [v6_if_t h51, v6_if_t h51]
          · rw [v6_if_f h51, v6_if_f h51]
            by_cases h50 : nh = 50
            · rw [v6_if_t h50, v6_if_t h50]
            · rw [v6_if_f h50, v6_if_f h50]
              have hrec_l : (nh = nhIcmpv6 ∨ (protocolConfig6 (hostOf c e4 e6 g4 g6)).recognizesUpper nh = true) := by
                by_cases h58 : nh = nhIcmpv6
                · exact Or.inl h58
                · right
                  simp only [protocolConfig6, hostOf, RfcFormIpReading.ipHostOf, decide_eq_true_eq]
                  exact ⟨h58, h50, h51⟩
              have hrec_r : (nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true) := Or.inr rfl
              rw [v6_if_t hrec_l, v6_if_t hrec_r]

theorem ipv6Walk_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (b : Bytes) :
    ipv6Walk (protocolConfig6 (hostOf c e4 e6 g4 g6)) b = ipv6Walk Ipv6Walk.C b := by
  unfold ipv6Walk
  split_ifs
  · rw [walkOptions_hostOf]
  · rfl
  · rw [walkChain_hostOf]

theorem earlyHbhError_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (b : Bytes) :
    v6EarlyHbhError (protocolConfig6 (hostOf c e4 e6 g4 g6)) b = v6EarlyHbhError Ipv6Walk.C b := by
  unfold v6EarlyHbhError
  split_ifs
  · rw [walkOptions_hostOf]
  · rfl

theorem ipv6Meaning_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (b : Bytes) :
    ipv6Meaning (protocolConfig6 (hostOf c e4 e6 g4 g6)) b = ipv6Meaning Ipv6Walk.C b := by
  unfold ipv6Meaning
  rw [ipv6Walk_hostOf]

theorem ipv6HasError_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (b : Bytes) (e : Ipv6Error) :
    Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) b e ↔ Ipv6HasError Ipv6Walk.C b e := by
  cases e <;> simp [Ipv6HasError, ipv6Walk_hostOf, earlyHbhError_hostOf]

/-! ## `quotedUpper` = `chainUpperAt` -/

theorem chainUpperAt_shift (nh pos k : Nat) (l : Bytes) :
    chainUpperAt nh (pos + k) l = (chainUpperAt nh pos l).map (fun p => (p.1, p.2 + k)) := by
  refine v6_bytes_strong_rec (P := fun l => ∀ nh pos,
    chainUpperAt nh (pos + k) l = (chainUpperAt nh pos l).map (fun p => (p.1, p.2 + k))) (fun l ih => ?_) l nh pos
  intro nh pos
  conv_lhs => rw [chainUpperAt.eq_def]
  conv_rhs => rw [chainUpperAt.eq_def]
  by_cases h1 : nh = nhNoNext ∨ nh = 50
  · rw [v6_if_t h1]; try rw [v6_if_t h1]; rfl
  · rw [v6_if_f h1]; try rw [v6_if_f h1]
    by_cases h2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth
    · rw [v6_if_t h2]; try rw [v6_if_t h2]
      by_cases h3 : l.length < 2
      · rw [v6_if_t h3]; try rw [v6_if_t h3]; rfl
      · rw [v6_if_f h3]; try rw [v6_if_f h3]
        by_cases h4 : nh = nhFragment ∧ be16 l 2 / 8 ≠ 0
        · rw [v6_if_t h4]; try rw [v6_if_t h4]; rfl
        · rw [v6_if_f h4]; try rw [v6_if_f h4]
          by_cases h5 : nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0)
          · rw [v6_if_t h5]; try rw [v6_if_t h5]; rfl
          · rw [v6_if_f h5]; try rw [v6_if_f h5]
            by_cases h6 : extSize nh (byteAt l 1) ≤ l.length
            · rw [v6_dif_t h6]; try rw [v6_dif_t h6]
              have hpos := extSize_pos nh (byteAt l 1)
              rw [show pos + k + extSize nh (byteAt l 1) = (pos + extSize nh (byteAt l 1)) + k by omega]
              exact ih (l.drop (extSize nh (byteAt l 1))) (by simp [List.length_drop]; omega) _ _
            · rw [v6_dif_f h6]; try rw [v6_dif_f h6]; rfl
    · rw [v6_if_f h2]; try rw [v6_if_f h2]; rfl

theorem quotedUpper_eq_chainUpperAt (b : Bytes) :
    ∀ (fuel nh pos : Nat), b.length - pos < fuel → pos ≤ b.length →
      quotedUpper fuel b nh pos = chainUpperAt nh pos (b.drop pos) := by
  intro fuel
  induction fuel with
  | zero => intro nh pos h; omega
  | succ f ih =>
    intro nh pos hfuel hle
    rw [quotedUpper, chainUpperAt.eq_def]
    have hdl : (b.drop pos).length = b.length - pos := List.length_drop
    have hb_drop : ∀ j, byteAt (b.drop pos) j = byteAt b (pos + j) := fun j => by
      simp [byteAt, List.getElem?_drop]
    have hbe16_drop : ∀ j, be16 (b.drop pos) j = be16 b (pos + j) := fun j => by
      simp only [Ipv6Walk.be16_eq, hb_drop, Nat.add_assoc]
    by_cases hstop : nh = 59 ∨ nh = 50
    · have hc1 : nh = nhNoNext ∨ nh = 50 := by rcases hstop with rfl | rfl <;> simp [nhNoNext]
      have hne1 : ¬ (nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 51) := by rcases hstop with rfl | rfl <;> omega
      have hne44 : nh ≠ 44 := by rcases hstop with rfl | rfl <;> omega
      have hstop' : nh = 50 ∨ nh = 59 := hstop.symm
      simp [hc1, hne1, hne44, hstop']
    · push Not at hstop
      have hnc1 : ¬ (nh = nhNoNext ∨ nh = 50) := by unfold nhNoNext; omega
      by_cases hext : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 51
      · have hc2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth := by
          unfold nhHopByHop nhRouting nhDestination nhFragment nhAuth; omega
        have hne44 : ¬ (nh = nhFragment ∧ be16 (b.drop pos) 2 / 8 ≠ 0) := by
          intro h; unfold nhFragment at h; omega
        rw [v6_if_t hext, v6_if_f hnc1, v6_if_t hc2]
        by_cases h2 : pos + 2 ≤ b.length
        · have hn2 : ¬ (b.drop pos).length < 2 := by rw [hdl]; omega
          rw [v6_if_t h2, v6_if_f hn2, v6_if_f hne44]
          simp only [hb_drop]
          have hsz : extSize nh (byteAt b (pos + 1)) =
              if nh = 51 then 4 * (byteAt b (pos + 1) + 2) else 8 * (byteAt b (pos + 1) + 1) := by
            unfold extSize nhAuth
            rcases hext with rfl | rfl | rfl | rfl <;> (simp [nhFragment]; omega)
          rw [hsz]
          have h51eq : (nh = nhAuth) ↔ (nh = 51) := by unfold nhAuth; rfl
          set nsz : Nat := if nh = 51 then 4 * (byteAt b (pos + 1) + 2) else 8 * (byteAt b (pos + 1) + 1)
          have hnsz_pos : 0 < nsz := by dsimp only [nsz]; split_ifs <;> omega
          by_cases hbad : nh = 51 ∧ (nsz < 12 ∨ nsz % 8 ≠ 0)
          · have hbad' : nh = nhAuth ∧ (nsz < 12 ∨ nsz % 8 ≠ 0) := ⟨h51eq.mpr hbad.1, hbad.2⟩
            rw [v6_if_t hbad, v6_if_t hbad']
          · have hnbad' : ¬ (nh = nhAuth ∧ (nsz < 12 ∨ nsz % 8 ≠ 0)) := fun h => hbad ⟨h51eq.mp h.1, h.2⟩
            rw [v6_if_f hnbad']; rw [v6_if_f hbad]
            by_cases hfit : pos + nsz ≤ b.length
            · have hfit' : nsz ≤ (b.drop pos).length := by rw [hdl]; omega
              rw [v6_if_t hfit, v6_dif_t hfit', List.drop_drop, Nat.add_zero]
              exact ih (byteAt b pos) (pos + nsz) (by omega) hfit
            · have hnfit' : ¬ nsz ≤ (b.drop pos).length := by rw [hdl]; omega
              rw [v6_if_f hfit, v6_dif_f hnfit']
        · have hlt2 : (b.drop pos).length < 2 := by rw [hdl]; omega
          rw [v6_if_f h2, v6_if_t hlt2]
      · by_cases h44 : nh = 44
        · subst h44
          have hc2 : (44 : Nat) = nhHopByHop ∨ 44 = nhRouting ∨ 44 = nhDestination ∨ 44 = nhFragment ∨ 44 = nhAuth :=
            Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          have hsz44 : extSize 44 (byteAt b (pos + 1)) = 8 := rfl
          have hne_ah : ¬ ((44 : Nat) = nhAuth ∧ (8 < 12 ∨ 8 % 8 ≠ 0)) := by
            intro h; unfold nhAuth at h; omega
          rw [v6_if_f hext, v6_if_t rfl, v6_if_f hnc1, v6_if_t hc2]
          by_cases h8 : pos + 8 ≤ b.length ∧ be16 b (pos + 2) / 8 = 0
          · have hn2 : ¬ (b.drop pos).length < 2 := by rw [hdl]; omega
            have hle8 : 8 ≤ (b.drop pos).length := by rw [hdl]; omega
            have hnf : ¬ ((44 : Nat) = nhFragment ∧ be16 (b.drop pos) 2 / 8 ≠ 0) := by
              rw [hbe16_drop]; exact fun h => h.2 h8.2
            rw [v6_if_t h8, v6_if_f hn2, v6_if_f hnf, hb_drop, hsz44, v6_if_f hne_ah, v6_dif_t hle8,
              hb_drop, Nat.add_zero, List.drop_drop]
            exact ih (byteAt b pos) (pos + 8) (by omega) h8.1
          · rw [v6_if_f h8]
            by_cases hlt2 : (b.drop pos).length < 2
            · rw [v6_if_t hlt2]
            · rw [v6_if_f hlt2]
              by_cases hnz : be16 b (pos + 2) / 8 ≠ 0
              · have hf : (44 : Nat) = nhFragment ∧ be16 (b.drop pos) 2 / 8 ≠ 0 := by
                  rw [hbe16_drop]; exact ⟨rfl, hnz⟩
                rw [v6_if_t hf]
              · have hnf : ¬ ((44 : Nat) = nhFragment ∧ be16 (b.drop pos) 2 / 8 ≠ 0) := by
                  rw [hbe16_drop]; exact fun h => hnz h.2
                have hlt8 : ¬ 8 ≤ (b.drop pos).length := by rw [hdl]; omega
                rw [v6_if_f hnf, hb_drop, hsz44, v6_if_f hne_ah, v6_dif_f hlt8]
        · have hnc2 : ¬ (nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth) := by
            unfold nhHopByHop nhRouting nhDestination nhFragment nhAuth; omega
          have hns : ¬ (nh = 50 ∨ nh = 59) := by omega
          rw [v6_if_f hext, v6_if_f h44, v6_if_f hns, v6_if_f hnc1, v6_if_f hnc2]

end IpLayerV6
