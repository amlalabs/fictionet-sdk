import IpLayerV4
import Ipv6Walk
import Ipv6Upper
import Ipv6Write
import IcmpHeaderRfc
import IcmpChecksum
import IcmpWrite

/-! # IPv6 receive, rejection, ICMPv6, and refusal of the IP layer against `rfc/ip`

Proves:
* `for_us6_spec`, `source_ok_spec`, `multicast_spec`, `addressed6_iff`: `v6`
  address checks match `Addressed6 (hostOf c e4 e6)`;
* `protocolConfig6_eq_C6`, `quotedUpper_eq_chainUpperAt`, `walkChain_to_walkFrom`,
  `decode_field_unrecognized`: bridges `Ipv6Walk`, `Ipv6Upper`, `IpHostRules.walkFrom`,
  and `IpProtoSpec.chainUpperAt`;
* `v6_send_spec`: `v6.send` builds an `Ipv6Encodes` + `Icmp6Encodes` frame
  satisfying `OwedFrameOk`, preserving `IpInv`;
* `v6_report_spec`, `v6_parameter_spec`: `v6.report` and `v6.parameter` preserve
  `LimitInv` / `Icmp6RateLimited 10 10` (RFC 4443 §2.4(f)) and refine `Reject6`;
* `v6_message_of_spec`, `v6_quoted_spec`, `v6_icmp_spec`: `v6.icmp` refines
  `Whole.Step.icmp6` (`RecvIcmp6` + `Answer6` with `sent6Frag' = q.sent6Frag` and
  `hadFragmentHeader = false`, plus `Calls.Owes` room on Echo Request);
* `v6_arrive_spec`: `v6.arrive` refines `Whole.Step.recv6` / `Whole.Step.reject6` /
  `Whole.Step.icmp6` (with `Calls.Owes` room when the ICMP queue is full);
* `v6_refused_spec`: `v6.refused` refines `Whole.Step.handBack6` (`HandBack6`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

open scoped Classical

/-! ## Small bind / branch / induction helpers -/

private theorem step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

private theorem if_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split <;> [rfl; exact absurd h ‹_›]

private theorem if_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by split <;> [exact absurd ‹_› h; rfl]

private theorem dif_t {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by split <;> [rfl; exact absurd h ‹_›]

private theorem dif_f {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := by split <;> [exact absurd ‹_› h; rfl]

private theorem bytes_strong_rec {P : Bytes → Prop}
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
  r.sourceAnycast = d.source_anycast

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
  r.message = .v6 (icmp6Message bytes)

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

theorem slice_natBytes16 (P : List UInt8) (a : Nat) (h : a + 16 ≤ P.length) :
    slice P a 16 = natBytes 16 (beNat P a 16) := by
  have hl : (slice P a 16).length = 16 := by simp [slice]; omega
  have hbe : beNat (slice P a 16) 0 16 = beNat P a 16 := by
    unfold beNat
    apply List.foldl_ext
    intro acc k hk
    have hk' := List.mem_range.mp hk
    have hb : byteAt (slice P a 16) k = byteAt P (a + k) := by
      unfold byteAt slice
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    rw [Nat.zero_add, hb]
  rw [← hbe]
  exact (beNat_of_wire_length (slice P a 16) 16 hl).symm

theorem source6_eq (P : List UInt8) (h : 40 ≤ P.length) :
    source6 P = natBytes 16 (v6Src P) :=
  slice_natBytes16 P 8 (by omega)

theorem destination6_eq (P : List UInt8) (h : 40 ≤ P.length) :
    destination6 P = natBytes 16 (v6Dst P) :=
  slice_natBytes16 P 24 (by omega)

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

private theorem for_us6_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (hany : host.config.any_ip = false)
    (d : U128) (s : Slice Cidr6) (hle : host.v6_len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), host.v6_len.val - k.val ≤ n →
      v6.Host.for_us6_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.identification host.limit host.icmp host.payload_max
        host.routes4_len host.routes6_len host.now host.last4_until host.last6_until
        host.routes4 host.routes6 d s k ⦃ b =>
        b = ((s.val.take host.v6_len.val).drop k.val).any
          (fun c => (natBytes 16 d.val == natBytes 16 c.address.val) ||
            (natBytes 16 d.val == solicitedOf c.address)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [v6.Host.for_us6_loop]
    have hge : ¬ k < host.v6_len := by scalar_tac
    simp only [hge, hany, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    have : (s.val.take host.v6_len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    rw [this]; rfl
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
        congr 1
        rw [List.getElem_take, hc]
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
      · simp only [hhit, ↓reduceIte]
        have hf : ((c.address = d) || (sol = d)) = false := Bool.eq_false_iff.mpr hhit
        obtain ⟨k1, hk1_ok, hk1⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have hk1' : k1.val = k.val + 1 := by simpa [show (1#usize : Usize).val = 1 from rfl] using hk1
        rw [hk1_ok, bind_ok]
        refine WP.spec_mono (ih k1 (by omega)) ?_
        intro b hb
        rw [hb, hdrop, List.any_cons, ← hmatch, hf, Bool.false_or, hk1']
    · simp only [hlt, hany, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have hge : host.v6_len.val ≤ k.val := by scalar_tac
      have : (s.val.take host.v6_len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
      rw [this]; rfl

theorem for_us6_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 s q) (d : U128) :
    v6.Host.for_us6 mem s.host d ⦃ b =>
      b = ((hostOf c e4 e6).own6 (natBytes 16 d.val) || (hostOf c e4 e6).groups6 (natBytes 16 d.val)) ⦄ := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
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
  · simp only [ha, ↓reduceIte, WP.spec_ok]
    simp only [Bool.or_eq_true, decide_eq_true_eq, hall1, hall2] at ha
    rcases ha with h1 | h2
    · simp [hostOf, h1]
    · simp [hostOf, h2]
  · simp only [ha, ↓reduceIte, hs6, bind_ok]
    have hna : natBytes 16 d.val ≠ allNodes1 ∧ natBytes 16 d.val ≠ allNodes2 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, hall1, hall2, not_or] at ha
      exact ha
    refine WP.spec_mono (for_us6_loop_spec mem s.host (by rw [hinv.cfgEq]; exact hinv.defaults.1) d s6 hs6le s.host.v6_len.val 0#usize (by simp)) ?_
    intro b hb
    rw [hb, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, hs6eq]
    simp only [hostOf]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, hna.1, hna.2, false_or]
    constructor
    · rintro ⟨x, hx, h1 | h2⟩
      · exact Or.inl ⟨x, hx, h1⟩
      · exact Or.inr ⟨x, hx, h2⟩
    · rintro (⟨x, hx, h1⟩ | ⟨x, hx, h2⟩)
      · exact ⟨x, hx, Or.inl h1⟩
      · exact ⟨x, hx, Or.inr h2⟩

theorem addressed6_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (hok : ConfigOk c e4 e6) (P : List UInt8) (hl : 40 ≤ P.length) :
    Addressed6 (hostOf c e4 e6) P ↔
      (multicast6 (source6 P) = false ∧ loopback6 (source6 P) = false) ∧
      ((hostOf c e4 e6).own6 (destination6 P) || (hostOf c e4 e6).groups6 (destination6 P)) = true := by
  have hv6 := hok.2.2.2.1
  unfold Addressed6
  constructor
  · rintro ⟨_, hdg, hms, hls, _⟩
    refine ⟨⟨hms, hls⟩, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hdg ⊢
    rcases hdg with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨⟨hms, hls⟩, hdg⟩
    simp only [Bool.or_eq_true] at hdg
    rcases hdg with hown | hgrp
    · simp only [hostOf, List.any_eq_true, beq_iff_eq] at hown
      obtain ⟨e, he, hde⟩ := hown
      obtain ⟨_, hnm, _, hnl⟩ := hv6 e he
      have hnlb : loopback6 (destination6 P) = false := by
        rw [hde, loopback6_natBytes _ (u128_lt _)]; simp [hnl]
      have hnmc : multicast6 (destination6 P) = false := by
        rw [hde, multicast6_natBytes _ (u128_lt _)]; exact decide_eq_false hnm
      have hnsz : scopeZero6 (destination6 P) = false := by
        unfold scopeZero6; rw [hnmc]; rfl
      refine ⟨hnlb, ?_, hms, hls, hnsz⟩
      simp only [hostOf, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact Or.inl ⟨e, he, hde⟩
    · simp only [hostOf, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hgrp
      rcases hgrp with (h1 | h2) | ⟨e, he, hs⟩
      · rw [h1]
        refine ⟨by decide, ?_, hms, hls, by decide⟩
        simp only [hostOf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact Or.inr ⟨by decide, Or.inl (Or.inl trivial)⟩
      · rw [h2]
        refine ⟨by decide, ?_, hms, hls, by decide⟩
        simp only [hostOf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact Or.inr ⟨by decide, Or.inl (Or.inr trivial)⟩
      · rw [hs]
        have hsol_b0 : byteAt (solicitedOf e.address) 0 = 255 := rfl
        have hsol_b1 : byteAt (solicitedOf e.address) 1 = 2 := rfl
        have hsol_mc : multicast6 (solicitedOf e.address) = true := by
          unfold multicast6; rw [hsol_b0]; rfl
        have hsol_sz : scopeZero6 (solicitedOf e.address) = false := by
          unfold scopeZero6; rw [hsol_mc, hsol_b1]; rfl
        have hsol_lb : loopback6 (solicitedOf e.address) = false := by
          unfold loopback6
          rw [beq_eq_false_iff_ne]
          intro heq
          have hb0 := congrArg (fun l => byteAt l 0) heq
          rw [hsol_b0] at hb0
          have : byteAt (List.replicate 15 (0 : UInt8) ++ [1]) 0 = 0 := rfl
          omega
        refine ⟨hsol_lb, ?_, hms, hls, hsol_sz⟩
        simp only [hostOf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
        exact Or.inr ⟨hsol_mc, Or.inr ⟨e, he, rfl⟩⟩

/-! ## `protocolConfig6` = `Ipv6Walk.C`, `quotedUpper` = `chainUpperAt`, `walkChain` ↔ `walkFrom` -/

theorem upperHeaderSize_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (nh : Nat) (b : Bytes) :
    upperHeaderSize (protocolConfig6 (hostOf c e4 e6)) nh b = upperHeaderSize Ipv6Walk.C nh b := by
  unfold upperHeaderSize protocolConfig6 hostOf Ipv6Walk.C
  dsimp only
  split_ifs <;> first | rfl | omega

theorem chainHeaderSize_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (nh : Nat) (b : Bytes) :
    chainHeaderSize (protocolConfig6 (hostOf c e4 e6)) nh b = chainHeaderSize Ipv6Walk.C nh b := by
  refine bytes_strong_rec (P := fun b => ∀ nh,
    chainHeaderSize (protocolConfig6 (hostOf c e4 e6)) nh b = chainHeaderSize Ipv6Walk.C nh b) (fun b ih => ?_) b nh
  intro nh
  conv_lhs => rw [chainHeaderSize.eq_def]
  conv_rhs => rw [chainHeaderSize.eq_def]
  by_cases h59 : nh = nhNoNext
  · rw [if_t h59, if_t h59]
  · rw [if_f h59]; try rw [if_f h59]
    by_cases hext : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth
    · rw [if_t hext]; try rw [if_t hext]
      by_cases hl2 : b.length < 2
      · rw [if_t hl2]; try rw [if_t hl2]
      · rw [if_f hl2]; try rw [if_f hl2]
        by_cases hah : nh = nhAuth ∧ (extSize nh (byteAt b 1) < 12 ∨ extSize nh (byteAt b 1) % 8 ≠ 0)
        · rw [if_t hah]; try rw [if_t hah]
        · rw [if_f hah]; try rw [if_f hah]
          by_cases hfit : extSize nh (byteAt b 1) ≤ b.length
          · rw [dif_t hfit]; try rw [dif_t hfit]
            have hpos := extSize_pos nh (byteAt b 1)
            rw [ih (b.drop (extSize nh (byteAt b 1))) (by simp [List.length_drop]; omega)]
          · rw [dif_f hfit]; try rw [dif_f hfit]
    · rw [if_f hext, if_f hext, upperHeaderSize_hostOf]

theorem chainComplete_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (nh : Nat) (b : Bytes) :
    chainComplete (protocolConfig6 (hostOf c e4 e6)) nh b = chainComplete Ipv6Walk.C nh b := by
  unfold chainComplete
  rw [chainHeaderSize_hostOf]

theorem walkOptions_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (isHbh : Bool) (hdrPos basePl pos : Nat) (b : Bytes) :
    walkOptions (protocolConfig6 (hostOf c e4 e6)) isHbh hdrPos basePl pos b =
      walkOptions Ipv6Walk.C isHbh hdrPos basePl pos b := by
  refine bytes_strong_rec (P := fun b => ∀ pos,
    walkOptions (protocolConfig6 (hostOf c e4 e6)) isHbh hdrPos basePl pos b =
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
          have hopt : (protocolConfig6 (hostOf c e4 e6)).recognizesOption t.toNat =
              Ipv6Walk.C.recognizesOption t.toNat := rfl
          simp only [hrec, hopt]

theorem walkChain_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (pl nh nhPos : Nat) (fromHdr : Bool) (pos : Nat) (l : Bytes) (basePl : Nat) :
    walkChain (protocolConfig6 (hostOf c e4 e6)) pl nh nhPos fromHdr pos l basePl =
      walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl := by
  refine bytes_strong_rec (P := fun l => ∀ nh nhPos fromHdr pos,
    walkChain (protocolConfig6 (hostOf c e4 e6)) pl nh nhPos fromHdr pos l basePl =
      walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl) (fun l ih => ?_) l nh nhPos fromHdr pos
  intro nh nhPos fromHdr pos
  conv_lhs => rw [walkChain.eq_def]
  conv_rhs => rw [walkChain.eq_def]
  by_cases h59 : nh = nhNoNext
  · rw [if_t h59, if_t h59]
  · rw [if_f h59, if_f h59]
    by_cases h0f : nh = nhHopByHop ∧ ¬ fromHdr
    · rw [if_t h0f, if_t h0f]
    · rw [if_f h0f, if_f h0f]
      by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
      · rw [if_t hext, if_t hext]
        by_cases hl2 : l.length < 2
        · rw [if_t hl2, if_t hl2]
        · rw [if_f hl2, if_f hl2]
          by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
          · rw [dif_t hfit, dif_t hfit]
            have hrec := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
              (byteAt l 0) pos false (pos + (8 + 8 * byteAt l 1))
            dsimp only; rw [hrec, walkOptions_hostOf]
          · rw [dif_f hfit, dif_f hfit]
      · rw [if_f hext, if_f hext]
        by_cases h44 : nh = nhFragment
        · rw [if_t h44, if_t h44]
          by_cases hpl : pl > 65535
          · rw [if_t hpl, if_t hpl]
          · rw [if_f hpl, if_f hpl]
            by_cases hl8 : l.length < 8
            · rw [dif_t hl8, dif_t hl8]
            · rw [dif_f hl8, dif_f hl8]
              by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
              · rw [if_t h00, if_t h00]
              · rw [if_f h00, if_f h00]
                by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ (be16 l 2 % 2 = 1)
                · rw [if_t hatom, if_t hatom]
                  have hrec := ih (l.drop 8) (by simp [List.length_drop]; omega)
                    (byteAt l 0) pos false (pos + 8)
                  dsimp only; rw [hrec]
                · rw [if_f hatom, if_f hatom]
                  simp only [chainComplete_hostOf]
        · rw [if_f h44, if_f h44]
          by_cases h51 : nh = nhAuth
          · rw [if_t h51, if_t h51]
          · rw [if_f h51, if_f h51]
            by_cases h50 : nh = 50
            · rw [if_t h50, if_t h50]
            · rw [if_f h50, if_f h50]
              have hrec_l : (nh = nhIcmpv6 ∨ (protocolConfig6 (hostOf c e4 e6)).recognizesUpper nh = true) := by
                by_cases h58 : nh = nhIcmpv6
                · exact Or.inl h58
                · right
                  simp only [protocolConfig6, hostOf, decide_eq_true_eq]
                  exact ⟨h58, h50, h51⟩
              have hrec_r : (nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true) := Or.inr rfl
              rw [if_t hrec_l, if_t hrec_r]

theorem ipv6Walk_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (b : Bytes) :
    ipv6Walk (protocolConfig6 (hostOf c e4 e6)) b = ipv6Walk Ipv6Walk.C b := by
  unfold ipv6Walk
  split_ifs
  · rw [walkOptions_hostOf]
  · rfl
  · rw [walkChain_hostOf]

theorem earlyHbhError_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (b : Bytes) :
    v6EarlyHbhError (protocolConfig6 (hostOf c e4 e6)) b = v6EarlyHbhError Ipv6Walk.C b := by
  unfold v6EarlyHbhError
  split_ifs
  · rw [walkOptions_hostOf]
  · rfl

theorem ipv6Meaning_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (b : Bytes) :
    ipv6Meaning (protocolConfig6 (hostOf c e4 e6)) b = ipv6Meaning Ipv6Walk.C b := by
  unfold ipv6Meaning
  rw [ipv6Walk_hostOf]

theorem ipv6HasError_hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (b : Bytes) (e : Ipv6Error) :
    Ipv6HasError (protocolConfig6 (hostOf c e4 e6)) b e ↔ Ipv6HasError Ipv6Walk.C b e := by
  cases e <;> simp [Ipv6HasError, ipv6Walk_hostOf, earlyHbhError_hostOf]

/-! ## `quotedUpper` = `chainUpperAt` -/

theorem chainUpperAt_shift (nh pos k : Nat) (l : Bytes) :
    chainUpperAt nh (pos + k) l = (chainUpperAt nh pos l).map (fun p => (p.1, p.2 + k)) := by
  refine bytes_strong_rec (P := fun l => ∀ nh pos,
    chainUpperAt nh (pos + k) l = (chainUpperAt nh pos l).map (fun p => (p.1, p.2 + k))) (fun l ih => ?_) l nh pos
  intro nh pos
  conv_lhs => rw [chainUpperAt.eq_def]
  conv_rhs => rw [chainUpperAt.eq_def]
  by_cases h1 : nh = nhNoNext ∨ nh = 50
  · rw [if_t h1]; try rw [if_t h1]; rfl
  · rw [if_f h1]; try rw [if_f h1]
    by_cases h2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth
    · rw [if_t h2]; try rw [if_t h2]
      by_cases h3 : l.length < 2
      · rw [if_t h3]; try rw [if_t h3]; rfl
      · rw [if_f h3]; try rw [if_f h3]
        by_cases h4 : nh = nhFragment ∧ be16 l 2 / 8 ≠ 0
        · rw [if_t h4]; try rw [if_t h4]; rfl
        · rw [if_f h4]; try rw [if_f h4]
          by_cases h5 : nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0)
          · rw [if_t h5]; try rw [if_t h5]; rfl
          · rw [if_f h5]; try rw [if_f h5]
            by_cases h6 : extSize nh (byteAt l 1) ≤ l.length
            · rw [dif_t h6]; try rw [dif_t h6]
              have hpos := extSize_pos nh (byteAt l 1)
              rw [show pos + k + extSize nh (byteAt l 1) = (pos + extSize nh (byteAt l 1)) + k by omega]
              exact ih (l.drop (extSize nh (byteAt l 1))) (by simp [List.length_drop]; omega) _ _
            · rw [dif_f h6]; try rw [dif_f h6]; rfl
    · rw [if_f h2]; try rw [if_f h2]; rfl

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
        rw [if_t hext, if_f hnc1, if_t hc2]
        by_cases h2 : pos + 2 ≤ b.length
        · have hn2 : ¬ (b.drop pos).length < 2 := by rw [hdl]; omega
          rw [if_t h2, if_f hn2, if_f hne44]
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
            rw [if_t hbad, if_t hbad']
          · have hnbad' : ¬ (nh = nhAuth ∧ (nsz < 12 ∨ nsz % 8 ≠ 0)) := fun h => hbad ⟨h51eq.mp h.1, h.2⟩
            rw [if_f hnbad']; rw [if_f hbad]
            by_cases hfit : pos + nsz ≤ b.length
            · have hfit' : nsz ≤ (b.drop pos).length := by rw [hdl]; omega
              rw [if_t hfit, dif_t hfit', List.drop_drop, Nat.add_zero]
              exact ih (byteAt b pos) (pos + nsz) (by omega) hfit
            · have hnfit' : ¬ nsz ≤ (b.drop pos).length := by rw [hdl]; omega
              rw [if_f hfit, dif_f hnfit']
        · have hlt2 : (b.drop pos).length < 2 := by rw [hdl]; omega
          rw [if_f h2, if_t hlt2]
      · by_cases h44 : nh = 44
        · subst h44
          have hc2 : (44 : Nat) = nhHopByHop ∨ 44 = nhRouting ∨ 44 = nhDestination ∨ 44 = nhFragment ∨ 44 = nhAuth :=
            Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          have hsz44 : extSize 44 (byteAt b (pos + 1)) = 8 := rfl
          have hne_ah : ¬ ((44 : Nat) = nhAuth ∧ (8 < 12 ∨ 8 % 8 ≠ 0)) := by
            intro h; unfold nhAuth at h; omega
          rw [if_f hext, if_t rfl, if_f hnc1, if_t hc2]
          by_cases h8 : pos + 8 ≤ b.length ∧ be16 b (pos + 2) / 8 = 0
          · have hn2 : ¬ (b.drop pos).length < 2 := by rw [hdl]; omega
            have hle8 : 8 ≤ (b.drop pos).length := by rw [hdl]; omega
            have hnf : ¬ ((44 : Nat) = nhFragment ∧ be16 (b.drop pos) 2 / 8 ≠ 0) := by
              rw [hbe16_drop]; exact fun h => h.2 h8.2
            rw [if_t h8, if_f hn2, if_f hnf, hb_drop, hsz44, if_f hne_ah, dif_t hle8,
              hb_drop, Nat.add_zero, List.drop_drop]
            exact ih (byteAt b pos) (pos + 8) (by omega) h8.1
          · rw [if_f h8]
            by_cases hlt2 : (b.drop pos).length < 2
            · rw [if_t hlt2]
            · rw [if_f hlt2]
              by_cases hnz : be16 b (pos + 2) / 8 ≠ 0
              · have hf : (44 : Nat) = nhFragment ∧ be16 (b.drop pos) 2 / 8 ≠ 0 := by
                  rw [hbe16_drop]; exact ⟨rfl, hnz⟩
                rw [if_t hf]
              · have hnf : ¬ ((44 : Nat) = nhFragment ∧ be16 (b.drop pos) 2 / 8 ≠ 0) := by
                  rw [hbe16_drop]; exact fun h => hnz h.2
                have hlt8 : ¬ 8 ≤ (b.drop pos).length := by rw [hdl]; omega
                rw [if_f hnf, hb_drop, hsz44, if_f hne_ah, dif_f hlt8]
        · have hnc2 : ¬ (nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth) := by
            unfold nhHopByHop nhRouting nhDestination nhFragment nhAuth; omega
          have hns : ¬ (nh = 50 ∨ nh = 59) := by omega
          rw [if_f hext, if_f h44, if_f hns, if_f hnc1, if_f hnc2]

/-! ## Bridge between `walkChain` (`Ipv6Walk.C`) and `walkFrom` (`hostOf`) -/

/-- No atomic Fragment header (`offset = 0, more = false`) appears in the packet's
extension-header walk. Non-atomic fragments are handled identically by `walkChain`
(`.fragmentData`) and `walkFrom` (`.fragment`), while atomic fragments recurse
only in `walkChain` (`IpProtoSpec`), not in `walkFrom` (`IpHostRules`). -/
def NoAtomicFragment6 (b : Bytes) : Prop :=
  ∀ e ∈ (ipv6Walk Ipv6Walk.C b).exts, ¬ ∃ id, e.ext = .fragment 0 false id

private theorem walkOptions_ok_iff_options_ok (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (p : Bytes) (mc isHbh : Bool) (hdrPos basePl : Nat) (hbase : basePl = v6PayloadLength p) :
    ∀ (n pos finish : Nat),
      finish ≤ p.length → pos ≤ finish → finish - pos ≤ n →
      ((walkOptions Ipv6Walk.C isHbh hdrPos basePl pos (Ipv6Walk.seg p pos finish)).stop = none ↔
        options (hostOf c e4 e6) p mc isHbh n pos finish = .ok) := by
  intro n
  induction n with
  | zero =>
    intro pos finish hfin hle hn
    have heq : pos = finish := by omega
    subst heq
    rw [Ipv6Walk.seg_nil p pos pos (le_refl _), walkOptions.eq_def]
    simp [options]
  | succ n ih =>
    intro pos finish hfin hle hn
    by_cases hdone : finish ≤ pos
    · rw [Ipv6Walk.seg_nil p pos finish hdone, walkOptions.eq_def]
      simp [options, hdone]
    · have hlt : pos < finish := by omega
      rw [Ipv6Walk.seg_cons p pos finish hfin hlt, walkOptions.eq_def, options]
      simp only [hdone, ↓reduceIte]
      have hbpos : (p[pos]'(by omega)).toNat = byteAt p pos := Ipv6Walk.byteAt_get p pos (by omega)
      rw [hbpos]
      by_cases h0 : byteAt p pos = 0
      · simp only [h0, ↓reduceIte]
        exact ih (pos + 1) finish hfin (by omega) (by omega)
      · simp only [h0, ↓reduceIte]
        have hseglen : (Ipv6Walk.seg p (pos + 1) finish).length = finish - (pos + 1) :=
          Ipv6Walk.seg_length p (pos + 1) finish hfin
        cases hrest : Ipv6Walk.seg p (pos + 1) finish with
        | nil =>
          have hfin_eq : pos + 1 = finish := by rw [hrest] at hseglen; simp at hseglen; omega
          have hover : finish < pos + 2 + byteAt p (pos + 1) := by omega
          simp [hover]
        | cons len data =>
          have hpos1 : pos + 1 < finish := by
            have : (Ipv6Walk.seg p (pos + 1) finish).length ≥ 1 := by rw [hrest]; simp
            omega
          have hlen_eq : len.toNat = byteAt p (pos + 1) := by
            have hb1 := Ipv6Walk.byteAt_seg p (pos + 1) finish 0 hfin
            rw [hrest] at hb1
            simpa [byteAt, hpos1] using hb1
          have hdata_len : data.length = finish - (pos + 2) := by
            rw [hrest] at hseglen; simp at hseglen; omega
          by_cases hover : finish < pos + 2 + byteAt p (pos + 1)
          · have hgt_d : len.toNat > data.length := by omega
            simp [hover, hgt_d]
          · have hge2 : pos + 2 + byteAt p (pos + 1) ≤ finish := by omega
            have hge_d : ¬ len.toNat > data.length := by omega
            have hdrop_d : data.drop len.toNat = Ipv6Walk.seg p (pos + 2 + byteAt p (pos + 1)) finish := by
              have h1 := Ipv6Walk.seg_drop p (pos + 1) finish (len.toNat + 1)
              rw [hrest, List.drop_succ_cons] at h1
              rw [h1, hlen_eq]; congr 1; omega
            simp only [hover, hge_d, ↓reduceIte]
            by_cases h1 : byteAt p pos = 1
            · have hne5 : ¬ (byteAt p pos = 5 ∧ isHbh = true) := fun h => by omega
              have hne194 : byteAt p pos ≠ 194 := by omega
              rw [if_t h1, if_f hne5, if_f hne194, if_t (Or.inl h1)]
              dsimp only; rw [hdrop_d, hlen_eq]
              exact ih (pos + 2 + byteAt p (pos + 1)) finish hfin (by omega) (by omega)
            · by_cases h5 : byteAt p pos = 5 ∧ isHbh = true
              · have hne194 : byteAt p pos ≠ 194 := fun h => by omega
                rw [if_f h1, if_t h5, if_t h5]
                by_cases hl2 : len.toNat ≠ 2
                · have hl2' : byteAt p (pos + 1) ≠ 2 := by omega
                  rw [if_t hl2, if_t hl2']; simp
                · have hl2' : ¬ byteAt p (pos + 1) ≠ 2 := by omega
                  rw [if_f hl2, if_f hl2']
                  dsimp only; rw [hdrop_d, hlen_eq]
                  exact ih (pos + 2 + byteAt p (pos + 1)) finish hfin (by omega) (by omega)
              · by_cases h194 : byteAt p pos = 194
                · rw [if_f h1, if_f h5, if_t h194, if_f h5, if_t h194]
                  by_cases hhbh : isHbh = true
                  · have hnh : ¬ (¬ isHbh = true) := not_not.mpr hhbh
                    rw [if_f hnh, if_f hnh]
                    by_cases hl4 : len.toNat ≠ 4
                    · have hl4' : byteAt p (pos + 1) ≠ 4 := by omega
                      rw [if_t hl4, if_t hl4']; simp
                    · have hl4' : ¬ byteAt p (pos + 1) ≠ 4 := by omega
                      rw [if_f hl4, if_f hl4', hbase]
                      by_cases hpl0 : v6PayloadLength p ≠ 0
                      · rw [if_t hpl0, if_t hpl0]; simp
                      · rw [if_f hpl0, if_f hpl0]
                        have hbe32 : be32 (data.take len.toNat) 0 = be32 p (pos + 2) := by
                          have hseg_d : data = Ipv6Walk.seg p (pos + 2) finish := by
                            have h1 := Ipv6Walk.seg_drop p (pos + 1) finish 1
                            rw [hrest, List.drop_succ_cons, List.drop_zero] at h1
                            rw [h1]
                          have htk : data.take len.toNat = Ipv6Walk.seg p (pos + 2) (pos + 2 + len.toNat) := by
                            rw [hseg_d, Ipv6Walk.seg_take p (pos + 2) finish len.toNat (by omega)]
                          rw [htk]
                          simp only [Ipv6Walk.be32_eq, Ipv6Walk.byteAt_seg p (pos + 2) (pos + 2 + len.toNat) _ (by omega)]
                          have h0' : pos + 2 + 0 < pos + 2 + len.toNat := by omega
                          have h1' : pos + 2 + 1 < pos + 2 + len.toNat := by omega
                          have h2' : pos + 2 + 2 < pos + 2 + len.toNat := by omega
                          have h3' : pos + 2 + 3 < pos + 2 + len.toNat := by omega
                          simp only [h0', h1', h2', h3', ↓reduceIte, Nat.add_zero]
                        rw [hbe32]
                        by_cases hj : be32 p (pos + 2) ≤ 65535
                        · rw [if_t hj, if_t hj]; simp
                        · rw [if_f hj, if_f hj]
                          dsimp only; rw [hdrop_d, hlen_eq, ← hbase]
                          exact ih (pos + 2 + byteAt p (pos + 1)) finish hfin (by omega) (by omega)
                  · conv_lhs => rw [if_t hhbh]
                    conv_rhs => rw [if_t hhbh]
                    cases mc <;> simp
                · rw [if_f h1, if_f h5, if_f h194, if_f h5, if_f h194]
                  have hkn_f : (hostOf c e4 e6).knownOption6 (byteAt p pos) = false := rfl
                  have hkn_c : Ipv6Walk.C.recognizesOption (byteAt p pos) = false := rfl
                  have hn1k : ¬ (byteAt p pos = 1 ∨ (hostOf c e4 e6).knownOption6 (byteAt p pos) = true) := by simp [h1, hkn_f]
                  rw [if_f hn1k]
                  unfold optionAction
                  by_cases ha0 : byteAt p pos / 64 = 0
                  · have hc0 : Ipv6Walk.C.recognizesOption (byteAt p pos) = true ∨ byteAt p pos / 64 = 0 := Or.inr ha0
                    rw [if_t hc0, if_t ha0]
                    dsimp only; rw [hdrop_d, hlen_eq]
                    exact ih (pos + 2 + byteAt p (pos + 1)) finish hfin (by omega) (by omega)
                  · have hnc0 : ¬ (Ipv6Walk.C.recognizesOption (byteAt p pos) = true ∨ byteAt p pos / 64 = 0) := by simp [hkn_c, ha0]
                    rw [if_f hnc0, if_f ha0]
                    by_cases ha1 : byteAt p pos / 64 = 1
                    · rw [if_t ha1]; simp
                    · rw [if_f ha1]
                      by_cases ha2 : byteAt p pos / 64 = 2
                      · rw [if_t ha2]; simp
                      · rw [if_f ha2]; cases mc <;> simp

private theorem walkChain_eq_walk_aux (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (p : Bytes) (h40 : 40 ≤ p.length) (hfit : limit6 p ≤ p.length)
    (hno_mj : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none)) :
    ∀ (fuel nh nhPos pos : Nat) (first : Bool),
      40 ≤ pos → pos ≤ limit6 p → limit6 p - pos < fuel →
      (first = true → nh = v6NextHeader p ∧ pos = 40) →
      (∀ e ∈ (walkChain Ipv6Walk.C (payloadLength6 p) nh nhPos first pos
        (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p)).exts, ¬ ∃ id, e.ext = .fragment 0 false id) →
      (∀ pr at_, (walkChain Ipv6Walk.C (payloadLength6 p) nh nhPos first pos
        (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p)).result = .ok (.upper pr at_) →
        walk (hostOf c e4 e6) p (limit6 p) (multicast6 (destination6 p)) fuel nh pos nhPos first = .upper pr at_) ∧
      (∀ pr at_, (walkChain Ipv6Walk.C (payloadLength6 p) nh nhPos first pos
        (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p)).result = .ok (.ipsec pr at_) →
        (pr = 50 ∨ pr = 51) ∧
        walk (hostOf c e4 e6) p (limit6 p) (multicast6 (destination6 p)) fuel nh pos nhPos first = .upper pr at_) ∧
      (∀ at_, (walkChain Ipv6Walk.C (payloadLength6 p) nh nhPos first pos
        (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p)).result = .ok (.noNext at_) →
        walk (hostOf c e4 e6) p (limit6 p) (multicast6 (destination6 p)) fuel nh pos nhPos first = .noNext) ∧
      (∀ at_, (walkChain Ipv6Walk.C (payloadLength6 p) nh nhPos first pos
        (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p)).result = .ok (.fragmentData at_) →
        ∃ pos' fld', walk (hostOf c e4 e6) p (limit6 p) (multicast6 (destination6 p)) fuel nh pos nhPos first = .fragment pos' fld') ∧
      (∀ errs, (walkChain Ipv6Walk.C (payloadLength6 p) nh nhPos first pos
        (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p)).result = .error errs →
        ∀ pr at_, walk (hostOf c e4 e6) p (limit6 p) (multicast6 (destination6 p)) fuel nh pos nhPos first = .upper pr at_ →
        pr = 50 ∨ pr = 51) := by
  intro fuel
  induction fuel with
  | zero => intro nh nhPos pos first _ _ h; omega
  | succ f ih =>
    intro nh nhPos pos first hpos40 hposle hfuel hfirst hnoatom
    have hseglen : (Ipv6Walk.seg p pos (limit6 p)).length = limit6 p - pos :=
      Ipv6Walk.seg_length p pos (limit6 p) hfit
    have hseg_b : ∀ k, pos + k < limit6 p → byteAt (Ipv6Walk.seg p pos (limit6 p)) k = byteAt p (pos + k) :=
      fun k hk => by rw [Ipv6Walk.byteAt_seg p pos (limit6 p) k hfit]; simp [hk]
    rw [walkChain.eq_def, walk]
    by_cases h59 : nh = 59
    · have hc : nh = nhNoNext := h59
      rw [if_t hc, if_t h59]
      refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ => rfl,
        fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · have hne59 : nh ≠ nhNoNext := h59
      rw [if_f hne59, if_f h59]
      by_cases h0f : nh = 0 ∧ first = false
      · have hc : nh = nhHopByHop ∧ ¬ first = true := ⟨h0f.1, by simp [h0f.2]⟩
        rw [if_t hc, if_t h0f]
        refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h),
          fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
      · have hnc0f : ¬ (nh = nhHopByHop ∧ ¬ first = true) := by
          intro ⟨a, b⟩; apply h0f; exact ⟨a, Bool.eq_false_iff.mpr b⟩
        rw [if_f hnc0f, if_f h0f]
        by_cases h44 : nh = 44
        · have hc44 : nh = nhFragment := h44
          have hne_ext : ¬ (nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting) := by
            unfold nhHopByHop nhDestination nhRouting; omega
          rw [if_f hne_ext, if_t hc44, if_t h44]
          by_cases hpl : payloadLength6 p > 65535
          · rw [if_t hpl, if_t hpl]
            refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h),
              fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
          · rw [if_f hpl, if_f hpl]
            by_cases hlt8 : (Ipv6Walk.seg p pos (limit6 p)).length < 8
            · have hlt8' : limit6 p < pos + 8 := by omega
              rw [dif_t hlt8, if_t hlt8']
              refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h),
                fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
            · have hge8 : ¬ limit6 p < pos + 8 := by omega
              have hbe2 : be16 (Ipv6Walk.seg p pos (limit6 p)) 2 = be16 p (pos + 2) := by
                rw [Ipv6Walk.be16_eq, Ipv6Walk.be16_eq, hseg_b 2 (by omega), hseg_b 3 (by omega)]
              have hb0 : byteAt (Ipv6Walk.seg p pos (limit6 p)) 0 = byteAt p pos := hseg_b 0 (by omega)
              rw [dif_f hlt8, if_f hge8]; dsimp only; rw [hbe2, hb0]
              by_cases h00 : be16 p (pos + 2) / 8 = 0 ∧ byteAt p pos = 0
              · have h00' : be16 p (pos + 2) / 8 = 0 ∧ byteAt p pos = nhHopByHop := h00
                rw [if_t h00', if_t h00]
                refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h),
                  fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
              · have hnc00 : ¬ (be16 p (pos + 2) / 8 = 0 ∧ byteAt p pos = nhHopByHop) := h00
                rw [if_f hnc00, if_f h00]
                by_cases hatom : be16 p (pos + 2) / 8 = 0 ∧ ¬ (be16 p (pos + 2) % 2 = 1)
                · exfalso
                  rw [walkChain.eq_def, if_f hne59, if_f hnc0f, if_f hne_ext, if_t hc44, if_f hpl, dif_f hlt8] at hnoatom
                  dsimp only at hnoatom; rw [hbe2, hb0, if_f hnc00, if_t hatom] at hnoatom
                  apply hnoatom ⟨pos, .fragment 0 false (BitVec.ofNat 32 (be32 (Ipv6Walk.seg p pos (limit6 p)) 4)), byteAt p pos⟩
                  · simp [hatom.1, hatom.2]
                  · exact ⟨_, rfl⟩
                · rw [if_f hatom]
                  by_cases herrs : ((if be16 p (pos + 2) % 2 = 1 ∧ ((Ipv6Walk.seg p pos (limit6 p)).length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
                      (if (pos - 40) + 8 * (be16 p (pos + 2) / 8) + ((Ipv6Walk.seg p pos (limit6 p)).length - 8) > 65535 then [Ipv6Error.fragmentTooLong (pos + 2)] else [])) = []
                  · rw [if_t herrs]
                    refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                      fun _ h => (by cases h), fun _ _ => ⟨pos, nhPos, rfl⟩, fun _ h => (by cases h)⟩
                  · rw [if_f herrs]
                    refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                      fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
        · rw [if_f h44]
          by_cases hext : nh = 0 ∨ nh = 60 ∨ nh = 43
          · have hcext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting := by
              unfold nhHopByHop nhDestination nhRouting; omega
            have hmj_f : ¬ (first = true ∧ nh = 0 ∧ v6PayloadLength p = 0 ∧ (validJumbo6 p).isNone = true) := by
              intro ⟨hf1, hnh0, hpl0, hvj⟩
              have hvj' : v6ValidJumboField p = none := by
                unfold validJumbo6 at hvj
                cases hv : v6ValidJumboField p with
                | none => rfl
                | some x => simp [hv] at hvj
              have hnhp : v6NextHeader p = nhHopByHop := by rw [← (hfirst hf1).1, hnh0]; rfl
              exact hno_mj ⟨hpl0, hnhp, hvj'⟩
            have hmj_b : ¬ ((first && (nh == 0) && (v6PayloadLength p == 0) && (validJumbo6 p).isNone) = true) := by
              intro h; simp only [Bool.and_eq_true, beq_iff_eq] at h
              exact hmj_f ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
            rw [if_t hcext, if_t hext]
            have hmj_b' : (first && (nh == 0) && (v6PayloadLength p == 0) && (validJumbo6 p).isNone) = false := Bool.eq_false_iff.mpr hmj_b
            simp only [hmj_b', Bool.false_eq_true, ↓reduceIte]
            by_cases hl2 : (Ipv6Walk.seg p pos (limit6 p)).length < 2
            · have hlt_len : limit6 p < pos + (8 + 8 * byteAt p (pos + 1)) := by omega
              rw [if_t hl2, if_t hlt_len]
              refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by split at h <;> cases h)⟩
            · rw [if_f hl2]
              have hb1 : byteAt (Ipv6Walk.seg p pos (limit6 p)) 1 = byteAt p (pos + 1) := hseg_b 1 (by omega)
              by_cases hfit8 : 8 + 8 * byteAt (Ipv6Walk.seg p pos (limit6 p)) 1 ≤ (Ipv6Walk.seg p pos (limit6 p)).length
              · have hge8 : ¬ limit6 p < pos + (8 + 8 * byteAt p (pos + 1)) := by rw [hb1, hseglen] at hfit8; omega
                have hb0 : byteAt (Ipv6Walk.seg p pos (limit6 p)) 0 = byteAt p pos := hseg_b 0 (by omega)
                have hdrop_eq : (Ipv6Walk.seg p pos (limit6 p)).drop (8 + 8 * byteAt p (pos + 1)) =
                    Ipv6Walk.seg p (pos + (8 + 8 * byteAt p (pos + 1))) (limit6 p) :=
                  Ipv6Walk.seg_drop p pos (limit6 p) (8 + 8 * byteAt p (pos + 1))
                rw [dif_t hfit8, if_f hge8]; rw [hb1, hb0, hdrop_eq]
                by_cases h43 : nh = 43
                · have h43r : nh = nhRouting := h43
                  rw [if_t h43r, if_t h43]
                  have hsegL : byteAt (slice (Ipv6Walk.seg p pos (limit6 p)) 2 (8 + 8 * byteAt p (pos + 1) - 2)) 1 =
                      byteAt p (pos + 3) := by
                    rw [Ipv6Walk.slice_seg]; unfold Ipv6Walk.seg
                    rw [List.take_drop, List.drop_drop, List.take_take,
                      show min (pos + (2 + (8 + 8 * byteAt p (pos + 1) - 2))) (limit6 p) =
                        pos + (8 + 8 * byteAt p (pos + 1)) by omega]
                    have := Ipv6Walk.byteAt_seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) 1 (by omega)
                    unfold Ipv6Walk.seg at this
                    rw [this]; simp [show pos + 2 + 1 < pos + (8 + 8 * byteAt p (pos + 1)) by omega]
                  rw [hsegL]
                  by_cases hsl0 : byteAt p (pos + 3) = 0
                  · have hne0 : ¬ byteAt p (pos + 3) ≠ 0 := not_not.mpr hsl0
                    rw [if_f hne0, if_t hsl0]
                    have hnoatom' : ∀ e ∈ (walkChain Ipv6Walk.C (payloadLength6 p) (byteAt p pos) pos false
                        (pos + (8 + 8 * byteAt p (pos + 1)))
                        (Ipv6Walk.seg p (pos + (8 + 8 * byteAt p (pos + 1))) (limit6 p)) (v6PayloadLength p)).exts,
                        ¬ ∃ id, e.ext = .fragment 0 false id := by
                      intro e he
                      apply hnoatom e
                      rw [walkChain.eq_def, if_f hne59, if_f hnc0f, if_t hcext, if_f hl2, dif_t hfit8]
                      dsimp only; rw [hb1, hb0, hdrop_eq, if_t h43r, hsegL, if_f hne0]
                      exact List.mem_cons_of_mem _ he
                    exact ih (byteAt p pos) pos (pos + (8 + 8 * byteAt p (pos + 1))) false
                      (by omega) (by omega) (by omega) (fun h => (by cases h)) hnoatom'
                  · rw [if_t hsl0, if_f hsl0]
                    refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                      fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
                · have hne43 : nh ≠ nhRouting := h43
                  rw [if_f hne43, if_f h43]
                  have hcontent : slice (Ipv6Walk.seg p pos (limit6 p)) 2 (8 + 8 * byteAt p (pos + 1) - 2) =
                      Ipv6Walk.seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) := by
                    rw [Ipv6Walk.slice_seg]; unfold Ipv6Walk.seg
                    rw [List.take_drop, List.drop_drop, List.take_take]
                    congr 1; congr 1; omega
                  rw [hcontent]
                  have hbeqh : decide (nh = nhHopByHop) = (nh == 0) := by
                    unfold nhHopByHop; cases h : (nh == 0) <;> simp_all
                  rw [hbeqh]
                  have hopt_iff := walkOptions_ok_iff_options_ok c e4 e6 p (multicast6 (destination6 p)) (nh == 0)
                    pos (v6PayloadLength p) rfl (8 + 8 * byteAt p (pos + 1) - 2) (pos + 2)
                    (pos + (8 + 8 * byteAt p (pos + 1))) (by omega) (by omega) (by omega)
                  cases hws : (walkOptions Ipv6Walk.C (nh == 0) pos (v6PayloadLength p) (pos + 2)
                      (Ipv6Walk.seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))))).stop with
                  | none =>
                    have hok := hopt_iff.mp hws
                    rw [hok]; dsimp only
                    have hnoatom' : ∀ e ∈ (walkChain Ipv6Walk.C (payloadLength6 p) (byteAt p pos) pos false
                        (pos + (8 + 8 * byteAt p (pos + 1)))
                        (Ipv6Walk.seg p (pos + (8 + 8 * byteAt p (pos + 1))) (limit6 p)) (v6PayloadLength p)).exts,
                        ¬ ∃ id, e.ext = .fragment 0 false id := by
                      intro e he
                      apply hnoatom e
                      rw [walkChain.eq_def, if_f hne59, if_f hnc0f, if_t hcext, if_f hl2, dif_t hfit8]
                      dsimp only; rw [hb1, hb0, hdrop_eq, if_f hne43, hcontent, hbeqh, hws]
                      exact List.mem_cons_of_mem _ he
                    exact ih (byteAt p pos) pos (pos + (8 + 8 * byteAt p (pos + 1))) false
                      (by omega) (by omega) (by omega) (fun h => (by cases h)) hnoatom'
                  | some err =>
                    have hnok : options (hostOf c e4 e6) p (multicast6 (destination6 p)) (nh == 0)
                        (8 + 8 * byteAt p (pos + 1) - 2) (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) ≠ .ok :=
                      fun h => by rw [hopt_iff.mpr h] at hws; cases hws
                    cases hw_opt : options (hostOf c e4 e6) p (multicast6 (destination6 p)) (nh == 0)
                        (8 + 8 * byteAt p (pos + 1) - 2) (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) with
                    | ok => exact absurd hw_opt hnok
                    | discard =>
                      refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                        fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
                    | problem _ _ =>
                      refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                        fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
                    | malformed _ =>
                      refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                        fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
              · have hlt8 : limit6 p < pos + (8 + 8 * byteAt p (pos + 1)) := by rw [hb1, hseglen] at hfit8; omega
                rw [dif_f hfit8, if_t hlt8]
                refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                  fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by split at h <;> cases h)⟩
          · have hncext : ¬ (nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting) := by
              unfold nhHopByHop nhDestination nhRouting; omega
            have hnc44 : nh ≠ nhFragment := h44
            rw [if_f hncext, if_f hnc44, if_f hext]
            by_cases h51 : nh = 51
            · have hc51 : nh = nhAuth := h51
              have hup51 : nh = 50 ∨ nh = 51 ∨ nh = 58 ∨ (hostOf c e4 e6).upper6 nh = true := Or.inr (Or.inl h51)
              rw [if_t hc51, if_t hup51]
              by_cases hah : (ahMeaning true (Ipv6Walk.seg p pos (limit6 p))).isSome = true
              · rw [if_t hah]
                refine ⟨fun _ _ h => (by cases h), fun pr at_ h => ?_,
                  fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
                injection h with h1; injection h1 with h2 h3; subst h2; subst h3
                exact ⟨Or.inr h51, rfl⟩
              · rw [if_f hah]
                refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                  fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ pr at_ h => ?_⟩
                injection h with h1 _; subst h1; exact Or.inr h51
            · have hnc51 : nh ≠ nhAuth := h51
              rw [if_f hnc51]
              by_cases h50 : nh = 50
              · have hup50 : nh = 50 ∨ nh = 51 ∨ nh = 58 ∨ (hostOf c e4 e6).upper6 nh = true := Or.inl h50
                rw [if_t h50, if_t hup50]
                by_cases hesp : (espMeaning (Ipv6Walk.seg p pos (limit6 p))).isSome = true
                · rw [if_t hesp]
                  refine ⟨fun _ _ h => (by cases h), fun pr at_ h => ?_,
                    fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
                  injection h with h1; injection h1 with h2 h3; subst h2; subst h3
                  exact ⟨Or.inl h50, rfl⟩
                · rw [if_f hesp]
                  refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                    fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ pr at_ h => ?_⟩
                  injection h with h1 _; subst h1; exact Or.inl h50
              · rw [if_f h50]
                have hup_t : (nh = 50 ∨ nh = 51 ∨ nh = 58 ∨ (hostOf c e4 e6).upper6 nh = true) := by
                  by_cases h58 : nh = 58
                  · exact Or.inr (Or.inr (Or.inl h58))
                  · right; right; right; simp [hostOf, h58, h50, h51]
                have hrec_c : (nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true) := Or.inr rfl
                rw [if_t hrec_c, if_t hup_t]
                refine ⟨fun pr at_ h => ?_, fun _ _ h => (by cases h),
                  fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
                injection h with h1; injection h1 with h2 h3; subst h2; subst h3; rfl

theorem walkChain_to_walkFrom (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (p : Bytes) (h40 : 40 ≤ p.length) (hfit : limit6 p ≤ p.length)
    (hno_mj : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none))
    (hnoatom : NoAtomicFragment6 p) :
    let cw := ipv6Walk Ipv6Walk.C p
    let wk := walkFrom (hostOf c e4 e6) p (limit6 p) (byteAt p 6) 40 6 true
    (∀ pr at_, cw.result = .ok (.upper pr at_) → wk = .upper pr at_) ∧
    (∀ pr at_, cw.result = .ok (.ipsec pr at_) → (pr = 50 ∨ pr = 51) ∧ wk = .upper pr at_) ∧
    (∀ at_, cw.result = .ok (.noNext at_) → wk = .noNext) ∧
    (∀ at_, cw.result = .ok (.fragmentData at_) → ∃ pos' fld', wk = .fragment pos' fld') ∧
    (∀ errs, cw.result = .error errs → ∀ pr at_, wk = .upper pr at_ → pr = 50 ∨ pr = 51) := by
  have heq_cw : ipv6Walk Ipv6Walk.C p =
      walkChain Ipv6Walk.C (payloadLength6 p) (byteAt p 6) 6 true 40
        (Ipv6Walk.seg p 40 (limit6 p)) (v6PayloadLength p) := by
    have hpl_eq : v6PacketPayloadLength p = payloadLength6 p := rfl
    have hlim_eq : 40 + v6PacketPayloadLength p = limit6 p := by
      unfold limit6 payloadLength6; rfl
    unfold ipv6Walk v6Payload
    simp only [hno_mj, ↓reduceIte, Ipv6Walk.slice_seg, hlim_eq, hpl_eq]
    rfl
  unfold walkFrom
  have hnoatom' : ∀ e ∈ (walkChain Ipv6Walk.C (payloadLength6 p) (byteAt p 6) 6 true 40
      (Ipv6Walk.seg p 40 (limit6 p)) (v6PayloadLength p)).exts, ¬ ∃ id, e.ext = .fragment 0 false id := by
    rw [← heq_cw]; exact hnoatom
  have hmain := walkChain_eq_walk_aux c e4 e6 p h40 hfit hno_mj (limit6 p + 1) (byteAt p 6) 6 40 true
    (le_refl _) (by unfold limit6; omega) (by unfold limit6; omega) (fun _ => ⟨rfl, rfl⟩) hnoatom'
  rw [heq_cw]
  exact hmain

/-- A packet accepted by `walkFrom` with `NoAtomicFragment6` has no Fragment header
anywhere in its chain (`hasFragmentHeader6 p = false`), so `hadFragmentHeader = false`
in `Answer6` and `control6`. -/
private theorem frag_nonatom_not_upper {e : Ipv6ExtEntry} {s errs : List Ipv6Error} {pos pr at_ : Nat}
    (h : (if errs = [] then ({ exts := [e], soft := s, result := Except.ok (.fragmentData (pos + 8)) } : ChainWalk)
      else ({ exts := [], soft := s, result := Except.error errs } : ChainWalk)).result = .ok (.upper pr at_)) : False := by
  by_cases he : errs = []
  · rw [if_t he] at h; cases h
  · rw [if_f he] at h; cases h

private theorem walkChain_upper_no_frag_aux (pl : Nat) (basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (fromHdr : Bool),
      (∀ e ∈ (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).exts,
        ¬ ∃ id, e.ext = .fragment 0 false id) →
      (∃ pr at_, (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_)) →
      chainHasFragment nh l = false := by
  intro l
  refine bytes_strong_rec (P := fun l => ∀ (nh nhPos pos : Nat) (fromHdr : Bool),
      (∀ e ∈ (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).exts,
        ¬ ∃ id, e.ext = .fragment 0 false id) →
      (∃ pr at_, (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_)) →
      chainHasFragment nh l = false) (fun l ih => ?_) l
  intro nh nhPos pos fromHdr hnoatom ⟨pr, at_, hres⟩
  rw [walkChain.eq_def] at hres hnoatom
  rw [chainHasFragment.eq_def]
  by_cases h59 : nh = nhNoNext
  · rw [if_t h59] at hres; cases hres
  · rw [if_f h59] at hres hnoatom
    by_cases h0f : nh = nhHopByHop ∧ ¬ fromHdr
    · rw [if_t h0f] at hres; cases hres
    · rw [if_f h0f] at hres hnoatom
      by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
      · rw [if_t hext] at hres hnoatom
        have hne44 : nh ≠ nhFragment := by unfold nhHopByHop nhDestination nhRouting nhFragment at *; omega
        have hch : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhAuth := by omega
        rw [if_f hne44, if_t hch]
        by_cases hl2 : l.length < 2
        · rw [if_t hl2] at hres; cases hres
        · rw [if_f hl2] at hres hnoatom ⊢
          by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
          · rw [dif_t hfit] at hres hnoatom
            have hsz : extSize nh (byteAt l 1) = 8 + 8 * byteAt l 1 := by
              unfold extSize nhHopByHop nhDestination nhRouting nhFragment nhAuth at *
              rcases hext with rfl | rfl | rfl <;> rfl
            rw [hsz, dif_t hfit]
            by_cases h43 : nh = nhRouting
            · rw [if_t h43] at hres hnoatom
              by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
              · rw [if_t hsl] at hres; cases hres
              · rw [if_f hsl] at hres hnoatom
                exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
                  (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false
                  (fun e he => hnoatom e (List.mem_cons_of_mem _ he)) ⟨pr, at_, hres⟩
            · rw [if_f h43] at hres hnoatom; dsimp only at hres hnoatom
              cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2)
                  (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
              | some _ => rw [hws] at hres; cases hres
              | none =>
                rw [hws] at hres hnoatom
                exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
                  (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false
                  (fun e he => hnoatom e (List.mem_cons_of_mem _ he)) ⟨pr, at_, hres⟩
          · rw [dif_f hfit] at hres; cases hres
      · rw [if_f hext] at hres hnoatom
        by_cases h44 : nh = nhFragment
        · exfalso
          rw [if_t h44] at hres hnoatom
          by_cases hpl : pl > 65535
          · rw [if_t hpl] at hres; cases hres
          · rw [if_f hpl] at hres hnoatom
            by_cases hl8 : l.length < 8
            · rw [dif_t hl8] at hres; cases hres
            · rw [dif_f hl8] at hres hnoatom
              by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
              · rw [if_t h00] at hres; cases hres
              · rw [if_f h00] at hres hnoatom
                by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
                · rw [if_t hatom] at hnoatom
                  exact hnoatom ⟨pos, .fragment 0 false (BitVec.ofNat 32 (be32 l 4)), byteAt l 0⟩
                    (by simp [hatom.1, hatom.2]) ⟨_, rfl⟩
                · rw [if_f hatom] at hres
                  exact frag_nonatom_not_upper hres
        · rw [if_f h44] at hres
          by_cases h51 : nh = nhAuth
          · rw [if_t h51] at hres
            cases h : (ahMeaning true l).isSome <;> simp [h] at hres
          · have hnc : ¬ (nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhAuth) := by omega
            rw [if_f h44, if_f hnc]

theorem hasFragmentHeader6_false_of_upper (p : Bytes)
    (hno_mj : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none))
    (hnoatom : NoAtomicFragment6 p)
    (pr at_ : Nat) (hres : (ipv6Walk Ipv6Walk.C p).result = .ok (.upper pr at_)) :
    hasFragmentHeader6 p = false := by
  unfold hasFragmentHeader6
  unfold NoAtomicFragment6 at hnoatom
  unfold ipv6Walk at hres hnoatom
  simp only [hno_mj, ↓reduceIte] at hres hnoatom
  exact walkChain_upper_no_frag_aux (v6PacketPayloadLength p) (v6PayloadLength p)
    (v6Payload p) (v6NextHeader p) 6 40 true hnoatom ⟨pr, at_, hres⟩

/-! ## Tracking `h.field` through `ipv6.decode` for `Refused.Protocol` (`HandBack6`) -/

private theorem walkChain_upper_pos_le :
    ∀ (l : Bytes) (pl nh nhPos pos basePl : Nat) (fromHdr : Bool) (pr at_ : Nat),
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_) →
      pos ≤ at_ := by
  intro l
  refine bytes_strong_rec (P := fun l => ∀ (pl nh nhPos pos basePl : Nat) (fromHdr : Bool) (pr at_ : Nat),
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_) →
      pos ≤ at_) (fun l ih => ?_) l
  intro pl nh nhPos pos basePl fromHdr pr at_ hr
  rw [walkChain.eq_def] at hr
  by_cases c1 : nh = nhNoNext
  · rw [if_t c1] at hr; cases hr
  rw [if_f c1] at hr
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr
  · rw [if_t c2] at hr; cases hr
  rw [if_f c2] at hr
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [if_t c3] at hr
    by_cases hl2 : l.length < 2
    · rw [if_t hl2] at hr; cases hr
    rw [if_f hl2] at hr
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [dif_t hfit] at hr
      by_cases h43 : nh = nhRouting
      · rw [if_t h43] at hr
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [if_t hsl] at hr; cases hr
        · rw [if_f hsl] at hr
          have := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            pl (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) basePl false pr at_ hr
          omega
      · rw [if_f h43] at hr; dsimp only at hr
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ => rw [hws] at hr; cases hr
        | none =>
          rw [hws] at hr
          have := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            pl (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) basePl false pr at_ hr
          omega
    · rw [dif_f hfit] at hr; cases hr
  rw [if_f c3] at hr
  by_cases c4 : nh = nhFragment
  · rw [if_t c4] at hr
    by_cases hpl : pl > 65535
    · rw [if_t hpl] at hr; cases hr
    rw [if_f hpl] at hr
    by_cases hl8 : l.length < 8
    · rw [dif_t hl8] at hr; cases hr
    rw [dif_f hl8] at hr
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [if_t h00] at hr; cases hr
    rw [if_f h00] at hr
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [if_t hatom] at hr
      have := ih (l.drop 8) (by simp [List.length_drop]; omega)
        pl (byteAt l 0) pos (pos + 8) basePl false pr at_ hr
      omega
    · rw [if_f hatom] at hr
      exact (frag_nonatom_not_upper hr).elim
  rw [if_f c4] at hr
  by_cases c5 : nh = nhAuth
  · rw [if_t c5] at hr
    cases h : (ahMeaning true l).isSome <;> simp [h] at hr
  rw [if_f c5] at hr
  by_cases c6 : nh = 50
  · rw [if_t c6] at hr
    cases h : (espMeaning l).isSome <;> simp [h] at hr
  rw [if_f c6] at hr
  have hrec : nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true := Or.inr rfl
  rw [if_t hrec] at hr
  injection hr with h1; injection h1 with _ h2; omega

private theorem walkChain_unrecognized_of_upper (cfg : Ipv6Config) (pr : Nat)
    (hpr58 : pr ≠ 58) (hpr50 : pr ≠ 50) (hpr51 : pr ≠ 51)
    (hopt : ∀ n, cfg.recognizesOption n = Ipv6Walk.C.recognizesOption n)
    (hup : ∀ n, cfg.recognizesUpper n = decide (n ≠ pr)) :
    ∀ (l : Bytes) (pl nh nhPos pos basePl : Nat) (fromHdr : Bool),
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr pos) →
      (walkChain cfg pl nh nhPos fromHdr pos l basePl).result = .error [.nextHeaderUnrecognized nhPos] := by
  intro l pl nh nhPos pos basePl fromHdr hres
  rw [walkChain.eq_def] at hres ⊢
  by_cases h59 : nh = nhNoNext
  · rw [if_t h59] at hres; cases hres
  rw [if_f h59] at hres ⊢
  by_cases h0f : nh = nhHopByHop ∧ ¬ fromHdr
  · rw [if_t h0f] at hres; cases hres
  rw [if_f h0f] at hres ⊢
  by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · exfalso
    rw [if_t hext] at hres
    by_cases hl2 : l.length < 2
    · rw [if_t hl2] at hres; cases hres
    rw [if_f hl2] at hres
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [dif_t hfit] at hres
      by_cases h43 : nh = nhRouting
      · rw [if_t h43] at hres
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [if_t hsl] at hres; cases hres
        · rw [if_f hsl] at hres
          have := walkChain_upper_pos_le _ _ _ _ _ _ _ _ _ hres; omega
      · rw [if_f h43] at hres; dsimp only at hres
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ => rw [hws] at hres; cases hres
        | none =>
          rw [hws] at hres
          have := walkChain_upper_pos_le _ _ _ _ _ _ _ _ _ hres; omega
    · rw [dif_f hfit] at hres; cases hres
  rw [if_f hext] at hres ⊢
  by_cases h44 : nh = nhFragment
  · exfalso
    rw [if_t h44] at hres
    by_cases hpl : pl > 65535
    · rw [if_t hpl] at hres; cases hres
    rw [if_f hpl] at hres
    by_cases hl8 : l.length < 8
    · rw [dif_t hl8] at hres; cases hres
    rw [dif_f hl8] at hres
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [if_t h00] at hres; cases hres
    rw [if_f h00] at hres
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [if_t hatom] at hres
      have := walkChain_upper_pos_le _ _ _ _ _ _ _ _ _ hres; omega
    · rw [if_f hatom] at hres
      exact frag_nonatom_not_upper hres
  rw [if_f h44] at hres ⊢
  by_cases h51 : nh = nhAuth
  · rw [if_t h51] at hres; cases h : (ahMeaning true l).isSome <;> simp [h] at hres
  rw [if_f h51] at hres ⊢
  by_cases h50 : nh = 50
  · rw [if_t h50] at hres; cases h : (espMeaning l).isSome <;> simp [h] at hres
  rw [if_f h50] at hres ⊢
  have hrec_c : nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true := Or.inr rfl
  rw [if_t hrec_c] at hres
  injection hres with h1; injection h1 with hpr_eq _
  subst hpr_eq
  have hne58 : nh ≠ nhIcmpv6 := hpr58
  have hnu : cfg.recognizesUpper nh = false := by rw [hup]; simp
  have hnot_rec : ¬ (nh = nhIcmpv6 ∨ cfg.recognizesUpper nh = true) := by simp [hne58, hnu]
  rw [if_f hnot_rec]

private theorem walkOptions_congr_opt (cfg1 cfg2 : Ipv6Config)
    (hopt : ∀ n, cfg1.recognizesOption n = cfg2.recognizesOption n)
    (isHbh : Bool) (hdrPos basePl pos : Nat) (b : Bytes) :
    walkOptions cfg1 isHbh hdrPos basePl pos b = walkOptions cfg2 isHbh hdrPos basePl pos b := by
  refine bytes_strong_rec (P := fun b => ∀ pos,
      walkOptions cfg1 isHbh hdrPos basePl pos b = walkOptions cfg2 isHbh hdrPos basePl pos b) ?_ b pos
  intro b ih pos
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
          simp only [hrec, hopt]

section
open fictionet_proto_ip

/-- Direct recursive proof for `ipv6.step` + `ipv6.walk_loop` tracking `field`:
when `ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd` returns `.Ok (.Upper pr at_, fld)` with `pr.val ≠ 58`,
`fld.val < bd.end.val` and `walkChain cfg' ... = .error [.nextHeaderUnrecognized fld.val]`. -/
private theorem ext_never_end (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (t : ipv6.Tail) :
    ipv6.extension fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f ≠ ok (.End t) := by
  intro hg
  unfold ipv6.extension at hg
  cases hi : bd.end - a with
  | div => rw [hi] at hg; simp at hg
  | vis _ _ => rw [hi] at hg; simp at hg
  | ret i =>
    rw [hi, bind_ok] at hg
    split at hg
    · simp at hg
    · cases hi1 : a + 1#usize with
      | div => rw [hi1] at hg; simp at hg
      | vis _ _ => rw [hi1] at hg; simp at hg
      | ret i1 =>
        rw [hi1, bind_ok] at hg
        cases hi2 : Slice.index_usize p i1 with
        | div => rw [hi2] at hg; simp at hg
        | vis _ _ => rw [hi2] at hg; simp at hg
        | ret i2 =>
          rw [hi2, bind_ok, lift, bind_ok] at hg
          cases hi4 : 8#usize * UScalar.cast .Usize i2 with
          | div => rw [hi4] at hg; simp at hg
          | vis _ _ => rw [hi4] at hg; simp at hg
          | ret i4 =>
            rw [hi4, bind_ok] at hg
            cases hsz : 8#usize + i4 with
            | div => rw [hsz] at hg; simp at hg
            | vis _ _ => rw [hsz] at hg; simp at hg
            | ret size =>
              rw [hsz, bind_ok] at hg
              split at hg
              · simp at hg
              · split at hg
                · cases hi5 : a + 3#usize with
                  | div => rw [hi5] at hg; simp at hg
                  | vis _ _ => rw [hi5] at hg; simp at hg
                  | ret i5 =>
                    rw [hi5, bind_ok] at hg
                    cases hi6 : Slice.index_usize p i5 with
                    | div => rw [hi6] at hg; simp at hg
                    | vis _ _ => rw [hi6] at hg; simp at hg
                    | ret i6 =>
                      rw [hi6, bind_ok] at hg
                      split at hg
                      · cases hi7 : a + 2#usize with
                        | div => rw [hi7] at hg; simp at hg
                        | vis _ _ => rw [hi7] at hg; simp at hg
                        | ret i7 => rw [hi7, bind_ok] at hg; simp at hg
                      · cases hi7 : Slice.index_usize p a with
                        | div => rw [hi7] at hg; simp at hg
                        | vis _ _ => rw [hi7] at hg; simp at hg
                        | ret i7 =>
                          rw [hi7, bind_ok] at hg
                          cases hi8 : a + size with
                          | div => rw [hi8] at hg; simp at hg
                          | vis _ _ => rw [hi8] at hg; simp at hg
                          | ret i8 => rw [hi8, bind_ok] at hg; simp at hg
                · cases hcar : (if nx = ipv6.HOP_BY_HOP then ok ipv6.Carrier.HopByHop else ok ipv6.Carrier.Destination) with
                  | div => rw [hcar] at hg; simp at hg
                  | vis _ _ => rw [hcar] at hg; simp at hg
                  | ret car =>
                    rw [hcar, bind_ok] at hg
                    cases hi5 : a + 2#usize with
                    | div => rw [hi5] at hg; simp at hg
                    | vis _ _ => rw [hi5] at hg; simp at hg
                    | ret i5 =>
                      rw [hi5, bind_ok] at hg
                      cases hi6 : a + size with
                      | div => rw [hi6] at hg; simp at hg
                      | vis _ _ => rw [hi6] at hg; simp at hg
                      | ret i6 =>
                        rw [hi6, bind_ok] at hg
                        cases hr : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i5 i6 car bd.base with
                        | div => rw [hr] at hg; simp at hg
                        | vis _ _ => rw [hr] at hg; simp at hg
                        | ret r =>
                          rw [hr, bind_ok] at hg
                          cases r with
                          | Err _ => simp at hg
                          | Ok _ =>
                            cases hi7 : Slice.index_usize p a with
                            | div => rw [hi7] at hg; simp at hg
                            | vis _ _ => rw [hi7] at hg; simp at hg
                            | ret i7 => rw [hi7, bind_ok] at hg; simp at hg

private theorem ext_next_field (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (hle : a.val ≤ bd.end.val)
    (hcext : nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting)
    (h0f : ¬ (nx.val = nhHopByHop ∧ ¬ fst = true))
    (cfg' : Ipv6Config) (hopt : ∀ n, cfg'.recognizesOption n = Ipv6Walk.C.recognizesOption n)
    (n' : U8) (a' f' : Usize) (hg : ipv6.extension fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f = ok (.Next n' a' f')) :
    f'.val = a.val ∧
      (walkChain cfg' bd.payload.val nx.val f.val fst a.val
        (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
      (walkChain cfg' bd.payload.val n'.val f'.val false a'.val
        (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).result := by
  have hE' : bd.end.val ≤ (wire p.val).length := by simpa [Slice.length] using hE
  have hseglen := Ipv6Walk.seg_length (wire p.val) a.val bd.end.val hE'
  have h59 : nx.val ≠ nhNoNext := by unfold nhNoNext nhHopByHop nhDestination nhRouting at *; omega
  unfold ipv6.extension at hg
  obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (Usize.sub_spec (x := bd.end) (y := a) (by scalar_tac))
  rw [hi, bind_ok] at hg
  by_cases hi2 : i < 2#usize
  · rw [if_t hi2] at hg; simp at hg
  rw [if_f hi2] at hg
  have hge2 : 2 ≤ bd.end.val - a.val := by
    have h2i : ¬ i.val < 2 := by scalar_tac
    omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  have hi1v' : i1.val = a.val + 1 := by simpa [show (1#usize : Usize).val = 1 from rfl] using hi1v
  obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i1 (by omega))
  change b1.val = byteAt (wire p.val) i1.val at hb1v
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b1) (by
    rw [U8.cast_Usize_val_eq]; have := u8_lt b1; scalar_tac))
  have hi4v' : i4.val = 8 * b1.val := by
    rw [hi4v, U8.cast_Usize_val_eq]; rfl
  obtain ⟨size, hsz, hszv⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := i4) (by
    have := u8_lt b1; scalar_tac))
  have hszv' : size.val = 8 + 8 * b1.val := by
    rw [hszv, hi4v']; rfl
  rw [hi1, bind_ok, hb1, bind_ok, lift, bind_ok, hi4, bind_ok, hsz, bind_ok] at hg
  by_cases hgt : size > i
  · rw [if_t hgt] at hg; simp at hg
  rw [if_f hgt] at hg
  have hfit_sz : size.val ≤ bd.end.val - a.val := by
    have hsi : size.val ≤ i.val := by scalar_tac
    omega
  have hb1_seg : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 = b1.val := by
    rw [Ipv6Walk.byteAt_segk (wire p.val) a.val bd.end.val 1 hE' (by omega), ← hi1v', hb1v]
  have hb0_seg : byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = byteAt (wire p.val) a.val := by
    rw [Ipv6Walk.byteAt_segk (wire p.val) a.val bd.end.val 0 hE' (by omega), Nat.add_zero]
  have hfit_wc : 8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 ≤
      (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length := by rw [hb1_seg, hseglen]; omega
  have hnl2 : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 2 := by rw [hseglen]; omega
  have hdrop_eq : (Ipv6Walk.seg (wire p.val) a.val bd.end.val).drop (8 + 8 * b1.val) =
      Ipv6Walk.seg (wire p.val) (a.val + size.val) bd.end.val := by
    rw [Ipv6Walk.seg_drop, hszv']
  have hcontent : slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 (8 + 8 * b1.val - 2) =
      Ipv6Walk.seg (wire p.val) (a.val + 2) (a.val + size.val) := by
    rw [Ipv6Walk.slice_seg]
    unfold Ipv6Walk.seg
    rw [List.take_drop, List.drop_drop, List.take_take]
    congr 1; congr 1; omega
  by_cases h43 : nx = ipv6.ROUTING
  · rw [if_t h43] at hg
    have h43v : nx.val = nhRouting := by rw [h43, Ipv6Walk.k_routing]; rfl
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 3#usize) (by scalar_tac))
    have hi5v' : i5.val = a.val + 3 := by simpa [show (3#usize : Usize).val = 3 from rfl] using hi5v
    obtain ⟨b3, hb3, hb3v⟩ := ok_of_spec (Ipv6Walk.idx_spec p i5 (by omega))
    change b3.val = byteAt (wire p.val) i5.val at hb3v
    rw [hi5, bind_ok, hb3, bind_ok] at hg
    by_cases hsl : b3 != 0#u8
    · rw [if_t hsl] at hg
      obtain ⟨i7, hi7, _⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
      rw [hi7, bind_ok] at hg; simp at hg
    rw [if_f hsl] at hg
    have hb3_0 : b3.val = 0 := by simpa using hsl
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
    change i7.val = byteAt (wire p.val) a.val at hi7v
    obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := size) (by scalar_tac))
    rw [hi7, bind_ok, hi8, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg
    obtain ⟨rfl, rfl, rfl⟩ := hg
    refine ⟨rfl, ?_⟩
    rw [walkChain.eq_def]
    rw [if_f h59, if_f h0f, if_t hcext, if_f hnl2, dif_t hfit_wc, if_t h43v]
    have hseg0 : ¬ byteAt (slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2
        (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 - 2)) 1 ≠ 0 := by
      rw [hb1_seg, hcontent, Ipv6Walk.byteAt_segk (wire p.val) (a.val + 2) (a.val + size.val) 1 (by omega) (by omega)]
      rw [show a.val + 2 + 1 = i5.val by omega, ← hb3v, hb3_0]; omega
    rw [if_f hseg0]
    dsimp only
    rw [hb1_seg, hb0_seg, ← hi7v, hdrop_eq, ← hszv', ← hi8v]
  · rw [if_f h43] at hg
    have h43v : nx.val ≠ nhRouting := by
      intro h; apply h43; rw [Ipv6Walk.k_routing]; exact UScalar.eq_of_val_eq h
    let car := if nx = ipv6.HOP_BY_HOP then ipv6.Carrier.HopByHop else ipv6.Carrier.Destination
    have hcar_eq : (if nx = ipv6.HOP_BY_HOP then ok ipv6.Carrier.HopByHop else ok ipv6.Carrier.Destination) = ok car := by
      dsimp only [car]; split_ifs <;> rfl
    have hcar_hbh : car = ipv6.Carrier.HopByHop ↔ nx.val = nhHopByHop := by
      dsimp only [car]; rw [Ipv6Walk.k_hbh]
      by_cases h0 : nx = 0#u8
      · simp [h0, nhHopByHop]
      · have h0' : nx.val ≠ nhHopByHop := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp [h0, h0']
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
    have hi5v' : i5.val = a.val + 2 := by simpa [show (2#usize : Usize).val = 2 from rfl] using hi5v
    obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := size) (by scalar_tac))
    rw [hcar_eq, bind_ok, hi5, bind_ok, hi6, bind_ok] at hg
    have hopts : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i5 i6 car bd.base ⦃ r =>
        Ipv6Walk.OptRel r (walkOptions Ipv6Walk.C (decide (nx.val = nhHopByHop))
          a.val bd.base.val (a.val + 2) (Ipv6Walk.seg (wire p.val) (a.val + 2) (a.val + size.val))).stop ⦄ := by
      unfold ipv6.options
      have h := Ipv6Walk.options_loop_spec Ipv6Walk.receiver_represents p i6 bd.base (decide (nx.val = nhHopByHop)) a.val
        (by omega) (i6.val - i5.val) i5 (le_refl _) (by omega)
      rw [hi5v', hi6v] at h
      change ipv6.options_loop fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p i6 bd.base (decide (nx.val = nhHopByHop)) i5 ⦃ r => Ipv6Walk.OptRel r (walkOptions Ipv6Walk.C (decide (nx.val = nhHopByHop)) a.val bd.base.val (a.val + 2) (Ipv6Walk.seg (wire p.val) (a.val + 2) (a.val + size.val))).stop ⦄ at h
      cases hcar : car with
      | HopByHop =>
        have h0 : nx.val = nhHopByHop := hcar_hbh.mp hcar
        simpa [h0] using h
      | Destination =>
        have h0 : nx.val ≠ nhHopByHop := fun e => by have := hcar_hbh.mpr e; rw [hcar] at this; cases this
        simpa [h0] using h
    obtain ⟨r_opt, hropt, hopt_rel⟩ := ok_of_spec hopts
    rw [hropt, bind_ok] at hg
    cases r_opt with
    | Err _ => simp at hg
    | Ok _ =>
      have hstop_none : (walkOptions Ipv6Walk.C (decide (nx.val = nhHopByHop))
          a.val bd.base.val (a.val + 2) (Ipv6Walk.seg (wire p.val) (a.val + 2) (a.val + size.val))).stop = none := by
        simpa [Ipv6Walk.OptRel] using hopt_rel
      obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
      change i7.val = byteAt (wire p.val) a.val at hi7v
      change (do let i7 ← p.index_usize a; ok (ipv6.Step.Next i7 i6 a)) = ok (ipv6.Step.Next n' a' f') at hg
      rw [hi7, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg
      obtain ⟨rfl, rfl, rfl⟩ := hg
      refine ⟨rfl, ?_⟩
      rw [walkChain.eq_def]
      rw [if_f h59, if_f h0f, if_t hcext, if_f hnl2, dif_t hfit_wc, if_f h43v]
      have hstop_cfg : (walkOptions cfg' (decide (nx.val = nhHopByHop)) a.val bd.base.val (a.val + 2)
          (slice (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2
            (8 + 8 * byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 1 - 2))).stop = none := by
        rw [hb1_seg, hcontent, walkOptions_congr_opt cfg' Ipv6Walk.C hopt]
        exact hstop_none
      dsimp only
      rw [hstop_cfg]
      dsimp only
      rw [hb1_seg, hb0_seg, ← hi7v, hdrop_eq, ← hszv', ← hi6v]

private theorem frag_next_field (p : Slice U8) (bd : ipv6.Bounds) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (hle : a.val ≤ bd.end.val) (cfg' : Ipv6Config)
    (n' : U8) (a' f' : Usize) (hg : ipv6.fragment fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd a f = ok (.Next n' a' f')) :
    f'.val = a.val ∧
      (walkChain cfg' bd.payload.val nhFragment f.val fst a.val
        (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
      (walkChain cfg' bd.payload.val n'.val f'.val false a'.val
        (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).result := by
  have hE' : bd.end.val ≤ (wire p.val).length := by simpa [Slice.length] using hE
  have hseglen := Ipv6Walk.seg_length (wire p.val) a.val bd.end.val hE'
  unfold ipv6.fragment at hg
  by_cases hpl : bd.payload > ipv6.PAYLOAD_MAX
  · rw [if_t hpl] at hg; simp at hg
  rw [if_f hpl] at hg
  have hnpl : ¬ bd.payload.val > 65535 := by
    rw [Ipv6Walk.k_pmax] at hpl; scalar_tac
  obtain ⟨i, hi, hiv, _⟩ := ok_of_spec (Usize.sub_spec (x := bd.end) (y := a) (by scalar_tac))
  rw [hi, bind_ok] at hg
  by_cases hi8 : i < 8#usize
  · rw [if_t hi8] at hg; simp at hg
  rw [if_f hi8] at hg
  have hge8 : 8 ≤ bd.end.val - a.val := by
    have h8i : ¬ i.val < 8 := by scalar_tac
    omega
  obtain ⟨next, hnx, hnxv⟩ := ok_of_spec (Ipv6Walk.idx_spec p a (by omega))
  change next.val = byteAt (wire p.val) a.val at hnxv
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 2#usize) (by scalar_tac))
  have hi1v' : i1.val = a.val + 2 := by simpa [show (2#usize : Usize).val = 2 from rfl] using hi1v
  have hi1_fit : i1.val + 2 ≤ p.length := by omega
  obtain ⟨word, hword, hwordv⟩ := ok_of_spec (Ipv6Walk.be16_spec p i1 (by scalar_tac))
  change word.val = be16 (wire p.val) i1.val at hwordv
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U16.div_spec (x := word) (y := 8#u16) (by decide))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U16.rem_spec (x := word) (y := 2#u16) (by decide))
  rw [hnx, bind_ok, hi1, bind_ok, hword, bind_ok, hi2, bind_ok, lift, bind_ok, hi3, bind_ok] at hg
  set offset : Usize := UScalar.cast .Usize i2
  have hoff_v : offset.val = be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 := by
    rw [U16.cast_Usize_val_eq, hi2v, show (8#u16 : U16).val = 8 from rfl, hwordv, hi1v',
      Ipv6Walk.be16_segk (wire p.val) a.val bd.end.val 2 hE' (by omega)]
  have hi3_v : i3.val = be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 % 2 := by
    rw [hi3v, show (2#u16 : U16).val = 2 from rfl, hwordv, hi1v',
      Ipv6Walk.be16_segk (wire p.val) a.val bd.end.val 2 hE' (by omega)]
  by_cases h00 : ((offset = 0#usize) && (next = ipv6.HOP_BY_HOP)) = true
  · rw [if_t h00] at hg; simp at hg
  rw [if_f h00] at hg
  have hn00 : ¬ (be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 = 0 ∧
      byteAt (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 0 = nhHopByHop) := by
    intro ⟨h1, h2⟩; apply h00
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [Ipv6Walk.byteAt_segk (wire p.val) a.val bd.end.val 0 hE' (by omega), Nat.add_zero] at h2
    refine ⟨UScalar.eq_of_val_eq (by rw [hoff_v, h1]; rfl),
      by rw [Ipv6Walk.k_hbh]; exact UScalar.eq_of_val_eq (by rw [hnxv, h2]; rfl)⟩
  by_cases hatom : ((offset = 0#usize) && decide (¬ i3 = 1#u16)) = true
  · rw [if_t hatom] at hg
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 8#usize) (by scalar_tac))
    have hi4v' : i4.val = a.val + 8 := by simpa [show (8#usize : Usize).val = 8 from rfl] using hi4v
    rw [hi4, bind_ok, ok.injEq, ipv6.Step.Next.injEq] at hg
    obtain ⟨rfl, rfl, rfl⟩ := hg
    refine ⟨rfl, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hatom
    have hatom' : be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 / 8 = 0 ∧
        ¬ be16 (Ipv6Walk.seg (wire p.val) a.val bd.end.val) 2 % 2 = 1 :=
      ⟨by rw [← hoff_v, hatom.1]; rfl,
       fun h => hatom.2 (UScalar.eq_of_val_eq (by rw [hi3_v, h]; rfl))⟩
    rw [walkChain.eq_def]
    have h44_1 : nhFragment ≠ nhNoNext := by decide
    have h44_2 : ¬ (nhFragment = nhHopByHop ∧ ¬ fst = true) := by intro h; cases h.1
    have h44_3 : ¬ (nhFragment = nhHopByHop ∨ nhFragment = nhDestination ∨ nhFragment = nhRouting) := by decide
    have hnl8 : ¬ (Ipv6Walk.seg (wire p.val) a.val bd.end.val).length < 8 := by rw [hseglen]; omega
    rw [if_f h44_1, if_f h44_2, if_f h44_3, if_t rfl, if_f hnpl, dif_f hnl8, if_f hn00, if_t hatom']
    dsimp only
    rw [Ipv6Walk.byteAt_segk (wire p.val) a.val bd.end.val 0 hE' (by omega), Nat.add_zero, ← hnxv,
      Ipv6Walk.seg_drop, ← hi4v']
  · exfalso
    rw [if_f hatom] at hg
    obtain ⟨len, hlen, _⟩ := ok_of_spec (Usize.sub_spec (x := i) (y := 8#usize) (by scalar_tac))
    rw [hlen, bind_ok] at hg
    cases hb : core.num.Usize.is_multiple_of len 8#usize with
    | div => rw [hb] at hg; simp at hg
    | vis _ _ => rw [hb] at hg; simp at hg
    | ret b =>
      rw [hb, bind_ok] at hg
      split at hg
      · simp at hg
      · cases hbef : a - ipv6.HEADER with
        | div => rw [hbef] at hg; simp at hg
        | vis _ _ => rw [hbef] at hg; simp at hg
        | ret bef =>
          rw [hbef, bind_ok] at hg
          cases hi4 : 8#usize * offset with
          | div => rw [hi4] at hg; simp at hg
          | vis _ _ => rw [hi4] at hg; simp at hg
          | ret i4 =>
            rw [hi4, bind_ok] at hg
            cases hi5 : bef + i4 with
            | div => rw [hi5] at hg; simp at hg
            | vis _ _ => rw [hi5] at hg; simp at hg
            | ret i5 =>
              rw [hi5, bind_ok] at hg
              cases hi6 : i5 + len with
              | div => rw [hi6] at hg; simp at hg
              | vis _ _ => rw [hi6] at hg; simp at hg
              | ret i6 =>
                rw [hi6, bind_ok] at hg
                split at hg
                · simp at hg
                · cases hi7 : a + 8#usize with
                  | div => rw [hi7] at hg; simp at hg
                  | vis _ _ => rw [hi7] at hg; simp at hg
                  | ret i7 =>
                    rw [hi7, bind_ok] at hg
                    cases hcc : ipv6.chain_complete fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p next i7 bd.end with
                    | div => rw [hcc] at hg; simp at hg
                    | vis _ _ => rw [hcc] at hg; simp at hg
                    | ret b1 => rw [hcc, bind_ok] at hg; split at hg <;> simp at hg

private theorem frag_never_end_upper (p : Slice U8) (bd : ipv6.Bounds) (a f : Usize) (pr : U8) (at_ : Usize) :
    ipv6.fragment fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd a f ≠ ok (.End (.Upper pr at_)) := by
  intro hg
  unfold ipv6.fragment at hg
  split at hg
  · simp at hg
  · cases hi : bd.end - a with
    | div => rw [hi] at hg; simp at hg
    | vis _ _ => rw [hi] at hg; simp at hg
    | ret i =>
      rw [hi, bind_ok] at hg
      split at hg
      · simp at hg
      · cases hnx : Slice.index_usize p a with
        | div => rw [hnx] at hg; simp at hg
        | vis _ _ => rw [hnx] at hg; simp at hg
        | ret nx =>
          rw [hnx, bind_ok] at hg
          cases hi1 : a + 2#usize with
          | div => rw [hi1] at hg; simp at hg
          | vis _ _ => rw [hi1] at hg; simp at hg
          | ret i1 =>
            rw [hi1, bind_ok] at hg
            cases hw : ipv6.be16 p i1 with
            | div => rw [hw] at hg; simp at hg
            | vis _ _ => rw [hw] at hg; simp at hg
            | ret w =>
              rw [hw, bind_ok] at hg
              cases hi2 : w / 8#u16 with
              | div => rw [hi2] at hg; simp at hg
              | vis _ _ => rw [hi2] at hg; simp at hg
              | ret i2 =>
                rw [hi2, bind_ok, lift, bind_ok] at hg
                cases hi3 : w % 2#u16 with
                | div => rw [hi3] at hg; simp at hg
                | vis _ _ => rw [hi3] at hg; simp at hg
                | ret i3 =>
                  rw [hi3, bind_ok] at hg
                  split at hg
                  · simp at hg
                  · split at hg
                    · cases hi4 : a + 8#usize with
                      | div => rw [hi4] at hg; simp at hg
                      | vis _ _ => rw [hi4] at hg; simp at hg
                      | ret i4 => rw [hi4, bind_ok] at hg; simp at hg
                    · cases hlen : i - 8#usize with
                      | div => rw [hlen] at hg; simp at hg
                      | vis _ _ => rw [hlen] at hg; simp at hg
                      | ret len =>
                        rw [hlen, bind_ok] at hg
                        cases hb : core.num.Usize.is_multiple_of len 8#usize with
                        | div => rw [hb] at hg; simp at hg
                        | vis _ _ => rw [hb] at hg; simp at hg
                        | ret b =>
                          rw [hb, bind_ok] at hg
                          split at hg
                          · simp at hg
                          · cases hbef : a - ipv6.HEADER with
                            | div => rw [hbef] at hg; simp at hg
                            | vis _ _ => rw [hbef] at hg; simp at hg
                            | ret bef =>
                              rw [hbef, bind_ok] at hg
                              cases hi4 : 8#usize * UScalar.cast .Usize i2 with
                              | div => rw [hi4] at hg; simp at hg
                              | vis _ _ => rw [hi4] at hg; simp at hg
                              | ret i4 =>
                                rw [hi4, bind_ok] at hg
                                cases hi5 : bef + i4 with
                                | div => rw [hi5] at hg; simp at hg
                                | vis _ _ => rw [hi5] at hg; simp at hg
                                | ret i5 =>
                                  rw [hi5, bind_ok] at hg
                                  cases hi6 : i5 + len with
                                  | div => rw [hi6] at hg; simp at hg
                                  | vis _ _ => rw [hi6] at hg; simp at hg
                                  | ret i6 =>
                                    rw [hi6, bind_ok] at hg
                                    split at hg
                                    · simp at hg
                                    · cases hi7 : a + 8#usize with
                                      | div => rw [hi7] at hg; simp at hg
                                      | vis _ _ => rw [hi7] at hg; simp at hg
                                      | ret i7 =>
                                        rw [hi7, bind_ok] at hg
                                        cases hcc : ipv6.chain_complete fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p nx i7 bd.end with
                                        | div => rw [hcc] at hg; simp at hg
                                        | vis _ _ => rw [hcc] at hg; simp at hg
                                        | ret b1 => rw [hcc, bind_ok] at hg; split at hg <;> simp at hg

/-- Direct recursive proof for `ipv6.step` + `ipv6.walk_loop` tracking `field`:
when `ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd` returns `.Ok (.Upper pr at_, fld)` with `pr.val ≠ 58`,
`fld.val < bd.end.val` and `walkChain cfg' ... = .error [.nextHeaderUnrecognized fld.val]`. -/
private theorem step_field_spec (p : Slice U8) (bd : ipv6.Bounds) (nx : U8) (a f : Usize) (fst : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ a.val) (hle : a.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) (pr : U8) (hpr58 : pr.val ≠ 58)
    (cfg' : Ipv6Config)
    (hopt : ∀ n, cfg'.recognizesOption n = Ipv6Walk.C.recognizesOption n)
    (hup : ∀ n, cfg'.recognizesUpper n = decide (n ≠ pr.val)) :
    ipv6.step fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd nx a f fst ⦃ g =>
      Ipv6Walk.StepRel Ipv6Walk.C p bd (Ipv6Walk.WC Ipv6Walk.C p bd nx.val f.val fst a.val) a.val g ∧
      (∀ n' a' f', g = .Next n' a' f' → f'.val = a.val ∧
        (walkChain cfg' bd.payload.val nx.val f.val fst a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
          (walkChain cfg' bd.payload.val n'.val f'.val false a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).result) ∧
      (∀ at_, g = .End (.Upper pr at_) →
        (walkChain cfg' bd.payload.val nx.val f.val fst a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
          .error [.nextHeaderUnrecognized f.val]) ⦄ := by
  have hs := Ipv6Walk.step_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p bd nx a f fst hE h40 hle hend
  obtain ⟨g, hg, hrel⟩ := ok_of_spec hs
  rw [hg, WP.spec_ok]
  refine ⟨hrel, ?_, ?_⟩
  · intro n' a' f' hgn
    subst hgn
    unfold ipv6.step at hg
    rw [Ipv6Walk.k_nonext, Ipv6Walk.k_hbh, Ipv6Walk.k_dest, Ipv6Walk.k_routing,
      Ipv6Walk.k_frag, Ipv6Walk.k_ah, Ipv6Walk.k_esp] at hg
    split at hg
    · simp at hg
    split at hg
    · simp at hg
    split at hg
    · rename_i hnot59 hnot0f hx
      have hcext : nx.val = nhHopByHop ∨ nx.val = nhDestination ∨ nx.val = nhRouting := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
        rcases hx with (rfl | rfl) | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
      have h0f : ¬ (nx.val = nhHopByHop ∧ ¬ fst = true) := by
        intro ⟨h0, hf⟩; apply hnot0f
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        exact ⟨UScalar.eq_of_val_eq (by rw [h0]; rfl), hf⟩
      exact ext_next_field p bd nx a f fst hE hle hcext h0f cfg' hopt n' a' f' hg
    split at hg
    · rename_i h44
      have h44v : nx.val = nhFragment := by rw [h44]; rfl
      rw [h44v]
      exact frag_next_field p bd a f fst hE hle cfg' n' a' f' hg
    split at hg
    · exfalso
      unfold ipv6.ah at hg
      cases hi : bd.end - a with
      | div => rw [hi] at hg; simp at hg
      | vis _ _ => rw [hi] at hg; simp at hg
      | ret i =>
        rw [hi, bind_ok] at hg; split at hg; · simp at hg
        cases hi1 : a + 1#usize with
        | div => rw [hi1] at hg; simp at hg
        | vis _ _ => rw [hi1] at hg; simp at hg
        | ret i1 =>
          rw [hi1, bind_ok] at hg
          cases hl1 : Slice.index_usize p i1 with
          | div => rw [hl1] at hg; simp at hg
          | vis _ _ => rw [hl1] at hg; simp at hg
          | ret l1 =>
            rw [hl1, bind_ok] at hg
            cases hsz : ipv6.extension_size ipv6.AH l1 with
            | div => rw [hsz] at hg; simp at hg
            | vis _ _ => rw [hsz] at hg; simp at hg
            | ret sz =>
              rw [hsz, bind_ok] at hg
              cases hm : ipv6.ah_misaligned ipv6.AH sz with
              | div => rw [hm] at hg; simp at hg
              | vis _ _ => rw [hm] at hg; simp at hg
              | ret m =>
                rw [hm, bind_ok] at hg; split at hg; · simp at hg
                split at hg; · simp at hg
                cases hi3 : a + 4#usize with
                | div => rw [hi3] at hg; simp at hg
                | vis _ _ => rw [hi3] at hg; simp at hg
                | ret i3 =>
                  rw [hi3, bind_ok] at hg
                  cases hspi : ipv6.be32 p i3 with
                  | div => rw [hspi] at hg; simp at hg
                  | vis _ _ => rw [hspi] at hg; simp at hg
                  | ret spi => rw [hspi, bind_ok] at hg; split at hg <;> simp at hg
    split at hg
    · exfalso
      unfold ipv6.esp at hg
      cases hi : bd.end - a with
      | div => rw [hi] at hg; simp at hg
      | vis _ _ => rw [hi] at hg; simp at hg
      | ret i =>
        rw [hi, bind_ok] at hg; split at hg; · simp at hg
        cases hspi : ipv6.be32 p a with
        | div => rw [hspi] at hg; simp at hg
        | vis _ _ => rw [hspi] at hg; simp at hg
        | ret spi => rw [hspi, bind_ok] at hg; split at hg <;> simp at hg
    · simp at hg
  · intro at_ hge
    subst hge
    have hwc_ok : (walkChain Ipv6Walk.C bd.payload.val nx.val f.val fst a.val
        (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result = .ok (.upper pr.val at_.val) := by
      simpa [wire, Ipv6Walk.StepRel, Ipv6Walk.WC, Ipv6Walk.tailSpec] using hrel
    unfold ipv6.step at hg
    rw [Ipv6Walk.k_nonext, Ipv6Walk.k_hbh, Ipv6Walk.k_dest, Ipv6Walk.k_routing,
      Ipv6Walk.k_frag, Ipv6Walk.k_ah, Ipv6Walk.k_esp] at hg
    split at hg; · simp at hg
    split at hg; · simp at hg
    split at hg; · exact absurd hg (ext_never_end p bd nx a f _)
    split at hg; · exact absurd hg (frag_never_end_upper p bd a f pr at_)
    split at hg
    · exfalso
      have hah := Ipv6Walk.ah_spec (cfg := Ipv6Walk.C) p bd a f.val fst hE hle
      rw [hg, WP.spec_ok] at hah
      simp only [Ipv6Walk.StepRel, Ipv6Walk.WC, Ipv6Walk.tailSpec] at hah
      rw [walkChain.eq_def] at hah
      have h1 : nhAuth ≠ nhNoNext := by decide
      have h2 : ¬ (nhAuth = nhHopByHop ∧ ¬ fst = true) := by intro h; cases h.1
      have h3 : ¬ (nhAuth = nhHopByHop ∨ nhAuth = nhDestination ∨ nhAuth = nhRouting) := by decide
      have h4 : nhAuth ≠ nhFragment := by decide
      rw [if_f h1, if_f h2, if_f h3, if_f h4, if_t rfl] at hah
      split at hah <;> simp at hah
    split at hg
    · exfalso
      have hesp := Ipv6Walk.esp_spec (cfg := Ipv6Walk.C) p bd a f.val fst hE hle
      rw [hg, WP.spec_ok] at hesp
      simp only [Ipv6Walk.StepRel, Ipv6Walk.WC, Ipv6Walk.tailSpec] at hesp
      rw [walkChain.eq_def] at hesp
      have h1 : (50 : Nat) ≠ nhNoNext := by decide
      have h2 : ¬ ((50 : Nat) = nhHopByHop ∧ ¬ fst = true) := by intro h; cases h.1
      have h3 : ¬ ((50 : Nat) = nhHopByHop ∨ 50 = nhDestination ∨ 50 = nhRouting) := by decide
      have h4 : (50 : Nat) ≠ nhFragment := by decide
      have h5 : (50 : Nat) ≠ nhAuth := by decide
      rw [if_f h1, if_f h2, if_f h3, if_f h4, if_f h5, if_t rfl] at hesp
      split at hesp <;> simp at hesp
    · rename_i _ _ _ _ hne51 hne50
      simp only [ok.injEq, ipv6.Step.End.injEq, ipv6.Tail.Upper.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      have hpr50 : nx.val ≠ 50 := fun e => hne50 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have hpr51 : nx.val ≠ 51 := fun e => hne51 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      exact walkChain_unrecognized_of_upper cfg' nx.val hpr58 hpr50 hpr51 hopt hup
        (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.payload.val nx.val f.val a.val bd.base.val fst hwc_ok

private theorem walk_loop_field_unrec (p : Slice U8) (bd : ipv6.Bounds) (hE : bd.end.val ≤ p.length)
    (hend : bd.end.val = 40 + bd.payload.val) (pr : U8) (hpr58 : pr.val ≠ 58)
    (cfg' : Ipv6Config)
    (hopt : ∀ n, cfg'.recognizesOption n = Ipv6Walk.C.recognizesOption n)
    (hup : ∀ n, cfg'.recognizesUpper n = decide (n ≠ pr.val)) :
    ∀ n (going : ipv6.Step) (nx : U8) (a f : Usize) (fst : Bool),
      bd.end.val - a.val ≤ n → 40 ≤ a.val → a.val ≤ bd.end.val → f.val < bd.end.val →
      Ipv6Walk.StepRel Ipv6Walk.C p bd (Ipv6Walk.WC Ipv6Walk.C p bd nx.val f.val fst a.val) a.val going →
      (∀ n' a' f', going = .Next n' a' f' → f'.val = a.val ∧
        (walkChain cfg' bd.payload.val nx.val f.val fst a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
          (walkChain cfg' bd.payload.val n'.val f'.val false a'.val (Ipv6Walk.seg (wire p.val) a'.val bd.end.val) bd.base.val).result) →
      (∀ at_, going = .End (.Upper pr at_) →
        (walkChain cfg' bd.payload.val nx.val f.val fst a.val (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
          .error [.nextHeaderUnrecognized f.val]) →
      ipv6.walk_loop fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes going p bd nx a f fst ⦃ r =>
        ∀ at_, r.2 = .End (.Upper pr at_) →
          r.1.val < bd.end.val ∧
          (walkChain cfg' bd.payload.val nx.val f.val fst a.val
            (Ipv6Walk.seg (wire p.val) a.val bd.end.val) bd.base.val).result =
            .error [.nextHeaderUnrecognized r.1.val] ⦄ := by
  intro n
  induction n with
  | zero =>
    intro going nx a f fst hn h40 hle hf hrel hnext hend_u
    cases going with
    | Next _ _ _ => simp only [Ipv6Walk.StepRel] at hrel; omega
    | End t =>
      rw [ipv6.walk_loop, WP.spec_ok]
      intro at_ ht; injection ht with ht; subst ht
      exact ⟨hf, hend_u at_ rfl⟩
    | Refused _ => rw [ipv6.walk_loop, WP.spec_ok]; intro _ h; cases h
  | succ n ih =>
    intro going nx a f fst hn h40 hle hf hrel hnext hend_u
    cases going with
    | Next n' a' f' =>
      obtain ⟨hlt, hle', _, _⟩ := hrel
      obtain ⟨hf'eq, hwc_step⟩ := hnext n' a' f' rfl
      rw [ipv6.walk_loop]
      apply WP.spec_bind (step_field_spec p bd n' a' f' false hE (by omega) hle' hend pr hpr58 cfg' hopt hup)
      intro g ⟨hgrel, hgnext, hgend⟩
      have hrec := ih g n' a' f' false (by omega) (by omega) hle' (by omega) hgrel hgnext hgend
      apply WP.spec_mono hrec
      intro r hr at_ hat
      obtain ⟨hr1, hr2⟩ := hr at_ hat
      exact ⟨hr1, hwc_step.trans hr2⟩
    | End t =>
      rw [ipv6.walk_loop, WP.spec_ok]
      intro at_ ht; injection ht with ht; subst ht
      exact ⟨hf, hend_u at_ rfl⟩
    | Refused _ => rw [ipv6.walk_loop, WP.spec_ok]; intro _ h; cases h

/-- When `ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)` with `h.tail = .Upper pr at_` and `pr ≠ 58`,
then `h.field.val < h.end.val` and in the config `cfg'` where `pr` is no longer
recognized as an upper protocol, `Ipv6HasError cfg' (wire p.val) (.nextHeaderUnrecognized h.field.val)`. -/
theorem decode_field_unrecognized (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (p : Slice U8) (h : ipv6.Packet) (pr : U8) (at_ : Usize)
    (hdec : ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h)) (htail : h.tail = .Upper pr at_) (hpr58 : pr.val ≠ 58) :
    h.field.val < h.end.val ∧
      let cfg' : HostConfig :=
        { hostOf c e4 e6 with upper6 := fun n => decide (n ≠ pr.val) && (hostOf c e4 e6).upper6 n }
      Ipv6HasError (protocolConfig6 cfg') (wire p.val) (.nextHeaderUnrecognized h.field.val) := by
  let cfg' : HostConfig :=
    { hostOf c e4 e6 with upper6 := fun n => decide (n ≠ pr.val) && (hostOf c e4 e6).upper6 n }
  -- Use `ipv6_packet_decode` for the basic header facts:
  have hspec := Ipv6Walk.ipv6_packet_decode p
  rw [hdec, WP.spec_ok] at hspec
  obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq⟩ := hspec
  have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
      v6Version (wire p.val) = 6 := by
    unfold ipv6Meaning at hmean
    by_contra hc
    have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
    rw [if_f hneg] at hmean; cases hmean
  have h40 : 40 ≤ p.length := by simpa [Slice.length] using hcond.1
  have hfit : 40 + v6PacketPayloadLength (wire p.val) ≤ p.length := by simpa [Slice.length] using hcond.2.1
  have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
      v6ValidJumboField (wire p.val) = none) := by
    intro hmj
    have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
        (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
        v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
    have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
        v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
        v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
    unfold ipv6Meaning ipv6Walk at hmean
    rw [if_t hcond', if_t hmj'] at hmean
    by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
        48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
    · rw [if_t h48] at hmean
      dsimp only at hmean
      cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
          true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
          (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
        (rw [hws] at hmean; cases hmean)
    · rw [if_f h48] at hmean; cases hmean
  -- Show `h.field` came from `ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd`:
  have hwalk_ok : ∃ bd : ipv6.Bounds, bd.end = h.end ∧ bd.end.val ≤ p.length ∧
      bd.end.val = 40 + bd.payload.val ∧ bd.payload.val = v6PacketPayloadLength (wire p.val) ∧
      bd.base.val = v6PayloadLength (wire p.val) ∧
      ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p bd = ok (.Ok (h.tail, h.field)) := by
    unfold ipv6.decode at hdec
    rw [Ipv6Walk.k_header] at hdec
    have hn40 : ¬ Slice.len p < 40#usize := by scalar_tac
    simp only [hn40, ↓reduceIte] at hdec
    obtain ⟨b0, hb0, hb0v⟩ := ok_of_spec (Ipv6Walk.idx_spec p 0#usize (by scalar_tac))
    obtain ⟨ver, hver, hverv, _⟩ := ok_of_spec (U8.ShiftRight_IScalar_spec b0 4#i32 (by decide) (by decide))
    have hver6 : ver = 6#u8 := UScalar.eq_of_val_eq (by
      rw [hverv, Nat.shiftRight_eq_div_pow, hb0v]; exact hcond.2.2)
    obtain ⟨base16, hbase16, hbase16v⟩ := ok_of_spec (Ipv6Walk.be16_spec p 4#usize (by scalar_tac))
    obtain ⟨nh, hnh, hnhv⟩ := ok_of_spec (Ipv6Walk.idx_spec p 6#usize (by scalar_tac))
    have h48 : (40#usize : Usize) + 8#usize = ok 48#usize := by
      obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
      rw [hv, show v = 48#usize from UScalar.eq_of_val_eq hvv]
    rw [hb0, bind_ok, hver, bind_ok, if_f (by simp [hver6]), hbase16, bind_ok, lift, bind_ok,
      hnh, bind_ok, h48, bind_ok] at hdec
    set base : Usize := UScalar.cast .Usize base16
    have hbasev : base.val = v6PayloadLength (wire p.val) := by
      rw [U16.cast_Usize_val_eq, hbase16v]; rfl
    -- Skip past the early HBH check (either branch leads to `payload_length` since `hdec = ok (.Ok h)`):
    have htail_dec : (do
        let payload ← ipv6.payload_length p base
        let i13 := Slice.len p
        let i14 ← i13 - 40#usize
        if i14 < payload then ok (core.result.Result.Err ipv6.Error.Truncated)
        else if ((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (payload <= ipv6.PAYLOAD_MAX)
          then do let e ← ipv6.missing_jumbo fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p; ok (core.result.Result.Err e)
          else do
            let i15 ← 40#usize + payload
            let r1 ← ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p { «end» := i15, payload, base }
            match r1 with
            | core.result.Result.Ok p1 =>
              let (tail, field) := p1
              let i16 ← ipv6.be128 p 8#usize
              let i17 ← ipv6.be128 p 24#usize
              ok (core.result.Result.Ok ({ «end» := i15, tail, field, source := i16, destination := i17 } : ipv6.Packet))
            | core.result.Result.Err error => ok (core.result.Result.Err error)) = ok (core.result.Result.Ok h) := by
      by_cases hcand : ((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (Slice.len p >= 48#usize)
      · simp only [hcand, ↓reduceIte] at hdec
        have h41 : (40#usize : Usize) + 1#usize = ok 41#usize := by
          obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 1#usize) (by scalar_tac))
          rw [hv, show v = 41#usize from UScalar.eq_of_val_eq hvv]
        rw [h41, bind_ok] at hdec
        have hge48 : 48 ≤ p.length := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcand; scalar_tac
        obtain ⟨b41, hb41, _⟩ := ok_of_spec (Ipv6Walk.idx_spec p 41#usize (by scalar_tac))
        obtain ⟨x1, hx1, hx1v⟩ := ok_of_spec (UScalar.mul_spec (x := 8#usize) (y := UScalar.cast .Usize b41) (by
          rw [U8.cast_Usize_val_eq]; have := u8_lt b41; scalar_tac))
        obtain ⟨he, hhe, _⟩ := ok_of_spec (UScalar.add_spec (x := 48#usize) (y := x1) (by
          rw [hx1v, U8.cast_Usize_val_eq]; have := u8_lt b41; scalar_tac))
        rw [hb41, bind_ok, lift, bind_ok, hx1, bind_ok, hhe, bind_ok] at hdec
        by_cases hle_e : Slice.len p >= he
        · simp only [hle_e, ↓reduceIte] at hdec
          have h42 : (40#usize : Usize) + 2#usize = ok 42#usize := by
            obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 2#usize) (by scalar_tac))
            rw [hv, show v = 42#usize from UScalar.eq_of_val_eq hvv]
          rw [h42, bind_ok] at hdec
          cases ho : ipv6.options fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p 42#usize he ipv6.Carrier.HopByHop 0#usize with
          | ret res =>
            rw [ho, bind_ok] at hdec
            cases res with
            | Ok _ => exact hdec
            | Err _ => simp at hdec
          | vis _ _ => rw [ho] at hdec; simp at hdec
          | div => rw [ho] at hdec; simp at hdec
        · simp only [hle_e, ↓reduceIte] at hdec; exact hdec
      · simp only [hcand, ↓reduceIte] at hdec; exact hdec
    obtain ⟨pay, hpay, hpayv⟩ := ok_of_spec (Ipv6Walk.payload_length_spec p base h40 hbasev)
    obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len p) (y := 40#usize) (by scalar_tac))
    rw [hpay, bind_ok] at htail_dec
    dsimp only at htail_dec
    rw [hrem, bind_ok] at htail_dec
    have hnot_lt : ¬ rem < pay := by
      intro hlt; rw [if_t hlt] at htail_dec; simp at htail_dec
    have hnot_mj : ¬ (((base = 0#usize) && (nh = ipv6.HOP_BY_HOP)) && (pay <= ipv6.PAYLOAD_MAX)) = true := by
      intro hmj; rw [if_f hnot_lt, if_t hmj] at htail_dec
      cases hmj_e : ipv6.missing_jumbo fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p with
      | ret _ => rw [hmj_e, bind_ok] at htail_dec; simp at htail_dec
      | vis _ _ => rw [hmj_e] at htail_dec; simp at htail_dec
      | div => rw [hmj_e] at htail_dec; simp at htail_dec
    rw [if_f hnot_lt, if_f hnot_mj] at htail_dec
    obtain ⟨i15, hi15, hi15v⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := pay) (by scalar_tac))
    rw [hi15, bind_ok] at htail_dec
    cases hw : ipv6.walk fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p { «end» := i15, payload := pay, base := base } with
    | ret res =>
      rw [hw, bind_ok] at htail_dec
      cases res with
      | Err _ => simp at htail_dec
      | Ok tf =>
        rcases tf with ⟨t1, f1⟩
        obtain ⟨s128, hs128, _⟩ := ok_of_spec (Ipv6Walk.be128_spec p 8#usize (by scalar_tac))
        obtain ⟨d128, hd128, _⟩ := ok_of_spec (Ipv6Walk.be128_spec p 24#usize (by scalar_tac))
        change (do
          let i16 ← ipv6.be128 p 8#usize
          let i17 ← ipv6.be128 p 24#usize
          ok (core.result.Result.Ok ({ «end» := i15, tail := t1, field := f1, source := i16, destination := i17 } : ipv6.Packet))) =
          ok (core.result.Result.Ok h) at htail_dec
        rw [hs128, bind_ok, hd128, bind_ok, ok.injEq, core.result.Result.Ok.injEq] at htail_dec
        subst htail_dec
        have h40_v : (40#usize : Usize).val = 40 := rfl
        have hplen_v : (Slice.len p).val = p.length := rfl
        rw [h40_v] at hi15v hremv
        rw [hplen_v] at hremv
        have hpay_le : pay.val ≤ p.length - 40 := by
          by_contra hlt
          exact hnot_lt (by show rem.val < pay.val; omega)
        exact ⟨{ «end» := i15, payload := pay, base := base }, rfl, by dsimp only; omega, by dsimp only; omega, hpayv, hbasev, hw⟩
    | vis _ _ => rw [hw] at htail_dec; simp at htail_dec
    | div => rw [hw] at htail_dec; simp at htail_dec
  obtain ⟨bd, hbd_end, hbd_le, hbd_40, hbd_pay, hbd_base, hwalk⟩ := hwalk_ok
  -- Check `walkChain cfg'` matches `cfg'`:
  have hopt_cfg' : ∀ n, (protocolConfig6 cfg').recognizesOption n = Ipv6Walk.C.recognizesOption n := fun _ => rfl
  -- Note: `walkChain` only queries `recognizesUpper` when `nh ∉ {59, 0, 60, 43, 44, 51, 50, 58}`,
  -- where `(protocolConfig6 cfg').recognizesUpper n = decide (n ≠ pr.val)`!
  let cfg2 : Ipv6Config :=
    { recognizesOption := fun _ => false
      recognizesUpper := fun n => decide (n ≠ pr.val)
      upperHeaderLen := (protocolConfig6 cfg').upperHeaderLen }
  have hwc_cfg'_eq : ∀ (l : Bytes) (pl nh nhPos pos basePl : Nat) (fromHdr : Bool),
      (walkChain (protocolConfig6 cfg') pl nh nhPos fromHdr pos l basePl).result =
        (walkChain cfg2 pl nh nhPos fromHdr pos l basePl).result := by
    intro l
    refine bytes_strong_rec (P := fun l => ∀ (pl nh nhPos pos basePl : Nat) (fromHdr : Bool),
        (walkChain (protocolConfig6 cfg') pl nh nhPos fromHdr pos l basePl).result =
          (walkChain cfg2 pl nh nhPos fromHdr pos l basePl).result) (fun l ih => ?_) l
    intro pl nh nhPos pos basePl fromHdr
    conv_lhs => rw [walkChain.eq_def]
    conv_rhs => rw [walkChain.eq_def]
    by_cases c1 : nh = nhNoNext
    · rw [if_t c1, if_t c1]
    rw [if_f c1, if_f c1]
    by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr
    · rw [if_t c2, if_t c2]
    rw [if_f c2, if_f c2]
    by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · rw [if_t c3, if_t c3]
      by_cases hl2 : l.length < 2
      · rw [if_t hl2, if_t hl2]
      rw [if_f hl2, if_f hl2]
      by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
      · rw [dif_t hfit, dif_t hfit]
        by_cases h43 : nh = nhRouting
        · rw [if_t h43, if_t h43]
          by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
          · rw [if_t hsl, if_t hsl]
          · rw [if_f hsl, if_f hsl]
            exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ _
        · rw [if_f h43, if_f h43]; dsimp only
          rw [walkOptions_congr_opt (protocolConfig6 cfg') cfg2 (fun _ => rfl)]
          cases (walkOptions cfg2 (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop
          · exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ _
          · rfl
      · rw [dif_f hfit, dif_f hfit]
    rw [if_f c3, if_f c3]
    by_cases c4 : nh = nhFragment
    · rw [if_t c4, if_t c4]
      by_cases hpl : pl > 65535
      · rw [if_t hpl, if_t hpl]
      rw [if_f hpl, if_f hpl]
      by_cases hl8 : l.length < 8
      · rw [dif_t hl8, dif_t hl8]
      rw [dif_f hl8, dif_f hl8]
      by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
      · rw [if_t h00, if_t h00]
      rw [if_f h00, if_f h00]
      by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
      · rw [if_t hatom, if_t hatom]
        exact ih (l.drop 8) (by simp [List.length_drop]; omega) _ _ _ _ _ _
      · rw [if_f hatom, if_f hatom]
        have hcc : chainComplete (protocolConfig6 cfg') (byteAt l 0) (l.drop 8) =
            chainComplete cfg2 (byteAt l 0) (l.drop 8) := by
          have hup_eq : ∀ n, (protocolConfig6 cfg').upperHeaderLen n = cfg2.upperHeaderLen n := fun _ => rfl
          unfold chainComplete
          congr 1
          have hch : ∀ nh_ b_, chainHeaderSize (protocolConfig6 cfg') nh_ b_ = chainHeaderSize cfg2 nh_ b_ := by
            intro nh_ b_
            refine bytes_strong_rec (P := fun b_ => ∀ nh_, chainHeaderSize (protocolConfig6 cfg') nh_ b_ = chainHeaderSize cfg2 nh_ b_) (fun b_ ih_ nh_ => ?_) b_ nh_
            conv_lhs => rw [chainHeaderSize.eq_def]
            conv_rhs => rw [chainHeaderSize.eq_def]
            by_cases k0 : nh_ = nhNoNext
            · rw [if_t k0, if_t k0]
            rw [if_f k0, if_f k0]
            by_cases k1 : nh_ = nhHopByHop ∨ nh_ = nhRouting ∨ nh_ = nhDestination ∨ nh_ = nhFragment ∨ nh_ = nhAuth
            · rw [if_t k1, if_t k1]
              by_cases hlt : b_.length < 2
              · rw [if_t hlt, if_t hlt]
              rw [if_f hlt, if_f hlt]
              by_cases hfit : extSize nh_ (byteAt b_ 1) ≤ b_.length
              · rw [dif_t hfit, dif_t hfit]
                have hpos : 0 < extSize nh_ (byteAt b_ 1) := by unfold extSize; split_ifs <;> omega
                rw [ih_ (b_.drop (extSize nh_ (byteAt b_ 1))) (by simp [List.length_drop]; omega)]
              · rw [dif_f hfit, dif_f hfit]
            · rw [if_f k1, if_f k1]
              unfold upperHeaderSize; rw [hup_eq]
          rw [hch]
        simp only [hcc]
    rw [if_f c4, if_f c4]
    by_cases c5 : nh = nhAuth
    · rw [if_t c5, if_t c5]
    rw [if_f c5, if_f c5]
    by_cases c6 : nh = 50
    · rw [if_t c6, if_t c6]
    rw [if_f c6, if_f c6]
    have hru : (nh = nhIcmpv6 ∨ (protocolConfig6 cfg').recognizesUpper nh = true) ↔
        (nh = nhIcmpv6 ∨ cfg2.recognizesUpper nh = true) := by
      simp only [protocolConfig6, cfg', cfg2, hostOf, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, nhIcmpv6, nhAuth] at c5 c6 ⊢
      omega
    by_cases hr : nh = nhIcmpv6 ∨ cfg2.recognizesUpper nh = true
    · rw [if_t (hru.mpr hr), if_t hr]
    · have hr' : ¬ (nh = nhIcmpv6 ∨ (protocolConfig6 cfg').recognizesUpper nh = true) := fun h => hr (hru.mp h)
      rw [if_f hr', if_f hr]
  -- Run `walk_loop_field_unrec` on `hwalk`:
  unfold ipv6.walk at hwalk
  obtain ⟨nx0, hnx0, hnx0v⟩ := ok_of_spec (Ipv6Walk.idx_spec p 6#usize (by scalar_tac))
  change nx0.val = byteAt (wire p.val) 6 at hnx0v
  rw [hnx0, bind_ok, Ipv6Walk.k_header] at hwalk
  have h40_v : (40#usize : Usize).val = 40 := rfl
  have h6_v : (6#usize : Usize).val = 6 := rfl
  obtain ⟨g0, hg0, hg0_rel, hg0_next, hg0_end⟩ :=
    ok_of_spec (step_field_spec p bd nx0 40#usize 6#usize true hbd_le (by omega) (by omega) hbd_40 pr hpr58 cfg2 (fun _ => rfl) (fun _ => rfl))
  rw [hg0, bind_ok] at hwalk
  obtain ⟨⟨fld1, g1⟩, hloop, hloop_post⟩ := ok_of_spec (walk_loop_field_unrec p bd hbd_le hbd_40 pr hpr58 cfg2
    (fun _ => rfl) (fun _ => rfl) (bd.end.val - 40) g0 nx0 40#usize 6#usize true (by omega) (by omega) (by omega)
    (by omega) hg0_rel hg0_next hg0_end)
  rw [hloop, bind_ok] at hwalk
  change (match g1 with
    | ipv6.Step.Next _ _ _ => ok (core.result.Result.Err ipv6.Error.Truncated)
    | ipv6.Step.End tail => ok (core.result.Result.Ok (tail, fld1))
    | ipv6.Step.Refused error => ok (core.result.Result.Err error)) =
    ok (core.result.Result.Ok (h.tail, h.field)) at hwalk
  cases g1 with
  | Next _ _ _ => simp at hwalk
  | Refused _ => simp at hwalk
  | End t1 =>
    simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at hwalk
    obtain ⟨ht1, hf1⟩ := hwalk
    subst hf1
    have hgt := hloop_post at_ (by rw [ht1, htail])
    refine ⟨by rw [← hbd_end]; exact hgt.1, ?_⟩
    have hres_cfg2 : (ipv6Walk cfg2 (wire p.val)).result = .error [.nextHeaderUnrecognized h.field.val] := by
      unfold ipv6Walk v6Payload
      rw [if_f hno_mj]
      unfold v6NextHeader
      have hseg_eq : slice (wire p.val) 40 (v6PacketPayloadLength (wire p.val)) =
          Ipv6Walk.seg (wire p.val) 40 bd.end.val := by
        rw [Ipv6Walk.slice_seg, hbd_40, hbd_pay]
      rw [hseg_eq, ← hbd_pay, ← hbd_base, ← hnx0v]
      have hgt2 := hgt.2
      rw [h40_v, h6_v] at hgt2
      exact hgt2
    have hres_cfg' : (ipv6Walk (protocolConfig6 cfg') (wire p.val)).result = .error [.nextHeaderUnrecognized h.field.val] := by
      unfold ipv6Walk at hres_cfg2 ⊢
      simp only [hno_mj, ↓reduceIte] at hres_cfg2 ⊢
      rw [hwc_cfg'_eq]
      exact hres_cfg2
    unfold Ipv6HasError
    refine ⟨hcond.1, hcond.2.2, Or.inr ⟨hcond.2.1, Or.inr ⟨[.nextHeaderUnrecognized h.field.val], hres_cfg', List.mem_singleton_self _⟩⟩⟩

end

/-! ## `v6.send`: writing and queueing an ICMPv6 packet -/

private theorem v6_icmp_write_ok_clean (msg : fictionet_proto_ip.icmp.Message) (s9 : Slice U8) (h8 : 8 ≤ s9.length)
    (hmsg : (∃ e, msg = .V6EchoReply e) ∨ (∃ code : U8, code.val ≤ 6 ∧ msg = .V6DestinationUnreachable code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ msg = .V6ParameterProblem code ptr)) :
    ∃ s10, fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } s9 = ok (.Ok 8#usize, s10) ∧
      s10.length = s9.length := by
  have hwt : ∀ (k c : U8), (8#usize : Usize).val = 4 + (IcmpWrite.fieldsOf msg).length →
      fictionet_proto_ip.icmp.kind_and_code msg = ok (.V6, k, c) →
      fictionet_proto_ip.icmp.check_sent_code .V6 k c = ok (.Ok ()) →
      fictionet_proto_ip.icmp.check_next_hop_mtu msg = ok (.Ok ()) →
      fictionet_proto_ip.icmp.sent_length msg = ok (.Ok 8#usize) →
      ∃ s10, fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } s9 = ok (.Ok 8#usize, s10) ∧
        s10.length = s9.length := by
    intro k c hn hkc hsc hmtu hsl
    obtain ⟨⟨r, s10⟩, hw_tail, hpost⟩ := ok_of_spec (IcmpWrite.write_tail s9 k c 0#u16 msg 8#usize hn)
    have h8v : (8#usize : Usize).val = 8 := rfl
    have hok_r : r = .Ok 8#usize ∧ s10.length = s9.length := by
      cases r with
      | Err _ => exfalso; exact absurd hpost.2.1 (by omega)
      | Ok n => exact ⟨congrArg _ hpost.1, hpost.2.2.1⟩
    refine ⟨s10, ?_, hok_r.2⟩
    unfold fictionet_proto_ip.icmp.write
    rw [hkc, bind_ok]
    change (do
      let r ← fictionet_proto_ip.icmp.check_sent_code .V6 k c
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ =>
        let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu msg
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ =>
          let r2 ← fictionet_proto_ip.icmp.sent_length msg
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val =>
            if s9.len < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s9)
            else do
              let out1 ← s9.update 0#usize k
              let out2 ← out1.update 1#usize c
              let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
              let out4 ← fictionet_proto_ip.icmp.put_fields msg out3
              ok (core.result.Result.Ok val, out4)
          | .Break residual => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
            ok (r3, s9)
        | .Break residual => do
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
            (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
          ok (r2, s9)
      | .Break residual => do
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
          (core.convert.FromSame fictionet_proto_ip.icmp.Error) residual
        ok (r1, s9)) = ok (.Ok 8#usize, s10)
    rw [hsc, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hmtu, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hsl, bind_ok]; simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    rw [hw_tail, hok_r.1]
  rcases hmsg with ⟨e, rfl⟩ | ⟨code, hc, rfl⟩ | ⟨code, ptr, hc, rfl⟩
  · refine hwt 129#u8 0#u8 (by simp [IcmpWrite.fieldsOf, Wire.beBytes]) rfl ?_ rfl rfl
    unfold fictionet_proto_ip.icmp.check_sent_code
    exact step_bind (show ok 0#u8 = ok 0#u8 from rfl) (if_t (by scalar_tac))
  · refine hwt 1#u8 code (by simp [IcmpWrite.fieldsOf, Wire.beBytes]) rfl ?_ rfl rfl
    unfold fictionet_proto_ip.icmp.check_sent_code
    exact step_bind (show ok 6#u8 = ok 6#u8 from rfl) (if_t (by scalar_tac))
  · refine hwt 4#u8 code (by simp [IcmpWrite.fieldsOf, Wire.beBytes]) rfl ?_ rfl rfl
    unfold fictionet_proto_ip.icmp.check_sent_code
    exact step_bind (show ok 3#u8 = ok 3#u8 from rfl) (if_t (by scalar_tac))

/-- Specification of `v6.send` with `[d0, empty, empty]` (used by `v6.echo`,
`v6.parameter`, and `v6.refused`). Either queues one valid ICMPv6 frame `f`
satisfying `Ipv6Encodes`, `Icmp6Encodes`, and `OwedFrameOk`, or drops cleanly
(when no route, queue full, or `48 + d0.length > host.icmp.size`) leaving `Owes`
unchanged. -/
theorem v6_send_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hml : MemLaws mem) (hcfg : host.config = c) (hok : ConfigOk c e4 e6)
    (haddr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6)
    (hr6 : host.routes6_len = 0#usize)
    (howes : Owes mem host.icmp q.owed)
    (hsz1280 : host.icmp.size.val ≤ 1280)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (to_ from_ : U128) (msg : fictionet_proto_ip.icmp.Message) (x : Icmp6Message) (d0 : Slice U8)
    (hlen_fit : 48 + d0.length ≤ Usize.max)
    (hmsg_ok : match msg with
      | .V6EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire d0.val)
      | .V6DestinationUnreachable code => code.val ≤ 6 ∧ x = .destinationUnreachable code.bv (wire d0.val)
      | .V6ParameterProblem code ptr => code.val ≤ 3 ∧ x = .parameterProblem code.bv ptr.bv (wire d0.val)
      | _ => False) :
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    ∃ (h' : _) (owe : Option StackBoundary.Frame),
      v6.send mem host (to_, from_) msg (Array.make 3#usize [d0, emp, emp]) = ok h' ∧
      h'.config = host.config ∧ h'.v4 = host.v4 ∧ h'.v4_len = host.v4_len ∧
      h'.v6 = host.v6 ∧ h'.v6_len = host.v6_len ∧ (h'.last4 = host.last4 ∧ h'.last6 = host.last6) ∧
      (h'.identification = host.identification ∧ h'.routes4_len = host.routes4_len ∧ h'.routes6_len = host.routes6_len) ∧
      h'.limit = host.limit ∧
      h'.payload_max = host.payload_max ∧
      Owes mem h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      match owe with
      | none =>
          hop6Of c.gateway6 e6 to_ = none ∨
          host.icmp.len.val = host.icmp.count.val ∨
          host.icmp.size.val < 48 + d0.length
      | some f =>
          f.bytes.length = 48 + d0.length ∧ f.bytes.length ≤ 1280 ∧ f.tos = 0 ∧
          v6Src f.bytes = from_.val ∧ v6Dst f.bytes = to_.val ∧
          trafficClass6 f.bytes = 0 ∧
          OwedFrameOk c e4 e6 f ∧
          ∃ pk,
            (∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk f.bytes) ∧
            pk.header.trafficClass = 0 ∧ pk.header.flowLabel = 0 ∧
            pk.header.hopLimit.toNat = c.hop_limit.val ∧
            pk.header.src = from_.bv ∧ pk.header.dst = to_.bv ∧
            pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
            Icmp6Encodes from_.bv to_.bv x pk.body := by
  intro emp
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := haddr6
  have h40_hdr : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
  have h48_add : v6.HEADER + 8#usize = ok 48#usize := by
    rw [h40_hdr]
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
    rw [hv, show v = 48#usize from UScalar.eq_of_val_eq hvv]
  let arr : Std.Array (Slice U8) 3#usize := Array.make 3#usize [d0, emp, emp]
  have hi0 : Array.index_usize arr 0#usize = ok d0 := rfl
  have hi1 : Array.index_usize arr 1#usize = ok emp := rfl
  have hi2 : Array.index_usize arr 2#usize = ok emp := rfl
  have hemp_len : emp.length = 0 := rfl
  have hemp_slen : (Slice.len emp).val = 0 := rfl
  let lenU : Usize := UScalar.ofNatCore (48 + d0.length) (by scalar_tac)
  have hlenU_val : lenU.val = 48 + d0.length := rfl
  have hadd0 : (48#usize : Usize) + Slice.len d0 = ok lenU := by
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := 48#usize) (y := Slice.len d0) (by scalar_tac))
    rw [hv]; congr 1; exact UScalar.eq_of_val_eq (by rw [hvv, hlenU_val]; rfl)
  have hadd1 : lenU + Slice.len emp = ok lenU := by
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.add_spec (x := lenU) (y := Slice.len emp) (by scalar_tac))
    rw [hv]; congr 1; exact UScalar.eq_of_val_eq (by rw [hvv, hemp_slen]; omega)
  obtain ⟨hop, hnh6, hhop_eq⟩ := ok_of_spec (next_hop6_spec mem host s6 hs6 hs6le hr6 to_)
  rw [hcfg, hs6eq] at hhop_eq
  cases hcase : hop6Of c.gateway6 e6 to_ with
  | none =>
    rw [hcase] at hhop_eq; simp only [Option.map_none] at hhop_eq; subst hhop_eq
    have hsend_eq : v6.send mem host (to_, from_) msg arr = ok host := by
      unfold v6.send
      exact step_bind h48_add (step_bind hi0 (step_bind hadd0 (step_bind hi1
        (step_bind hadd1 (step_bind hi2 (step_bind hadd1 (step_bind hnh6 rfl)))))))
    refine ⟨host, none, hsend_eq, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
      by simpa using howes, rfl, rfl, Or.inl rfl⟩
  | some nh =>
    rw [hcase] at hhop_eq; simp only [Option.map_some] at hhop_eq; subst hhop_eq
    by_cases hfull : host.icmp.len.val = host.icmp.count.val
    · obtain ⟨sback, hslot, hsback⟩ := slot_full mem host.icmp q.owed howes hadd_cap hfull
      have hsend_eq : v6.send mem host (to_, from_) msg arr = ok host := by
        unfold v6.send
        exact step_bind h48_add (step_bind hi0 (step_bind hadd0 (step_bind hi1
          (step_bind hadd1 (step_bind hi2 (step_bind hadd1 (step_bind hnh6
            (step_bind hslot (by simp [hsback])))))))))
      refine ⟨host, none, hsend_eq, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
        by simpa using howes, rfl, rfl, Or.inr (Or.inl hfull)⟩
    · have hroom : host.icmp.len.val < host.icmp.count.val := by
        have := howes.2.2.1; omega
      obtain ⟨place, sback, hslot, hplen, hback_all⟩ := slot_push mem hml host.icmp q.owed howes hadd_cap hroom
      by_cases hgt : lenU > Slice.len place
      · have hsz_lt : host.icmp.size.val < 48 + d0.length := by
          have : lenU.val > place.length := by scalar_tac
          omega
        obtain ⟨howes_b, hcnt_b, hsz_b, _, _, _⟩ := hback_all place hplen
        have hsend_eq : v6.send mem host (to_, from_) msg arr = ok { host with icmp := sback (some place) } := by
          unfold v6.send
          exact step_bind h48_add (step_bind hi0 (step_bind hadd0 (step_bind hi1
            (step_bind hadd1 (step_bind hi2 (step_bind hadd1 (step_bind hnh6
              (step_bind hslot (by change (if lenU > Slice.len place then _ else _) = _; rw [if_t hgt])))))))))
        refine ⟨{ host with icmp := sback (some place) }, none, hsend_eq,
          rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
          by simpa using howes_b, hcnt_b, hsz_b, Or.inr (Or.inr hsz_lt)⟩
      · have hfit_sz : 48 + d0.length ≤ host.icmp.size.val := by
          have : lenU.val ≤ place.length := by scalar_tac
          omega
        have hlen_le_pl : lenU.val ≤ place.length := by omega
        -- Execute slice mutations and copies cleanly:
        obtain ⟨⟨out, back0⟩, hout_ok, hout_v, hout_len, hback0⟩ :=
          ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := lenU } place hlen_le_pl)
        dsimp only at hout_v hout_len
        have hle48 : (48#usize : Usize) ≤ lenU := by show (48 : Nat) ≤ lenU.val; omega
        obtain ⟨⟨s3, back1⟩, hs3_ok, hs3_v, hs3_len, hback1⟩ :=
          ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := 48#usize, «end» := lenU } out hle48 (by show lenU.val ≤ out.length; omega))
        dsimp only at hs3_v hs3_len
        obtain ⟨s4, hs4_ok, hs4_v⟩ :=
          ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s3 d0 (by rw [hs3_len, hlenU_val]; show 48 + d0.length - 48 = d0.length; omega))
        let out1 := back1 s4
        have hout1_len : out1.length = lenU.val := by
          have : out1.val.length = out.val.length := by simp [out1, hback1, List.length_setSlice!]
          simpa [Slice.length, hout_len] using this
        have hout1_drop48 : out1.val.drop 48 = d0.val := by
          rw [show out1.val = out.val.setSlice! 48 s4.val by simp [out1, hback1]]
          rw [hs4_v]
          have h48_le : 48 ≤ out.val.length := by simpa [Slice.length, hout_len] using hle48
          have hdlen : 48 + d0.val.length = out.val.length := by
            have : out.val.length = lenU.val := hout_len
            have : d0.val.length = d0.length := rfl
            omega
          unfold List.setSlice!
          rw [List.append_assoc, List.drop_append_of_le_length (by simp [h48_le]), List.drop_take, Nat.sub_self, List.take_zero, List.nil_append]
          rw [List.drop_of_length_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
        obtain ⟨⟨s5, back2⟩, hs5_ok, hs5_v, hs5_len, hback2⟩ :=
          ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := lenU, «end» := lenU } out1 (le_refl _) (by show lenU.val ≤ out1.length; omega))
        dsimp only at hs5_v hs5_len
        obtain ⟨s6', hs6'_ok, hs6'_v⟩ :=
          ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s5 emp (by rw [hs5_len, hemp_len]; omega))
        let out2 := back2 s6'
        have hout2_val : out2.val = out1.val := by
          have hemp_nil : emp.val = [] := rfl
          simp only [out2, hback2, hs6'_v, hemp_nil, Slice.setSlice!_val, List.setSlice!]
          simp [show out1.val.length = lenU.val from hout1_len]
        obtain ⟨⟨s7, back3⟩, hs7_ok, hs7_v, hs7_len, hback3⟩ :=
          ok_of_spec (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := lenU } out2 (by
            show lenU.val ≤ out2.val.length; rw [hout2_val]; exact le_of_eq hout1_len.symm))
        dsimp only at hs7_v hs7_len
        obtain ⟨s8, hs8_ok, hs8_v⟩ :=
          ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s7 emp (by
            rw [hs7_len, hemp_len]; show out2.val.length - lenU.val = 0
            have h1 : out1.val.length = lenU.val := hout1_len
            rw [hout2_val, h1]; omega))
        let out3 := back3 s8
        have hout3_val : out3.val = out1.val := by
          have hemp_nil : emp.val = [] := rfl
          simp only [out3, hback3, hs8_v, hemp_nil, hout2_val, Slice.setSlice!_val, List.setSlice!]
          simp [show out1.val.length = lenU.val from hout1_len]
        have hout3_len : out3.length = 48 + d0.length := by
          show out3.val.length = _; rw [hout3_val]; exact hout1_len
        have hout3_drop48 : out3.val.drop 48 = d0.val := by rw [hout3_val]; exact hout1_drop48
        -- Slice `out3[40..]` for `icmp.write` and `icmp.seal6`:
        obtain ⟨⟨s9, back4⟩, hs9_ok, hs9_v, hs9_len, hback4⟩ :=
          ok_of_spec (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := v6.HEADER } out3 (by
            rw [h40_hdr]; show 40 ≤ out3.length; omega))
        dsimp only at hs9_v hs9_len
        have hs9_len_eq : s9.length = 8 + d0.length := by rw [hs9_len, hout3_len, h40_hdr, show (40#usize : Usize).val = 40 from rfl]; omega
        have hs9_drop8 : s9.val.drop 8 = d0.val := by
          rw [hs9_v, h40_hdr, show (40#usize : Usize).val = 40 from rfl, List.drop_drop, hout3_drop48]
        have hmsg_valid : (∃ e, msg = .V6EchoReply e) ∨ (∃ code : U8, code.val ≤ 6 ∧ msg = .V6DestinationUnreachable code) ∨
            (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ msg = .V6ParameterProblem code ptr) := by
          cases msg with
          | V6EchoReply e => exact Or.inl ⟨e, rfl⟩
          | V6DestinationUnreachable code => exact Or.inr (Or.inl ⟨code, hmsg_ok.1, rfl⟩)
          | V6ParameterProblem code ptr => exact Or.inr (Or.inr ⟨code, ptr, hmsg_ok.1, rfl⟩)
          | _ => simp at hmsg_ok
        obtain ⟨s10, hs10_ok, hs10_len⟩ := v6_icmp_write_ok_clean msg s9 (by omega) hmsg_valid
        let out4 := back4 s10
        have hout4_len : out4.length = 48 + d0.length := by
          have : out4.val.length = out3.val.length := by simp [out4, hback4, List.length_setSlice!]
          simpa [Slice.length, hout3_len] using this
        obtain ⟨⟨s11, back5⟩, hs11_ok, hs11_v, hs11_len, hback5⟩ :=
          ok_of_spec (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := v6.HEADER } out4 (by
            rw [h40_hdr]; show 40 ≤ out4.length; omega))
        dsimp only at hs11_v hs11_len
        have hs11_eq_s10 : s11 = s10 := by
          have hval : s11.val = s10.val := by
            rw [hs11_v, h40_hdr]
            simp only [out4, hback4, h40_hdr, Slice.setSlice!_val, show (40#usize : Usize).val = 40 from rfl]
            have h40le : 40 ≤ out3.val.length := by simpa [Slice.length] using (by omega : 40 ≤ out3.length)
            have hls10 : 40 + s10.val.length = out3.val.length := by
              have : s10.val.length = s9.length := hs10_len
              have : out3.val.length = out3.length := rfl
              omega
            unfold List.setSlice!
            rw [List.append_assoc, List.drop_append_of_le_length (by simp [h40le]), List.drop_take, Nat.sub_self, List.take_zero, List.nil_append]
            rw [List.drop_of_length_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
          exact Slice.ext s11 s10 hval
        -- Run `icmp.seal6` and extract `Icmp6Encodes`:
        have hws := IcmpWrite.icmp6_write_seal from_ to_ { checksum := 0#u16, message := msg } s9
        rw [hs10_ok, bind_ok] at hws
        obtain ⟨⟨ok_s, s12⟩, hseal_ok, hseal_post⟩ := ok_of_spec (IcmpChecksum.icmp6_seal from_ to_ s10)
        change (do let (ok_s, o) ← fictionet_proto_ip.icmp.seal6 from_ to_ s10; ok (core.result.Result.Ok (8#usize, ok_s), o)) ⦃ _ ⦄ at hws
        rw [hseal_ok, bind_ok] at hws
        change ok (core.result.Result.Ok (8#usize, ok_s), s12) ⦃ _ ⦄ at hws
        rw [WP.spec_ok] at hws
        obtain ⟨_, hs12_len, _, henc_i⟩ := hws
        have hseal_s11 : fictionet_proto_ip.icmp.seal6 from_ to_ s11 = ok (ok_s, s12) := by
          rw [hs11_eq_s10]; exact hseal_ok
        let out5 := back5 s12
        have hout5_len : out5.length = 48 + d0.length := by
          have : out5.val.length = out4.val.length := by simp [out5, hback5, List.length_setSlice!]
          simpa [Slice.length, hout4_len] using this
        have hout5_drop40 : out5.val.drop 40 = s12.val := by
          simp only [out5, hback5, h40_hdr, Slice.setSlice!_val, show (40#usize : Usize).val = 40 from rfl]
          have h40le : 40 ≤ out4.val.length := by simpa [Slice.length] using (by omega : 40 ≤ out4.length)
          have hls12 : 40 + s12.val.length = out4.val.length := by
            have : s12.val.length = s9.length := hs12_len
            have : out4.val.length = out4.length := rfl
            omega
          unfold List.setSlice!
          rw [List.append_assoc, List.drop_append_of_le_length (by simp [h40le]), List.drop_take, Nat.sub_self, List.take_zero, List.nil_append]
          rw [List.drop_of_length_le (by omega), List.append_nil, List.take_of_length_le (by omega)]
        -- Write the IPv6 fixed header:
        let outg : fictionet_proto_ip.ipv6.Outgoing :=
          { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
            hop_limit := c.hop_limit, source := from_, destination := to_ }
        have h6_ok := Ipv6Write.ipv6_write_ok out5 outg (by omega) (by omega) (by change (0#u32 : U32).val < 2 ^ 20; decide)
        obtain ⟨⟨b6, out6⟩, hw6_ok, hb6_t, hout6_len, hout6_val⟩ := ok_of_spec h6_ok
        dsimp only at hb6_t hout6_len hout6_val
        subst hb6_t
        have hw6_cfg : fictionet_proto_ip.ipv6.write out5
            { traffic_class := 0#u8, flow_label := 0#u32, next_header := v6.ICMP6,
              hop_limit := host.config.hop_limit, source := from_, destination := to_ } = ok (true, out6) := by
          rw [hcfg]; exact hw6_ok
        -- Push into ICMP queue:
        let place1 := back0 out6
        have hplace1_len : place1.length = host.icmp.size.val := by
          have : place1.val.length = place.val.length := by simp [place1, hback0, List.length_setSlice!]
          simpa [Slice.length, hplen] using this
        have hplace1_take : place1.val.take lenU.val = out6.val := by
          rw [show place1.val = place.val.setSlice! 0 out6.val by simp [place1, hback0]]
          have hl6 : out6.val.length = lenU.val := by simpa [Slice.length, hlenU_val] using hout6_len.trans hout5_len
          unfold List.setSlice!
          simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl6, Nat.min_eq_left hlen_le_pl]
          rw [List.take_append_of_le_length (by simp [hl6]), List.take_take, Nat.min_self,
            List.take_of_length_le (by rw [hl6])]
        obtain ⟨_, _, _, _, _, hpush_fn⟩ := hback_all place1 hplace1_len
        obtain ⟨icmp', hpush, howes', hcnt', hsz'⟩ := hpush_fn lenU
          (.V6 (core.num.U128.to_be_bytes nh)) (by simpa [hlenU_val] using hfit_sz)
        -- Assemble `v6.send` equality:
        have hsend_eq : v6.send mem host (to_, from_) msg arr = ok { host with icmp := icmp' } := by
          unfold v6.send
          refine step_bind h48_add (step_bind hi0 (step_bind hadd0 (step_bind hi1
            (step_bind hadd1 (step_bind hi2 (step_bind hadd1 (step_bind hnh6
              (step_bind hslot ?_))))))))
          change (if lenU > Slice.len place then _ else _) = _
          rw [if_f hgt]
          refine step_bind hout_ok (step_bind hadd0 (step_bind hs3_ok (step_bind hs4_ok
            (step_bind hadd0 (step_bind hadd1 (step_bind hs5_ok (step_bind hs6'_ok
              (step_bind hadd1 (step_bind hs7_ok (step_bind hs8_ok (step_bind hs9_ok
                (step_bind hs10_ok ?_))))))))))))
          dsimp only
          refine step_bind hs11_ok (step_bind hseal_s11 (step_bind hw6_cfg ?_))
          change (if true = true then _ else _) = _
          rw [if_t rfl]
          exact step_bind hpush rfl
        -- Frame properties from `ipv6_header_write`:
        let f : StackBoundary.Frame := ⟨natBytes 16 nh.val, wire out6.val, 0⟩
        have hf_eq : (⟨addrOf (.V6 (core.num.U128.to_be_bytes nh)), wire (place1.val.take lenU.val), 0⟩ : StackBoundary.Frame) = f := by
          simp [f, addrOf, u128_to_be_bytes_wire, hplace1_take]
        rw [hf_eq] at howes'
        have hhdr_gen : ∀ cfg6 : Ipv6Config,
            v6Version f.bytes = 6 ∧ v6TrafficClass f.bytes = 0 ∧ v6Src f.bytes = from_.val ∧ v6Dst f.bytes = to_.val ∧
            (∃ pk, Ipv6Encodes cfg6 pk f.bytes ∧
              pk.header.trafficClass = 0 ∧ pk.header.flowLabel = 0 ∧
              pk.header.hopLimit.toNat = c.hop_limit.val ∧
              pk.header.src = from_.bv ∧ pk.header.dst = to_.bv ∧
              pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
              pk.body = wire s12.val) := by
          intro cfg6
          have hspec6 := Ipv6Write.ipv6_header_write cfg6 out5 outg
          rw [hw6_ok, WP.spec_ok] at hspec6
          obtain ⟨_, _, _, _, hdrop40, hv, htc, hfl, hpl, hnh_w, hhl_w, hsrc_w, hdst_w, henc_fn⟩ := hspec6
          have hicmp58 : outg.next_header.val = nhIcmpv6 := by
            unfold outg v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6 nhIcmpv6; rfl
          obtain ⟨pk, henc_pk, hptc, hpfl, _, _, hphl, hpsrc, hpdst, hpexts, hptail, hpbody⟩ :=
            henc_fn (Or.inl hicmp58) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
              (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
              (by rw [hicmp58]; decide) (by rw [hicmp58]; decide) (by rw [hicmp58]; decide)
          refine ⟨hv, htc, hsrc_w, hdst_w, pk, henc_pk,
            BitVec.eq_of_toNat_eq hptc, BitVec.eq_of_toNat_eq hpfl, hphl,
            BitVec.eq_of_toNat_eq (by rw [hpsrc]; rfl), BitVec.eq_of_toNat_eq (by rw [hpdst]; rfl),
            hpexts, by rw [hicmp58] at hptail; exact hptail,
            by rw [hpbody]; change (wire out5.val).drop 40 = wire s12.val; rw [← wire_drop, hout5_drop40]⟩
        obtain ⟨hv6_f, htc_f, hsrc_f, hdst_f, _⟩ := hhdr_gen Ipv6Walk.C
        have hf_len : f.bytes.length = 48 + d0.length := by
          dsimp only [f]; rw [wire_length]; exact hout6_len.trans hout5_len
        have htc6_f : trafficClass6 f.bytes = 0 := by
          unfold trafficClass6
          unfold v6TrafficClass be16 at htc_f
          have hbe : beNat f.bytes 0 2 = byteAt f.bytes 0 * 256 + byteAt f.bytes 1 := by
            simp [beNat, List.range_succ]
          rw [hbe] at htc_f
          have h0 : byteAt f.bytes 0 < 256 := by
            unfold byteAt; cases f.bytes[0]? with | none => simp | some b => simpa using b.toNat_lt
          have h1 : byteAt f.bytes 1 < 256 := by
            unfold byteAt; cases f.bytes[1]? with | none => simp | some b => simpa using b.toNat_lt
          omega
        have hx_enc : Icmp6Encodes from_.bv to_.bv x (wire s12.val) := by
          have hd8 : (List.map (fun y : U8 => UInt8.ofBitVec y.bv) s9.val).drop 8 = wire d0.val := by
            rw [← List.map_drop, hs9_drop8]; rfl
          have hbv8 : ∀ u : U8, BitVec.ofNat 8 u.val = u.bv := fun u =>
            BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u8_lt u)])
          have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u =>
            BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
          have hbv32 : ∀ u : U32, BitVec.ofNat 32 u.val = u.bv := fun u =>
            BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u32_lt u)])
          cases msg with
          | V6EchoReply e =>
            simp only at hmsg_ok; subst hmsg_ok; simpa [wire, hd8, hbv16] using henc_i
          | V6DestinationUnreachable code =>
            obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8] using henc_i
          | V6ParameterProblem code ptr =>
            obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe; simpa [wire, hd8, hbv8, hbv32] using henc_i
          | _ => simp at hmsg_ok
        have howed_f : OwedFrameOk c e4 e6 f := by
          unfold OwedFrameOk
          dsimp only
          have his6 : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true :=
            decide_eq_true ⟨by omega, hv6_f⟩
          refine ⟨by omega, rfl, (fun h => by rw [his6] at h; cases h), fun st hst => ?_⟩
          rw [his6]; simp only [↓reduceIte]
          have hkey6_f : Whole.key6 f.bytes = ⟨true, natBytes 16 from_.val, natBytes 16 to_.val, 0⟩ := by
            unfold Whole.key6
            rw [source6_eq f.bytes (by omega), destination6_eq f.bytes (by omega), hsrc_f, hdst_f, htc6_f]
          rw [hkey6_f]
          have hfh := firstHop6_of_hop6 c e4 e6 st hst (natBytes 16 from_.val) to_ 0
          rw [hcase] at hfh
          exact hfh
        have hnh58_f : v6NextHeader f.bytes = nhIcmpv6 := by
          have hspec6 := Ipv6Write.ipv6_header_write Ipv6Walk.C out5 outg
          rw [hw6_ok, WP.spec_ok] at hspec6
          have := hspec6.2.2.2.2.2.2.2.2.2.1
          simpa [f, wire, outg, v6.ICMP6, fictionet_proto_ip.ipv6.ICMPV6, nhIcmpv6] using this
        obtain ⟨_, _, _, _, pk, henc_c, h1, h2, h3, h4, h5, h6, h7, hbody⟩ := hhdr_gen Ipv6Walk.C
        have henc_all_cfg : ∀ cfg6 : Ipv6Config, Ipv6Encodes cfg6 pk f.bytes := by
          intro cfg6
          obtain ⟨_, _, _, _, pk', henc', _, _, _, _, _, _, _, _⟩ := hhdr_gen cfg6
          have hwalk_eq : ipv6Walk cfg6 f.bytes = ipv6Walk Ipv6Walk.C f.bytes := by
            unfold ipv6Walk
            have hnot0 : v6NextHeader f.bytes ≠ nhHopByHop := by rw [hnh58_f]; decide
            simp only [hnot0, false_and, and_false, ↓reduceIte]
            conv_lhs => rw [walkChain.eq_def]
            conv_rhs => rw [walkChain.eq_def]
            simp [hnh58_f, nhIcmpv6, nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, nhAuth]
          have hmean_eq : ipv6Meaning cfg6 f.bytes = ipv6Meaning Ipv6Walk.C f.bytes := by
            unfold ipv6Meaning; rw [hwalk_eq]
          have hm1 := henc_c.2.2.1
          have hm2 := henc'.2.2.1
          rw [hmean_eq, hm1, Option.some.injEq] at hm2
          subst hm2
          exact henc'
        refine ⟨{ host with icmp := icmp' }, some f, hsend_eq,
          rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl,
          by simpa using howes', hcnt', hsz',
          hf_len, by omega, rfl, hsrc_f, hdst_f, htc6_f, howed_f,
          pk, henc_all_cfg, h1, h2, h3, h4, h5, h6, h7, by rw [hbody]; exact hx_enc⟩

/-! ## `v6.cut` and `v6.report` -/

theorem cut_spec (run : Slice U8) (room : Usize) :
    v6.cut run room ⦃ s => s.val = run.val.take room.val ∧ s.length = min run.length room.val ⦄ := by
  unfold v6.cut
  by_cases hlt : Slice.len run < room
  · simp only [hlt, ↓reduceIte, WP.spec_ok]
    have hlv : run.length < room.val := by scalar_tac
    have hrl : run.val.length = run.length := rfl
    exact ⟨(List.take_of_length_le (by omega)).symm, by omega⟩
  · simp only [hlt, ↓reduceIte]
    have hge : room.val ≤ run.length := by scalar_tac
    refine WP.spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := room } run hge) ?_
    intro s ⟨hsv, hsl⟩
    dsimp only at hsl
    exact ⟨hsv, by omega⟩

private theorem le_usize_max_1280 : (1280 : Nat) ≤ Usize.max := by
  have h : (1280#usize : Usize).val ≤ Usize.max := by scalar_tac
  exact h

/-- Shared inner body of `v6.report` after the source and group checks have passed. -/
private theorem v6_report_inner_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (hml : MemLaws mem) (hcfg : host.config = c) (hok : ConfigOk c e4 e6)
    (haddr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6)
    (hr6 : host.routes6_len = 0#usize)
    (howes : Owes mem host.icmp q.owed)
    (hsz1280 : host.icmp.size.val ≤ 1280)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (hlim : LimitInv host.limit q.errors6)
    (hmono : host.limit.last.val ≤ now.val)
    (inv0 : Slice U8) (fixed : fictionet_proto_ip.ipv6.Fixed)
    (hsrc_nz : fixed.source ≠ 0#u128) (hsrc_nl : fixed.source ≠ 1#u128)
    (hsrc_nm : multicast6 (natBytes 16 fixed.source.val) = false)
    (hdst_nl : fixed.destination ≠ 1#u128)
    (rep : v6.Report6)
    (hrep_msg : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr)) :
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    let invoking : Std.Array (Slice U8) 3#usize := Array.make 3#usize [inv0, emp, emp]
    ∃ (h' : _) (owe : Option StackBoundary.Frame),
      (do
        let b2 ← v6.Host.own6 mem host fixed.destination
        if b2 then
          let (b3, l) ← icmp.Limit.take host.limit now
          if b3 then
            let i ← v6.MTU_MIN - v6.HEADER
            let room ← i - 8#usize
            let first ← v6.cut inv0 room
            let s1 ← Array.index_usize invoking 1#usize
            let i1 := Slice.len first
            let i2 ← room - i1
            let second ← v6.cut s1 i2
            let s2 ← Array.index_usize invoking 2#usize
            let i3 := Slice.len first
            let i4 ← room - i3
            let i5 := Slice.len second
            let i6 ← i4 - i5
            let third ← v6.cut s2 i6
            v6.send mem { host with limit := l } (fixed.source, fixed.destination) rep.error
              (Array.make 3#usize [first, second, third])
          else ok { host with limit := l }
        else if host.v6_len > 0#usize then
          let s1 ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6
          let c0 ← Slice.index_usize s1 0#usize
          let (b3, l) ← icmp.Limit.take host.limit now
          if b3 then
            let i ← v6.MTU_MIN - v6.HEADER
            let room ← i - 8#usize
            let first ← v6.cut inv0 room
            let s2 ← Array.index_usize invoking 1#usize
            let i1 := Slice.len first
            let i2 ← room - i1
            let second ← v6.cut s2 i2
            let s3 ← Array.index_usize invoking 2#usize
            let i3 := Slice.len first
            let i4 ← room - i3
            let i5 := Slice.len second
            let i6 ← i4 - i5
            let third ← v6.cut s3 i6
            v6.send mem { host with limit := l } (fixed.source, c0.address) rep.error
              (Array.make 3#usize [first, second, third])
          else ok { host with limit := l }
        else ok host) = ok h' ∧
      h'.config = host.config ∧ h'.v4 = host.v4 ∧ h'.v4_len = host.v4_len ∧
      h'.v6 = host.v6 ∧ h'.v6_len = host.v6_len ∧ (h'.last4 = host.last4 ∧ h'.last6 = host.last6) ∧
      (h'.identification = host.identification ∧ h'.routes4_len = host.routes4_len ∧ h'.routes6_len = host.routes6_len) ∧
      h'.payload_max = host.payload_max ∧
      h'.limit.last.val = now.val ∧
      Owes mem h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
      match owe with
      | none =>
          (∃ l, icmp.Limit.take host.limit now = ok (false, l)) ∨
          hop6Of c.gateway6 e6 fixed.source = none ∨
          host.icmp.len.val = host.icmp.count.val ∨
          host.icmp.size.val < 48 + min inv0.length 1232
      | some f =>
          Icmp6RateLimited 10 10 ((q.errors6 ++ [now.val]).map (· / 1000)) ∧
          f.bytes.length ≤ 1280 ∧ f.tos = 0 ∧ trafficClass6 f.bytes = 0 ∧
          v6Dst f.bytes = fixed.source.val ∧
          OwedFrameOk c e4 e6 f ∧
          Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6)) fixed.destination.bv (BitVec.ofNat 128 (v6Src f.bytes)) ∧
          ∃ pk x,
            (match rep.error with
             | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv ((wire inv0.val).take 1232)
             | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv ((wire inv0.val).take 1232)
             | _ => False) ∧
            (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
            Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6)) true pk.header ∧
            pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
            Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
  intro emp invoking
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := haddr6
  obtain ⟨b_own, hown_ok, hown_val⟩ := ok_of_spec (own6_spec mem host s6 hs6 hs6le fixed.destination)
  rw [hs6eq] at hown_val
  obtain ⟨b_lim, lim', htake_ok, hlast', hlim_past, hlim_app⟩ := limit_take_spec host.limit q.errors6 now hlim
  have hlast_now : lim'.last.val = now.val := by rw [hlast']; omega
  -- Helper for executing the `b_lim` branch with a chosen source `from_`:
  have hfrom_step : ∀ (from_ : U128),
      (∃ e ∈ e6, e.address = from_) →
      ((nodeAddresses (hostOf c e4 e6)).unicastDst fixed.destination.bv → from_ = fixed.destination) →
      ∃ (h' : _) (owe : Option StackBoundary.Frame),
        (if b_lim then do
          let i ← v6.MTU_MIN - v6.HEADER
          let room ← i - 8#usize
          let first ← v6.cut inv0 room
          let s1 ← Array.index_usize invoking 1#usize
          let i1 := Slice.len first
          let i2 ← room - i1
          let second ← v6.cut s1 i2
          let s2 ← Array.index_usize invoking 2#usize
          let i3 := Slice.len first
          let i4 ← room - i3
          let i5 := Slice.len second
          let i6 ← i4 - i5
          let third ← v6.cut s2 i6
          v6.send mem { host with limit := lim' } (fixed.source, from_) rep.error
            (Array.make 3#usize [first, second, third])
         else ok { host with limit := lim' }) = ok h' ∧
        h'.config = host.config ∧ h'.v4 = host.v4 ∧ h'.v4_len = host.v4_len ∧
        h'.v6 = host.v6 ∧ h'.v6_len = host.v6_len ∧ (h'.last4 = host.last4 ∧ h'.last6 = host.last6) ∧
        (h'.identification = host.identification ∧ h'.routes4_len = host.routes4_len ∧ h'.routes6_len = host.routes6_len) ∧
        h'.payload_max = host.payload_max ∧
        h'.limit.last.val = now.val ∧
        Owes mem h'.icmp (q.owed ++ owe.toList) ∧
        h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
        LimitInv h'.limit (q.errors6 ++ (owe.map (fun _ => now.val)).toList) ∧
        match owe with
        | none =>
            (∃ l, icmp.Limit.take host.limit now = ok (false, l)) ∨
            hop6Of c.gateway6 e6 fixed.source = none ∨
            host.icmp.len.val = host.icmp.count.val ∨
            host.icmp.size.val < 48 + min inv0.length 1232
        | some f =>
            Icmp6RateLimited 10 10 ((q.errors6 ++ [now.val]).map (· / 1000)) ∧
            f.bytes.length ≤ 1280 ∧ f.tos = 0 ∧ trafficClass6 f.bytes = 0 ∧
            v6Dst f.bytes = fixed.source.val ∧
            OwedFrameOk c e4 e6 f ∧
            Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6)) fixed.destination.bv (BitVec.ofNat 128 (v6Src f.bytes)) ∧
            ∃ pk x,
              (match rep.error with
               | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv ((wire inv0.val).take 1232)
               | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv ((wire inv0.val).take 1232)
               | _ => False) ∧
              (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
              Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6)) true pk.header ∧
              pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
              Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
    intro from_ ⟨ef, hef_mem, hef_eq⟩ hfrom_uni
    cases hb : b_lim with
    | false =>
      rw [hb] at htake_ok
      refine ⟨{ host with limit := lim' }, none, by simp, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl,
        hlast_now, by simpa using howes, rfl, rfl, by simpa using hlim_past, Or.inl ⟨lim', htake_ok⟩⟩
    | true =>
      obtain ⟨hlim_app', hrl_app⟩ := hlim_app hb hmono
      have hm1240 : v6.MTU_MIN - v6.HEADER = ok 1240#usize := by
        unfold v6.MTU_MIN v6.HEADER fictionet_proto_ip.ipv6.HEADER
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.sub_spec (x := 1280#usize) (y := 40#usize) (by scalar_tac))
        rw [hv, show v = 1240#usize from UScalar.eq_of_val_eq hvv.1]
      have hr1232 : (1240#usize : Usize) - 8#usize = ok 1232#usize := by
        obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.sub_spec (x := 1240#usize) (y := 8#usize) (by scalar_tac))
        rw [hv, show v = 1232#usize from UScalar.eq_of_val_eq hvv.1]
      obtain ⟨first, hfirst_ok, hfirst_v, hfirst_l⟩ := ok_of_spec (cut_spec inv0 1232#usize)
      have hfirst_le : first.length ≤ 1232 := by rw [hfirst_l]; exact Nat.min_le_right _ _
      obtain ⟨rem1, hrem1, hrem1v⟩ := ok_of_spec (Usize.sub_spec (x := 1232#usize) (y := Slice.len first) (by show first.length ≤ 1232; exact hfirst_le))
      obtain ⟨second, hsec_ok, hsec_v, hsec_l⟩ := ok_of_spec (cut_spec emp rem1)
      have hsec_emp : second = emp := Slice.ext second emp (by rw [hsec_v]; simp [emp])
      obtain ⟨rem2, hrem2, hrem2v⟩ := ok_of_spec (Usize.sub_spec (x := rem1) (y := Slice.len second) (by
        rw [hsec_emp]; change 0 ≤ rem1.val; omega))
      obtain ⟨third, hth_ok, hth_v, _⟩ := ok_of_spec (cut_spec emp rem2)
      have hth_emp : third = emp := Slice.ext third emp (by rw [hth_v]; simp [emp])
      -- Construct the expected `x : Icmp6Message`:
      let x : Icmp6Message := match rep.error with
        | .V6DestinationUnreachable code => .destinationUnreachable code.bv (wire first.val)
        | .V6ParameterProblem code ptr => .parameterProblem code.bv ptr.bv (wire first.val)
        | _ => .destinationUnreachable 0 []
      have hmsg_ok : match rep.error with
        | .V6EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire first.val)
        | .V6DestinationUnreachable code => code.val ≤ 6 ∧ x = .destinationUnreachable code.bv (wire first.val)
        | .V6ParameterProblem code ptr => code.val ≤ 3 ∧ x = .parameterProblem code.bv ptr.bv (wire first.val)
        | _ => False := by
        rcases hrep_msg with ⟨code, hc, hre⟩ | ⟨code, ptr, hc, hre⟩ <;> simp [hre, x, hc]
      obtain ⟨h', owe, hsend_ok, h1, h2, h3, h4, h5, h6, h7, h8, h9, howes', hcnt', hsz', hpost⟩ :=
        v6_send_spec mem c e4 e6 { host with limit := lim' } q hml hcfg hok ⟨s6, hs6, hs6le, hs6eq⟩ hr6
          howes hsz1280 hadd_cap fixed.source from_ rep.error x first
            (Nat.le_trans (by omega : 48 + first.length ≤ 1280) le_usize_max_1280) hmsg_ok
      have hbody_eq : (if true = true then do
          let i ← v6.MTU_MIN - v6.HEADER
          let room ← i - 8#usize
          let first' ← v6.cut inv0 room
          let s1 ← Array.index_usize invoking 1#usize
          let i1 := Slice.len first'
          let i2 ← room - i1
          let second' ← v6.cut s1 i2
          let s2 ← Array.index_usize invoking 2#usize
          let i3 := Slice.len first'
          let i4 ← room - i3
          let i5 := Slice.len second'
          let i6 ← i4 - i5
          let third' ← v6.cut s2 i6
          v6.send mem { host with limit := lim' } (fixed.source, from_) rep.error
            (Array.make 3#usize [first', second', third'])
        else ok { host with limit := lim' }) = ok h' := by
        simp only [↓reduceIte]
        have hi1 : Array.index_usize invoking 1#usize = ok emp := rfl
        have hi2 : Array.index_usize invoking 2#usize = ok emp := rfl
        refine step_bind hm1240 (step_bind hr1232 (step_bind hfirst_ok (step_bind hi1
          (step_bind hrem1 (step_bind hsec_ok (step_bind hi2 (step_bind hrem1
            (step_bind hrem2 (step_bind hth_ok ?_)))))))))
        rw [hsec_emp, hth_emp]; exact hsend_ok
      cases owe with
      | none =>
        refine ⟨h', none, hbody_eq, h1, h2, h3, h4, h5, h6, h7, h9,
          by rw [h8]; exact hlast_now, by simpa using howes', hcnt', hsz',
          by rw [h8]; simpa using hlim_past, ?_⟩
        rcases hpost with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (by rw [hfirst_l] at h; exact h)))
      | some f =>
        obtain ⟨_, hflen1280, hftos, hfsrc, hfdst, hftc6, howed_f, pk, henc_all, hptc, hpfl, hphl, hpsrc, hpdst, hpexts, hptail, henc_i⟩ := hpost
        obtain ⟨_, hf_nm, hf_nz, hf_nl⟩ := hok.2.2.2.1 ef hef_mem
        rw [hef_eq] at hf_nm hf_nz hf_nl
        have hsrc_bv : BitVec.ofNat 128 (v6Src f.bytes) = from_.bv := by
          rw [hfsrc]; exact BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u128_lt from_)])
        have hdst_bv : BitVec.ofNat 128 (v6Dst f.bytes) = fixed.source.bv := by
          rw [hfdst]; exact BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u128_lt fixed.source)])
        have hown_from : (nodeAddresses (hostOf c e4 e6)).ownUnicast from_.bv := by
          show (hostOf c e4 e6).own6 (natBytes 16 from_.val) = true
          simp only [hostOf, List.any_eq_true, beq_iff_eq]
          exact ⟨ef, hef_mem, by rw [hef_eq]⟩
        have hsrc_addr : Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6)) fixed.destination.bv
            (BitVec.ofNat 128 (v6Src f.bytes)) := by
          rw [hsrc_bv]
          refine ⟨hf_nz, by unfold v6IsMulticast; change decide (from_.val / 2 ^ 120 = 255) = false; exact decide_eq_false hf_nm,
            fun hu => by rw [hfrom_uni hu],
            fun _ => ⟨hown_from, by simp [nodeAddresses, hostOf]⟩⟩
        have hmay_send : Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6)) true pk.header := by
          unfold Ipv6NodeMaySend; dsimp only; rw [hpsrc, hpdst]
          have hdst_nm : v6IsMulticast fixed.source.val = false := by
            rw [multicast6_natBytes fixed.source.val (u128_lt _)] at hsrc_nm
            exact hsrc_nm
          refine ⟨Or.inl hown_from,
            (by unfold v6IsMulticast; change decide (from_.val / 2 ^ 120 = 255) = false; exact decide_eq_false hf_nm),
            (by intro h; exact hsrc_nz (UScalar.eq_of_val_eq h)),
            (by rintro ⟨hm, _⟩; rw [show fixed.source.bv.toNat = fixed.source.val from rfl, hdst_nm] at hm; cases hm),
            fun _ => ⟨hf_nl, fun h => hsrc_nl (UScalar.eq_of_val_eq h)⟩⟩
        have hx_take : match rep.error with
            | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv ((wire inv0.val).take 1232)
            | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv ((wire inv0.val).take 1232)
            | _ => False := by
          have hw_first : wire first.val = (wire inv0.val).take 1232 := by rw [hfirst_v, show (1232#usize : Usize).val = 1232 from rfl, wire_take]
          rcases hrep_msg with ⟨code, _, hre⟩ | ⟨code, ptr, _, hre⟩ <;> simp [hre, x, hw_first]
        refine ⟨h', some f, hbody_eq, h1, h2, h3, h4, h5, h6, h7, h9,
          by rw [h8]; exact hlast_now, by simpa using howes', hcnt', hsz',
          by rw [h8]; simpa using hlim_app',
          hrl_app, hflen1280, hftos, hftc6, hfdst, howed_f, hsrc_addr,
          pk, x, hx_take, fun cfg6 _ => henc_all cfg6, hmay_send, hpexts, hptail, by rw [hsrc_bv, hdst_bv]; exact henc_i⟩
  -- Now dispatch on `b_own`:
  by_cases hown : b_own = true
  · have hmem_dst : ∃ e ∈ e6, e.address = fixed.destination := by
      rw [hown] at hown_val
      have := List.any_eq_true.mp hown_val.symm
      obtain ⟨e, he, hd⟩ := this
      exact ⟨e, he, by simpa using hd⟩
    obtain ⟨h', owe, hbody, hrest⟩ := hfrom_step fixed.destination hmem_dst (fun _ => rfl)
    refine ⟨h', owe, ?_, hrest⟩
    exact step_bind hown_ok (by rw [hown]; simp only [↓reduceIte]; exact step_bind htake_ok hbody)
  · have hown_f : b_own = false := Bool.eq_false_iff.mpr hown
    have hnot_own : ¬ (nodeAddresses (hostOf c e4 e6)).unicastDst fixed.destination.bv := by
      intro ⟨hu, _, _, _⟩
      rcases hu with h1 | hlb
      · simp only [nodeAddresses, hostOf, List.any_eq_true, beq_iff_eq] at h1
        obtain ⟨e, he, heq⟩ := h1
        have heq' : e.address = fixed.destination :=
          UScalar.eq_of_val_eq (natBytes16_inj _ _ (u128_lt _) (u128_lt _) heq).symm
        rw [hown_f] at hown_val
        have := List.any_eq_false.mp hown_val.symm e he
        simp [heq'] at this
      · exact hdst_nl (UScalar.eq_of_val_eq hlb)
    -- `e6 ≠ []`, so `host.v6_len > 0` and `s6[0]` is `e6[0]`:
    have hv6_pos : host.v6_len > 0#usize := by
      have hne : e6 ≠ [] := hok.2.2.2.2
      have hlen_pos : 0 < host.v6_len.val := by
        by_contra h0; push Not at h0
        have hz : host.v6_len.val = 0 := by omega
        rw [hz] at hs6eq; simp at hs6eq; exact hne hs6eq
      show (0 : Nat) < host.v6_len.val; exact hlen_pos
    have h0lt_v6 : 0 < host.v6_len.val := hv6_pos
    have hs6_0 : 0 < s6.length := by omega
    obtain ⟨c0, hc0_ok, hc0_v⟩ := ok_of_spec (Slice.index_usize_spec s6 0#usize hs6_0)
    have hc0_mem : c0 ∈ e6 := by
      rw [← hs6eq]
      have h0s : 0 < s6.val.length := hs6_0
      have : (s6.val.take host.v6_len.val)[0]'(by simp [h0lt_v6, h0s]) = c0 := by
        rw [List.getElem_take, hc0_v]; rfl
      rw [← this]; exact List.getElem_mem _
    obtain ⟨h', owe, hbody, hrest⟩ := hfrom_step c0.address ⟨c0, hc0_mem, rfl⟩ (fun hu => absurd hu hnot_own)
    refine ⟨h', owe, ?_, hrest⟩
    exact step_bind hown_ok (by
      rw [hown_f, if_f (by decide), if_t hv6_pos]
      exact step_bind hs6 (step_bind hc0_ok (step_bind htake_ok hbody)))

/-! ## Option-action and upper-header helpers for `v6.parameter` and `v6.refused` -/

private theorem walkOptions_unrec_action (cfg : Ipv6Config) (hbh : Bool) (hs base : Nat) :
    ∀ (l : Bytes) (pos : Nat),
      (∀ e ∈ (walkOptions cfg hbh hs base pos l).soft, ∀ p a, e ≠ .optionUnrecognized p a) ∧
      (∀ p a, (walkOptions cfg hbh hs base pos l).stop = some (.optionUnrecognized p a) →
        pos ≤ p ∧ p - pos < l.length ∧ optionAction (byteAt l (p - pos)) = a) := by
  intro l
  refine bytes_strong_rec (P := fun l => ∀ pos,
      (∀ e ∈ (walkOptions cfg hbh hs base pos l).soft, ∀ p a, e ≠ .optionUnrecognized p a) ∧
      (∀ p a, (walkOptions cfg hbh hs base pos l).stop = some (.optionUnrecognized p a) →
        pos ≤ p ∧ p - pos < l.length ∧ optionAction (byteAt l (p - pos)) = a)) (fun l ih => ?_) l
  intro pos
  cases l with
  | nil =>
    rw [walkOptions.eq_def]; simp
  | cons b0 rest =>
    rw [walkOptions.eq_def]; dsimp only
    by_cases h0 : b0.toNat = 0
    · rw [if_t h0]
      obtain ⟨hsoft, hstop⟩ := ih rest (by simp) (pos + 1)
      refine ⟨hsoft, fun p a hs' => ?_⟩
      obtain ⟨hge, hlt, hact⟩ := hstop p a hs'
      refine ⟨by omega, by simp; omega, ?_⟩
      have hidx : byteAt (b0 :: rest) (p - pos) = byteAt rest (p - (pos + 1)) := by
        unfold byteAt
        have heq : p - pos = (p - (pos + 1)) + 1 := by omega
        rw [heq]; rfl
      rw [hidx]; exact hact
    · rw [if_f h0]
      cases rest with
      | nil => simp
      | cons b1 tail =>
        dsimp only
        by_cases hlen : b1.toNat > tail.length
        · rw [if_t hlen]; simp
        · rw [if_f hlen]
          have hstep_pos : (tail.drop b1.toNat).length < (b0 :: b1 :: tail).length := by
            simp [List.length_drop]; omega
          obtain ⟨hsoft_n, hstop_n⟩ := ih (tail.drop b1.toNat) hstep_pos (pos + 2 + b1.toNat)
          by_cases h1 : b0.toNat = 1
          · rw [if_t h1]
            refine ⟨fun e he p a => ?_, fun p a hs' => ?_⟩
            · simp only [List.mem_append, List.mem_map] at he
              rcases he with ⟨_, _, rfl⟩ | h2
              · intro h; cases h
              · exact hsoft_n e h2 p a
            · obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
              refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
              have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                unfold byteAt
                have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
              rw [hidx]; exact hact
          · rw [if_f h1]
            by_cases h5 : b0.toNat = 5 ∧ hbh = true
            · rw [if_t h5]
              by_cases hl2 : b1.toNat ≠ 2
              · rw [if_t hl2]; refine ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
              · rw [if_f hl2]
                refine ⟨fun e he p a => ?_, fun p a hs' => ?_⟩
                · simp only [List.mem_append] at he
                  rcases he with h1 | h2
                  · split_ifs at h1 <;> simp at h1; subst h1; intro h; cases h
                  · exact hsoft_n e h2 p a
                · obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
                  refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
                  have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                    unfold byteAt
                    have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                    rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
                  rw [hidx]; exact hact
            · rw [if_f h5]
              by_cases h194 : b0.toNat = 194
              · rw [if_t h194]
                by_cases hnhbh : ¬ hbh = true
                · rw [if_t hnhbh]
                  refine ⟨fun _ h => by simp at h, fun p a hs' => ?_⟩
                  simp only [Option.some.injEq, Ipv6Error.optionUnrecognized.injEq] at hs'
                  obtain ⟨rfl, rfl⟩ := hs'
                  refine ⟨le_refl _, by simp, ?_⟩
                  simp [Nat.sub_self, byteAt, h194, optionAction]
                · rw [if_f hnhbh]
                  split_ifs
                  · refine ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
                  · refine ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
                  · refine ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩
                  · refine ⟨fun e he p a => ?_, fun p a hs' => ?_⟩
                    · simp only [List.mem_append, List.mem_singleton] at he
                      rcases he with rfl | h2
                      · intro h; cases h
                      · exact hsoft_n e h2 p a
                    · obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
                      refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
                      have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                        unfold byteAt
                        have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                        rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
                      rw [hidx]; exact hact
                  · refine ⟨fun e he p a => hsoft_n e (by simpa using he) p a, fun p a hs' => ?_⟩
                    obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
                    refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
                    have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                      unfold byteAt
                      have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                      rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
                    rw [hidx]; exact hact
              · rw [if_f h194]
                by_cases hro : cfg.recognizesOption b0.toNat = true ∨ optionAction b0.toNat = 0
                · rw [if_t hro]
                  refine ⟨hsoft_n, fun p a hs' => ?_⟩
                  obtain ⟨hge, hlt, hact⟩ := hstop_n p a hs'
                  refine ⟨by omega, by simp [List.length_drop] at hlt ⊢; omega, ?_⟩
                  have hidx : byteAt (b0 :: b1 :: tail) (p - pos) = byteAt (tail.drop b1.toNat) (p - (pos + 2 + b1.toNat)) := by
                    unfold byteAt
                    have heq : p - pos = (p - (pos + 2 + b1.toNat) + b1.toNat) + 2 := by omega
                    rw [heq]; simp [List.getElem?_drop, Nat.add_comm]
                  rw [hidx]; exact hact
                · rw [if_f hro]
                  refine ⟨fun _ h => by simp at h, fun p a hs' => ?_⟩
                  simp only [Option.some.injEq, Ipv6Error.optionUnrecognized.injEq] at hs'
                  obtain ⟨rfl, rfl⟩ := hs'
                  refine ⟨le_refl _, by simp, ?_⟩
                  simp [Nat.sub_self, byteAt]

private theorem walkChain_unrec_action (cfg : Ipv6Config) (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (fromHdr : Bool),
      let cw := walkChain cfg pl nh nhPos fromHdr pos l basePl
      (∀ p a, Ipv6Error.optionUnrecognized p a ∈ cw.soft → False) ∧
      (∀ es p a, cw.result = .error es → Ipv6Error.optionUnrecognized p a ∈ es →
        pos ≤ p ∧ p - pos < l.length ∧ optionAction (byteAt l (p - pos)) = a) := by
  intro l
  refine bytes_strong_rec (P := fun l => ∀ (nh nhPos pos : Nat) (fromHdr : Bool),
      let cw := walkChain cfg pl nh nhPos fromHdr pos l basePl
      (∀ p a, Ipv6Error.optionUnrecognized p a ∈ cw.soft → False) ∧
      (∀ es p a, cw.result = .error es → Ipv6Error.optionUnrecognized p a ∈ es →
        pos ≤ p ∧ p - pos < l.length ∧ optionAction (byteAt l (p - pos)) = a)) (fun l ih => ?_) l
  intro nh nhPos pos fromHdr
  dsimp only
  rw [walkChain.eq_def]
  by_cases c1 : nh = nhNoNext
  · rw [if_t c1]; refine ⟨fun _ _ h => by simp at h, fun _ _ _ hr => by cases hr⟩
  rw [if_f c1]
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr = true
  · rw [if_t c2]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
  rw [if_f c2]
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [if_t c3]
    by_cases hl2 : l.length < 2
    · rw [if_t hl2]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
    rw [if_f hl2]
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [dif_t hfit]; dsimp only
      obtain ⟨hsoft_n, hres_n⟩ := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
        (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false
      by_cases h43 : nh = nhRouting
      · rw [if_t h43]
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [if_t hsl]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
        · rw [if_f hsl]
          refine ⟨hsoft_n, fun es p a hr hm => ?_⟩
          obtain ⟨hge, hlt, hact⟩ := hres_n es p a hr hm
          refine ⟨by omega, by simp [List.length_drop] at hlt; omega, ?_⟩
          have hidx : byteAt l (p - pos) = byteAt (l.drop (8 + 8 * byteAt l 1)) (p - (pos + (8 + 8 * byteAt l 1))) := by
            unfold byteAt
            have hsum : (8 + 8 * byteAt l 1) + (p - (pos + (8 + 8 * byteAt l 1))) = p - pos := by omega
            unfold byteAt at hsum
            rw [List.getElem?_drop, hsum]
          rw [hidx]; exact hact
      · rw [if_f h43]
        obtain ⟨hwo_soft, hwo_stop⟩ :=
          walkOptions_unrec_action cfg (decide (nh = nhHopByHop)) pos basePl (slice l 2 (8 + 8 * byteAt l 1 - 2)) (pos + 2)
        cases hws : (walkOptions cfg (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some e =>
          refine ⟨fun p a hm => hwo_soft _ hm p a rfl, fun es p a hr hm => ?_⟩
          simp only [Except.error.injEq] at hr; subst hr
          simp only [List.mem_singleton] at hm; subst hm
          obtain ⟨hge, hlt, hact⟩ := hwo_stop p a hws
          have hclen : (slice l 2 (8 + 8 * byteAt l 1 - 2)).length = 8 + 8 * byteAt l 1 - 2 := by
            unfold slice; simp [List.length_take, List.length_drop]; omega
          rw [hclen] at hlt
          refine ⟨by omega, by omega, ?_⟩
          have hidx : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) (p - (pos + 2)) = byteAt l (p - pos) := by
            have hlt2 : p - (pos + 2) < 8 + 8 * byteAt l 1 - 2 := hlt
            unfold slice byteAt at hlt2 ⊢
            rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop, show 2 + (p - (pos + 2)) = p - pos by omega]
          rw [← hidx]; exact hact
        | none =>
          refine ⟨fun p a hm => ?_, fun es p a hr hm => ?_⟩
          · simp only [List.mem_append] at hm
            rcases hm with hm1 | hm2
            · exact hwo_soft _ hm1 p a rfl
            · exact hsoft_n p a hm2
          · obtain ⟨hge, hlt, hact⟩ := hres_n es p a hr hm
            refine ⟨by omega, by simp [List.length_drop] at hlt; omega, ?_⟩
            have hidx : byteAt l (p - pos) = byteAt (l.drop (8 + 8 * byteAt l 1)) (p - (pos + (8 + 8 * byteAt l 1))) := by
              unfold byteAt
              have hsum : (8 + 8 * byteAt l 1) + (p - (pos + (8 + 8 * byteAt l 1))) = p - pos := by omega
              unfold byteAt at hsum
              rw [List.getElem?_drop, hsum]
            rw [hidx]; exact hact
    · rw [dif_f hfit]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
  rw [if_f c3]
  by_cases c4 : nh = nhFragment
  · rw [if_t c4]
    by_cases hpl : pl > 65535
    · rw [if_t hpl]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
    rw [if_f hpl]
    by_cases hl8 : l.length < 8
    · rw [dif_t hl8]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
    rw [dif_f hl8]
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [if_t h00]; refine ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
    rw [if_f h00]
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [if_t hatom]
      obtain ⟨hsoft_n, hres_n⟩ := ih (l.drop 8) (by simp [List.length_drop]; omega)
        (byteAt l 0) pos (pos + 8) false
      refine ⟨hsoft_n, fun es p a hr hm => ?_⟩
      obtain ⟨hge, hlt, hact⟩ := hres_n es p a hr hm
      refine ⟨by omega, by simp [List.length_drop] at hlt; omega, ?_⟩
      have hidx : byteAt l (p - pos) = byteAt (l.drop 8) (p - (pos + 8)) := by
        unfold byteAt; rw [List.getElem?_drop, show 8 + (p - (pos + 8)) = p - pos by omega]
      rw [hidx]; exact hact
    · rw [if_f hatom]
      dsimp only
      set errs := (if be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
        (if (pos - 40) + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535
         then [Ipv6Error.fragmentTooLong (pos + 2)] else [])
      by_cases herrs : errs = []
      · simp only [herrs, ↓reduceIte]
        refine ⟨fun p a hm => by split_ifs at hm <;> simp at hm, fun _ _ _ hr => by cases hr⟩
      · simp only [herrs, ↓reduceIte]
        refine ⟨fun p a hm => by split_ifs at hm <;> simp at hm, fun es p a hr hm => ?_⟩
        simp only [Except.error.injEq] at hr; rw [← hr] at hm
        simp only [errs, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hm
        rcases hm with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rw [if_f c4]
  by_cases c5 : nh = nhAuth
  · rw [if_t c5]; split_ifs
    · exact ⟨fun _ _ h => by simp at h, fun _ _ _ hr => by cases hr⟩
    · exact ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
  rw [if_f c5]
  by_cases c6 : nh = 50
  · rw [if_t c6]; split_ifs
    · exact ⟨fun _ _ h => by simp at h, fun _ _ _ hr => by cases hr⟩
    · exact ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩
  rw [if_f c6]
  split_ifs
  · exact ⟨fun _ _ h => by simp at h, fun _ _ _ hr => by cases hr⟩
  · exact ⟨fun _ _ h => by simp at h, fun es _ _ hr hm => by simp only [Except.error.injEq] at hr; subst hr; simp at hm⟩

theorem ipv6HasError_optionUnrec_action (cfg : Ipv6Config) (pkt : Bytes) (pos a : Nat)
    (h : Ipv6HasError cfg pkt (.optionUnrecognized pos a)) :
    optionAction (byteAt pkt pos) = a := by
  obtain ⟨h40, hv6, hrest⟩ := h
  rcases hrest with he | ⟨hfit, hwalk⟩
  · unfold v6EarlyHbhError at he
    split_ifs at he with hc
    obtain ⟨_, hstop⟩ := walkOptions_unrec_action cfg true 40 0 (slice pkt 42 (6 + 8 * byteAt pkt 41)) 42
    obtain ⟨hge, hlt, hact⟩ := hstop pos a he
    have hidx : byteAt (slice pkt 42 (6 + 8 * byteAt pkt 41)) (pos - 42) = byteAt pkt pos := by
      have hlt2 : pos - 42 < 6 + 8 * byteAt pkt 41 := by
        unfold slice at hlt; simp only [List.length_take, List.length_drop] at hlt; omega
      unfold slice byteAt at hlt2 ⊢
      rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop, show 42 + (pos - 42) = pos by omega]
    rw [← hidx]; exact hact
  · unfold ipv6Walk at hwalk
    by_cases hmj : v6PayloadLength pkt = 0 ∧ v6NextHeader pkt = nhHopByHop ∧ v6ValidJumboField pkt = none
    · rw [if_t hmj] at hwalk
      by_cases h48 : pkt.length ≥ 48 + 8 * byteAt pkt 41
      · rw [if_t h48] at hwalk; dsimp only at hwalk
        obtain ⟨hsoft, hstop⟩ := walkOptions_unrec_action cfg true 40 0 (slice pkt 42 (6 + 8 * byteAt pkt 41)) 42
        cases hws : (walkOptions cfg true 40 0 42 (slice pkt 42 (6 + 8 * byteAt pkt 41))).stop with
        | some e =>
          rw [hws] at hwalk
          rcases hwalk with hsm | ⟨es, heq, hm⟩
          · exact False.elim (hsoft _ hsm pos a rfl)
          · simp only [Except.error.injEq] at heq; subst heq
            simp only [List.mem_singleton] at hm; subst hm
            obtain ⟨hge, hlt, hact⟩ := hstop pos a hws
            have hidx : byteAt (slice pkt 42 (6 + 8 * byteAt pkt 41)) (pos - 42) = byteAt pkt pos := by
              have hlt2 : pos - 42 < 6 + 8 * byteAt pkt 41 := by
                unfold slice at hlt; simp only [List.length_take, List.length_drop] at hlt; omega
              unfold slice byteAt at hlt2 ⊢
              rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop, show 42 + (pos - 42) = pos by omega]
            rw [← hidx]; exact hact
        | none =>
          rw [hws] at hwalk
          rcases hwalk with hsm | ⟨es, heq, hm⟩
          · exact False.elim (hsoft _ hsm pos a rfl)
          · simp only [Except.error.injEq] at heq; subst heq; simp at hm
      · rw [if_f h48] at hwalk
        rcases hwalk with hsm | ⟨es, heq, hm⟩
        · simp at hsm
        · simp only [Except.error.injEq] at heq; subst heq; simp at hm
    · rw [if_f hmj] at hwalk
      obtain ⟨hsoft, hres⟩ := walkChain_unrec_action cfg (v6PacketPayloadLength pkt) (v6PayloadLength pkt)
        (v6Payload pkt) (v6NextHeader pkt) 6 40 true
      rcases hwalk with hsm | ⟨es, heq, hm⟩
      · exact False.elim (hsoft pos a hsm)
      · obtain ⟨hge, hlt, hact⟩ := hres es pos a heq hm
        have hidx : byteAt (v6Payload pkt) (pos - 40) = byteAt pkt pos := by
          unfold v6Payload slice byteAt
          have hlt2 : pos - 40 < v6PacketPayloadLength pkt := by
            unfold v6Payload slice at hlt; simp only [List.length_take, List.length_drop] at hlt; omega
          rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop, show 40 + (pos - 40) = pos by omega]
        rw [← hidx]; exact hact

private theorem chainUpperAt_of_walkChain_upper (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (fromHdr : Bool) (pr at_ : Nat),
      (∀ e ∈ (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).exts,
        ¬ ∃ id, e.ext = .fragment 0 false id) →
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_) →
      chainUpperAt nh pos l = some (pr, at_) := by
  intro l
  refine bytes_strong_rec (P := fun l => ∀ (nh nhPos pos : Nat) (fromHdr : Bool) (pr at_ : Nat),
      (∀ e ∈ (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).exts,
        ¬ ∃ id, e.ext = .fragment 0 false id) →
      (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl).result = .ok (.upper pr at_) →
      chainUpperAt nh pos l = some (pr, at_)) (fun l ih => ?_) l
  intro nh nhPos pos fromHdr pr at_ hnoatom hres
  rw [walkChain.eq_def] at hres hnoatom
  rw [chainUpperAt.eq_def]
  by_cases c1 : nh = nhNoNext
  · rw [if_t c1] at hres; cases hres
  rw [if_f c1] at hres hnoatom
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr
  · rw [if_t c2] at hres; cases hres
  rw [if_f c2] at hres hnoatom
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [if_t c3] at hres hnoatom
    have hnc1 : ¬ (nh = nhNoNext ∨ nh = 50) := by unfold nhHopByHop nhDestination nhRouting nhNoNext at *; omega
    have hc2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth := by omega
    rw [if_f hnc1, if_t hc2]
    by_cases hl2 : l.length < 2
    · rw [if_t hl2] at hres; cases hres
    rw [if_f hl2] at hres hnoatom ⊢
    have hne44 : ¬ (nh = nhFragment ∧ be16 l 2 / 8 ≠ 0) := by
      unfold nhHopByHop nhDestination nhRouting nhFragment at *; intro h; omega
    rw [if_f hne44]
    have hsz : extSize nh (byteAt l 1) = 8 + 8 * byteAt l 1 := by
      unfold extSize nhHopByHop nhDestination nhRouting nhFragment nhAuth at *
      rcases c3 with rfl | rfl | rfl <;> rfl
    have hne51 : ¬ (nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0)) := by
      unfold nhHopByHop nhDestination nhRouting nhAuth at *; intro h; omega
    rw [if_f hne51, hsz]
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [dif_t hfit] at hres hnoatom
      rw [dif_t hfit]
      by_cases h43 : nh = nhRouting
      · rw [if_t h43] at hres hnoatom
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [if_t hsl] at hres; cases hres
        · rw [if_f hsl] at hres hnoatom
          exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false pr at_
            (fun e he => hnoatom e (List.mem_cons_of_mem _ he)) hres
      · rw [if_f h43] at hres hnoatom; dsimp only at hres hnoatom
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ => rw [hws] at hres; cases hres
        | none =>
          rw [hws] at hres hnoatom
          exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
            (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false pr at_
            (fun e he => hnoatom e (List.mem_cons_of_mem _ he)) hres
    · rw [dif_f hfit] at hres; cases hres
  rw [if_f c3] at hres hnoatom
  by_cases c4 : nh = nhFragment
  · exfalso
    rw [if_t c4] at hres hnoatom
    by_cases hpl : pl > 65535
    · rw [if_t hpl] at hres; cases hres
    rw [if_f hpl] at hres hnoatom
    by_cases hl8 : l.length < 8
    · rw [dif_t hl8] at hres; cases hres
    rw [dif_f hl8] at hres hnoatom
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [if_t h00] at hres; cases hres
    rw [if_f h00] at hres hnoatom
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [if_t hatom] at hnoatom
      exact hnoatom ⟨pos, .fragment 0 false (BitVec.ofNat 32 (be32 l 4)), byteAt l 0⟩
        (by simp [hatom.1, hatom.2]) ⟨_, rfl⟩
    · rw [if_f hatom] at hres
      exact frag_nonatom_not_upper hres
  rw [if_f c4] at hres
  by_cases c5 : nh = nhAuth
  · rw [if_t c5] at hres; cases h : (ahMeaning true l).isSome <;> simp [h] at hres
  rw [if_f c5] at hres
  by_cases c6 : nh = 50
  · rw [if_t c6] at hres; cases h : (espMeaning l).isSome <;> simp [h] at hres
  rw [if_f c6] at hres
  have hrec : nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true := Or.inr rfl
  rw [if_t hrec] at hres
  injection hres with h1; injection h1 with hpr hat
  subst hpr; subst hat
  have hnc1 : ¬ (nh = nhNoNext ∨ nh = 50) := by omega
  have hnc2 : ¬ (nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth) := by omega
  rw [if_f hnc1, if_f hnc2]

private theorem not_carriesIcmp6ErrorOrRedirect_of_upper_ne58 (p : Bytes) (group anyc : Bool)
    (h40 : 40 ≤ p.length) (hfit : 40 + v6PacketPayloadLength p ≤ p.length)
    (hno_mj : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none))
    (hnoatom : NoAtomicFragment6 p) (pr at_ : Nat)
    (hres : (ipv6Walk Ipv6Walk.C p).result = .ok (.upper pr at_)) (hne58 : pr ≠ 58) :
    ¬ carriesIcmp6ErrorOrRedirect ⟨p, group, anyc, false⟩ := by
  unfold carriesIcmp6ErrorOrRedirect; dsimp only
  have hlim : v6ErrorInspectLength p = 40 + v6PacketPayloadLength p := by
    unfold v6ErrorInspectLength
    have hneg : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ (v6ValidJumboField p).isNone = true) := by
      intro ⟨a, b, c⟩; exact hno_mj ⟨a, b, Option.isNone_iff_eq_none.mp c⟩
    rw [if_f hneg]; omega
  rw [hlim, Nat.add_sub_cancel_left]
  unfold NoAtomicFragment6 at hnoatom
  unfold ipv6Walk at hres hnoatom
  rw [if_f hno_mj] at hres hnoatom
  have hcu := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength p) (v6PayloadLength p)
    (v6Payload p) (v6NextHeader p) 6 40 true pr at_ hnoatom hres
  rintro ⟨off, hcu', _⟩
  change chainUpperAt (v6NextHeader p) 40 (v6Payload p) = some (nhIcmpv6, off) at hcu'
  rw [hcu] at hcu'
  simp only [Option.some.injEq, Prod.mk.injEq, nhIcmpv6] at hcu'
  exact hne58 hcu'.1

private theorem addressed6_dst_props (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (hok : ConfigOk c e4 e6) (p : Bytes) (h40 : 40 ≤ p.length)
    (haddr : Addressed6 (hostOf c e4 e6) p) :
    v6Dst p ≠ 1 ∧
    ¬ (v6IsMulticast (v6Dst p) = true ∧ v6MulticastScope (v6Dst p) = 0) ∧
    Ipv6DestinedForNode (nodeAddresses (hostOf c e4 e6)) true (BitVec.ofNat 128 (v6Dst p)) := by
  have hdst_eq : destination6 p = natBytes 16 (v6Dst p) := destination6_eq p h40
  have hdst_lt : v6Dst p < 2 ^ 128 := by
    unfold v6Dst; exact IpLayerWire.beNat_lt p 24 16
  have hbv_nat : (BitVec.ofNat 128 (v6Dst p)).toNat = v6Dst p := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdst_lt]
  obtain ⟨hnlb_d, hd, _, _, hnsc0_d⟩ := haddr
  have hne1 : v6Dst p ≠ 1 := by
    rw [hdst_eq, loopback6_natBytes _ hdst_lt] at hnlb_d
    exact of_decide_eq_false hnlb_d
  have hnsc0 : ¬ (v6IsMulticast (v6Dst p) = true ∧ v6MulticastScope (v6Dst p) = 0) := by
    rw [hdst_eq, scopeZero6_natBytes _ hdst_lt] at hnsc0_d
    rintro ⟨hm, h0⟩
    unfold v6IsMulticast at hm; unfold v6MulticastScope at h0
    simp only [decide_eq_true_eq] at hm
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hnsc0_d
    rcases hnsc0_d with h1 | h2
    · exact h1 hm
    · exact h2 (by omega)
  refine ⟨hne1, hnsc0, ?_⟩
  unfold Ipv6DestinedForNode; dsimp only; rw [hbv_nat]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hd
  have hne0 : v6Dst p ≠ v6Unspecified := by
    rcases hd with hown | ⟨hmc, _⟩
    · simp only [hostOf, List.any_eq_true, beq_iff_eq] at hown
      obtain ⟨e, he, hde⟩ := hown
      have hnz := (hok.2.2.2.1 e he).2.2.1
      intro h0
      rw [hdst_eq, h0] at hde
      exact hnz (natBytes16_inj e.address.val 0 (u128_lt _) (by norm_num) hde.symm)
    · rw [hdst_eq, multicast6_natBytes _ hdst_lt] at hmc
      have h255 := of_decide_eq_true hmc
      intro h0; rw [h0] at h255; simp [v6Unspecified] at h255
  refine ⟨hne0, fun ⟨_, h1⟩ => hne1 h1, hnsc0, ?_⟩
  rcases hd with hown | ⟨hmc, hgrp⟩
  · left
    show (hostOf c e4 e6).own6 (natBytes 16 (BitVec.ofNat 128 (v6Dst p)).toNat) = true
    rw [hbv_nat, ← hdst_eq]; exact hown
  · right; right
    refine ⟨?_, Or.inl ?_⟩
    · rw [hdst_eq, multicast6_natBytes _ hdst_lt] at hmc; exact hmc
    · show (hostOf c e4 e6).groups6 (natBytes 16 (BitVec.ofNat 128 (v6Dst p)).toNat) = true
      rw [hbv_nat, ← hdst_eq]; exact hgrp

/-! ## `v6.report` (full wrapper over `LinkCast`) and `v6.parameter` -/

theorem v6_report_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast)
    (hml : MemLaws mem) (hcfg : host.config = c) (hok : ConfigOk c e4 e6)
    (haddr6 : ∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6 = ok s6 ∧
      host.v6_len.val ≤ s6.length ∧ s6.val.take host.v6_len.val = e6)
    (hr6 : host.routes6_len = 0#usize)
    (howes : Owes mem host.icmp q.owed)
    (hsz1280 : host.icmp.size.val ≤ 1280)
    (hadd_cap : host.icmp.count.val + host.icmp.count.val ≤ Usize.max)
    (hlim : LimitInv host.limit q.errors6)
    (hmono : host.limit.last.val ≤ now.val)
    (inv0 : Slice U8)
    (h40 : 40 ≤ inv0.length) (hv6 : v6Version (wire inv0.val) = 6)
    (hdst_nl : v6Dst (wire inv0.val) ≠ 1)
    (rep : v6.Report6)
    (hrep_msg : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
      (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr)) :
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    ∃ (h' : _) (owe : Option StackBoundary.Frame),
      v6.report mem host now cast (Array.make 3#usize [inv0, emp, emp]) rep = ok h' ∧
      h'.config = host.config ∧ h'.v4 = host.v4 ∧ h'.v4_len = host.v4_len ∧
      h'.v6 = host.v6 ∧ h'.v6_len = host.v6_len ∧ (h'.last4 = host.last4 ∧ h'.last6 = host.last6) ∧
      (h'.identification = host.identification ∧ h'.routes4_len = host.routes4_len ∧ h'.routes6_len = host.routes6_len) ∧
      h'.payload_max = host.payload_max ∧
      h'.limit.last.val ≤ max host.limit.last.val now.val ∧
      Owes mem h'.icmp (q.owed ++ owe.toList) ∧
      h'.icmp.count = host.icmp.count ∧ h'.icmp.size = host.icmp.size ∧
      LimitInv h'.limit (q.errors6 ++ (owe.map fun _ => now.val).toList) ∧
      match owe with
      | none =>
        v6Src (wire inv0.val) = 0 ∨ v6Src (wire inv0.val) = 1 ∨
        v6IsMulticast (v6Src (wire inv0.val)) = true ∨
        ((v6IsMulticast (v6Dst (wire inv0.val)) = true ∨ cast ≠ .Unicast) ∧ rep.group = false) ∨
        (∃ l, host.limit.take now = ok (false, l)) ∨
        (∃ s : U128, s.val = v6Src (wire inv0.val) ∧ hop6Of c.gateway6 e6 s = none) ∨
        host.icmp.len.val = host.icmp.count.val ∨
        host.icmp.size.val < 48 + min inv0.length 1232
      | some f =>
        v6Src (wire inv0.val) ≠ 0 ∧ v6Src (wire inv0.val) ≠ 1 ∧
        v6IsMulticast (v6Src (wire inv0.val)) = false ∧
        ((v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true) ∧
        Icmp6RateLimited 10 10 ((q.errors6 ++ [now.val]).map (· / 1000)) ∧
        f.bytes.length ≤ 1280 ∧ f.tos = 0 ∧ trafficClass6 f.bytes = 0 ∧
        v6Dst f.bytes = v6Src (wire inv0.val) ∧
        OwedFrameOk c e4 e6 f ∧
        Icmp6SourceAddress (nodeAddresses (hostOf c e4 e6)) (BitVec.ofNat 128 (v6Dst (wire inv0.val)))
          (BitVec.ofNat 128 (v6Src f.bytes)) ∧
        ∃ pk x,
          (match rep.error with
           | .V6DestinationUnreachable code => x = .destinationUnreachable code.bv ((wire inv0.val).take 1232)
           | .V6ParameterProblem code ptr => x = .parameterProblem code.bv ptr.bv ((wire inv0.val).take 1232)
           | _ => False) ∧
          (∀ cfg6 : Ipv6Config, (∀ n, cfg6.recognizesOption n = false) → Ipv6Encodes cfg6 pk f.bytes) ∧
          Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6)) true pk.header ∧
          pk.exts = [] ∧ pk.tail = .upper nhIcmpv6 40 ∧
          Icmp6Encodes (BitVec.ofNat 128 (v6Src f.bytes)) (BitVec.ofNat 128 (v6Dst f.bytes)) x pk.body := by
  let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
  let invoking : Std.Array (Slice U8) 3#usize := Array.make 3#usize [inv0, emp, emp]
  have hi0 : Array.index_usize invoking 0#usize = ok inv0 := rfl
  obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C inv0)
  cases ofix with
  | none =>
    exfalso
    rcases hfix_spec with ⟨hlt, _⟩ | ⟨_, hbv⟩
    · change (wire inv0.val).length < 40 at hlt
      rw [wire_length] at hlt; change inv0.length < 40 at hlt; omega
    · unfold Ipv6HasError at hbv; exact hbv.2 hv6
  | some fixed =>
    obtain ⟨_, _, _, _, _, hfsrc, hfdst⟩ := hfix_spec
    change fixed.source.val = v6Src (wire inv0.val) at hfsrc
    change fixed.destination.val = v6Dst (wire inv0.val) at hfdst
    obtain ⟨_, hmc_s_ok, hmc_s_val⟩ := ok_of_spec (multicast_spec fixed.source)
    have hmc_s : v6.multicast fixed.source = ok (multicast6 (natBytes 16 fixed.source.val)) := by
      rw [hmc_s_ok, hmc_s_val]
    obtain ⟨_, hmc_d_ok, hmc_d_val⟩ := ok_of_spec (multicast_spec fixed.destination)
    have hmc_d : v6.multicast fixed.destination = ok (multicast6 (natBytes 16 fixed.destination.val)) := by
      rw [hmc_d_ok, hmc_d_val]
    have hdst_nl' : fixed.destination ≠ 1#u128 := fun e => hdst_nl (by rw [← hfdst, e]; rfl)
    have hsrc_mc_iff : multicast6 (natBytes 16 fixed.source.val) = v6IsMulticast (v6Src (wire inv0.val)) := by
      rw [← hfsrc, multicast6_natBytes _ (u128_lt fixed.source)]; rfl
    have hdst_mc_iff : multicast6 (natBytes 16 fixed.destination.val) = v6IsMulticast (v6Dst (wire inv0.val)) := by
      rw [← hfdst, multicast6_natBytes _ (u128_lt fixed.destination)]; rfl
    have hdst_bv : fixed.destination.bv = BitVec.ofNat 128 (v6Dst (wire inv0.val)) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← hfdst, Nat.mod_eq_of_lt (u128_lt fixed.destination)]; rfl
    have hrep_step : v6.report mem host now cast invoking rep =
        (if ((fixed.source = 0#u128) || (fixed.source = 1#u128)) || multicast6 (natBytes 16 fixed.source.val)
         then ok host
         else if ((multicast6 (natBytes 16 fixed.destination.val) ||
             (match cast with | .Unicast => false | .Multicast => true | .Broadcast => true)) && (!rep.group))
         then ok host
         else do
           let b2 ← v6.Host.own6 mem host fixed.destination
           if b2 then
             let (b3, l) ← icmp.Limit.take host.limit now
             if b3 then
               let i ← v6.MTU_MIN - v6.HEADER
               let room ← i - 8#usize
               let first ← v6.cut inv0 room
               let s1 ← Array.index_usize invoking 1#usize
               let i1 := Slice.len first
               let i2 ← room - i1
               let second ← v6.cut s1 i2
               let s2 ← Array.index_usize invoking 2#usize
               let i3 := Slice.len first
               let i4 ← room - i3
               let i5 := Slice.len second
               let i6 ← i4 - i5
               let third ← v6.cut s2 i6
               v6.send mem { host with limit := l } (fixed.source, fixed.destination) rep.error
                 (Array.make 3#usize [first, second, third])
             else ok { host with limit := l }
           else if host.v6_len > 0#usize then
             let s1 ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6
             let c0 ← Slice.index_usize s1 0#usize
             let (b3, l) ← icmp.Limit.take host.limit now
             if b3 then
               let i ← v6.MTU_MIN - v6.HEADER
               let room ← i - 8#usize
               let first ← v6.cut inv0 room
               let s2 ← Array.index_usize invoking 1#usize
               let i1 := Slice.len first
               let i2 ← room - i1
               let second ← v6.cut s2 i2
               let s3 ← Array.index_usize invoking 2#usize
               let i3 := Slice.len first
               let i4 ← room - i3
               let i5 := Slice.len second
               let i6 ← i4 - i5
               let third ← v6.cut s3 i6
               v6.send mem { host with limit := l } (fixed.source, c0.address) rep.error
                 (Array.make 3#usize [first, second, third])
             else ok { host with limit := l }
           else ok host) := by
      unfold v6.report
      rw [hi0, bind_ok, hfix_ok, bind_ok]; dsimp only
      rw [hmc_s, bind_ok]
      by_cases hb : (((fixed.source = 0#u128) || (fixed.source = 1#u128)) || multicast6 (natBytes 16 fixed.source.val)) = true
      · rw [if_t hb, if_t hb]
      · rw [if_f hb, if_f hb, hmc_d, bind_ok]
        cases cast <;> simp [Bool.or_false, Bool.or_true]
    by_cases hbad_src : (((fixed.source = 0#u128) || (fixed.source = 1#u128)) || multicast6 (natBytes 16 fixed.source.val)) = true
    · refine ⟨host, none, ?_, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, le_max_left _ _,
        by simpa using howes, rfl, rfl, by simpa using hlim, ?_⟩
      · rw [hrep_step, if_t hbad_src]
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad_src
        rcases hbad_src with (h0 | h1) | hmc
        · exact Or.inl (by rw [← hfsrc, h0]; rfl)
        · exact Or.inr (Or.inl (by rw [← hfsrc, h1]; rfl))
        · exact Or.inr (Or.inr (Or.inl (by rw [← hsrc_mc_iff]; exact hmc)))
    · have hbad_src_f : (((fixed.source = 0#u128) || (fixed.source = 1#u128)) || multicast6 (natBytes 16 fixed.source.val)) = false :=
        Bool.eq_false_iff.mpr hbad_src
      have hsrc_nz : fixed.source ≠ 0#u128 := by
        intro e; rw [e] at hbad_src_f; simp at hbad_src_f
      have hsrc_nl : fixed.source ≠ 1#u128 := by
        intro e; rw [e] at hbad_src_f; simp at hbad_src_f
      have hsrc_nm : multicast6 (natBytes 16 fixed.source.val) = false := by
        cases h : multicast6 (natBytes 16 fixed.source.val)
        · rfl
        · rw [h] at hbad_src_f; simp at hbad_src_f
      rw [if_f hbad_src] at hrep_step
      let isGrp : Bool := match cast with | .Unicast => false | .Multicast => true | .Broadcast => true
      have hisGrp_iff : isGrp = true ↔ cast ≠ .Unicast := by cases cast <;> simp [isGrp]
      by_cases hg : ((multicast6 (natBytes 16 fixed.destination.val) || isGrp) && (!rep.group)) = true
      · refine ⟨host, none, ?_, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, le_max_left _ _,
          by simpa using howes, rfl, rfl, by simpa using hlim, ?_⟩
        · change v6.report mem host now cast invoking rep = ok host
          rw [hrep_step]
          cases cast <;> dsimp only [isGrp] at hg ⊢ <;> rw [if_t hg]
        · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hg
          rcases hg with ⟨h1 | h2, hrg⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl (by rw [← hdst_mc_iff]; exact h1), hrg⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr (hisGrp_iff.mp h2), hrg⟩)))
      · have hallow : (v6IsMulticast (v6Dst (wire inv0.val)) = false ∧ cast = .Unicast) ∨ rep.group = true := by
          rw [hdst_mc_iff] at hg
          cases h1 : v6IsMulticast (v6Dst (wire inv0.val)) <;> cases cast <;> cases h2 : rep.group <;> simp_all [isGrp]
        have hrep_step' : v6.report mem host now cast invoking rep =
            (do let b2 ← v6.Host.own6 mem host fixed.destination
                if b2 = true then do
                  let (b3, l) ← host.limit.take now
                  if b3 = true then do
                    let i ← v6.MTU_MIN - v6.HEADER; let room ← i - 8#usize
                    let first ← v6.cut inv0 room; let s1 ← invoking.index_usize 1#usize
                    let i2 ← room - first.len; let second ← v6.cut s1 i2
                    let s2 ← invoking.index_usize 2#usize
                    let i4 ← room - first.len; let i6 ← i4 - second.len; let third ← v6.cut s2 i6
                    v6.send mem { host with limit := l } (fixed.source, fixed.destination) rep.error (Array.make 3#usize [first, second, third])
                  else ok { host with limit := l }
                else if host.v6_len > 0#usize then do
                  let s1 ← mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref host.v6
                  let c0 ← s1.index_usize 0#usize
                  let (b3, l) ← host.limit.take now
                  if b3 = true then do
                    let i ← v6.MTU_MIN - v6.HEADER; let room ← i - 8#usize
                    let first ← v6.cut inv0 room; let s2 ← invoking.index_usize 1#usize
                    let i2 ← room - first.len; let second ← v6.cut s2 i2
                    let s3 ← invoking.index_usize 2#usize
                    let i4 ← room - first.len; let i6 ← i4 - second.len; let third ← v6.cut s3 i6
                    v6.send mem { host with limit := l } (fixed.source, c0.address) rep.error (Array.make 3#usize [first, second, third])
                  else ok { host with limit := l }
                else ok host) := by
          rw [hrep_step]
          cases cast <;> dsimp only [isGrp] at hg ⊢ <;> rw [if_f hg]
        obtain ⟨h', owe, hbody, h1, h2, h3, h4, h5, h6, h7, h8, hlast, howes', hcnt', hsz', hlim', hpost⟩ :=
          v6_report_inner_spec mem c e4 e6 host q now hml hcfg hok haddr6 hr6 howes hsz1280 hadd_cap
            hlim hmono inv0 fixed hsrc_nz hsrc_nl hsrc_nm hdst_nl' rep hrep_msg
        refine ⟨h', owe, hrep_step'.trans hbody, h1, h2, h3, h4, h5, h6, h7, h8,
          by rw [hlast]; exact le_max_right _ _, howes', hcnt', hsz', hlim', ?_⟩
        cases owe with
        | none =>
          rcases hpost with h | h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fixed.source, hfsrc, h⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        | some f =>
          obtain ⟨hrl, hflen, hftos, hftc, hfd, howed_f, hsrc_a, pk, x, hx, henc, hmay, hexts, htail, hi⟩ := hpost
          refine ⟨by intro e; exact hsrc_nz (UScalar.eq_of_val_eq (hfsrc.trans e)),
            by intro e; exact hsrc_nl (UScalar.eq_of_val_eq (hfsrc.trans e)),
            by rw [← hsrc_mc_iff]; exact hsrc_nm, hallow,
            hrl, hflen, hftos, hftc, by rw [hfd, hfsrc], howed_f, by rw [← hdst_bv]; exact hsrc_a,
            pk, x, hx, henc, hmay, hexts, htail, hi⟩

private theorem v6_fixed_header_prefix (b : Bytes) (n : Nat) (h40 : 40 ≤ n) (hle : n ≤ b.length) :
    v6Version (b.take n) = v6Version b ∧
    v6Src (b.take n) = v6Src b ∧
    v6Dst (b.take n) = v6Dst b ∧
    v6NextHeader (b.take n) = v6NextHeader b ∧
    v6PayloadLength (b.take n) = v6PayloadLength b := by
  have hb : ∀ j, j < 40 → byteAt (b.take n) j = byteAt b j := fun j hj => by
    unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]
  have hbe : ∀ off k, off + k ≤ 40 → beNat (b.take n) off k = beNat b off k := by
    intro off k hok
    unfold beNat
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (by omega), hb (off + k) (by omega)]
  exact ⟨by unfold v6Version; rw [hb 0 (by omega)],
    by unfold v6Src; exact hbe 8 16 (by omega),
    by unfold v6Dst; exact hbe 24 16 (by omega),
    by unfold v6NextHeader; rw [hb 6 (by omega)],
    by unfold v6PayloadLength be16; exact hbe 4 2 (by omega)⟩

theorem v6_parameter_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (problem : v6.Problem) (err : Ipv6Error)
    (hinv : IpInv mem c e4 e6 s q)
    (hadd_cap : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max)
    (hmono : s.host.limit.last.val ≤ now.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (haddr : Addressed6 (hostOf c e4 e6) (wire p.val))
    (herr : Ipv6HasError (protocolConfig6 (hostOf c e4 e6)) (wire p.val) err)
    (hcode_le : problem.code.val ≤ 3)
    (hrep_eq : err.report = .parameterProblem problem.code.val problem.pointer.val)
    (hgrp_iff : problem.group = true ↔ ∃ pos, err = .optionUnrecognized pos 2)
    (hinsp : min p.length (40 + v6PayloadLength (wire p.val)) = v6ErrorInspectLength (wire p.val))
    (hreq_ok : ¬ err.AllowedReport (v6IsMulticast (v6Dst (wire p.val))) .silent →
      ¬ Icmp6ErrorForbidden ⟨wire p.val, cast != .Unicast, false, false⟩ (Icmp6Cause.headerError err).multicastException →
      Icmp6RateLimited 10 10 ((q.errors6 ++ [now.val]).map (· / 1000)) →
      (∀ l, s.host.limit.take now ≠ ok (false, l)) ∧
      (∀ src : U128, src.val = v6Src (wire p.val) → hop6Of c.gateway6 e6 src ≠ none) ∧
      48 + min (v6ErrorInspectLength (wire p.val)) 1232 ≤ s.host.icmp.size.val) :
    ∃ h',
      v6.parameter mem s.host now cast p problem = ok h' ∧
      ((∃ owe q',
          Whole.Step (hostOf c e4 e6) ipChoices q
            (.reject6 now.val (wire p.val) (cast != .Unicast) err owe) q' ∧
          IpInv mem c e4 e6 { s with host := h' } q' ∧
          h'.limit.last.val ≤ max s.host.limit.last.val now.val) ∨
        (IpInv mem c e4 e6 { s with host := h' } q ∧
          h'.limit.last.val ≤ max s.host.limit.last.val now.val ∧
          q.owed ≠ [] ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
  let a : Ipv6Arrival := ⟨wire p.val, cast != .Unicast, false, false⟩
  have hcast_eq : (cast != .Unicast) = true ↔ cast ≠ .Unicast := by cases cast <;> simp
  have hany_f : (hostOf c e4 e6).anycast6 (source6 (wire p.val)) = false := rfl
  have hlg_eq : (⟨wire p.val, cast != .Unicast, (hostOf c e4 e6).anycast6 (source6 (wire p.val)), false⟩ : Ipv6Arrival) = a := by
    simp [a, hany_f]
  obtain ⟨hdst_nl, hdst_nsc0, _⟩ := addressed6_dst_props c e4 e6 hinv.cfgOk (wire p.val) (by simpa [wire_length] using h40) haddr
  obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
  cases ofix with
  | none =>
    exfalso
    rcases hfix_spec with ⟨hlt, _⟩ | ⟨_, hbv⟩
    · change (wire p.val).length < 40 at hlt
      rw [wire_length] at hlt; change p.length < 40 at hlt; omega
    · unfold Ipv6HasError at hbv; exact hbv.2 hv6
  | some fixed =>
    obtain ⟨_, _, hfpl, hfnh, _, hfsrc, hfdst⟩ := hfix_spec
    change fixed.payload_length.val = v6PayloadLength (wire p.val) at hfpl
    change fixed.next_header.val = v6NextHeader (wire p.val) at hfnh
    change fixed.source.val = v6Src (wire p.val) at hfsrc
    change fixed.destination.val = v6Dst (wire p.val) at hfdst
    have h40_hdr : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
    have hpl_u : (UScalar.cast .Usize fixed.payload_length : Usize).val = fixed.payload_length.val :=
      U16.cast_Usize_val_eq fixed.payload_length
    have hend_le_max : 40 + fixed.payload_length.val ≤ Usize.max := by
      have hpl_lt := u16_lt fixed.payload_length
      have h65575 : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
      exact Nat.le_trans (by change 40 + fixed.payload_length.val ≤ 65575; omega) h65575
    obtain ⟨endU, hend_ok, hend_v⟩ :=
      ok_of_spec (Usize.add_spec (x := v6.HEADER) (y := UScalar.cast .Usize fixed.payload_length) (by
        rw [h40_hdr, hpl_u]; exact hend_le_max))
    have hend_val : endU.val = 40 + v6PayloadLength (wire p.val) := by
      rw [hend_v, h40_hdr, hpl_u, hfpl]; rfl
    have hinv_build : ∃ inv : Slice U8,
        (if endU < Slice.len p then
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p { «end» := endU }
         else ok p) = ok inv ∧
        inv.val = p.val.take (v6ErrorInspectLength (wire p.val)) ∧
        inv.length = v6ErrorInspectLength (wire p.val) := by
      by_cases hlt : endU < Slice.len p
      · have hlt_v : endU.val < p.length := by scalar_tac
        obtain ⟨inv, hinv_ok, hinv_v, hinv_l⟩ :=
          ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := endU } p (le_of_lt hlt_v))
        dsimp only at hinv_v hinv_l
        have heq_m : endU.val = v6ErrorInspectLength (wire p.val) := by rw [← hinsp, ← hend_val]; omega
        refine ⟨inv, by rw [if_t hlt]; exact hinv_ok, by rw [hinv_v, heq_m]; simp [List.slice], by rw [hinv_l, heq_m]⟩
      · have hge_v : p.length ≤ endU.val := by scalar_tac
        have heq_m : p.length = v6ErrorInspectLength (wire p.val) := by rw [← hinsp, ← hend_val]; omega
        refine ⟨p, by rw [if_f hlt], by rw [← heq_m]; exact (List.take_of_length_le (le_refl _)).symm, heq_m⟩
    obtain ⟨inv, hinv_ok, hinv_v, hinv_l⟩ := hinv_build
    have hinv_w : wire inv.val = (wire p.val).take (v6ErrorInspectLength (wire p.val)) := by
      rw [hinv_v, wire_take]
    have hinsp_ge40 : 40 ≤ v6ErrorInspectLength (wire p.val) := by rw [← hinsp]; omega
    have hinsp_le : v6ErrorInspectLength (wire p.val) ≤ p.length := by rw [← hinsp]; exact Nat.min_le_left _ _
    have hinv_40 : 40 ≤ inv.length := by omega
    obtain ⟨hinv_v6, hinv_src, hinv_dst, hinv_nh, _⟩ :=
      v6_fixed_header_prefix (wire p.val) (v6ErrorInspectLength (wire p.val)) hinsp_ge40 (by simpa [wire_length] using hinsp_le)
    rw [← hinv_w] at hinv_v6 hinv_src hinv_dst hinv_nh
    obtain ⟨ou, hou_ok, hou_eq⟩ := ok_of_spec (Ipv6Upper.ipv6_upper inv fixed.next_header v6.HEADER (inv.length + 1) (by omega))
    have hqu_eq : quotedUpper (inv.length + 1) (wire inv.val) fixed.next_header.val v6.HEADER.val =
        chainUpperAt (v6NextHeader (wire p.val)) 40 (slice (wire p.val) 40 (v6ErrorInspectLength (wire p.val) - 40)) := by
      rw [h40_hdr, show (40#usize : Usize).val = 40 from rfl, hfnh]
      have hwl : (wire inv.val).length = inv.length := wire_length inv.val
      rw [quotedUpper_eq_chainUpperAt (wire inv.val) (inv.length + 1) (v6NextHeader (wire p.val)) 40 (by omega) (by omega)]
      congr 1
      rw [hinv_w]; unfold slice; rw [List.drop_take]
    have hqu_eq' : quotedUpper (inv.length + 1) (List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) inv.val)
        fixed.next_header.val v6.HEADER.val =
        chainUpperAt (v6NextHeader (wire p.val)) 40 (slice (wire p.val) 40 (v6ErrorInspectLength (wire p.val) - 40)) := hqu_eq
    rw [hqu_eq'] at hou_eq
    have hex_eq : (Icmp6Cause.headerError err).multicastException = problem.group := by
      cases hg : problem.group
      · unfold Icmp6Cause.multicastException
        cases he : err with
        | optionUnrecognized pos act =>
          by_cases h2 : act = 2
          · subst h2; exfalso
            have := hgrp_iff.mpr ⟨pos, he⟩; rw [hg] at this; cases this
          · simp [h2]
        | _ => rfl
      · obtain ⟨pos, rfl⟩ := hgrp_iff.mp hg; rfl
    have hlim_past := hinv.limit
    have hpast_le : ∀ t ∈ q.errors6.map (· / 1000), t ≤ now.val / 1000 := by
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨x, hx, rfl⟩ := ht
      exact Nat.div_le_div_right (le_trans (hlim_past.2.1 x hx) hmono)
    have hrl_past : Icmp6RateLimited 10 10 (q.errors6.map (· / 1000)) := hlim_past.2.2.1
    -- Helper to emit `owe = none` when forbidden or optional:
    have hnone_step : ∀ (h' : _) (hpar : v6.parameter mem s.host now cast p problem = ok h'),
        h'.config = s.host.config → h'.v4 = s.host.v4 → h'.v4_len = s.host.v4_len →
        h'.v6 = s.host.v6 → h'.v6_len = s.host.v6_len → (h'.last4 = s.host.last4 ∧ h'.last6 = s.host.last6) →
        (h'.identification = s.host.identification ∧ h'.routes4_len = s.host.routes4_len ∧ h'.routes6_len = s.host.routes6_len) → h'.payload_max = s.host.payload_max →
        h'.limit.last.val ≤ max s.host.limit.last.val now.val →
        Owes mem h'.icmp q.owed → h'.icmp.count = s.host.icmp.count → h'.icmp.size = s.host.icmp.size →
        LimitInv h'.limit q.errors6 →
        (err.AllowedReport (v6IsMulticast (v6Dst (wire p.val))) .silent ∨
          Icmp6ErrorForbidden a (Icmp6Cause.headerError err).multicastException ∨
          ¬ Icmp6RateLimited 10 10 ((q.errors6 ++ [now.val]).map (· / 1000))) →
        ∃ h'_, v6.parameter mem s.host now cast p problem = ok h'_ ∧
          ((∃ owe q', Whole.Step (hostOf c e4 e6) ipChoices q
              (.reject6 now.val (wire p.val) (cast != .Unicast) err owe) q' ∧
            IpInv mem c e4 e6 { s with host := h'_ } q' ∧
            h'_.limit.last.val ≤ max s.host.limit.last.val now.val) ∨
          (IpInv mem c e4 e6 { s with host := h'_ } q ∧
            h'_.limit.last.val ≤ max s.host.limit.last.val now.val ∧
            q.owed ≠ [] ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
      intro h' hpar h1 h2 h3 h4 h5 h6 h7 h8 hlast howes' hcnt' hsz' hlim' hwhy
      have hrej : Reject6 (hostOf c e4 e6) ipChoices now.val q.errors6 (wire p.val) (cast != .Unicast) err none := by
        refine ⟨haddr, none, ⟨herr, by decide, by decide, hpast_le, hrl_past, ?_⟩, trivial⟩
        rw [hlg_eq]
        rcases hwhy with hopt | hforb | hrl
        · exact Or.inl (not_not.mpr hopt)
        · exact Or.inr (Or.inl hforb)
        · exact Or.inr (Or.inr (by simpa [ipChoices, List.map_append] using hrl))
      have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
          (.reject6 now.val (wire p.val) (cast != .Unicast) err none) q := by
        refine ⟨hrej, ?_⟩
        cases q; simp [Whole.State.owe]
      have hinv' : IpInv mem c e4 e6 { s with host := h' } q :=
        { memLaws := hinv.memLaws, cfgEq := h1.trans hinv.cfgEq, cfgOk := hinv.cfgOk,
          pmax := h8.trans hinv.pmax,
          defaults := ⟨hinv.defaults.1, by rw [h7.2.1]; exact hinv.defaults.2.1, by rw [h7.2.2]; exact hinv.defaults.2.2⟩,
          addr4 := by rw [h2, h3]; exact hinv.addr4,
          addr6 := by rw [h4, h5]; exact hinv.addr6,
          last4 := by rw [h6.1]; exact hinv.last4,
          last6 := by rw [h6.2]; exact hinv.last6,
          noReasm := hinv.noReasm, owed := howes', icmpSize := by rw [hsz']; exact hinv.icmpSize,
          owedOk := hinv.owedOk, limit := hlim', paths := hinv.paths, sent4Unique := hinv.sent4Unique,
          noIpsec := hinv.noIpsec }
      exact ⟨h', hpar, Or.inl ⟨none, q, hstep, hinv', hlast⟩⟩
    -- Helper when `v6.parameter` falls through to `v6.report` (knowing `¬ carriesIcmp6ErrorOrRedirect a`):
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    let rep : v6.Report6 := { error := .V6ParameterProblem problem.code problem.pointer, group := problem.group }
    have hcall_report : ¬ carriesIcmp6ErrorOrRedirect a →
        v6.parameter mem s.host now cast p problem =
          v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep →
        ∃ h', v6.parameter mem s.host now cast p problem = ok h' ∧
          ((∃ owe q', Whole.Step (hostOf c e4 e6) ipChoices q
              (.reject6 now.val (wire p.val) (cast != .Unicast) err owe) q' ∧
            IpInv mem c e4 e6 { s with host := h' } q' ∧
            h'.limit.last.val ≤ max s.host.limit.last.val now.val) ∨
          (IpInv mem c e4 e6 { s with host := h' } q ∧
            h'.limit.last.val ≤ max s.host.limit.last.val now.val ∧
            q.owed ≠ [] ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
      intro hncar hpar_eq
      obtain ⟨h', owe, hrep_ok, h1, h2, h3, h4, h5, h6, h7, h8, hlast, howes', hcnt', hsz', hlim', hpost⟩ :=
        v6_report_spec mem c e4 e6 s.host q now cast hinv.memLaws hinv.cfgEq hinv.cfgOk hinv.addr6 hinv.defaults.2.2
          hinv.owed hinv.icmpSize hadd_cap hinv.limit hmono inv hinv_40 (hinv_v6.trans hv6) (by rw [hinv_dst]; exact hdst_nl)
          rep (Or.inr ⟨problem.code, problem.pointer, hcode_le, rfl⟩)
      rw [← hpar_eq] at hrep_ok
      cases owe with
      | none =>
        rw [hinv_src, hinv_dst] at hpost
        by_cases hopt : err.AllowedReport (v6IsMulticast (v6Dst (wire p.val))) .silent
        · exact hnone_step h' hrep_ok h1 h2 h3 h4 h5 h6 h7 h8 hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim') (Or.inl hopt)
        by_cases hforb : Icmp6ErrorForbidden a (Icmp6Cause.headerError err).multicastException
        · exact hnone_step h' hrep_ok h1 h2 h3 h4 h5 h6 h7 h8 hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim') (Or.inr (Or.inl hforb))
        by_cases hrl : Icmp6RateLimited 10 10 ((q.errors6 ++ [now.val]).map (· / 1000))
        · obtain ⟨hlim_ne, hhop_ne, hsz_ge⟩ := hreq_ok hopt hforb hrl
          rcases hpost with hs0 | hs1 | hsmc | hgrp | ⟨l, hl⟩ | ⟨src_, hsrc_v, hnh_n⟩ | hfull | htoo_sm
          · exfalso; exact hforb (Or.inr (Or.inr (Or.inr (Or.inl hs0))))
          · exfalso; exact hforb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hs1⟩))))))
          · exfalso; exact hforb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hsmc)))))
          · exfalso
            have hgr' : (Icmp6Cause.headerError err).multicastException = false := by rw [hex_eq]; exact hgrp.2
            exact hforb (Or.inr (Or.inr (Or.inl ⟨hgr', hgrp.1.imp id (fun h => hcast_eq.mpr h)⟩)))
          · exfalso; exact hlim_ne l hl
          · exfalso; exact hhop_ne src_ hsrc_v hnh_n
          · have hqne : q.owed ≠ [] := by
              intro hnil
              have hlen_eq : q.owed.length = s.host.icmp.len.val := hinv.owed.2.2.2.2.2.1
              have hc_pos : 0 < s.host.icmp.count.val := hinv.owed.1
              rw [hnil] at hlen_eq; simp at hlen_eq; omega
            have hinv' : IpInv mem c e4 e6 { s with host := h' } q :=
              { memLaws := hinv.memLaws, cfgEq := h1.trans hinv.cfgEq, cfgOk := hinv.cfgOk,
                pmax := h8.trans hinv.pmax,
                defaults := ⟨hinv.defaults.1, by rw [h7.2.1]; exact hinv.defaults.2.1, by rw [h7.2.2]; exact hinv.defaults.2.2⟩,
                addr4 := by rw [h2, h3]; exact hinv.addr4,
                addr6 := by rw [h4, h5]; exact hinv.addr6,
                last4 := by rw [h6.1]; exact hinv.last4,
                last6 := by rw [h6.2]; exact hinv.last6,
                noReasm := hinv.noReasm, owed := by simpa using howes',
                icmpSize := by rw [hsz']; exact hinv.icmpSize,
                owedOk := hinv.owedOk, limit := by simpa using hlim',
                paths := hinv.paths, sent4Unique := hinv.sent4Unique, noIpsec := hinv.noIpsec }
            exact ⟨h', hrep_ok, Or.inr ⟨hinv', hlast, hqne, hfull⟩⟩
          · exfalso; rw [hinv_l] at htoo_sm; omega
        · exact hnone_step h' hrep_ok h1 h2 h3 h4 h5 h6 h7 h8 hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim') (Or.inr (Or.inr hrl))
      | some f =>
        obtain ⟨hs_nz, hs_nl, hs_nm, hallow, hrl', hflen, hftos, hftc, hfdst_f, howed_f, hsrc_a,
          pk, x, hx_eq, henc, hmay, hexts, htail, hi_enc⟩ := hpost
        rw [hinv_src] at hs_nz hs_nl hs_nm hfdst_f
        rw [hinv_dst] at hallow hsrc_a
        dsimp only [rep] at hx_eq hallow
        subst hx_eq
        have hptr_eq : problem.pointer.bv.toNat = problem.pointer.val := rfl
        have hcode_eq : problem.code.bv.toNat = problem.code.val := rfl
        have hcode_bv : BitVec.ofNat 8 problem.code.val = problem.code.bv :=
          BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u8_lt problem.code)])
        have hptr_bv : BitVec.ofNat 32 problem.pointer.val = problem.pointer.bv :=
          BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u32_lt problem.pointer)])
        have hnforb_resp : ¬ Icmp6ErrorForbidden a (decide (problem.code.bv.toNat = 2 ∧ optionAction (byteAt a.packet problem.pointer.bv.toNat) = 2)) := by
          unfold Icmp6ErrorForbidden
          rintro (hcar | hsc0 | ⟨hfl, hm_or_lg⟩ | hs0 | hsm | hany | ⟨_, hs1⟩)
          · exact hncar hcar
          · exact hdst_nsc0 hsc0
          · rcases hallow with ⟨hnm, huni⟩ | hgt
            · rcases hm_or_lg with hm | hlg
              · rw [hnm] at hm; cases hm
              · simp [a, huni] at hlg
            · obtain ⟨pos, rfl⟩ := hgrp_iff.mp hgt
              simp only [Ipv6Error.report, show (2 : Nat) ≥ 2 by omega, ↓reduceIte, ErrorReport.parameterProblem.injEq] at hrep_eq
              obtain ⟨hc2, hp_eq⟩ := hrep_eq
              have hact2 := ipv6HasError_optionUnrec_action _ (wire p.val) pos 2 herr
              rw [hcode_eq, hptr_eq, ← hc2, ← hp_eq] at hfl
              change decide (2 = 2 ∧ optionAction (byteAt (wire p.val) pos) = 2) = false at hfl
              rw [hact2] at hfl; simp at hfl
          · exact hs_nz hs0
          · rw [hs_nm] at hsm; cases hsm
          · simp [a] at hany
          · exact hs_nl hs1
        have herr_for : Icmp6ErrorFor (protocolConfig6 (hostOf c e4 e6)) (wire p.val) (.headerError err)
            (.parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)) := by
          refine ⟨herr, ?_⟩
          rw [hrep_eq]
          exact ⟨(wire inv.val).take 1232, by rw [hcode_bv, hptr_bv]⟩
        have hquote : Icmp6Quote (40 - 40) ((wire p.val).take (v6ErrorInspectLength (wire p.val))) ((wire inv.val).take 1232) := by
          unfold Icmp6Quote ipv6MinMtu
          rw [hinv_w]; exact ⟨by omega, rfl⟩
        have hresp : Icmp6ErrorResponse (protocolConfig6 (hostOf c e4 e6)) (nodeAddresses (hostOf c e4 e6))
            a (.headerError err) f.bytes (.parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)) :=
          ⟨by simpa [a, wire_length] using h40, hv6, hnforb_resp, (fun h => by cases h), herr_for,
            ⟨pk, 40, henc _ (fun _ => rfl), hmay, htail, hi_enc, hquote⟩, hfdst_f, hsrc_a⟩
        have hrej : Reject6 (hostOf c e4 e6) ipChoices now.val q.errors6 (wire p.val) (cast != .Unicast) err (some f) := by
          refine ⟨haddr, some (f.bytes, .parameterProblem problem.code.bv problem.pointer.bv ((wire inv.val).take 1232)),
            ⟨herr, by decide, by decide, hpast_le, hrl_past, ?_⟩, rfl, by rw [hftos, hftc]⟩
          rw [hlg_eq]
          exact ⟨by simpa [ipChoices, List.map_append] using hrl', hresp⟩
        let q' : Whole.State := { q.owe q.paths (some f) with errors6 := q.errors6 ++ [now.val] }
        have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
            (.reject6 now.val (wire p.val) (cast != .Unicast) err (some f)) q' := ⟨hrej, rfl⟩
        have hinv' : IpInv mem c e4 e6 { s with host := h' } q' :=
          { memLaws := hinv.memLaws, cfgEq := h1.trans hinv.cfgEq, cfgOk := hinv.cfgOk,
            pmax := h8.trans hinv.pmax,
            defaults := ⟨hinv.defaults.1, by rw [h7.2.1]; exact hinv.defaults.2.1, by rw [h7.2.2]; exact hinv.defaults.2.2⟩,
            addr4 := by rw [h2, h3]; exact hinv.addr4,
            addr6 := by rw [h4, h5]; exact hinv.addr6,
            last4 := by rw [h6.1]; exact hinv.last4,
            last6 := by rw [h6.2]; exact hinv.last6,
            noReasm := hinv.noReasm, owed := howes', icmpSize := by rw [hsz']; exact hinv.icmpSize,
            owedOk := fun g hg => by
              simp only [q', Whole.State.owe, Option.toList, List.mem_append, List.mem_singleton] at hg
              rcases hg with hg | rfl
              · exact hinv.owedOk g hg
              · exact howed_f,
            limit := hlim', paths := hinv.paths, sent4Unique := hinv.sent4Unique,
            noIpsec := hinv.noIpsec }
        exact ⟨h', hrep_ok, Or.inl ⟨some f, q', hstep, hinv', hlast⟩⟩
    have hpar_eval_fn : ∀ (o : Option (U8 × Usize)),
        fictionet_proto_ip.ipv6.upper inv fixed.next_header v6.HEADER = ok o →
        v6.parameter mem s.host now cast p problem =
        match o with
        | none => v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep
        | some (pr_u, up_u) =>
          if pr_u = 58#u8 then
            if up_u < Slice.len inv then
              do let b_up ← Slice.index_usize inv up_u
                 if (b_up < 128#u8) || (b_up = 137#u8) then ok s.host
                 else v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep
            else v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep
          else v6.report mem s.host now cast (Array.make 3#usize [inv, emp, emp]) rep := by
      intro o ho_ok
      unfold v6.parameter
      rw [hfix_ok, bind_ok]; dsimp only
      rw [show lift (UScalar.cast .Usize fixed.payload_length) = ok (UScalar.cast .Usize fixed.payload_length) from rfl,
        bind_ok, hend_ok, bind_ok, hinv_ok, bind_ok, ho_ok, bind_ok]
      cases o with
      | none => simp [lift, bind_ok, emp, rep]
      | some pr_up =>
        rcases pr_up with ⟨pr_u, up_u⟩
        dsimp only
        by_cases h58 : pr_u = 58#u8
        · subst h58
          rw [if_t rfl]
          change (if up_u < Slice.len inv then do
              let i4 ← inv.index_usize up_u
              if (decide (i4 < 128#u8) || decide (i4 = 137#u8)) = true then ok s.host
              else do let s_1 ← lift (Std.Array.empty U8).to_slice; let s1 ← lift (Std.Array.empty U8).to_slice
                      v6.report mem s.host now cast (Array.make 3#usize [inv, s_1, s1]) rep
            else do let s_1 ← lift (Std.Array.empty U8).to_slice; let s1 ← lift (Std.Array.empty U8).to_slice
                    v6.report mem s.host now cast (Array.make 3#usize [inv, s_1, s1]) rep) = _
          by_cases hlt_up : up_u < Slice.len inv
          · rw [if_t hlt_up, if_t hlt_up]; congr 1; funext b_up
            by_cases hb : ((b_up < 128#u8) || (b_up = 137#u8)) = true <;> simp [hb, lift, bind_ok, emp, rep]
          · rw [if_f hlt_up, if_f hlt_up]; simp [lift, bind_ok, emp, rep]
        · rw [if_f h58]
          change (match pr_u with
            | UScalar.mk (58#8) => _
            | _ => do let s_1 ← lift (Std.Array.empty U8).to_slice; let s1 ← lift (Std.Array.empty U8).to_slice
                      v6.report mem s.host now cast (Array.make 3#usize [inv, s_1, s1]) rep) = _
          split
          · exact absurd rfl h58
          · simp [lift, bind_ok, emp, rep]
    have hpar_eval := hpar_eval_fn ou hou_ok
    -- Now dispatch on `ou` (result of `ipv6.upper`):
    cases ou with
    | none =>
      have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by
        rintro ⟨off, hcu, _⟩; rw [hcu] at hou_eq; cases hou_eq
      exact hcall_report hncar hpar_eval
    | some pr_up =>
      rcases pr_up with ⟨pr_u, up_u⟩
      dsimp only at hpar_eval
      by_cases h58 : pr_u = 58#u8
      · subst h58
        rw [if_t rfl] at hpar_eval
        by_cases hlt_up : up_u < Slice.len inv
        · rw [if_t hlt_up] at hpar_eval
          have hlt_v : up_u.val < inv.length := by scalar_tac
          obtain ⟨b_up, hb_ok, hb_v⟩ := ok_of_spec (Slice.index_usize_spec inv up_u hlt_v)
          rw [hb_ok, bind_ok] at hpar_eval
          have hb_byte : b_up.val = byteAt (wire p.val) up_u.val := by
            have h1 : (wire inv.val)[up_u.val]? = some (UInt8.ofBitVec b_up.bv) := by
              unfold wire; rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa [Slice.length] using hlt_v), ← hb_v]; rfl
            have h2 : byteAt (wire inv.val) up_u.val = b_up.val := by
              unfold byteAt; rw [h1]; rfl
            rw [← h2, hinv_w]; unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]
          by_cases hcond_i : ((b_up < 128#u8) || (b_up = 137#u8)) = true
          · have hinv_le_all : inv.length ≤ v6ErrorInspectLength (wire p.val) ∧ inv.length ≤ p.length := by
              have h1 := congrArg List.length hinv_w
              rw [wire_length, List.length_take, wire_length] at h1
              omega
            have hcar : carriesIcmp6ErrorOrRedirect a := by
              refine ⟨up_u.val, hou_eq.symm, Nat.lt_of_lt_of_le hlt_v hinv_le_all.1,
                by change up_u.val < (wire p.val).length; rw [wire_length]; exact Nat.lt_of_lt_of_le hlt_v hinv_le_all.2, ?_⟩
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond_i
              rw [← hb_byte]
              rcases hcond_i with hlt128 | h137
              · exact Or.inl (by scalar_tac)
              · exact Or.inr (by rw [h137]; rfl)
            rw [if_t hcond_i] at hpar_eval
            exact hnone_step s.host hpar_eval rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl (le_max_left _ _)
              hinv.owed rfl rfl hinv.limit (Or.inr (Or.inl (Or.inl hcar)))
          · have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by
              rintro ⟨off, hcu, _, _, hb_bad⟩
              rw [← hou_eq] at hcu; simp only [Option.some.injEq, Prod.mk.injEq] at hcu
              obtain ⟨_, rfl⟩ := hcu
              rw [← hb_byte] at hb_bad
              apply hcond_i
              simp only [Bool.or_eq_true, decide_eq_true_eq]
              rcases hb_bad with h1 | h2
              · exact Or.inl (by scalar_tac)
              · exact Or.inr (UScalar.eq_of_val_eq h2)
            rw [if_f hcond_i] at hpar_eval
            exact hcall_report hncar hpar_eval
        · have hge_v : inv.length ≤ up_u.val := by scalar_tac
          have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by
            rintro ⟨off, hcu, hlt_off, _, _⟩
            rw [← hou_eq] at hcu; simp only [Option.some.injEq, Prod.mk.injEq] at hcu
            obtain ⟨_, rfl⟩ := hcu; change up_u.val < v6ErrorInspectLength (wire p.val) at hlt_off; omega
          rw [if_f hlt_up] at hpar_eval
          exact hcall_report hncar hpar_eval
      · have hncar : ¬ carriesIcmp6ErrorOrRedirect a := by
          rintro ⟨off, hcu, _, _, _⟩
          rw [← hou_eq] at hcu; simp only [Option.some.injEq, Prod.mk.injEq] at hcu
          exact h58 (UScalar.eq_of_val_eq hcu.1)
        rw [if_f h58] at hpar_eval
        exact hcall_report hncar hpar_eval

/-! ## `v6.message_of`, `v6.quoted`, and `v6.icmp` -/

private theorem chainUpperAt_bounds :
    ∀ (l : Bytes) (nh pos pr at_ : Nat),
      chainUpperAt nh pos l = some (pr, at_) → pos ≤ at_ ∧ at_ ≤ pos + l.length := by
  intro l
  refine bytes_strong_rec (P := fun l => ∀ nh pos pr at_,
      chainUpperAt nh pos l = some (pr, at_) → pos ≤ at_ ∧ at_ ≤ pos + l.length) (fun l ih => ?_) l
  intro nh pos pr at_ hcu
  rw [chainUpperAt.eq_def] at hcu
  by_cases c1 : nh = nhNoNext ∨ nh = 50
  · rw [if_t c1] at hcu; cases hcu
  rw [if_f c1] at hcu
  by_cases c2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth
  · rw [if_t c2] at hcu
    by_cases hl2 : l.length < 2
    · rw [if_t hl2] at hcu; cases hcu
    rw [if_f hl2] at hcu
    by_cases hf : nh = nhFragment ∧ be16 l 2 / 8 ≠ 0
    · rw [if_t hf] at hcu; cases hcu
    rw [if_f hf] at hcu
    by_cases ha : nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0)
    · rw [if_t ha] at hcu; cases hcu
    rw [if_f ha] at hcu
    by_cases hfit : extSize nh (byteAt l 1) ≤ l.length
    · rw [dif_t hfit] at hcu
      have hpos : 0 < extSize nh (byteAt l 1) := by unfold extSize; split_ifs <;> omega
      obtain ⟨h1, h2⟩ := ih (l.drop (extSize nh (byteAt l 1))) (by simp [List.length_drop]; omega)
        (byteAt l 0) (pos + extSize nh (byteAt l 1)) pr at_ hcu
      simp only [List.length_drop] at h2
      omega
    · rw [dif_f hfit] at hcu; cases hcu
  · rw [if_f c2] at hcu
    simp only [Option.some.injEq, Prod.mk.injEq] at hcu
    obtain ⟨_, rfl⟩ := hcu; omega

private theorem chainUpper_of_chainUpperAt :
    ∀ (l : Bytes) (nh pos : Nat),
      chainUpper nh l = (chainUpperAt nh pos l).map Prod.fst := by
  intro l nh pos
  unfold chainUpper
  rw [show chainUpperAt nh pos l = (chainUpperAt nh 0 l).map (fun p => (p.1, p.2 + pos)) from by
    simpa using chainUpperAt_shift nh 0 pos l]
  simp [Option.map_map, Function.comp_def]

private theorem icmp6Meaning_some_of_msg (m : Bytes) (msg : fictionet_proto_ip.icmp.Message)
    (h : icmp6Meaning m = match msg with
      | .V6DestinationUnreachable c => some (.destinationUnreachable (BitVec.ofNat 8 c.val) (m.drop 8))
      | .V6PacketTooBig mtu => some (.packetTooBig (BitVec.ofNat 32 mtu.val) (m.drop 8))
      | .V6TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) (m.drop 8))
      | .V6ParameterProblem c p => some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val) (m.drop 8))
      | .V6EchoRequest e => some (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
      | .V6EchoReply e => some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
      | .V6Unknown k c => some (if k.val < 128 then .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4)
          else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4))
      | _ => none) :
    (∀ src dst, Icmp6ChecksumVerifies src dst m → ∀ e, ¬ Icmp6HasError src dst m e) ∨
      icmp6Meaning m = none := by
  by_cases hnone : icmp6Meaning m = none
  · exact Or.inr hnone
  left
  intro src dst hck e he
  cases e with
  | truncated =>
    unfold Icmp6HasError at he
    unfold icmp6Meaning at hnone
    rw [if_t he] at hnone; exact hnone rfl
  | badChecksum => exact he.2 hck
  | undefinedCode =>
    obtain ⟨h2, ht, hc⟩ := he
    have hlt_c : icmpCode m < 256 := by
      unfold icmpCode byteAt
      cases m[1]? with | none => simp | some b => simpa using b.toNat_lt
    unfold icmp6Meaning at h hnone
    by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
    · rw [if_t htr] at hnone; exact hnone rfl
    rw [if_f htr] at h
    rcases ht with h128 | h129
    · simp only [h128, show ¬ (128 : Nat) = 1 by decide, show ¬ (128 : Nat) = 2 by decide,
        show ¬ (128 : Nat) = 3 by decide, show ¬ (128 : Nat) = 4 by decide, ↓reduceIte] at h
      cases msg with
      | V6EchoRequest e =>
        simp only [Option.some.injEq, Icmp6Message.echoRequest.injEq] at h
        have h0 := congrArg BitVec.toNat h.1
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_c] at h0
        exact hc h0
      | V6Unknown k c =>
        by_cases hk : k.val < 128 <;> simp [hk] at h
      | _ => cases h
    · simp only [h129, show ¬ (129 : Nat) = 1 by decide, show ¬ (129 : Nat) = 2 by decide,
        show ¬ (129 : Nat) = 3 by decide, show ¬ (129 : Nat) = 4 by decide,
        show ¬ (129 : Nat) = 128 by decide, ↓reduceIte] at h
      cases msg with
      | V6EchoReply e =>
        simp only [Option.some.injEq, Icmp6Message.echoReply.injEq] at h
        have h0 := congrArg BitVec.toNat h.1
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_c] at h0
        exact hc h0
      | V6Unknown k c =>
        by_cases hk : k.val < 128 <;> simp [hk] at h
      | _ => cases h

theorem v6_message_of_spec (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (hle : at_.val ≤ h.end.val) (hend : h.end.val ≤ d.length)
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (hlim : h.end.val = limit6 (wire d.val)) :
    let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
    let src := addr6 (source6 (wire d.val))
    let dst := addr6 (destination6 (wire d.val))
    ∃ om, v6.message_of h at_ d = ok om ∧
      match om with
      | none => ∃ e, Icmp6HasError src dst m e
      | some msg =>
        (∀ e, ¬ Icmp6HasError src dst m e) ∧
        Icmp6ChecksumVerifies src dst m ∧
        icmp6Meaning m = match msg with
          | .V6DestinationUnreachable c => some (.destinationUnreachable (BitVec.ofNat 8 c.val) (m.drop 8))
          | .V6PacketTooBig mtu => some (.packetTooBig (BitVec.ofNat 32 mtu.val) (m.drop 8))
          | .V6TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) (m.drop 8))
          | .V6ParameterProblem c p => some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val) (m.drop 8))
          | .V6EchoRequest e => some (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
          | .V6EchoReply e => some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
          | .V6Unknown k c => some (if k.val < 128 then .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4)
              else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4))
          | _ => none := by
  have hsrc_bv : h.source.bv = addr6 (source6 (wire d.val)) := by
    rw [source6_eq (wire d.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = addr6 (destination6 (wire d.val)) := by
    rw [destination6_eq (wire d.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  obtain ⟨msl, hmsl_ok, hmsl_v, hmsl_l⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at_, «end» := h.end } d hle hend)
  dsimp only at hmsl_v hmsl_l
  have hmsl_w : wire msl.val = slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val) := by
    rw [hmsl_v, ← hlim]; unfold wire slice List.slice
    rw [List.map_take, List.map_drop]
  obtain ⟨ck, hck_ok, hck_iff⟩ := ok_of_spec (IcmpChecksum.icmp6_checksum h.source h.destination msl)
  change ck.val = 0 ↔ Icmp6ChecksumVerifies h.source.bv h.destination.bv (wire msl.val) at hck_iff
  rw [hsrc_bv, hdst_bv, hmsl_w] at hck_iff
  by_cases hck0 : ck != 0#u16
  · have hck_nz : ck.val ≠ 0 := by simpa using hck0
    have hncv : ¬ Icmp6ChecksumVerifies (addr6 (source6 (wire d.val))) (addr6 (destination6 (wire d.val)))
        (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) := fun hv => hck_nz (hck_iff.mpr hv)
    refine ⟨none, ?_, ?_⟩
    · unfold v6.message_of
      exact step_bind hmsl_ok (step_bind hck_ok (by rw [if_t hck0]))
    · by_cases h4 : (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).length < 4
      · refine ⟨.truncated, ?_⟩
        unfold Icmp6HasError; split_ifs <;> omega
      · exact ⟨.badChecksum, by omega, hncv⟩
  · have hck_z : ck.val = 0 := by simpa using hck0
    have hcv := hck_iff.mp hck_z
    obtain ⟨rr, hrr_ok, hrr_spec⟩ := ok_of_spec (IcmpHeaderRfc.icmp6_header_decode msl)
    have hmsl_w' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) msl.val =
        slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val) := hmsl_w
    rw [hmsl_w'] at hrr_spec
    cases rr with
    | Err err =>
      refine ⟨none, ?_, ?_⟩
      · unfold v6.message_of
        exact step_bind hmsl_ok (step_bind hck_ok (by rw [if_f hck0]; exact step_bind hrr_ok rfl))
      · rcases hrr_spec with ⟨_, ht⟩ | ⟨_, hc⟩
        · exact ⟨.truncated, ht _ _⟩
        · exact ⟨.undefinedCode, hc _ _⟩
    | Ok rd =>
      obtain ⟨_, hmean⟩ := hrr_spec
      have hnot_none : icmp6Meaning (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) ≠ none := by
        intro hnn
        rw [← hmsl_w] at hnn
        have hlen_lt : msl.length < (if icmp6IsKnown (icmpType (wire msl.val)) then 8 else 4) := by
          unfold icmp6Meaning at hnn
          by_contra hge
          rw [if_f (by rw [wire_length]; exact hge)] at hnn
          split_ifs at hnn
        unfold fictionet_proto_ip.icmp.read at hrr_ok
        dsimp only at hrr_ok
        by_cases hlt2 : msl.len < 2#usize
        · rw [if_t hlt2] at hrr_ok; simp at hrr_ok
        rw [if_f hlt2] at hrr_ok
        have h2' : 2 ≤ msl.length := by scalar_tac
        obtain ⟨t0, c1⟩ := IcmpHeaderRfc.kc msl h2'
        rw [IcmpHeaderRfc.idx_lit msl 0 (IcmpHeaderRfc.small _ (by norm_num)) (by omega),
          IcmpHeaderRfc.idx_lit msl 1 (IcmpHeaderRfc.small _ (by norm_num)) (by omega)] at hrr_ok
        simp only [bind_ok] at hrr_ok
        obtain ⟨rc, hrc_ok, _⟩ := ok_of_spec (IcmpHeaderRfc.code6_spec (msl.val[0]!) (msl.val[1]!))
        rw [hrc_ok, bind_ok] at hrr_ok
        cases rc with
        | Err _ => simp at hrr_ok
        | Ok _ =>
          dsimp only at hrr_ok
          obtain ⟨L, hL_ok, hL_val⟩ := ok_of_spec (IcmpHeaderRfc.hlen6_spec (msl.val[0]!))
          rw [hL_ok, bind_ok] at hrr_ok
          have hL_ge : (if icmp6IsKnown (icmpType (wire msl.val)) then 8 else 4) = L.val := by
            have ht0 : msl.val[0]!.val = byteAt (wire msl.val) 0 := t0.symm
            rw [hL_val, ht0]; unfold IcmpHeaderRfc.hlen6 icmp6IsKnown icmpType
            by_cases h1 : byteAt (wire msl.val) 0 = 1 <;>
            by_cases h2 : byteAt (wire msl.val) 0 = 2 <;>
            by_cases h3 : byteAt (wire msl.val) 0 = 3 <;>
            by_cases h4 : byteAt (wire msl.val) 0 = 4 <;>
            by_cases h128 : byteAt (wire msl.val) 0 = 128 <;>
            by_cases h129 : byteAt (wire msl.val) 0 = 129 <;>
            simp [h1, h2, h3, h4, h128, h129]
          have hltL : msl.len < L := by
            change msl.length < L.val; omega
          rw [if_t hltL] at hrr_ok; simp at hrr_ok
      have hno_err := (icmp6Meaning_some_of_msg _ rd.message hmean).resolve_right hnot_none _ _ hcv
      refine ⟨some rd.message, ?_, hno_err, hcv, hmean⟩
      unfold v6.message_of
      exact step_bind hmsl_ok (step_bind hck_ok (by rw [if_f hck0]; exact step_bind hrr_ok rfl))

private theorem usize_le_max (u : Usize) : u.val ≤ Usize.max := by scalar_tac

theorem v6_quoted_spec (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (hv6 : v6Version (wire d.val) = 6)
    (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend : h.end.val ≤ d.length)
    (hend32 : h.end.val ≤ U32.max)
    (hadd8 : at_.val + 8 ≤ Usize.max)
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (hlim : h.end.val = limit6 (wire d.val))
    (hnofrag : hasFragmentHeader6 (wire d.val) = false) :
    let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
    let q := m.drop 8
    ∃ ou, v6.quoted h at_ false d = ok ou ∧
      match ou with
      | none =>
        invokingProtocol q = none ∧
        ¬ (40 ≤ q.length ∧ v6Version q = 6 ∧ ∃ pr up, chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr, up))
      | some u =>
        ∃ pr up, 40 ≤ q.length ∧ v6Version q = 6 ∧
          chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr, up) ∧
          invokingProtocol q = some pr ∧
          ReadUp6 u (.upward (.error pr (error6 (wire d.val) at_.val (some (destination6 (wire d.val))) q pr up))) := by
  let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
  let q := m.drop 8
  have hdlen : d.val.length = d.length := rfl
  have hm_len : m.length = h.end.val - at_.val := by
    simp only [m, slice, List.length_take, List.length_drop, wire_length, hdlen, ← hlim]; omega
  obtain ⟨at8, hat8, hat8v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 8#usize) hadd8)
  have hat8_val : at8.val = at_.val + 8 := hat8v
  by_cases hlt : h.end < at8
  · have hlt_v : h.end.val < at_.val + 8 := by scalar_tac
    have hq_len : q.length = 0 := by simp [q, hm_len]; omega
    refine ⟨none, ?_, by unfold invokingProtocol; rw [if_t (Or.inl (by change q.length < 40; omega))], fun h => by change 40 ≤ q.length ∧ _ at h; omega⟩
    unfold v6.quoted; exact step_bind hat8 (by rw [if_t hlt])
  · have hge_v : at_.val + 8 ≤ h.end.val := by scalar_tac
    obtain ⟨qsl, hqsl_ok, hqsl_v, hqsl_l⟩ :=
      ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at8, «end» := h.end } d
        (by change at8.val ≤ h.end.val; rw [hat8_val]; omega) hend)
    dsimp only at hqsl_v hqsl_l
    have hqsl_w : wire qsl.val = q := by
      rw [hqsl_v, hat8_val]
      simp only [q, m, slice, List.slice, ← hlim]
      unfold wire
      rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
      congr 1
    obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C qsl)
    have hqsl_w' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) qsl.val = q := hqsl_w
    rw [hqsl_w'] at hfix_spec
    cases ofix with
    | none =>
      have hbad : q.length < 40 ∨ v6Version q ≠ 6 := by
        rcases hfix_spec with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2.2
      refine ⟨none, ?_, by unfold invokingProtocol; rw [if_t hbad], fun ⟨h1, h2, _⟩ => by rcases hbad with hb | hb <;> [exact absurd h1 (by change ¬ 40 ≤ q.length; omega); exact hb h2]⟩
      unfold v6.quoted
      exact step_bind hat8 (by rw [if_f hlt]; exact step_bind hqsl_ok (step_bind hfix_ok rfl))
    | some orig =>
      obtain ⟨hq40, hqv6, _, hqnh, _, _, _⟩ := hfix_spec
      have h40_hdr : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
      have hqlen_eq : qsl.length = q.length := by rw [← hqsl_w, wire_length]
      obtain ⟨ou, hou_ok, hou_eq⟩ := ok_of_spec (Ipv6Upper.ipv6_upper qsl orig.next_header v6.HEADER (qsl.length + 1) (by omega))
      have hqu_eq : quotedUpper (qsl.length + 1) (wire qsl.val) orig.next_header.val v6.HEADER.val =
          chainUpperAt (v6NextHeader q) 40 (q.drop 40) := by
        rw [hqsl_w, h40_hdr, show (40#usize : Usize).val = 40 from rfl, hqnh]
        exact quotedUpper_eq_chainUpperAt q (qsl.length + 1) (v6NextHeader q) 40 (by omega) hq40
      have hqu_eq' : quotedUpper (qsl.length + 1) (List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) qsl.val)
          orig.next_header.val v6.HEADER.val =
          chainUpperAt (v6NextHeader q) 40 (q.drop 40) := hqu_eq
      rw [hqu_eq'] at hou_eq
      have hshift : chainUpperAt (v6NextHeader q) 40 (q.drop 40) =
          (chainUpperAt (v6NextHeader q) 0 (q.drop 40)).map (fun p => (p.1, p.2 + 40)) := by
        simpa using chainUpperAt_shift (v6NextHeader q) 0 40 (q.drop 40)
      cases ou with
      | none =>
        have hcu0 : chainUpperAt (v6NextHeader q) 0 (q.drop 40) = none := by
          rw [hshift] at hou_eq
          cases h0 : chainUpperAt (v6NextHeader q) 0 (q.drop 40) with
          | none => rfl
          | some _ => rw [h0] at hou_eq; simp at hou_eq
        have hinv_n : invokingProtocol q = none := by
          unfold invokingProtocol
          rw [if_f (by push Not; exact ⟨hq40, hqv6⟩), chainUpper_of_chainUpperAt (q.drop 40) (v6NextHeader q) 0, hcu0]; rfl
        refine ⟨none, ?_, hinv_n, fun ⟨_, _, pr, up, hcu'⟩ => by rw [hcu0] at hcu'; cases hcu'⟩
        unfold v6.quoted
        exact step_bind hat8 (by rw [if_f hlt]; exact step_bind hqsl_ok (step_bind hfix_ok (step_bind hou_ok rfl)))
      | some pr_up =>
        rcases pr_up with ⟨pr_u, up_u⟩
        have hcu40 : chainUpperAt (v6NextHeader q) 40 (q.drop 40) = some (pr_u.val, up_u.val) := hou_eq.symm
        obtain ⟨hup_ge40, hup_le⟩ := chainUpperAt_bounds (q.drop 40) (v6NextHeader q) 40 pr_u.val up_u.val hcu40
        simp only [List.length_drop] at hup_le
        have hup_le_q : up_u.val ≤ qsl.length := by omega
        have hcu0 : chainUpperAt (v6NextHeader q) 0 (q.drop 40) = some (pr_u.val, up_u.val - 40) := by
          rw [hshift] at hcu40
          cases h0 : chainUpperAt (v6NextHeader q) 0 (q.drop 40) with
          | none => rw [h0] at hcu40; simp at hcu40
          | some p0 =>
            rw [h0] at hcu40; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu40
            obtain ⟨h1, h2⟩ := hcu40; congr 1; exact Prod.ext h1 (by omega)
        have hinv_s : invokingProtocol q = some pr_u.val := by
          unfold invokingProtocol
          rw [if_f (by push Not; exact ⟨hq40, hqv6⟩), chainUpper_of_chainUpperAt (q.drop 40) (v6NextHeader q) 0, hcu0]; rfl
        have hnot_gt : ¬ up_u > Slice.len qsl := by
          intro hgt
          have h1 : (Slice.len qsl).val < up_u.val := hgt
          change qsl.length < up_u.val at h1; omega
        obtain ⟨odfix, hdfix_ok, hdfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C d)
        cases odfix with
        | none =>
          exfalso
          rcases hdfix_spec with ⟨h1, _⟩ | ⟨_, h2⟩
          · change (wire d.val).length < 40 at h1; rw [wire_length] at h1; change d.length < 40 at h1; omega
          · exact h2.2 hv6
        | some dfix =>
          obtain ⟨_, _, _, _, hdhl, _, _⟩ := hdfix_spec
          have hnot_gt32 : ¬ h.end > UScalar.cast .Usize core.num.U32.MAX := by
            have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
              rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
            intro hgt
            have h1 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < h.end.val := hgt
            omega
          obtain ⟨pkt, hpkt_ok, hpkt_v, hpkt_l⟩ :=
            ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := h.end } d hend)
          dsimp only at hpkt_v hpkt_l
          have hi4_le : at8.val + up_u.val ≤ h.end.val := by
            have : qsl.length = h.end.val - at8.val := hqsl_l
            omega
          obtain ⟨i4, hi4_ok, hi4_v⟩ := ok_of_spec (Usize.add_spec (x := at8) (y := up_u) (le_trans hi4_le (usize_le_max h.end)))
          have hcast_u32 : ∀ (u : Usize), u.val ≤ U32.max → (UScalar.cast .U32 u : U32).val = u.val := by
            intro u hu
            rw [UScalar.cast_val_eq]
            have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
            exact Nat.mod_eq_of_lt (by omega)
          have hi3_v : (UScalar.cast .U32 at_ : U32).val = at_.val := hcast_u32 at_ (by omega)
          have hi5_v : (UScalar.cast .U32 i4 : U32).val = i4.val := hcast_u32 i4 (by omega)
          have hi6_v : (UScalar.cast .U32 h.end : U32).val = h.end.val := hcast_u32 h.end hend32
          let u : fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)) :=
            .Upward (.Error pr_u
              { packet := pkt
                start := UScalar.cast .U32 at_
                upper := UScalar.cast .U32 i4
                «end» := UScalar.cast .U32 h.end
                protocol := pr_u
                hop_limit := dfix.hop_limit
                fragment_header := false
                specific := .Destination })
          have hq_eq : v6.quoted h at_ false d = ok (some u) := by
            unfold v6.quoted
            simp only [core.slice.index.Slice.index]
            rw [hat8, bind_ok, if_f hlt, hqsl_ok, bind_ok, hfix_ok, bind_ok]; dsimp only
            rw [hou_ok, bind_ok]
            change (if up_u > qsl.len then _ else _) = _
            rw [if_f hnot_gt, hdfix_ok, bind_ok]; dsimp only
            rw [show lift (UScalar.cast .Usize core.num.U32.MAX) = ok _ from rfl, bind_ok,
              if_f hnot_gt32, hpkt_ok, bind_ok]
            simp only [lift, bind_ok, hi4_ok]; rfl
          have hpkt_w : wire pkt.val = (wire d.val).take (limit6 (wire d.val)) := by
            rw [hpkt_v, hlim]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, wire_take]
          have h40_lim : 40 ≤ limit6 (wire d.val) := by omega
          have hb0_w' : byteAt (wire pkt.val) 0 / 16 = 6 := by
            rw [hpkt_w]; unfold byteAt
            rw [List.getElem?_take_of_lt (by omega)]
            exact hv6
          have hsrc_w' : source6 (wire pkt.val) = source6 (wire d.val) := by
            rw [hpkt_w]; unfold source6 slice
            rw [List.drop_take, List.take_take]
            congr 1; omega
          have hdst_w' : destination6 (wire pkt.val) = destination6 (wire d.val) := by
            rw [hpkt_w]; unfold destination6 slice
            rw [List.drop_take, List.take_take]
            congr 1; omega
          have hhdr_w' : slice (wire pkt.val) 0 at_.val = (wire d.val).take at_.val := by
            rw [hpkt_w]; unfold slice
            rw [List.drop_zero, List.take_take]
            congr 1; omega
          have hbytes_w' : slice (wire pkt.val) at_.val (h.end.val - at_.val) = m := by
            rw [hpkt_w]; unfold m slice
            rw [List.drop_take, List.take_take, hlim]
            congr 1; omega
          have hoh_w' : slice (wire pkt.val) (at_.val + 8) (i4.val - (at_.val + 8)) =
              q.take (40 + (up_u.val - 40)) := by
            rw [hpkt_w, hi4_v, hat8_val]
            unfold q m slice
            rw [List.drop_take, List.drop_take, List.drop_drop, List.take_take, List.take_take]
            congr 1; omega
          have hqd_w' : slice (wire pkt.val) i4.val (h.end.val - i4.val) =
              q.drop (40 + (up_u.val - 40)) := by
            rw [hpkt_w, hi4_v, hat8_val]
            unfold q m slice
            rw [List.drop_take, List.drop_take, List.drop_take, List.drop_drop, List.drop_drop,
              List.take_take, hlim]
            congr 1
            · omega
            · congr 1; omega
          refine ⟨some u, hq_eq, pr_u.val, up_u.val - 40, hq40, hqv6, hcu0, hinv_s, rfl, ?_⟩
          unfold ReadError6 error6 control6
          dsimp only [u]
          rw [hi3_v, hi5_v, hi6_v, hpkt_l, hsrc_w', hdst_w', hhdr_w', hbytes_w', hoh_w', hqd_w']
          exact ⟨h40_at, by omega, by omega, rfl, hb0_w', rfl, rfl, rfl, hdhl.symm, hnofrag,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Side conditions for an arriving IPv6 packet `p` on `s` at `now`, naming the
exact layer-vs-RFC gaps:
1. Non-atomic fragments (`NoAtomicFragment6`), `p.length + 65536 ≤ Usize.max`, and
   `h.end ≤ U32.max` (layer rejects >4 GiB jumbograms);
2. Non-jumbogram `v6ErrorInspectLength` match on `v6.parameter`;
3. On a REQUIRED Parameter Problem (RFC 8200 §4.2/§4.4, RFC 2675 §3) that is
   neither forbidden by RFC 4443 §2.4(e) nor rate-limited at 1-second granularity:
   the ms token bucket allows it, a route to source exists, and the ICMP slot
   buffer holds the error packet;
4. On an ICMPv6 packet:
   - no Packet Too Big reporting MTU `< 1280` with a valid quoted upper protocol
     (Gap 6: `v6.rs` discards PTB `< 1280` matching `Answer6`, whereas `RecvIcmp6`
     does not filter `mtu < 1280`);
   - any quoted error packet's upper protocol is in `upper6` (not 50, 51, 58);
   - on a unicast Echo Request from a valid non-zero/non-loopback source, a route
     to source exists and the reply fits in `s.host.icmp.size` (no outgoing
     fragmentation, Gap 3). -/
def Arrive6Ok {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) : Prop :=
  s.host.limit.last.val ≤ now.val ∧
  s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max ∧
  p.length + 65536 ≤ Usize.max ∧
  (∃ sl, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok sl) ∧
  NoAtomicFragment6 (wire p.val) ∧
  (40 ≤ p.length → v6Version (wire p.val) = 6 →
    40 + v6PacketPayloadLength (wire p.val) ≤ U32.max ∧
    min p.length (40 + v6PayloadLength (wire p.val)) = v6ErrorInspectLength (wire p.val)) ∧
  (∀ err : Ipv6Error,
    Addressed6 (hostOf c e4 e6) (wire p.val) →
    Ipv6HasError (protocolConfig6 (hostOf c e4 e6)) (wire p.val) err →
    ¬ err.AllowedReport (v6IsMulticast (v6Dst (wire p.val))) .silent →
    ¬ Icmp6ErrorForbidden ⟨wire p.val, link != .Unicast, false, false⟩ (Icmp6Cause.headerError err).multicastException →
    Icmp6RateLimited 10 10 ((q.errors6 ++ [now.val]).map (· / 1000)) →
    (∀ l, s.host.limit.take now ≠ ok (false, l)) ∧
    (∀ src : U128, src.val = v6Src (wire p.val) → hop6Of c.gateway6 e6 src ≠ none) ∧
    48 + min (v6ErrorInspectLength (wire p.val)) 1232 ≤ s.host.icmp.size.val) ∧
  (∀ pos : Nat, Accepted6 (hostOf c e4 e6) (wire p.val) 58 pos →
    let m := slice (wire p.val) pos (limit6 (wire p.val) - pos)
    (∀ mtu qq, icmp6Meaning m = some (.packetTooBig mtu qq) → mtu.toNat < 1280 →
      ¬ (40 ≤ qq.length ∧ v6Version qq = 6 ∧ ∃ pr up, chainUpperAt (v6NextHeader qq) 0 (qq.drop 40) = some (pr, up) ∧
          (hostOf c e4 e6).upper6 pr = true)) ∧
    (∀ x qq pr up, icmp6Meaning m = some x → errorQuote6 x = some qq →
      40 ≤ qq.length → v6Version qq = 6 →
      chainUpperAt (v6NextHeader qq) 0 (qq.drop 40) = some (pr, up) →
      (hostOf c e4 e6).upper6 pr = true) ∧
    (∀ id sq data, icmp6Meaning m = some (.echoRequest 0 id sq data) →
      Icmp6ChecksumVerifies (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val))) m →
      v6IsMulticast (v6Dst (wire p.val)) = false →
      v6Src (wire p.val) ≠ 0 → v6Src (wire p.val) ≠ 1 →
      (∀ src : U128, src.val = v6Src (wire p.val) → hop6Of c.gateway6 e6 src ≠ none) ∧
      48 + data.length ≤ s.host.icmp.size.val))

private theorem v6_icmp_dispatch {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (om : Option fictionet_proto_ip.icmp.Message)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Upper 58#u8 at_)
    (hom : v6.message_of h at_ p = ok om) :
    v6.icmp mem host now false p =
      match om with
      | none => ok (.Done, host)
      | some (.V6DestinationUnreachable _) | some (.V6TimeExceeded _) | some (.V6ParameterProblem _ _) =>
        do let o1 ← v6.quoted h at_ false p
           match o1 with | none => ok (.Done, host) | some e => ok (.Up e, host)
      | some (.V6PacketTooBig mtu) =>
        do let i ← lift (UScalar.cast .Usize mtu)
           if i < v6.MTU_MIN then ok (.Done, host)
           else do let o1 ← v6.quoted h at_ false p
                   match o1 with | none => ok (.Done, host) | some e => ok (.Up e, host)
      | some (.V6EchoRequest req) =>
        do let b ← v6.multicast h.destination
           if b then ok (.Done, host)
           else do let host1 ← v6.echo mem host h at_ req p; ok (.Done, host1)
      | some (.V6EchoReply _) => ok (.Done, host)
      | some (.V6Unknown k _) =>
        if k < 128#u8 then
          do let o1 ← v6.quoted h at_ false p
             match o1 with | none => ok (.Done, host) | some e => ok (.Up e, host)
        else ok (.Done, host)
      | some _ => ok (.Done, host) := by
  rcases h with ⟨end_, tail, field_, src_, dst_⟩
  dsimp only at htail
  subst htail
  unfold v6.icmp
  conv_lhs => rw [hdec, bind_ok]; dsimp only; rw [hom, bind_ok]
  cases om with
  | none => rfl
  | some msg =>
    cases msg with
    | V6DestinationUnreachable _ | V6TimeExceeded _ | V6ParameterProblem _ _ =>
      simp only [v6.error_kind, bind_ok, ↓reduceIte]; rfl
    | V6PacketTooBig mtu =>
      simp only [v6.error_kind, bind_ok, ↓reduceIte]; rfl
    | V6EchoRequest _ => rfl
    | V6EchoReply _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | V6Unknown k c =>
      unfold v6.error_kind; dsimp only
      by_cases hk : k < 128#u8 <;> simp only [hk, decide_true, decide_false, bind_ok, ↓reduceIte, Bool.false_eq_true]; rfl
    | _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]

private theorem icmp6Message_eq_of_meaning (m : Bytes) (x : Icmp6Message)
    (hx : icmp6Meaning m = some x) : icmp6Message m = x := by
  unfold icmp6Meaning at hx
  by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
  · rw [if_t htr] at hx; cases hx
  rw [if_f htr] at hx
  unfold icmpType icmpCode at hx
  unfold icmp6Message
  by_cases h1 : byteAt m 0 = 1; · rw [if_t h1] at hx; simp only [Option.some.injEq] at hx; rw [h1]; exact hx
  rw [if_f h1] at hx
  by_cases h2 : byteAt m 0 = 2; · rw [if_t h2] at hx; simp only [Option.some.injEq] at hx; rw [h2]; exact hx
  rw [if_f h2] at hx
  by_cases h3 : byteAt m 0 = 3; · rw [if_t h3] at hx; simp only [Option.some.injEq] at hx; rw [h3]; exact hx
  rw [if_f h3] at hx
  by_cases h4 : byteAt m 0 = 4; · rw [if_t h4] at hx; simp only [Option.some.injEq] at hx; rw [h4]; exact hx
  rw [if_f h4] at hx
  by_cases h128 : byteAt m 0 = 128
  · rw [if_t h128] at hx; simp only [Option.some.injEq] at hx; rw [h128]; exact hx
  rw [if_f h128] at hx
  by_cases h129 : byteAt m 0 = 129
  · rw [if_t h129] at hx; simp only [Option.some.injEq] at hx; rw [h129]; exact hx
  rw [if_f h129] at hx
  dsimp only
  split
  · exact absurd (by assumption) h1
  · exact absurd (by assumption) h2
  · exact absurd (by assumption) h3
  · exact absurd (by assumption) h4
  · exact absurd (by assumption) h128
  · exact absurd (by assumption) h129
  · by_cases hlt : byteAt m 0 < 128
    · rw [if_t hlt] at hx; simp only [Option.some.injEq] at hx; rw [if_t hlt]; exact hx
    · rw [if_f hlt] at hx; simp only [Option.some.injEq] at hx; rw [if_f hlt]; exact hx

private theorem icmp6Meaning_ne_none_of_no_error (src dst : BitVec 128) (m : Bytes)
    (hno : ∀ e, ¬ Icmp6HasError src dst m e) : icmp6Meaning m ≠ none := by
  intro hn
  have htr : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) := hno .truncated
  unfold icmp6Meaning at hn
  rw [if_f htr] at hn
  by_cases h1 : icmpType m = 1; · rw [if_t h1] at hn; cases hn
  rw [if_f h1] at hn
  by_cases h2 : icmpType m = 2; · rw [if_t h2] at hn; cases hn
  rw [if_f h2] at hn
  by_cases h3 : icmpType m = 3; · rw [if_t h3] at hn; cases hn
  rw [if_f h3] at hn
  by_cases h4 : icmpType m = 4; · rw [if_t h4] at hn; cases hn
  rw [if_f h4] at hn
  by_cases h128 : icmpType m = 128; · rw [if_t h128] at hn; cases hn
  rw [if_f h128] at hn
  by_cases h129 : icmpType m = 129; · rw [if_t h129] at hn; cases hn
  rw [if_f h129] at hn
  by_cases hlt : icmpType m < 128
  · rw [if_t hlt] at hn; cases hn
  · rw [if_f hlt] at hn; cases hn

theorem v6_icmp_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (hinv : IpInv mem c e4 e6 s q) (hok : Arrive6Ok mem c e4 e6 s q now link p)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Upper 58#u8 at_)
    (haddr : Addressed6 (hostOf c e4 e6) (wire p.val))
    (hacc : Accepted6 (hostOf c e4 e6) (wire p.val) 58 at_.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val))
    (hnofrag : hasFragmentHeader6 (wire p.val) = false) :
    ∃ a h',
      v6.icmp mem s.host now false p = ok (a, h') ∧
      ((∃ out act owe q',
          Whole.Step (hostOf c e4 e6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) out act owe) q' ∧
          (match a with
           | .Done => out = .none
           | .Up u => ReadUp6 u (.upward out)
           | .Held | .Refused _ => False) ∧
          IpInv mem c e4 e6 { s with host := h' } q' ∧
          h'.limit.last = s.host.limit.last) ∨
        (a = .Done ∧ IpInv mem c e4 e6 { s with host := h' } q ∧
          h'.limit.last = s.host.limit.last ∧ q.owed ≠ [] ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
  have hadd_cap := hok.2.1
  have hadd8 : at_.val + 8 ≤ Usize.max := by have := hok.2.2.1; omega
  obtain ⟨hptb_ok, hqpr_ok, hecho_ok⟩ := hok.2.2.2.2.2.2.2 at_.val hacc
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  let src6 := addr6 (source6 (wire p.val))
  let dst6 := addr6 (destination6 (wire p.val))
  have hsrc_bv : h.source.bv = src6 := by
    rw [show src6 = addr6 (source6 (wire p.val)) from rfl, source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire p.val)) from rfl, destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  have hacc_uniq : ∀ pos', Accepted6 (hostOf c e4 e6) (wire p.val) 58 pos' → pos' = at_.val := by
    intro pos' hp'
    have h1 := hacc.2.2
    have h2 := hp'.2.2
    rw [h1] at h2; injection h2 with _ hp; exact hp.symm
  have hrec_none_of_no_quote : (∀ q_ pr up, errorQuote6 (icmp6Message m) = some q_ →
      40 ≤ q_.length → v6Version q_ = 6 →
      chainUpperAt (v6NextHeader q_) 0 (q_.drop 40) = some (pr, up) → False) →
      RecvIcmp6 (hostOf c e4 e6) (wire p.val) .none := by
    intro hno ⟨pos', q_, pr, up, hp', _, _, heq, hq40, hqv6, hcu⟩
    have := hacc_uniq pos' hp'; subst this
    exact hno q_ pr up heq hq40 hqv6 hcu
  obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ p h40 hle hend_le hsrc hdst hlim
  have hdisp := v6_icmp_dispatch mem s.host now p h at_ om hdec htail hom_ok
  cases om with
  | none =>
    obtain ⟨err, herr⟩ := hom_spec
    have hrec_none : RecvIcmp6 (hostOf c e4 e6) (wire p.val) .none := by
      rintro ⟨pos', q_, pr, up, hp', hvi, _, heq, hq40, hqv6, hcu⟩
      have := hacc_uniq pos' hp'; subst this
      obtain ⟨hck, h8, _⟩ := hvi none
      cases err with
      | truncated =>
        unfold Icmp6HasError at herr
        change 8 ≤ (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)).length at h8
        split_ifs at herr <;> omega
      | badChecksum =>
        have hck_eq : (control6 (wire p.val) at_.val none).checksumBytes =
            pseudoHeader6 src6 dst6 m.length nhIcmpv6 ++ m := by
          unfold Control.checksumBytes control6 pseudoHeader6
          have hs_nat : natBytes 16 src6.toNat = source6 (wire p.val) := by
            rw [← hsrc_bv, UScalar.bv_toNat, hsrc, source6_eq (wire p.val) (by simpa [wire_length] using h40)]
          have hd_nat : natBytes 16 dst6.toNat = destination6 (wire p.val) := by
            rw [← hdst_bv, UScalar.bv_toNat, hdst, destination6_eq (wire p.val) (by simpa [wire_length] using h40)]
          rw [hs_nat, hd_nat]
          simp only [m, nhIcmpv6, List.append_assoc]; rfl
        unfold ValidChecksum at hck
        rw [hck_eq] at hck
        exact herr.2 hck
      | undefinedCode =>
        obtain ⟨_, ht, _⟩ := herr
        unfold icmp6Message at heq
        rcases ht with h128 | h129
        · have h0 : byteAt (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) 0 = 128 := h128
          simp [h0, errorQuote6] at heq
        · have h0 : byteAt (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) 0 = 129 := h129
          simp [h0, errorQuote6] at heq
    have hans : Answer6 (hostOf c e4 e6) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire p.val) at_.val .discard [] q.sent6Frag q.paths :=
      ⟨fun hno => absurd herr (hno err), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
        (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
      ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
    exact ⟨.Done, s.host, hdisp, Or.inl ⟨.none, .discard, [], q, hstep, rfl, hinv, rfl⟩⟩
  | some msg =>
    obtain ⟨hno_err, hck, hmean⟩ := hom_spec
    have hquoted_branch : ∀ (x : Icmp6Message),
        icmp6Meaning m = some x →
        errorQuote6 x = some (m.drop 8) →
        (∀ act, (match invokingProtocol (m.drop 8) with
            | some pr => act = .toUpperLayer pr x
            | none => act = .discard) →
          Icmp6AllowedAction (protocolConfig6 (hostOf c e4 e6)) ipChoices.recognizes6 false
            (nodeAddresses (hostOf c e4 e6)) src6 dst6 m x act false false) →
        (match x with
         | .packetTooBig mtu _ => 1280 ≤ mtu.toNat
         | _ => True) →
        v6.icmp mem s.host now false p =
          (do let o1 ← v6.quoted h at_ false p
              match o1 with | none => ok (.Done, s.host) | some e => ok (.Up e, s.host)) →
        ∃ a h', v6.icmp mem s.host now false p = ok (a, h') ∧
          ((∃ out act owe q',
              Whole.Step (hostOf c e4 e6) ipChoices q
                (.icmp6 now.val (wire p.val) (link != .Unicast) out act owe) q' ∧
              (match a with | .Done => out = .none | .Up u => ReadUp6 u (.upward out) | .Held | .Refused _ => False) ∧
              IpInv mem c e4 e6 { s with host := h' } q' ∧ h'.limit.last = s.host.limit.last) ∨
            (a = .Done ∧ IpInv mem c e4 e6 { s with host := h' } q ∧
          h'.limit.last = s.host.limit.last ∧ q.owed ≠ [] ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
      intro x hx hxq hact hptb_ge hbody_eq
      have hmsg_eq : icmp6Message m = x := icmp6Message_eq_of_meaning m x hx
      have hend32 : h.end.val ≤ U32.max := by
        rw [hlim]; exact (hok.2.2.2.2.2.1 h40 hv6).1
      obtain ⟨ou, hou_ok, hou_spec⟩ := v6_quoted_spec h at_ p h40 hv6 h40_at hle hend_le hend32 hadd8 hsrc hdst hlim hnofrag
      rw [hou_ok, bind_ok] at hbody_eq
      cases ou with
      | none =>
        obtain ⟨hinv_n, hno_cu⟩ := hou_spec
        have hrec : RecvIcmp6 (hostOf c e4 e6) (wire p.val) .none := by
          apply hrec_none_of_no_quote
          intro q_ pr up heq hq40 hqv6 hcu
          rw [hmsg_eq, hxq, Option.some.injEq] at heq; subst heq
          exact hno_cu ⟨hq40, hqv6, pr, up, hcu⟩
        have hans : Answer6 (hostOf c e4 e6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths := by
          refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          rw [hnofrag]; exact hact .discard (by rw [hinv_n])
        have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
          ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
        exact ⟨.Done, s.host, hbody_eq, Or.inl ⟨.none, .discard, [], q, hstep, rfl, hinv, rfl⟩⟩
      | some u =>
        obtain ⟨pr, up, hq40, hqv6, hcu0, hinv_s, hread⟩ := hou_spec
        have hup6 : (hostOf c e4 e6).upper6 pr = true := hqpr_ok x (m.drop 8) pr up hx hxq hq40 hqv6 hcu0
        have hvalid_icmp : ∀ spec, ValidIcmp (control6 (wire p.val) at_.val spec) := by
          intro spec
          have hm8 : 8 ≤ m.length := by
            have hq40' : 40 ≤ (m.drop 8).length := hq40
            rw [List.length_drop] at hq40'; omega
          have hkind_lt : byteAt m 0 < 128 := by
            unfold icmp6Meaning at hx
            by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
            · rw [if_t htr] at hx; cases hx
            rw [if_f htr] at hx
            by_cases ht1 : icmpType m = 1; · unfold icmpType at ht1; omega
            by_cases ht2 : icmpType m = 2; · unfold icmpType at ht2; omega
            by_cases ht3 : icmpType m = 3; · unfold icmpType at ht3; omega
            by_cases ht4 : icmpType m = 4; · unfold icmpType at ht4; omega
            by_cases ht128 : icmpType m = 128
            · rw [if_f ht1, if_f ht2, if_f ht3, if_f ht4, if_t ht128] at hx
              simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
            by_cases ht129 : icmpType m = 129
            · rw [if_f ht1, if_f ht2, if_f ht3, if_f ht4, if_f ht128, if_t ht129] at hx
              simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
            rw [if_f ht1, if_f ht2, if_f ht3, if_f ht4, if_f ht128, if_f ht129] at hx
            by_cases hlt : icmpType m < 128
            · exact hlt
            · rw [if_f hlt, Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
          refine ⟨?_, hm8, ?_⟩
          · have hck_eq : (control6 (wire p.val) at_.val spec).checksumBytes =
                pseudoHeader6 src6 dst6 m.length nhIcmpv6 ++ m := by
              unfold Control.checksumBytes control6 pseudoHeader6
              have hs_nat : natBytes 16 src6.toNat = source6 (wire p.val) := by
                rw [← hsrc_bv, UScalar.bv_toNat, hsrc, source6_eq (wire p.val) (by simpa [wire_length] using h40)]
              have hd_nat : natBytes 16 dst6.toNat = destination6 (wire p.val) := by
                rw [← hdst_bv, UScalar.bv_toNat, hdst, destination6_eq (wire p.val) (by simpa [wire_length] using h40)]
              rw [hs_nat, hd_nat]
              simp only [m, nhIcmpv6, List.append_assoc]; rfl
            unfold ValidChecksum; rw [hck_eq]; exact hck
          · simp only [control6, ↓reduceIte, hnofrag]
            exact ⟨(fun h => by cases h), Or.inl hkind_lt⟩
        have hrec : RecvIcmp6 (hostOf c e4 e6) (wire p.val)
            (.error pr (error6 (wire p.val) at_.val (some (destination6 (wire p.val))) (m.drop 8) pr up)) :=
          ⟨at_.val, hacc, hvalid_icmp, hup6, m.drop 8, up, by rw [hmsg_eq]; exact hxq, hq40, hqv6, hcu0,
            some (destination6 (wire p.val)), rfl, rfl⟩
        have hans : Answer6 (hostOf c e4 e6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag q.paths := by
          refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), ?_, ?_⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          · rw [hnofrag]; exact hact (.toUpperLayer pr x) (by rw [hinv_s])
          · cases x with
            | packetTooBig mtu qq =>
              refine ⟨rfl, rfl, ?_⟩
              unfold TooBigReceived6; simp [hostOf]
            | _ => exact ⟨rfl, rfl, rfl⟩
        have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast)
              (.error pr (error6 (wire p.val) at_.val (some (destination6 (wire p.val))) (m.drop 8) pr up))
              (.toUpperLayer pr x) []) q :=
          ⟨hrec, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
        exact ⟨.Up u, s.host, hbody_eq, Or.inl ⟨_, _, [], q, hstep, hread, hinv, rfl⟩⟩
    cases msg with
    | V6DestinationUnreachable code =>
      dsimp only at hmean hdisp
      apply hquoted_branch _ hmean rfl
      · intro act ha; unfold Icmp6AllowedAction Icmp6MessageAction; exact ⟨hmean, ha⟩
      · trivial
      · exact hdisp
    | V6TimeExceeded code =>
      dsimp only at hmean hdisp
      apply hquoted_branch _ hmean rfl
      · intro act ha; unfold Icmp6AllowedAction Icmp6MessageAction; exact ⟨hmean, ha⟩
      · trivial
      · exact hdisp
    | V6ParameterProblem code ptr =>
      dsimp only at hmean hdisp
      apply hquoted_branch _ hmean rfl
      · intro act ha; unfold Icmp6AllowedAction Icmp6MessageAction; exact ⟨hmean, ha⟩
      · trivial
      · exact hdisp
    | V6PacketTooBig mtu =>
      dsimp only at hmean hdisp
      have hmtu_u : (UScalar.cast .Usize mtu : Usize).val = mtu.val := U32.cast_Usize_val_eq mtu
      have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
      by_cases hlt1280 : UScalar.cast .Usize mtu < v6.MTU_MIN
      · have hlt_v : mtu.val < 1280 := by
          have : (UScalar.cast .Usize mtu : Usize).val < v6.MTU_MIN.val := by scalar_tac
          omega
        have hlt_bv : (BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hlt_v
        have hrec : RecvIcmp6 (hostOf c e4 e6) (wire p.val) .none := by
          rintro ⟨pos', q_, pr, up, hp', _, hup6, heq, hq40, hqv6, hcu⟩
          have := hacc_uniq pos' hp'; subst this
          have hm_eq := icmp6Message_eq_of_meaning m _ hmean
          rw [hm_eq] at heq; simp only [errorQuote6, Option.some.injEq] at heq; subst heq
          exact hptb_ok (BitVec.ofNat 32 mtu.val) (m.drop 8) hmean hlt_bv ⟨hq40, hqv6, pr, up, hcu, hup6⟩
        have hans : Answer6 (hostOf c e4 e6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths := by
          refine ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt_bv⟩, ?_, rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          unfold Icmp6AllowedAction; simp [hlt_bv, hmean]
        have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
          ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
        refine ⟨.Done, s.host, ?_, Or.inl ⟨.none, .discard, [], q, hstep, rfl, hinv, rfl⟩⟩
        rw [hdisp]; exact step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [if_t hlt1280])
      · have hge_v : 1280 ≤ mtu.val := by
          have : v6.MTU_MIN.val ≤ (UScalar.cast .Usize mtu : Usize).val := by scalar_tac
          omega
        have hge_bv : 1280 ≤ (BitVec.ofNat 32 mtu.val).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hge_v
        apply hquoted_branch _ hmean rfl
        · intro act ha
          have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by
            unfold ipv6MinMtu; simp; omega
          unfold Icmp6AllowedAction Icmp6MessageAction
          dsimp only
          rw [if_f hnot_lt]
          exact ⟨hmean, ha⟩
        · exact hge_bv
        · rw [hdisp]; exact step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [if_f hlt1280])
    | V6EchoReply e =>
      dsimp only at hmean hdisp
      have hrec : RecvIcmp6 (hostOf c e4 e6) (wire p.val) .none := by
        apply hrec_none_of_no_quote
        intro q_ pr up heq _ _ _; rw [icmp6Message_eq_of_meaning m _ hmean] at heq; simp [errorQuote6] at heq
      have hans : Answer6 (hostOf c e4 e6) ipChoices now.val q.paths q.sent6 q.sent6Frag
          (wire p.val) at_.val (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8)))
          [] q.sent6Frag q.paths := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        rw [hnofrag]; unfold Icmp6AllowedAction Icmp6MessageAction; exact ⟨hmean, rfl⟩
      have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
          (.icmp6 now.val (wire p.val) (link != .Unicast) .none
            (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))) []) q :=
        ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
      exact ⟨.Done, s.host, hdisp, Or.inl ⟨_, _, [], q, hstep, rfl, hinv, rfl⟩⟩
    | V6Unknown k code =>
      dsimp only at hmean hdisp
      by_cases hk : k < 128#u8
      · have hkv : k.val < 128 := by scalar_tac
        rw [if_t hkv] at hmean
        have hdrop8 : (m.drop 4).drop 4 = m.drop 8 := by rw [List.drop_drop]
        apply hquoted_branch _ hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8)
        · intro act ha
          unfold Icmp6AllowedAction Icmp6MessageAction
          refine ⟨hmean, ?_⟩
          simp only [ipChoices, Bool.false_eq_true, ↓reduceIte]
          change (match invokingProtocol ((m.drop 4).drop 4) with
            | some p_1 => act = .toUpperLayer p_1 _
            | none => act = .discard)
          rw [hdrop8]
          exact ha
        · trivial
        · rw [hdisp, if_t hk]
      · have hkv : ¬ k.val < 128 := by scalar_tac
        rw [if_f hkv] at hmean
        have hrec : RecvIcmp6 (hostOf c e4 e6) (wire p.val) .none := by
          apply hrec_none_of_no_quote
          intro q_ pr up heq _ _ _; rw [icmp6Message_eq_of_meaning m _ hmean] at heq; simp [errorQuote6] at heq
        have hans : Answer6 (hostOf c e4 e6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          rw [hnofrag]; unfold Icmp6AllowedAction Icmp6MessageAction; simp [hmean, ipChoices]
        have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
          ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
        refine ⟨.Done, s.host, ?_, Or.inl ⟨.none, .discard, [], q, hstep, rfl, hinv, rfl⟩⟩
        rw [hdisp, if_f hk]
    | V6EchoRequest req =>
      dsimp only at hmean hdisp
      have hrec : RecvIcmp6 (hostOf c e4 e6) (wire p.val) .none := by
        apply hrec_none_of_no_quote
        intro q_ pr up heq _ _ _; rw [icmp6Message_eq_of_meaning m _ hmean] at heq; simp [errorQuote6] at heq
      obtain ⟨bmc, hmc_ok, hmc_v⟩ := ok_of_spec (multicast_spec h.destination)
      have hdst_mc_iff : multicast6 (natBytes 16 h.destination.val) = v6IsMulticast dst6.toNat := by
        rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, multicast6_natBytes _ (u128_lt _)]
        rfl
      by_cases hmd : multicast6 (natBytes 16 h.destination.val) = true
      · have hans : Answer6 (hostOf c e4 e6) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          rw [hnofrag]; unfold Icmp6AllowedAction Icmp6MessageAction
          exact ⟨hmean, Or.inr ⟨rfl, Or.inl (by rw [← hdst_mc_iff]; exact hmd)⟩⟩
        have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
          ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
        refine ⟨.Done, s.host, ?_, Or.inl ⟨.none, .discard, [], q, hstep, rfl, hinv, rfl⟩⟩
        rw [hdisp]; exact step_bind hmc_ok (by rw [hmc_v, if_t hmd])
      · have hmd_f : multicast6 (natBytes 16 h.destination.val) = false := Bool.eq_false_iff.mpr hmd
        have hdst_nm : v6IsMulticast dst6.toNat = false := by rw [← hdst_mc_iff]; exact hmd_f
        by_cases hs01 : ((h.source = 0#u128) || (h.source = 1#u128)) = true
        · have hs_bad : src6.toNat = v6Unspecified ∨ (false = false ∧ src6.toNat = v6Loopback) := by
            rw [← hsrc_bv, show h.source.bv.toNat = h.source.val from rfl]
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hs01
            rcases hs01 with h0 | h1
            · exact Or.inl (by rw [h0]; rfl)
            · exact Or.inr ⟨rfl, by rw [h1]; rfl⟩
          have hans : Answer6 (hostOf c e4 e6) ipChoices now.val q.paths q.sent6 q.sent6Frag
              (wire p.val) at_.val .discard [] q.sent6Frag q.paths := by
            refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
              fun ⟨er, her⟩ => absurd her (hno_err er)⟩
            rw [hnofrag]; unfold Icmp6AllowedAction Icmp6MessageAction
            refine ⟨hmean, Or.inr ⟨rfl, ?_⟩⟩
            rcases hs_bad with h0 | h1
            · exact Or.inr (Or.inr (Or.inl h0))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
          have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
              (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
            ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, by cases q; simp⟩
          refine ⟨.Done, s.host, ?_, Or.inl ⟨.none, .discard, [], q, hstep, rfl, hinv, rfl⟩⟩
          rw [hdisp]
          exact step_bind hmc_ok (by rw [hmc_v, if_f hmd]; exact step_bind (by unfold v6.echo; rw [if_t hs01]) rfl)
        · have hs01_f : ((h.source = 0#u128) || (h.source = 1#u128)) = false := Bool.eq_false_iff.mpr hs01
          have hsrc_nz : h.source ≠ 0#u128 := fun e => by rw [e] at hs01_f; simp at hs01_f
          have hsrc_nl : h.source ≠ 1#u128 := fun e => by rw [e] at hs01_f; simp at hs01_f
          have hsrc_v_nz : v6Src (wire p.val) ≠ 0 := fun e => hsrc_nz (UScalar.eq_of_val_eq (hsrc.trans e))
          have hsrc_v_nl : v6Src (wire p.val) ≠ 1 := fun e => hsrc_nl (UScalar.eq_of_val_eq (hsrc.trans e))
          have hdst_v_nm : v6IsMulticast (v6Dst (wire p.val)) = false := by
            rw [← hdst]; rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl] at hdst_nm; exact hdst_nm
          obtain ⟨hhop_ne, hdata_fit⟩ := hecho_ok _ _ (m.drop 8) hmean hck hdst_v_nm hsrc_v_nz hsrc_v_nl
          have hm8 : 8 ≤ m.length := by
            have hmean' : icmp6Meaning m = some (.echoRequest 0 (BitVec.ofNat 16 req.identifier.val)
                (BitVec.ofNat 16 req.sequence.val) (m.drop 8)) := hmean
            unfold icmp6Meaning at hmean'
            by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
            · rw [if_t htr] at hmean'; cases hmean'
            have h128 : icmpType m = 128 := by
              rw [if_f htr] at hmean'
              by_cases h1 : icmpType m = 1; · rw [if_t h1] at hmean'; cases hmean'
              rw [if_f h1] at hmean'
              by_cases h2 : icmpType m = 2; · rw [if_t h2] at hmean'; cases hmean'
              rw [if_f h2] at hmean'
              by_cases h3 : icmpType m = 3; · rw [if_t h3] at hmean'; cases hmean'
              rw [if_f h3] at hmean'
              by_cases h4 : icmpType m = 4; · rw [if_t h4] at hmean'; cases hmean'
              rw [if_f h4] at hmean'
              by_cases h128 : icmpType m = 128; · exact h128
              rw [if_f h128] at hmean'
              by_cases h129 : icmpType m = 129; · rw [if_t h129] at hmean'; cases hmean'
              rw [if_f h129] at hmean'
              by_cases hlt : icmpType m < 128
              · rw [if_t hlt] at hmean'; cases hmean'
              · rw [if_f hlt] at hmean'; cases hmean'
            rw [h128] at htr; simp [icmp6IsKnown] at htr; omega
          have hm_len : m.length = h.end.val - at_.val := by
            have hpl : p.val.length = p.length := rfl
            simp only [m, slice, List.length_take, List.length_drop, wire_length, hpl, ← hlim]; omega
          obtain ⟨at8, hat8, hat8v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 8#usize) hadd8)
          have hat8_val : at8.val = at_.val + 8 := hat8v
          obtain ⟨data, hdata_ok, hdata_v, hdata_l⟩ :=
            ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at8, «end» := h.end } p (by change at8.val ≤ h.end.val; omega) hend_le)
          dsimp only at hdata_v hdata_l
          have hdata_w : wire data.val = m.drop 8 := by
            have hlim' : h.end.val = limit6 (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) := hlim
            rw [hdata_v, hat8_val]
            simp only [m, wire, slice, List.slice, ← hlim]
            rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
            congr 1; omega
          have hdata_len : data.length = (m.drop 8).length := by rw [← hdata_w, wire_length]
          have h48_fit : 48 + data.length ≤ Usize.max := by
            have hsz_u : s.host.icmp.size.val ≤ Usize.max := by scalar_tac
            omega
          obtain ⟨h', owe, hsend_ok, h1, h2, h3, h4, h5, h6, h7, h8, h9, howes', hcnt', hsz', hpost⟩ :=
            v6_send_spec mem c e4 e6 s.host q hinv.memLaws hinv.cfgEq hinv.cfgOk hinv.addr6 hinv.defaults.2.2
              hinv.owed hinv.icmpSize hadd_cap h.source h.destination (.V6EchoReply req)
              (.echoReply 0 req.identifier.bv req.sequence.bv (wire data.val)) data h48_fit rfl
          have hicmp_eq : v6.icmp mem s.host now false p = ok (.Done, h') := by
            rw [hdisp]
            refine step_bind hmc_ok (by
              rw [hmc_v, if_f hmd]
              refine step_bind (by
                unfold v6.echo
                rw [if_f hs01]
                exact step_bind hat8 (step_bind hdata_ok (step_bind (show lift _ = ok _ from rfl)
                  (step_bind (show lift _ = ok _ from rfl) hsend_ok)))) rfl)
          cases owe with
          | none =>
            rcases hpost with hnh_n | hfull | htoo_sm
            · exfalso; exact hhop_ne h.source hsrc hnh_n
            · have hqne : q.owed ≠ [] := by
                intro hnil
                have hlen_eq : q.owed.length = s.host.icmp.len.val := hinv.owed.2.2.2.2.2.1
                have hc_pos : 0 < s.host.icmp.count.val := hinv.owed.1
                rw [hnil] at hlen_eq; simp at hlen_eq; omega
              have hinv' : IpInv mem c e4 e6 { s with host := h' } q :=
                { memLaws := hinv.memLaws, cfgEq := h1.trans hinv.cfgEq, cfgOk := hinv.cfgOk,
                  pmax := h9.trans hinv.pmax,
                  defaults := ⟨hinv.defaults.1, by rw [h7.2.1]; exact hinv.defaults.2.1, by rw [h7.2.2]; exact hinv.defaults.2.2⟩,
                  addr4 := by rw [h2, h3]; exact hinv.addr4,
                  addr6 := by rw [h4, h5]; exact hinv.addr6,
                  last4 := by rw [h6.1]; exact hinv.last4,
                  last6 := by rw [h6.2]; exact hinv.last6,
                  noReasm := hinv.noReasm, owed := by simpa using howes',
                  icmpSize := by rw [hsz']; exact hinv.icmpSize,
                  owedOk := hinv.owedOk, limit := by rw [h8]; exact hinv.limit,
                  paths := hinv.paths, sent4Unique := hinv.sent4Unique, noIpsec := hinv.noIpsec }
              exact ⟨.Done, h', hicmp_eq, Or.inr ⟨rfl, hinv', by rw [h8], hqne, hfull⟩⟩
            · exfalso; omega
          | some f =>
            obtain ⟨_, hflen1280, hftos, hfsrc_f, hfdst_f, hftc_f, howed_f,
              pk, henc_all, _, _, _, hpsrc, hpdst, _, hptail, hi_enc⟩ := hpost
            have hsrc_nm : v6IsMulticast src6.toNat = false := by
              have hns := haddr.2.2.1
              rw [source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc,
                multicast6_natBytes _ (u128_lt _)] at hns
              rw [← hsrc_bv]; exact hns
            have hown_dst : (nodeAddresses (hostOf c e4 e6)).ownUnicast h.destination.bv := by
              have hd := haddr.2.1
              rw [destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, hmd_f] at hd
              simp only [Bool.false_and, Bool.or_false] at hd
              show (hostOf c e4 e6).own6 (natBytes 16 h.destination.bv.toNat) = true
              exact hd
            have hdst_nl : h.destination.val ≠ 1 := by
              obtain ⟨hdnl, _, _⟩ := addressed6_dst_props c e4 e6 hinv.cfgOk (wire p.val) (by simpa [wire_length] using h40) haddr
              rw [hdst]; exact hdnl
            have hmay : Ipv6NodeMaySend (nodeAddresses (hostOf c e4 e6)) true pk.header := by
              unfold Ipv6NodeMaySend; dsimp only; rw [hpsrc, hpdst]
              refine ⟨Or.inl hown_dst, hdst_v_nm |> fun h0 => by rw [← hdst] at h0; exact h0,
                (by intro e; exact hsrc_nz (UScalar.eq_of_val_eq e)),
                (by rintro ⟨hm, _⟩; rw [hsrc_bv] at hm; rw [hsrc_nm] at hm; cases hm),
                fun _ => ⟨hdst_nl, fun e => hsrc_nl (UScalar.eq_of_val_eq e)⟩⟩
            have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u =>
              BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
            have hreply_for : Icmp6EchoReplyFor (protocolConfig6 (hostOf c e4 e6))
                (nodeAddresses (hostOf c e4 e6)) src6 dst6 m f.bytes false := by
              refine ⟨by rw [← hsrc_bv]; exact fun e => hsrc_nz (UScalar.eq_of_val_eq e),
                hsrc_nm, fun _ => by rw [← hsrc_bv]; exact fun e => hsrc_nl (UScalar.eq_of_val_eq e),
                0, req.identifier.bv, req.sequence.bv, m.drop 8,
                by simpa [hbv16] using hmean, ?_, ?_, ?_, ?_⟩
              · refine ⟨pk, 40, henc_all _, hmay, hptail, ?_⟩
                have hs_eq : BitVec.ofNat 128 (v6Src f.bytes) = h.destination.bv :=
                  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hfsrc_f, Nat.mod_eq_of_lt (u128_lt _)]; rfl)
                rw [hs_eq, ← hsrc_bv, ← hdata_w]; exact hi_enc
              · apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ofNat, hfdst_f, ← hsrc_bv, show h.source.bv.toNat = h.source.val from rfl,
                  Nat.mod_eq_of_lt (u128_lt _)]
              · rintro (hmc | hany)
                · rw [hdst_nm] at hmc; cases hmc
                · simp [nodeAddresses, hostOf] at hany
              · intro _
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ofNat, hfsrc_f, ← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl,
                  Nat.mod_eq_of_lt (u128_lt _)]
            have hcar : Carries6Reply (hostOf c e4 e6)
                (min (hostOf c e4 e6).mtu6 (q.paths.sendLimit (hostOf c e4 e6) (Whole.key6 f.bytes)))
                f.bytes [f] none := by
              left
              refine ⟨rfl, f, rfl, rfl, ?_, by rw [hftos, hftc_f]⟩
              rw [sendLimit_hostOf c e4 e6 q.paths hinv.cfgOk]
              simp only [hostOf, hinv.cfgOk.1]; omega
            have hans : Answer6 (hostOf c e4 e6) ipChoices now.val q.paths q.sent6 q.sent6Frag
                (wire p.val) at_.val (.reply f.bytes) [f] q.sent6Frag q.paths := by
              refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_,
                ⟨none, hcar, by simp, (fun h => by cases h), rfl⟩⟩,
                fun ⟨er, her⟩ => absurd her (hno_err er)⟩
              rw [hnofrag]; unfold Icmp6AllowedAction Icmp6MessageAction
              exact ⟨hmean, Or.inl ⟨f.bytes, rfl, hreply_for⟩⟩
            let q' : Whole.State := { q with owed := q.owed ++ [f] }
            have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
                (.icmp6 now.val (wire p.val) (link != .Unicast) .none (.reply f.bytes) [f]) q' :=
              ⟨rfl, at_.val, q.paths, q.sent6Frag, hacc, hans, rfl⟩
            have hinv' : IpInv mem c e4 e6 { s with host := h' } q' :=
              { memLaws := hinv.memLaws, cfgEq := h1.trans hinv.cfgEq, cfgOk := hinv.cfgOk,
                pmax := h9.trans hinv.pmax,
                defaults := ⟨hinv.defaults.1, by rw [h7.2.1]; exact hinv.defaults.2.1, by rw [h7.2.2]; exact hinv.defaults.2.2⟩,
                addr4 := by rw [h2, h3]; exact hinv.addr4,
                addr6 := by rw [h4, h5]; exact hinv.addr6,
                last4 := by rw [h6.1]; exact hinv.last4,
                last6 := by rw [h6.2]; exact hinv.last6,
                noReasm := hinv.noReasm, owed := by simpa using howes',
                icmpSize := by rw [hsz']; exact hinv.icmpSize,
                owedOk := fun g hg => by
                  simp only [q', List.mem_append, List.mem_singleton] at hg
                  rcases hg with hg | rfl
                  · exact hinv.owedOk g hg
                  · exact howed_f,
                limit := by rw [h8]; exact hinv.limit,
                paths := hinv.paths, sent4Unique := hinv.sent4Unique, noIpsec := hinv.noIpsec }
            exact ⟨.Done, h', hicmp_eq, Or.inl ⟨.none, .reply f.bytes, [f], q', hstep, rfl, hinv', by rw [h8]⟩⟩
    | _ =>
      dsimp only at hmean
      exact absurd hmean (icmp6Meaning_ne_none_of_no_error src6 dst6 m hno_err)

/-! ## `v6.gather` no-op when `reasm.count = 0` -/

theorem v6_gather_noop {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (hz : ip.reasm.count = 0#usize)
    (hsl : ∃ sl, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref ip.reasm.slots = ok sl)
    (hend : h.end.val ≤ p.length) (hat8 : at_f.val + 8 ≤ h.end.val)
    (hsz_max : p.length + 65536 ≤ Usize.max) :
    v6.gather mem ip now cast p h at_f = ok (.Done, ip) := by
  obtain ⟨sl, hsl_ok⟩ := hsl
  obtain ⟨of, hof_ok, hof_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fragment_read p at_f)
  cases of with
  | none =>
    unfold v6.gather; exact step_bind hof_ok rfl
  | some f =>
    have hfo_lt : f.offset.val < 8192 := by
      obtain ⟨_, _, hof_eq, _, _⟩ := hof_spec
      have hlt65 : be16 ((List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) p.val).drop at_f.val) 2 < 65536 := by
        unfold be16; exact IpLayerWire.beNat_lt _ _ 2
      rw [hof_eq]
      exact Nat.div_lt_of_lt_mul hlt65
    have hfo_u : (UScalar.cast .Usize f.offset : Usize).val = f.offset.val := U16.cast_Usize_val_eq f.offset
    obtain ⟨st, hst_ok, hst_v⟩ := ok_of_spec (Usize.mul_spec (x := UScalar.cast .Usize f.offset) (y := 8#usize) (by
      change (UScalar.cast .Usize f.offset : Usize).val * 8 ≤ Usize.max; rw [hfo_u]; omega))
    obtain ⟨at8, hat8_ok, hat8_v⟩ := ok_of_spec (Usize.add_spec (x := at_f) (y := 8#usize) (by
      change at_f.val + 8 ≤ Usize.max; omega))
    have hat8_val : at8.val = at_f.val + 8 := hat8_v
    obtain ⟨data, hdata_ok, _, hdata_l⟩ :=
      ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at8, «end» := h.end } p
        (by change at8.val ≤ h.end.val; omega) hend)
    dsimp only at hdata_l
    have hdl_le : (Slice.len data).val ≤ p.length := by
      have : data.length = h.end.val - at8.val := hdata_l
      change data.length ≤ p.length; omega
    obtain ⟨end_, hend_ok, _⟩ := ok_of_spec (Usize.add_spec (x := st) (y := Slice.len data) (by
      have hst_val : st.val = f.offset.val * 8 := by rw [hst_v, hfo_u]; rfl
      omega))
    unfold v6.gather
    refine step_bind hof_ok (step_bind (show lift (UScalar.cast .Usize f.offset) = ok _ from rfl)
      (step_bind hst_ok (step_bind hat8_ok (step_bind hdata_ok (step_bind hend_ok ?_)))))
    by_cases hskip : ((at_f > reasm.HEAD) || (end_ > ip.reasm.data_max)) = true
    · rw [if_t hskip]
    · rw [if_f hskip]
      have hfind : reasm.Reassembly.find mem ip.reasm
          { version := .V6, source := h.source, destination := h.destination, protocol := 0#u8, id := f.identification } =
          ok 0#usize := by
        unfold reasm.Reassembly.find
        refine step_bind hsl_ok ?_
        rw [reasm.Reassembly.find_loop, hz]
        rw [if_f (by scalar_tac)]
      have hopen : reasm.Reassembly.open mem ip.reasm
          { version := .V6, source := h.source, destination := h.destination, protocol := 0#u8, id := f.identification }
          (core.num.U64.saturating_add now v6.REASSEMBLY_MS) = ok (0#usize, ip.reasm) := by
        unfold reasm.Reassembly.open
        by_cases hdm : ip.reasm.data_max = 0#usize
        · rw [if_t hdm, hz]
        · rw [if_f hdm]
          have hff : reasm.Reassembly.first_free mem ip.reasm = ok 0#usize := by
            unfold reasm.Reassembly.first_free
            refine step_bind hsl_ok ?_
            rw [reasm.Reassembly.first_free_loop, hz]
            rw [if_f (by scalar_tac)]
          exact step_bind hff (by rw [hz, if_t rfl])
      have hsf : v4.slot_for mem ip.reasm
          { version := .V6, source := h.source, destination := h.destination, protocol := 0#u8, id := f.identification }
          now v6.REASSEMBLY_MS = ok (0#usize, ip.reasm) := by
        unfold v4.slot_for
        exact step_bind hfind (by rw [hz, if_f (by scalar_tac)]; exact step_bind (show lift _ = ok _ from rfl) hopen)
      exact step_bind hsf (by change (if 0#usize = ip.reasm.count then _ else _) = _; rw [hz]; simp)

/-! ## Pointer and fragment-offset bounds from `walkOptions` / `walkChain` -/

private theorem walkOptions_jumbo_pos (hbh : Bool) (hs base : Nat) :
    ∀ (l : Bytes) (pos p : Nat), hs ≤ pos →
      (walkOptions Ipv6Walk.C hbh hs base pos l).stop = some (.jumboMalformed p) →
      p ≤ max 4 (pos + l.length) := by
  intro l
  refine bytes_strong_rec (P := fun l => ∀ pos p, hs ≤ pos →
      (walkOptions Ipv6Walk.C hbh hs base pos l).stop = some (.jumboMalformed p) →
      p ≤ max 4 (pos + l.length)) (fun l ih => ?_) l
  intro pos p hsp hstop
  cases l with
  | nil => rw [walkOptions.eq_def] at hstop; simp at hstop
  | cons b0 rest =>
    rw [walkOptions.eq_def] at hstop; dsimp only at hstop
    by_cases h0 : b0.toNat = 0
    · rw [if_t h0] at hstop
      have := ih rest (by simp) (pos + 1) p (by omega) hstop
      simp only [List.length_cons] at *; omega
    rw [if_f h0] at hstop
    cases rest with
    | nil => simp at hstop
    | cons b1 tail =>
      dsimp only at hstop
      by_cases hlt : b1.toNat > tail.length
      · rw [if_t hlt] at hstop; simp at hstop
      rw [if_f hlt] at hstop
      have hdrop_lt : (tail.drop b1.toNat).length < (b0 :: b1 :: tail).length := by simp [List.length_drop]; omega
      have hdrop_len : (pos + 2 + b1.toNat) + (tail.drop b1.toNat).length = pos + (b0 :: b1 :: tail).length := by
        simp [List.length_drop]; omega
      by_cases h1 : b0.toNat = 1
      · rw [if_t h1] at hstop
        have := ih _ hdrop_lt (pos + 2 + b1.toNat) p (by omega) hstop; omega
      rw [if_f h1] at hstop
      by_cases h5 : b0.toNat = 5 ∧ hbh = true
      · rw [if_t h5] at hstop
        by_cases hl2 : b1.toNat ≠ 2
        · rw [if_t hl2] at hstop; simp at hstop
        · rw [if_f hl2] at hstop
          have := ih _ hdrop_lt (pos + 2 + b1.toNat) p (by omega) hstop; omega
      rw [if_f h5] at hstop
      by_cases h194 : b0.toNat = 194
      · rw [if_t h194] at hstop
        by_cases hnhbh : ¬ hbh = true
        · rw [if_t hnhbh] at hstop; simp at hstop
        rw [if_f hnhbh] at hstop
        by_cases hl4 : b1.toNat ≠ 4
        · rw [if_t hl4] at hstop; simp at hstop
        rw [if_f hl4] at hstop
        by_cases hb0 : base ≠ 0
        · rw [if_t hb0] at hstop; simp only [Option.some.injEq, Ipv6Error.jumboMalformed.injEq] at hstop; subst hstop; omega
        rw [if_f hb0] at hstop
        by_cases hle65 : be32 (tail.take b1.toNat) 0 ≤ 65535
        · rw [if_t hle65] at hstop; simp only [Option.some.injEq, Ipv6Error.jumboMalformed.injEq] at hstop; subst hstop; omega
        rw [if_f hle65] at hstop
        have := ih _ hdrop_lt (pos + 2 + b1.toNat) p (by omega) hstop; omega
      rw [if_f h194] at hstop
      by_cases hro : Ipv6Walk.C.recognizesOption b0.toNat = true ∨ optionAction b0.toNat = 0
      · rw [if_t hro] at hstop
        have := ih _ hdrop_lt (pos + 2 + b1.toNat) p (by omega) hstop; omega
      · rw [if_f hro] at hstop; simp at hstop

private theorem walkOptions_stop_ne3 (hbh : Bool) (hs base : Nat) :
    ∀ (l : Bytes) (pos' : Nat) (e : Ipv6Error),
      (walkOptions Ipv6Walk.C hbh hs base pos' l).stop = some e →
      (∀ p, e ≠ .hopByHopMisplaced p) ∧ (∀ p, e ≠ .routingUnrecognized p) ∧ (∀ p, e ≠ .fragmentTooLong p) := by
  intro l
  refine bytes_strong_rec (P := fun l => ∀ pos' e,
      (walkOptions Ipv6Walk.C hbh hs base pos' l).stop = some e →
      (∀ p, e ≠ .hopByHopMisplaced p) ∧ (∀ p, e ≠ .routingUnrecognized p) ∧ (∀ p, e ≠ .fragmentTooLong p))
    (fun l ih => ?_) l
  intro pos' e hs'
  cases l with
  | nil => rw [walkOptions.eq_def] at hs'; simp at hs'
  | cons b0 r0 =>
    rw [walkOptions.eq_def] at hs'; dsimp only at hs'
    by_cases h0 : b0.toNat = 0; · rw [if_t h0] at hs'; exact ih r0 (by simp) _ _ hs'
    rw [if_f h0] at hs'
    cases r0 with
    | nil => simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
    | cons b1 t0 =>
      dsimp only at hs'
      by_cases hl : b1.toNat > t0.length
      · rw [if_t hl] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
      rw [if_f hl] at hs'
      have hlt' : (t0.drop b1.toNat).length < (b0 :: b1 :: t0).length := by simp [List.length_drop]; omega
      by_cases h1 : b0.toNat = 1; · rw [if_t h1] at hs'; exact ih _ hlt' _ _ hs'
      rw [if_f h1] at hs'
      by_cases h5 : b0.toNat = 5 ∧ hbh = true
      · rw [if_t h5] at hs'
        by_cases hl2 : b1.toNat ≠ 2
        · rw [if_t hl2] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        · rw [if_f hl2] at hs'; exact ih _ hlt' _ _ hs'
      rw [if_f h5] at hs'
      by_cases h194 : b0.toNat = 194
      · rw [if_t h194] at hs'
        by_cases hnhbh : ¬ hbh = true
        · rw [if_t hnhbh] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rw [if_f hnhbh] at hs'
        by_cases hl4 : b1.toNat ≠ 4
        · rw [if_t hl4] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rw [if_f hl4] at hs'
        by_cases hb0 : base ≠ 0
        · rw [if_t hb0] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rw [if_f hb0] at hs'
        by_cases hle65 : be32 (t0.take b1.toNat) 0 ≤ 65535
        · rw [if_t hle65] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rw [if_f hle65] at hs'
        exact ih _ hlt' _ _ hs'
      rw [if_f h194] at hs'
      by_cases hro : Ipv6Walk.C.recognizesOption b0.toNat = true ∨ optionAction b0.toNat = 0
      · rw [if_t hro] at hs'; exact ih _ hlt' _ _ hs'
      · rw [if_f hro] at hs'; simp at hs'; subst hs'; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

private theorem walkChain_pos_bounds (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos : Nat) (fromHdr : Bool), nhPos ≤ pos →
      let cw := walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl
      (∀ a, cw.result = .ok (.fragmentData a) → a ≤ pos + l.length) ∧
      (∀ es e, cw.result = .error es → e ∈ es →
        match e with
        | .hopByHopMisplaced p | .routingUnrecognized p | .fragmentTooLong p | .jumboMalformed p =>
          p ≤ max 4 (pos + l.length)
        | _ => True) := by
  intro l
  refine bytes_strong_rec (P := fun l => ∀ nh nhPos pos fromHdr, nhPos ≤ pos →
      let cw := walkChain Ipv6Walk.C pl nh nhPos fromHdr pos l basePl
      (∀ a, cw.result = .ok (.fragmentData a) → a ≤ pos + l.length) ∧
      (∀ es e, cw.result = .error es → e ∈ es →
        match e with
        | .hopByHopMisplaced p | .routingUnrecognized p | .fragmentTooLong p | .jumboMalformed p =>
          p ≤ max 4 (pos + l.length)
        | _ => True)) (fun l ih => ?_) l
  intro nh nhPos pos fromHdr hnh_le
  dsimp only
  rw [walkChain.eq_def]
  by_cases c1 : nh = nhNoNext
  · rw [if_t c1]; refine ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  rw [if_f c1]
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr = true
  · rw [if_t c2]
    refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
    simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm
    omega
  rw [if_f c2]
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [if_t c3]
    by_cases hl2 : l.length < 2
    · rw [if_t hl2]; refine ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
    rw [if_f hl2]
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [dif_t hfit]; dsimp only
      obtain ⟨hf_n, he_n⟩ := ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega)
        (byteAt l 0) pos (pos + (8 + 8 * byteAt l 1)) false (by omega)
      have hlen_n : (pos + (8 + 8 * byteAt l 1)) + (l.drop (8 + 8 * byteAt l 1)).length = pos + l.length := by
        simp [List.length_drop]; omega
      by_cases h43 : nh = nhRouting
      · rw [if_t h43]
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [if_t hsl]
          refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
          simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm; omega
        · rw [if_f hsl]
          exact ⟨fun a h => by have := hf_n a h; omega, fun es e h hm => by
            have := he_n es e h hm; rw [hlen_n] at this; exact this⟩
      · rw [if_f h43]
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos basePl (pos + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some err =>
          refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
          simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm
          cases e with
          | jumboMalformed p =>
            have hjb := walkOptions_jumbo_pos (decide (nh = nhHopByHop)) pos basePl
              (slice l 2 (8 + 8 * byteAt l 1 - 2)) (pos + 2) p (by omega) hws
            have hcl : (slice l 2 (8 + 8 * byteAt l 1 - 2)).length = 8 + 8 * byteAt l 1 - 2 := by
              unfold slice; simp [List.length_take, List.length_drop]; omega
            omega
          | hopByHopMisplaced _ | routingUnrecognized _ | fragmentTooLong _ =>
            exfalso
            obtain ⟨h1, h2, h3⟩ := walkOptions_stop_ne3 (decide (nh = nhHopByHop)) pos basePl _ (pos + 2) _ hws
            first | exact h1 _ rfl | exact h2 _ rfl | exact h3 _ rfl
          | _ => trivial
        | none =>
          exact ⟨fun a h => by have := hf_n a h; omega, fun es e h hm => by
            have := he_n es e h hm; rw [hlen_n] at this; exact this⟩
    · rw [dif_f hfit]; refine ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
  rw [if_f c3]
  by_cases c4 : nh = nhFragment
  · rw [if_t c4]
    by_cases hpl : pl > 65535
    · rw [if_t hpl]
      refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
      simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm; omega
    rw [if_f hpl]
    by_cases hl8 : l.length < 8
    · rw [dif_t hl8]; refine ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
    rw [dif_f hl8]
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
    · rw [if_t h00]
      refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
      simp only [Except.error.injEq] at h; subst h; simp only [List.mem_singleton] at hm; subst hm; omega
    rw [if_f h00]
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [if_t hatom]
      obtain ⟨hf_n, he_n⟩ := ih (l.drop 8) (by simp [List.length_drop]; omega)
        (byteAt l 0) pos (pos + 8) false (by omega)
      have hlen_n : (pos + 8) + (l.drop 8).length = pos + l.length := by simp [List.length_drop]; omega
      exact ⟨fun a h => by have := hf_n a h; omega, fun es e h hm => by
        have := he_n es e h hm; rw [hlen_n] at this; exact this⟩
    · rw [if_f hatom]
      dsimp only
      set errs := (if be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
        (if (pos - 40) + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535
         then [Ipv6Error.fragmentTooLong (pos + 2)] else [])
      by_cases herrs : errs = []
      · simp only [herrs, ↓reduceIte]
        refine ⟨fun a h => ?_, fun _ _ h => (by cases h)⟩
        simp only [Except.ok.injEq, Ipv6Tail.fragmentData.injEq] at h; omega
      · simp only [herrs, ↓reduceIte]
        refine ⟨fun _ h => (by cases h), fun es e h hm => ?_⟩
        simp only [Except.error.injEq] at h; rw [← h] at hm
        simp only [errs, List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hm
        rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · trivial
        · omega
  rw [if_f c4]
  by_cases c5 : nh = nhAuth
  · rw [if_t c5]; split_ifs
    · exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · exact ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
  rw [if_f c5]
  by_cases c6 : nh = 50
  · rw [if_t c6]; split_ifs
    · exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
    · exact ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩
  rw [if_f c6]
  split_ifs
  · exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
  · exact ⟨fun _ h => (by cases h), fun es e h hm => by simp only [Except.error.injEq] at h; subst h; simp at hm; subst hm; trivial⟩

private theorem walkOptions_soft_only (hbh : Bool) (hs base : Nat) :
    ∀ (l : Bytes) (pos0 : Nat) (e : Ipv6Error),
      e ∈ (walkOptions Ipv6Walk.C hbh hs base pos0 l).soft →
        (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x) := by
  intro l
  refine bytes_strong_rec (P := fun l => ∀ pos0 e, e ∈ (walkOptions Ipv6Walk.C hbh hs base pos0 l).soft →
      (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x)) (fun l ih => ?_) l
  intro pos0 e he
  cases l with
  | nil => rw [walkOptions.eq_def] at he; simp at he
  | cons b0 rest =>
    rw [walkOptions.eq_def] at he; dsimp only at he
    by_cases h0 : b0.toNat = 0
    · rw [if_t h0] at he; exact ih rest (by simp) _ _ he
    rw [if_f h0] at he
    cases rest with
    | nil => simp at he
    | cons b1 tail =>
      dsimp only at he
      by_cases hl : b1.toNat > tail.length
      · rw [if_t hl] at he; simp at he
      rw [if_f hl] at he
      have hlt : (tail.drop b1.toNat).length < (b0 :: b1 :: tail).length := by simp [List.length_drop]; omega
      by_cases h1 : b0.toNat = 1
      · rw [if_t h1] at he
        simp only [List.mem_append, List.mem_map] at he
        rcases he with ⟨_, _, rfl⟩ | hrest
        · exact Or.inl ⟨_, rfl⟩
        · exact ih _ hlt _ _ hrest
      rw [if_f h1] at he
      by_cases h5 : b0.toNat = 5 ∧ hbh = true
      · rw [if_t h5] at he
        by_cases hl2 : b1.toNat ≠ 2
        · rw [if_t hl2] at he; simp at he
        · rw [if_f hl2] at he
          simp only [List.mem_append] at he
          rcases he with hf | hrest
          · split_ifs at hf <;> simp at hf; exact Or.inr ⟨_, hf⟩
          · exact ih _ hlt _ _ hrest
      rw [if_f h5] at he
      by_cases h194 : b0.toNat = 194
      · rw [if_t h194] at he
        by_cases hnhbh : ¬ hbh = true; · rw [if_t hnhbh] at he; simp at he
        rw [if_f hnhbh] at he
        by_cases hl4 : b1.toNat ≠ 4; · rw [if_t hl4] at he; simp at he
        rw [if_f hl4] at he
        by_cases hb0 : base ≠ 0; · rw [if_t hb0] at he; simp at he
        rw [if_f hb0] at he
        by_cases hle65 : be32 (tail.take b1.toNat) 0 ≤ 65535; · rw [if_t hle65] at he; simp at he
        rw [if_f hle65] at he
        simp only [List.mem_append] at he
        rcases he with hf | hrest
        · split_ifs at hf <;> simp at hf; exact Or.inr ⟨_, hf⟩
        · exact ih _ hlt _ _ hrest
      rw [if_f h194] at he
      by_cases hro : Ipv6Walk.C.recognizesOption b0.toNat = true ∨ optionAction b0.toNat = 0
      · rw [if_t hro] at he; exact ih _ hlt _ _ he
      · rw [if_f hro] at he; simp at he

private theorem walkChain_soft_only (pl basePl : Nat) :
    ∀ (l : Bytes) (nh nhPos pos0 : Nat) (fromHdr : Bool) (e : Ipv6Error),
      e ∈ (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos0 l basePl).soft →
        (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x) ∨ e = .firstFragmentIncomplete := by
  intro l
  refine bytes_strong_rec (P := fun l => ∀ nh nhPos pos0 fromHdr e,
      e ∈ (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos0 l basePl).soft →
        (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x) ∨ e = .firstFragmentIncomplete) (fun l ih => ?_) l
  intro nh nhPos pos0 fromHdr e he
  rw [walkChain.eq_def] at he
  by_cases c1 : nh = nhNoNext; · rw [if_t c1] at he; simp at he
  rw [if_f c1] at he
  by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr = true; · rw [if_t c2] at he; simp at he
  rw [if_f c2] at he
  by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
  · rw [if_t c3] at he
    by_cases hl2 : l.length < 2; · rw [if_t hl2] at he; simp at he
    rw [if_f hl2] at he
    by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
    · rw [dif_t hfit] at he; dsimp only at he
      by_cases h43 : nh = nhRouting
      · rw [if_t h43] at he
        by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
        · rw [if_t hsl] at he; simp at he
        · rw [if_f hsl] at he
          exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ he
      · rw [if_f h43] at he
        cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos0 basePl (pos0 + 2)
            (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
        | some _ =>
          rw [hws] at he
          rcases walkOptions_soft_only _ _ _ _ _ _ he with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        | none =>
          rw [hws] at he; simp only [List.mem_append] at he
          rcases he with h1 | h2
          · rcases walkOptions_soft_only _ _ _ _ _ _ h1 with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ h2
    · rw [dif_f hfit] at he; simp at he
  rw [if_f c3] at he
  by_cases c4 : nh = nhFragment
  · rw [if_t c4] at he
    by_cases hpl : pl > 65535; · rw [if_t hpl] at he; simp at he
    rw [if_f hpl] at he
    by_cases hl8 : l.length < 8; · rw [dif_t hl8] at he; simp at he
    rw [dif_f hl8] at he
    by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop; · rw [if_t h00] at he; simp at he
    rw [if_f h00] at he
    by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
    · rw [if_t hatom] at he
      exact ih (l.drop 8) (by simp [List.length_drop]; omega) _ _ _ _ _ he
    · rw [if_f hatom] at he; dsimp only at he
      set errs := (if be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
        (if (pos0 - 40) + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535
         then [Ipv6Error.fragmentTooLong (pos0 + 2)] else [])
      by_cases herrs : errs = [] <;> simp only [herrs, ↓reduceIte] at he <;>
        (split_ifs at he <;> simp at he; exact Or.inr (Or.inr he))
  rw [if_f c4] at he
  by_cases c5 : nh = nhAuth; · rw [if_t c5] at he; split_ifs at he <;> simp at he
  rw [if_f c5] at he
  by_cases c6 : nh = 50; · rw [if_t c6] at he; split_ifs at he <;> simp at he
  rw [if_f c6] at he
  split_ifs at he <;> simp at he

private theorem ipv6HasError_pos_le32 (pkt : Bytes) (e : Ipv6Error)
    (hlim32 : 40 + v6PacketPayloadLength pkt ≤ U32.max)
    (he : Ipv6HasError Ipv6Walk.C pkt e) :
    match e with
    | .hopByHopMisplaced p | .routingUnrecognized p | .fragmentTooLong p | .jumboMalformed p => p ≤ U32.max
    | _ => True := by
  have h2100 : (2100 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
  have hb41 : byteAt pkt 41 < 256 := by
    unfold byteAt; cases pkt[41]? with | none => simp | some b => simpa using b.toNat_lt
  cases e with
  | hopByHopMisplaced pos | routingUnrecognized pos | fragmentTooLong pos | jumboMalformed pos =>
    obtain ⟨_, _, hrest⟩ := he
    rcases hrest with hearly | ⟨_, hwalk_e⟩
    · unfold v6EarlyHbhError at hearly
      split_ifs at hearly with hc
      have hcl : (slice pkt 42 (6 + 8 * byteAt pkt 41)).length ≤ 6 + 8 * byteAt pkt 41 := by
        unfold slice; simp [List.length_take]
      first
      | (have hjb := walkOptions_jumbo_pos true 40 0 _ 42 pos (by omega) hearly; omega)
      | (exfalso; obtain ⟨h1, h2, h3⟩ := walkOptions_stop_ne3 true 40 0 _ 42 _ hearly
         first | exact h1 pos rfl | exact h2 pos rfl | exact h3 pos rfl)
    · unfold ipv6Walk at hwalk_e
      by_cases hmj : v6PayloadLength pkt = 0 ∧ v6NextHeader pkt = nhHopByHop ∧ v6ValidJumboField pkt = none
      · rw [if_t hmj] at hwalk_e
        by_cases h48 : pkt.length ≥ 48 + 8 * byteAt pkt 41
        · rw [if_t h48] at hwalk_e; dsimp only at hwalk_e
          cases hws : (walkOptions Ipv6Walk.C true 40 0 42 (slice pkt 42 (6 + 8 * byteAt pkt 41))).stop with
          | some err =>
            rw [hws] at hwalk_e
            rcases hwalk_e with hs | ⟨es, heq, hm⟩
            · rcases walkOptions_soft_only _ _ _ _ _ _ hs with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            · simp only [Except.error.injEq] at heq; subst heq; simp only [List.mem_singleton] at hm; subst hm
              have hcl : (slice pkt 42 (6 + 8 * byteAt pkt 41)).length ≤ 6 + 8 * byteAt pkt 41 := by
                unfold slice; simp [List.length_take]
              first
              | (have hjb := walkOptions_jumbo_pos true 40 0 _ 42 pos (by omega) hws; omega)
              | (exfalso; obtain ⟨h1, h2, h3⟩ := walkOptions_stop_ne3 true 40 0 _ 42 _ hws
                 first | exact h1 pos rfl | exact h2 pos rfl | exact h3 pos rfl)
          | none =>
            rw [hws] at hwalk_e
            rcases hwalk_e with hs | ⟨es, heq, hm⟩
            · rcases walkOptions_soft_only _ _ _ _ _ _ hs with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            · simp only [Except.error.injEq] at heq; subst heq; simp at hm; try (subst hm; omega)
        · rw [if_f h48] at hwalk_e
          rcases hwalk_e with hs | ⟨es, heq, hm⟩
          · simp at hs
          · simp only [Except.error.injEq] at heq; subst heq; simp at hm; try (subst hm; omega)
      · rw [if_f hmj] at hwalk_e
        rcases hwalk_e with hs | ⟨es, heq, hm⟩
        · rcases walkChain_soft_only _ _ _ _ _ _ _ _ hs with ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h
        · have hb := (walkChain_pos_bounds (v6PacketPayloadLength pkt) (v6PayloadLength pkt)
            (v6Payload pkt) (v6NextHeader pkt) 6 40 true (by omega)).2 es _ heq hm
          have hpl_l : (v6Payload pkt).length ≤ v6PacketPayloadLength pkt := by
            unfold v6Payload slice; simp [List.length_take]
          dsimp only at hb; omega
  | _ => trivial

/-! ## `v6.arrive` and `v6.refused` -/

theorem v6_arrive_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (hinv : IpInv mem c e4 e6 s q) (hok : Arrive6Ok mem c e4 e6 s q now link p) :
    ∃ a s',
      v6.arrive mem s now link p = ok (a, s') ∧
      ((∃ ev q',
          Whole.Step (hostOf c e4 e6) ipChoices q ev q' ∧
          (match ev with
           | .recv6 w g out =>
             w = wire p.val ∧ g = (link != .Unicast) ∧
             (match a with | .Done => out = .none | .Up u => ReadUp6 u (.upward out) | .Held | .Refused _ => False)
           | .reject6 t w g _ _ =>
             t = now.val ∧ w = wire p.val ∧ g = (link != .Unicast) ∧ a = .Done
           | .icmp6 t w g out _ _ =>
             t = now.val ∧ w = wire p.val ∧ g = (link != .Unicast) ∧
             (match a with | .Done => out = .none | .Up u => ReadUp6 u (.upward out) | .Held | .Refused _ => False)
           | _ => False) ∧
          IpInv mem c e4 e6 s' q' ∧
          s'.host.limit.last.val ≤ max s.host.limit.last.val now.val ∧
          q'.sent4 = q.sent4) ∨
        (a = .Done ∧ IpInv mem c e4 e6 s' q ∧
          s'.host.limit.last.val ≤ max s.host.limit.last.val now.val ∧
          q.owed ≠ [] ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
  have hquiet_recv : (¬ ∃ pr pos, Accepted6 (hostOf c e4 e6) (wire p.val) pr pos ∧ pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧
        (hostOf c e4 e6).upper6 pr = true) →
      (¬ ∃ pos, Accepted6 (hostOf c e4 e6) (wire p.val) 58 pos) →
      v6.arrive mem s now link p = ok (.Done, s) →
      ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
        ((∃ ev q', Whole.Step (hostOf c e4 e6) ipChoices q ev q' ∧
            (match ev with
             | .recv6 w g out => w = wire p.val ∧ g = (link != .Unicast) ∧
               (match a with | .Done => out = .none | .Up u => ReadUp6 u (.upward out) | .Held | .Refused _ => False)
             | .reject6 t w g _ _ => t = now.val ∧ w = wire p.val ∧ g = (link != .Unicast) ∧ a = .Done
             | .icmp6 t w g out _ _ => t = now.val ∧ w = wire p.val ∧ g = (link != .Unicast) ∧
               (match a with | .Done => out = .none | .Up u => ReadUp6 u (.upward out) | .Held | .Refused _ => False)
             | _ => False) ∧
            IpInv mem c e4 e6 s' q' ∧ s'.host.limit.last.val ≤ max s.host.limit.last.val now.val ∧
            q'.sent4 = q.sent4) ∨
          (a = .Done ∧ IpInv mem c e4 e6 s' q ∧ s'.host.limit.last.val ≤ max s.host.limit.last.val now.val ∧
            q.owed ≠ [] ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
    intro hnr hn58 harr
    exact ⟨.Done, s, harr, Or.inl ⟨.recv6 (wire p.val) (link != .Unicast) .none, q,
      ⟨hnr, hn58, rfl⟩, ⟨rfl, rfl, rfl⟩, hinv, le_max_left _ _, rfl⟩⟩
  obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  cases dec with
  | Err refusal =>
    dsimp only at hdec_spec
    have herr_host : Ipv6HasError (protocolConfig6 (hostOf c e4 e6)) (wire p.val) (Ipv6Walk.spec6 refusal) :=
      (ipv6HasError_hostOf c e4 e6 (wire p.val) (Ipv6Walk.spec6 refusal)).mpr (by
        cases refusal <;> exact hdec_spec)
    have hnot_acc : ∀ pr pos, Accepted6 (hostOf c e4 e6) (wire p.val) pr pos → pr = 50 ∨ pr = 51 := by
      intro pr pos ⟨hwf, _, hwalk⟩
      have h40w : 40 ≤ (wire p.val).length := hwf.1
      have hfitw : limit6 (wire p.val) ≤ (wire p.val).length := hwf.2.2
      have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
          v6ValidJumboField (wire p.val) = none) := by
        intro ⟨hpl0, hnh0, hvjn⟩
        have hvn : validJumbo6 (wire p.val) = none := by unfold validJumbo6; rw [hvjn]; rfl
        unfold walkFrom at hwalk; rw [walk.eq_def] at hwalk
        have hb6 : byteAt (wire p.val) 6 = 0 := hnh0
        simp only [hb6, show ¬ (0 : Nat) = 59 by decide, show ¬ (0 : Nat) = 44 by decide,
          show (0 : Nat) = 0 ∨ (0 : Nat) = 60 ∨ (0 : Nat) = 43 from Or.inl rfl, ↓reduceIte,
          Bool.false_eq_true, and_false, beq_self_eq_true, show (40 : Nat) + 1 = 41 from rfl,
          show (40 : Nat) + 2 = 42 from rfl] at hwalk
        have hmj_t' : (true && true && (v6PayloadLength (wire p.val) == 0) && (validJumbo6 (wire p.val)).isNone) = true := by
          simp [hpl0, hvn]
        simp only [hmj_t', ↓reduceIte] at hwalk
        by_cases hlt : (wire p.val).length < 40 + (8 + 8 * byteAt (wire p.val) 41)
        · rw [if_t hlt] at hwalk; cases hwalk
        · rw [if_f hlt] at hwalk
          cases ho : options (hostOf c e4 e6) (wire p.val) (multicast6 (destination6 (wire p.val))) true
              (8 + 8 * byteAt (wire p.val) 41 - 2) 42 (40 + (8 + 8 * byteAt (wire p.val) 41)) <;>
            (rw [ho] at hwalk; cases hwalk)
      have hds := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
      rw [hdec_ok, WP.spec_ok] at hds
      change Ipv6HasError Ipv6Walk.C (wire p.val) (Ipv6Walk.spec6 refusal) at hds
      have hwo_soft := walkOptions_soft_only
      have hwc_soft_upper : ∀ (l : Bytes) (pl nh nhPos pos0 basePl : Nat) (fromHdr : Bool) (pr' a' : Nat) (e : Ipv6Error),
          (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos0 l basePl).result = .ok (.upper pr' a') →
          e ∈ (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos0 l basePl).soft →
            (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x) := by
        intro l
        refine bytes_strong_rec (P := fun l => ∀ pl nh nhPos pos0 basePl fromHdr pr' a' e,
            (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos0 l basePl).result = .ok (.upper pr' a') →
            e ∈ (walkChain Ipv6Walk.C pl nh nhPos fromHdr pos0 l basePl).soft →
              (∃ x, e = .padNonzero x) ∨ (∃ x, e = .optionFormat x)) (fun l ih => ?_) l
        intro pl nh nhPos pos0 basePl fromHdr pr' a' e hok_u he
        rw [walkChain.eq_def] at he hok_u
        by_cases c1 : nh = nhNoNext; · rw [if_t c1] at hok_u; cases hok_u
        rw [if_f c1] at he hok_u
        by_cases c2 : nh = nhHopByHop ∧ ¬ fromHdr = true; · rw [if_t c2] at hok_u; cases hok_u
        rw [if_f c2] at he hok_u
        by_cases c3 : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
        · rw [if_t c3] at he hok_u
          by_cases hl2 : l.length < 2; · rw [if_t hl2] at hok_u; cases hok_u
          rw [if_f hl2] at he hok_u
          by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
          · rw [dif_t hfit] at he hok_u; dsimp only at he hok_u
            by_cases h43 : nh = nhRouting
            · rw [if_t h43] at he hok_u
              by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
              · rw [if_t hsl] at hok_u; cases hok_u
              · rw [if_f hsl] at he hok_u
                exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ _ _ _ _ hok_u he
            · rw [if_f h43] at he hok_u
              cases hws : (walkOptions Ipv6Walk.C (decide (nh = nhHopByHop)) pos0 basePl (pos0 + 2)
                  (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
              | some _ => rw [hws] at hok_u; cases hok_u
              | none =>
                rw [hws] at he hok_u; simp only [List.mem_append] at he
                rcases he with h1 | h2
                · exact hwo_soft _ _ _ _ _ _ h1
                · exact ih (l.drop (8 + 8 * byteAt l 1)) (by simp [List.length_drop]; omega) _ _ _ _ _ _ _ _ _ hok_u h2
          · rw [dif_f hfit] at hok_u; cases hok_u
        rw [if_f c3] at he hok_u
        by_cases c4 : nh = nhFragment
        · rw [if_t c4] at he hok_u
          by_cases hpl : pl > 65535; · rw [if_t hpl] at hok_u; cases hok_u
          rw [if_f hpl] at he hok_u
          by_cases hl8 : l.length < 8; · rw [dif_t hl8] at hok_u; cases hok_u
          rw [dif_f hl8] at he hok_u
          by_cases h00 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop; · rw [if_t h00] at hok_u; cases hok_u
          rw [if_f h00] at he hok_u
          by_cases hatom : be16 l 2 / 8 = 0 ∧ ¬ be16 l 2 % 2 = 1
          · rw [if_t hatom] at he hok_u
            exact ih (l.drop 8) (by simp [List.length_drop]; omega) _ _ _ _ _ _ _ _ _ hok_u he
          · rw [if_f hatom] at hok_u; dsimp only at hok_u
            set errs := (if be16 l 2 % 2 = 1 ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
              (if (pos0 - 40) + 8 * (be16 l 2 / 8) + (l.length - 8) > 65535
               then [Ipv6Error.fragmentTooLong (pos0 + 2)] else [])
            by_cases herrs : errs = [] <;> simp only [herrs, ↓reduceIte] at hok_u <;> cases hok_u
        rw [if_f c4] at he hok_u
        by_cases c5 : nh = nhAuth; · rw [if_t c5] at he; split_ifs at he <;> simp at he
        rw [if_f c5] at he hok_u
        by_cases c6 : nh = 50; · rw [if_t c6] at he; split_ifs at he <;> simp at he
        rw [if_f c6] at he hok_u
        split_ifs at he <;> simp at he
      have hwt := walkChain_to_walkFrom c e4 e6 (wire p.val) h40w hfitw hno_mj hok.2.2.2.2.1
      cases hres : (ipv6Walk Ipv6Walk.C (wire p.val)).result with
      | error es =>
        exact hwt.2.2.2.2 es hres pr pos hwalk
      | ok t =>
        cases t with
        | ipsec pr' a' =>
          obtain ⟨h5051, hwf_eq⟩ := hwt.2.1 pr' a' hres
          rw [hwf_eq] at hwalk; injection hwalk with hp _
          rcases h5051 with rfl | rfl <;> [exact Or.inl hp.symm; exact Or.inr hp.symm]
        | noNext a' =>
          have hwf_eq := hwt.2.2.1 a' hres; rw [hwf_eq] at hwalk; cases hwalk
        | fragmentData a' =>
          obtain ⟨_, _, hwf_eq⟩ := hwt.2.2.2.1 a' hres; rw [hwf_eq] at hwalk; cases hwalk
        | upper pr' a' =>
          exfalso
          cases hcr : refusal with
          | Truncated =>
            rw [hcr] at hds; unfold Ipv6Walk.spec6 Ipv6HasError at hds
            rcases hds with h1 | h2
            · omega
            · exact absurd hfitw (by unfold limit6 payloadLength6 at hfitw; omega)
          | BadVersion =>
            rw [hcr] at hds; unfold Ipv6Walk.spec6 Ipv6HasError at hds
            exact absurd hwf.2.1 hds.2
          | _ =>
            rw [hcr] at hds
            obtain ⟨_, _, hrest⟩ := hds
            rcases hrest with hearly | ⟨_, hwalk_e⟩
            · unfold v6EarlyHbhError at hearly
              split_ifs at hearly with hc
              have hwf_eq := hwt.1 pr' a' hres
              unfold walkFrom at hwalk
              rw [walk.eq_def] at hwalk
              have hnh0 : byteAt (wire p.val) 6 = 0 := hc.2.1
              have hge_ext : ¬ limit6 (wire p.val) < 40 + (8 + 8 * byteAt (wire p.val) 41) := by
                by_contra hlt_l
                have hpl0 : v6PayloadLength (wire p.val) = 0 := hc.1
                have hvj : v6ValidJumboField (wire p.val) ≠ none := fun e => hno_mj ⟨hpl0, hc.2.1, e⟩
                cases hvje : v6ValidJumboField (wire p.val) with
                | none => exact hvj hvje
                | some j =>
                  have hlim_gt : 40 + 65535 < limit6 (wire p.val) := by
                    unfold limit6 payloadLength6 v6PacketPayloadLength
                    rw [hpl0, hvje]; simp only [↓reduceIte]
                    unfold v6ValidJumboField at hvje
                    cases h1 : v6JumboField (wire p.val) with
                    | none => rw [h1] at hvje; simp at hvje
                    | some j0 =>
                      rw [h1] at hvje; simp only [Option.filter, Option.bind_some] at hvje
                      split at hvje
                      · rename_i hgt65; have h65 : 65535 < j0.2 := of_decide_eq_true hgt65
                        simp only [Option.some.injEq] at hvje; subst hvje
                        simp only [Option.map_some, Option.getD_some]; omega
                      · simp at hvje
                  have hb41_lt : byteAt (wire p.val) 41 < 256 := by
                    unfold byteAt; cases (wire p.val)[41]? with | none => simp | some b => simpa using b.toNat_lt
                  omega
              have hmj_f : (true && true && (v6PayloadLength (wire p.val) == 0) &&
                  (validJumbo6 (wire p.val)).isNone) = false := by
                simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, Option.isNone_iff_eq_none]
                by_cases hjn : validJumbo6 (wire p.val) = none
                · exact absurd ⟨hc.1, hc.2.1, Option.map_eq_none_iff.mp hjn⟩ hno_mj
                · exact Or.inr (by cases h : validJumbo6 (wire p.val) with | none => exact absurd h hjn | some _ => rfl)
              simp only [hnh0, show ¬ (0 : Nat) = 59 by decide, show ¬ (0 : Nat) = 44 by decide,
                Bool.false_eq_true, and_false, beq_self_eq_true,
                show (0 : Nat) = 0 ∨ (0 : Nat) = 60 ∨ (0 : Nat) = 43 from Or.inl rfl, ↓reduceIte,
                show (40 : Nat) + 1 = 41 from rfl, show (40 : Nat) + 2 = 42 from rfl,
                hmj_f, hge_ext, show ¬ (0 : Nat) = 43 by decide] at hwalk
              have hopt_iff := walkOptions_ok_iff_options_ok c e4 e6 (wire p.val) (multicast6 (destination6 (wire p.val)))
                true 40 0 hc.1.symm (8 + 8 * byteAt (wire p.val) 41 - 2) 42 (40 + (8 + 8 * byteAt (wire p.val) 41))
                (by omega) (by omega) (by omega)
              have hseg_eq : Ipv6Walk.seg (wire p.val) 42 (40 + (8 + 8 * byteAt (wire p.val) 41)) =
                  slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41) := by
                rw [Ipv6Walk.slice_seg]; congr 1; omega
              rw [hseg_eq] at hopt_iff
              have hnok : options (hostOf c e4 e6) (wire p.val) (multicast6 (destination6 (wire p.val))) true
                  (8 + 8 * byteAt (wire p.val) 41 - 2) 42 (40 + (8 + 8 * byteAt (wire p.val) 41)) ≠ .ok := by
                intro hok_o; rw [hopt_iff.mpr hok_o] at hearly; cases hearly
              cases ho : options (hostOf c e4 e6) (wire p.val) (multicast6 (destination6 (wire p.val))) true
                  (8 + 8 * byteAt (wire p.val) 41 - 2) 42 (40 + (8 + 8 * byteAt (wire p.val) 41)) with
              | ok => exact absurd ho hnok
              | discard => rw [ho] at hwalk; cases hwalk
              | problem _ _ => rw [ho] at hwalk; cases hwalk
              | malformed _ => rw [ho] at hwalk; cases hwalk
            · rcases hwalk_e with hsm | ⟨es, heq, _⟩
              · unfold ipv6Walk at hsm hres; rw [if_f hno_mj] at hsm hres
                rcases hwc_soft_upper _ _ _ _ _ _ _ pr' a' _ hres hsm with ⟨_, he⟩ | ⟨_, he⟩ <;> cases he
              · rw [hres] at heq; cases heq
    have hnot_recv : ¬ ∃ pr pos, Accepted6 (hostOf c e4 e6) (wire p.val) pr pos ∧ pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧
        (hostOf c e4 e6).upper6 pr = true := by
      rintro ⟨pr, pos, hacc, _, h50, h51, _⟩
      rcases hnot_acc pr pos hacc with rfl | rfl <;> contradiction
    have hnot_58 : ¬ ∃ pos, Accepted6 (hostOf c e4 e6) (wire p.val) 58 pos := by
      rintro ⟨pos, hacc⟩
      rcases hnot_acc 58 pos hacc with h | h <;> omega
    -- Evaluate `v6.ends (.Err refusal) p` = `ipv6.fixed p`:
    obtain ⟨ofix, hfix_ok, hfix_spec⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
    have hends_eq : v6.ends (.Err refusal) p = ok (ofix.map fun f => (f.source, f.destination)) := by
      unfold v6.ends; exact step_bind hfix_ok (by cases ofix <;> rfl)
    cases ofix with
    | none =>
      apply hquiet_recv hnot_recv hnot_58
      unfold v6.arrive; exact step_bind hdec_ok (step_bind hends_eq rfl)
    | some fixed =>
      obtain ⟨h40w, hv6, _, _, _, hfsrc, hfdst⟩ := hfix_spec
      have h40p : 40 ≤ p.length := by simpa [wire_length] using h40w
      obtain ⟨bsok, hsrc_ok_eq, hsrc_ok_iff⟩ := ok_of_spec (source_ok_spec fixed.source)
      by_cases hsok : bsok = true
      · obtain ⟨b_us, hus_ok, hus_val⟩ := ok_of_spec (for_us6_spec mem c e4 e6 s q hinv fixed.destination)
        by_cases hus : b_us = true
        · have haddr : Addressed6 (hostOf c e4 e6) (wire p.val) := by
            have h40w' : 40 ≤ (wire p.val).length := h40w
            have hfsrc' : fixed.source.val = v6Src (wire p.val) := hfsrc
            have hfdst' : fixed.destination.val = v6Dst (wire p.val) := hfdst
            rw [addressed6_iff c e4 e6 hinv.cfgOk (wire p.val) h40w']
            rw [source6_eq _ h40w', destination6_eq _ h40w', ← hfsrc', ← hfdst']
            exact ⟨hsrc_ok_iff.mp hsok, by rw [← hus_val, hus]⟩
          -- Dispatch on `v6.problem_of refusal`:
          have hprob_branch : ∀ (prob : v6.Problem) (hpo : v6.problem_of refusal = ok (some prob)),
              prob.code.val ≤ 3 →
              (Ipv6Walk.spec6 refusal).report = .parameterProblem prob.code.val prob.pointer.val →
              (prob.group = true ↔ ∃ pos, Ipv6Walk.spec6 refusal = .optionUnrecognized pos 2) →
              ∃ a s', v6.arrive mem s now link p = ok (a, s') ∧
                ((∃ ev q', Whole.Step (hostOf c e4 e6) ipChoices q ev q' ∧
                    (match ev with
                     | .recv6 w g out => w = wire p.val ∧ g = (link != .Unicast) ∧
                       (match a with | .Done => out = .none | .Up u => ReadUp6 u (.upward out) | .Held | .Refused _ => False)
                     | .reject6 t w g _ _ => t = now.val ∧ w = wire p.val ∧ g = (link != .Unicast) ∧ a = .Done
                     | .icmp6 t w g out _ _ => t = now.val ∧ w = wire p.val ∧ g = (link != .Unicast) ∧
                       (match a with | .Done => out = .none | .Up u => ReadUp6 u (.upward out) | .Held | .Refused _ => False)
                     | _ => False) ∧
                    IpInv mem c e4 e6 s' q' ∧ s'.host.limit.last.val ≤ max s.host.limit.last.val now.val ∧
                    q'.sent4 = q.sent4) ∨
                  (a = .Done ∧ IpInv mem c e4 e6 s' q ∧ s'.host.limit.last.val ≤ max s.host.limit.last.val now.val ∧
                    q.owed ≠ [] ∧ s.host.icmp.len.val = s.host.icmp.count.val)) := by
            intro prob hpo hcle hreq_r hgrp
            have hinsp := (hok.2.2.2.2.2.1 h40p hv6).2
            obtain ⟨h', hpar_ok, hpar_res⟩ :=
              v6_parameter_spec mem c e4 e6 s q now link p prob (Ipv6Walk.spec6 refusal) hinv
                hok.2.1 hok.1 h40p hv6 haddr herr_host hcle hreq_r hgrp hinsp
                (hok.2.2.2.2.2.2.1 (Ipv6Walk.spec6 refusal) haddr herr_host)
            have harr_eq : v6.arrive mem s now link p = ok (.Done, { s with host := h' }) := by
              unfold v6.arrive
              refine step_bind hdec_ok (step_bind hends_eq (by
                dsimp only
                exact step_bind hsrc_ok_eq (by
                  rw [if_t hsok]
                  exact step_bind hus_ok (by
                    rw [if_t hus]
                    exact step_bind hpo (step_bind hpar_ok rfl)))))
            rcases hpar_res with ⟨owe, q', hstep, hinv', hlast⟩ | ⟨hinv', hlast, hqne, hfull⟩
            · exact ⟨.Done, { s with host := h' }, harr_eq,
                Or.inl ⟨_, q', hstep, ⟨rfl, rfl, rfl, rfl⟩, hinv', hlast, by cases hstep; subst_vars; rfl⟩⟩
            · exact ⟨.Done, { s with host := h' }, harr_eq, Or.inr ⟨rfl, hinv', hlast, hqne, hfull⟩⟩
          have hcast32 : ∀ (u : Usize), u.val ≤ U32.max → (UScalar.cast .U32 u : U32).val = u.val := by
            intro u hu
            rw [UScalar.cast_val_eq]
            have hlt : u.val < 2 ^ UScalarTy.U32.numBits := by
              have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
              omega
            exact Nat.mod_eq_of_lt hlt
          have hpos_all := ipv6HasError_pos_le32 (wire p.val) (Ipv6Walk.spec6 refusal)
            (hok.2.2.2.2.2.1 h40p hv6).1 (by
              have hds := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p; rw [hdec_ok, WP.spec_ok] at hds; exact hds)
          cases refusal with
          | Truncated | BadVersion | ExtOverrun _ | OptionOverrun _ | IpsecMalformed _ =>
            apply hquiet_recv hnot_recv hnot_58
            unfold v6.arrive
            exact step_bind hdec_ok (step_bind hends_eq (by
              dsimp only
              exact step_bind hsrc_ok_eq (by
                rw [if_t hsok]
                exact step_bind hus_ok (by rw [if_t hus]; exact step_bind (by unfold v6.problem_of; rfl) rfl))))
          | OptionUnrecognized pos act =>
            by_cases hlt2 : act < 2#u8
            · apply hquiet_recv hnot_recv hnot_58
              unfold v6.arrive
              exact step_bind hdec_ok (step_bind hends_eq (by
                dsimp only
                exact step_bind hsrc_ok_eq (by
                  rw [if_t hsok]
                  exact step_bind hus_ok (by
                    rw [if_t hus]
                    exact step_bind (show v6.problem_of (.OptionUnrecognized pos act) = ok none by
                      unfold v6.problem_of; dsimp only; rw [if_t hlt2]) rfl))))
            · have hge2 : 2 ≤ act.val := by scalar_tac
              have hpos_bound : pos.val ≤ U32.max := by
                have hlim32 := (hok.2.2.2.2.2.1 h40p hv6).1
                have hds_o : Ipv6HasError Ipv6Walk.C (wire p.val) (.optionUnrecognized pos.val act.val) := hdec_spec
                obtain ⟨_, _, hrest⟩ := hds_o
                rcases hrest with hearly | ⟨_, hwalk_e⟩
                · unfold v6EarlyHbhError at hearly
                  split_ifs at hearly with hc
                  obtain ⟨_, hstop⟩ := walkOptions_unrec_action Ipv6Walk.C true 40 0 (slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41)) 42
                  obtain ⟨_, hlt, _⟩ := hstop pos.val act.val hearly
                  have hb41 : byteAt (wire p.val) 41 < 256 := by
                    unfold byteAt; cases (wire p.val)[41]? with | none => simp | some b => simpa using b.toNat_lt
                  have hcl : (slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41)).length ≤ 6 + 8 * byteAt (wire p.val) 41 := by
                    unfold slice; simp [List.length_take]
                  have : (2100 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
                  omega
                · unfold ipv6Walk at hwalk_e
                  by_cases hmj : v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧ v6ValidJumboField (wire p.val) = none
                  · rw [if_t hmj] at hwalk_e
                    by_cases h48 : (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41
                    · rw [if_t h48] at hwalk_e; dsimp only at hwalk_e
                      obtain ⟨hsoft, hstop⟩ := walkOptions_unrec_action Ipv6Walk.C true 40 0 (slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41)) 42
                      cases hws : (walkOptions Ipv6Walk.C true 40 0 42 (slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41))).stop with
                      | some e =>
                        rw [hws] at hwalk_e
                        rcases hwalk_e with hs | ⟨es, heq, hm⟩
                        · exact False.elim (hsoft _ hs _ _ rfl)
                        · simp only [Except.error.injEq] at heq; subst heq; simp only [List.mem_singleton] at hm; subst hm
                          obtain ⟨_, hlt, _⟩ := hstop pos.val act.val hws
                          have hb41 : byteAt (wire p.val) 41 < 256 := by
                            unfold byteAt; cases (wire p.val)[41]? with | none => simp | some b => simpa using b.toNat_lt
                          have hcl : (slice (wire p.val) 42 (6 + 8 * byteAt (wire p.val) 41)).length ≤ 6 + 8 * byteAt (wire p.val) 41 := by
                            unfold slice; simp [List.length_take]
                          have : (2100 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
                          omega
                      | none =>
                        rw [hws] at hwalk_e
                        rcases hwalk_e with hs | ⟨es, heq, hm⟩
                        · exact False.elim (hsoft _ hs _ _ rfl)
                        · simp only [Except.error.injEq] at heq; subst heq; simp at hm
                    · rw [if_f h48] at hwalk_e
                      rcases hwalk_e with hs | ⟨es, heq, hm⟩
                      · simp at hs
                      · simp only [Except.error.injEq] at heq; subst heq; simp at hm
                  · rw [if_f hmj] at hwalk_e
                    obtain ⟨hsoft, hres⟩ := walkChain_unrec_action Ipv6Walk.C (v6PacketPayloadLength (wire p.val))
                      (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true
                    rcases hwalk_e with hs | ⟨es, heq, hm⟩
                    · exact False.elim (hsoft _ _ hs)
                    · obtain ⟨_, hlt, _⟩ := hres es pos.val act.val heq hm
                      have hpl_l : (v6Payload (wire p.val)).length ≤ v6PacketPayloadLength (wire p.val) := by
                        unfold v6Payload slice; simp [List.length_take]
                      omega
              apply hprob_branch { code := 2#u8, pointer := UScalar.cast .U32 pos, group := decide (act = 2#u8) }
                (by unfold v6.problem_of; dsimp only; rw [if_f hlt2]; simp [lift, bind_ok]) (by show (2 : Nat) ≤ 3; decide)
              · simp [Ipv6Walk.spec6, Ipv6Error.report, hge2, hcast32 pos hpos_bound]
              · simp only [Ipv6Walk.spec6, Ipv6Error.optionUnrecognized.injEq, decide_eq_true_eq]
                constructor
                · intro h2; exact ⟨pos.val, rfl, by rw [h2]; rfl⟩
                · rintro ⟨_, _, h2⟩; exact UScalar.eq_of_val_eq h2
          | HopByHopMisplaced pos =>
            apply hprob_branch { code := 1#u8, pointer := UScalar.cast .U32 pos, group := false }
              (by unfold v6.problem_of; simp [lift, bind_ok]) (by show (1 : Nat) ≤ 3; decide)
            · simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hpos_all]
            · simp [Ipv6Walk.spec6]
          | RoutingUnrecognized pos =>
            apply hprob_branch { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }
              (by unfold v6.problem_of; simp [lift, bind_ok]) (by show (0 : Nat) ≤ 3; decide)
            · simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hpos_all]
            · simp [Ipv6Walk.spec6]
          | FragmentMisaligned =>
            apply hprob_branch { code := 0#u8, pointer := UScalar.cast .U32 4#usize, group := false }
              (by unfold v6.problem_of; simp [lift, bind_ok]) (by show (0 : Nat) ≤ 3; decide)
            · simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 4#usize (by simp [U32.max, U32.numBits])]
            · simp [Ipv6Walk.spec6]
          | FragmentTooLong pos =>
            apply hprob_branch { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }
              (by unfold v6.problem_of; simp [lift, bind_ok]) (by show (0 : Nat) ≤ 3; decide)
            · simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hpos_all]
            · simp [Ipv6Walk.spec6]
          | FirstFragmentIncomplete =>
            apply hprob_branch { code := 3#u8, pointer := UScalar.cast .U32 0#usize, group := false }
              (by unfold v6.problem_of; simp [lift, bind_ok]) (by show (3 : Nat) ≤ 3; decide)
            · simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 0#usize (by simp [U32.max, U32.numBits])]
            · simp [Ipv6Walk.spec6]
          | JumboMalformed pos =>
            apply hprob_branch { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }
              (by unfold v6.problem_of; simp [lift, bind_ok]) (by show (0 : Nat) ≤ 3; decide)
            · simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hpos_all]
            · simp [Ipv6Walk.spec6]
        · apply hquiet_recv hnot_recv hnot_58
          unfold v6.arrive
          exact step_bind hdec_ok (step_bind hends_eq (by
            dsimp only
            exact step_bind hsrc_ok_eq (by rw [if_t hsok]; exact step_bind hus_ok (by rw [if_f hus]))))
      · apply hquiet_recv hnot_recv hnot_58
        unfold v6.arrive
        exact step_bind hdec_ok (step_bind hends_eq (by
          dsimp only; exact step_bind hsrc_ok_eq (by rw [if_f hsok])))
  | Ok h =>
    obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq⟩ := hdec_spec
    have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
        v6Version (wire p.val) = 6 := by
      unfold ipv6Meaning at hmean
      by_contra hc
      have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
      rw [if_f hneg] at hmean; cases hmean
    have h40p : 40 ≤ p.length := by simpa [wire_length] using hcond.1
    have hfitp : limit6 (wire p.val) ≤ (wire p.val).length := hcond.2.1
    have hlim_eq : h.end.val = limit6 (wire p.val) := hend_eq
    have hend_le : h.end.val ≤ p.length := by rw [hlim_eq]; simpa [wire_length] using hfitp
    have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
        v6ValidJumboField (wire p.val) = none) := by
      intro hmj
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
      have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
          v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
          v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
      unfold ipv6Meaning ipv6Walk at hmean
      rw [if_t hcond', if_t hmj'] at hmean
      by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
          48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
      · rw [if_t h48] at hmean
        dsimp only at hmean
        cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
            true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
            (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
          (rw [hws] at hmean; cases hmean)
      · rw [if_f h48] at hmean; cases hmean
    have hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result =
        .ok (match h.tail with
             | .Upper pr a => .upper pr.val a.val
             | .Ipsec pr a => .ipsec pr.val a.val
             | .NoNext a => .noNext a.val
             | .Fragment a => .fragmentData (a.val + 8)) := by
      unfold ipv6Meaning at hmean
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
      rw [if_t hcond'] at hmean
      cases hw : (ipv6Walk Ipv6Walk.C (wire p.val)).result with
      | error e =>
        change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; cases hmean
      | ok t =>
        change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; simp only [Option.some.injEq] at hmean
        have ht : m.tail = t := by rw [← hmean]
        rw [← ht, hmtail]
        rfl
    have hwf : WellFormed6 (wire p.val) := ⟨hcond.1, hcond.2.2, hfitp⟩
    have hwt := walkChain_to_walkFrom c e4 e6 (wire p.val) hcond.1 hfitp hno_mj hok.2.2.2.2.1
    have hends_eq : v6.ends (.Ok h) p = ok (some (h.source, h.destination)) := rfl
    obtain ⟨bsok, hsrc_ok_eq, hsrc_ok_iff⟩ := ok_of_spec (source_ok_spec h.source)
    by_cases hsok : bsok = true
    · obtain ⟨b_us, hus_ok, hus_val⟩ := ok_of_spec (for_us6_spec mem c e4 e6 s q hinv h.destination)
      by_cases hus : b_us = true
      · have hsrc_eq' : h.source.val = v6Src (wire p.val) := hsrc_eq
        have hdst_eq' : h.destination.val = v6Dst (wire p.val) := hdst_eq
        have haddr : Addressed6 (hostOf c e4 e6) (wire p.val) := by
          rw [addressed6_iff c e4 e6 hinv.cfgOk (wire p.val) hcond.1]
          rw [source6_eq _ hcond.1, destination6_eq _ hcond.1, ← hsrc_eq', ← hdst_eq']
          exact ⟨hsrc_ok_iff.mp hsok, by rw [← hus_val, hus]⟩
        cases htl : h.tail with
        | Ipsec pr a =>
          rw [htl] at hcw_ok
          obtain ⟨hpr5051, hwf_eq⟩ := hwt.2.1 pr.val a.val hcw_ok
          apply hquiet_recv
          · rintro ⟨pr', pos', hacc', _, h50, h51, _⟩
            have := hacc'.2.2; rw [hwf_eq] at this; injection this with hp _
            rcases hpr5051 with h | h <;> omega
          · rintro ⟨pos', hacc'⟩
            have := hacc'.2.2; rw [hwf_eq] at this; injection this with hp _
            rcases hpr5051 with h | h <;> omega
          · unfold v6.arrive v6.deliver
            exact step_bind hdec_ok (step_bind hends_eq (by
              dsimp only; exact step_bind hsrc_ok_eq (by
                rw [if_t hsok]; exact step_bind hus_ok (by rw [if_t hus, htl]; dsimp only; exact step_bind rfl rfl))))
        | NoNext a =>
          rw [htl] at hcw_ok
          have hwf_eq := hwt.2.2.1 a.val hcw_ok
          apply hquiet_recv
          · rintro ⟨_, _, hacc', _⟩; have := hacc'.2.2; rw [hwf_eq] at this; cases this
          · rintro ⟨_, hacc'⟩; have := hacc'.2.2; rw [hwf_eq] at this; cases this
          · unfold v6.arrive v6.deliver
            exact step_bind hdec_ok (step_bind hends_eq (by
              dsimp only; exact step_bind hsrc_ok_eq (by
                rw [if_t hsok]; exact step_bind hus_ok (by rw [if_t hus, htl]; dsimp only; exact step_bind rfl rfl))))
        | Fragment at_f =>
          rw [htl] at hcw_ok
          obtain ⟨_, _, hwf_eq⟩ := hwt.2.2.2.1 (at_f.val + 8) hcw_ok
          have hat8_le : at_f.val + 8 ≤ h.end.val := by
            unfold ipv6Walk at hcw_ok; rw [if_f hno_mj] at hcw_ok
            have hb := (walkChain_pos_bounds (v6PacketPayloadLength (wire p.val)) (v6PayloadLength (wire p.val))
              (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true (by omega)).1 (at_f.val + 8) hcw_ok
            have hpl_l : (v6Payload (wire p.val)).length ≤ v6PacketPayloadLength (wire p.val) := by
              unfold v6Payload slice; simp [List.length_take]
            rw [hlim_eq]; unfold limit6 payloadLength6; omega
          have hgath := v6_gather_noop mem s now link p h at_f hinv.noReasm.1 hok.2.2.2.1 hend_le hat8_le hok.2.2.1
          apply hquiet_recv
          · rintro ⟨_, _, hacc', _⟩; have := hacc'.2.2; rw [hwf_eq] at this; cases this
          · rintro ⟨_, hacc'⟩; have := hacc'.2.2; rw [hwf_eq] at this; cases this
          · unfold v6.arrive
            exact step_bind hdec_ok (step_bind hends_eq (by
              dsimp only; exact step_bind hsrc_ok_eq (by
                rw [if_t hsok]; exact step_bind hus_ok (by rw [if_t hus, htl]; exact hgath))))
        | Upper pr at_ =>
          rw [htl] at hcw_ok
          have hwf_eq := hwt.1 pr.val at_.val hcw_ok
          have hacc : Accepted6 (hostOf c e4 e6) (wire p.val) pr.val at_.val := ⟨hwf, haddr, hwf_eq⟩
          have hnofrag := hasFragmentHeader6_false_of_upper (wire p.val) hno_mj hok.2.2.2.2.1 pr.val at_.val hcw_ok
          have hnoatom_chain : ∀ e ∈ (walkChain Ipv6Walk.C (v6PacketPayloadLength (wire p.val))
              (v6NextHeader (wire p.val)) 6 true 40 (v6Payload (wire p.val)) (v6PayloadLength (wire p.val))).exts,
              ¬ ∃ id, e.ext = .fragment 0 false id := by
            have hna := hok.2.2.2.2.1
            unfold NoAtomicFragment6 ipv6Walk at hna; rw [if_f hno_mj] at hna; exact hna
          have hcu_at := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire p.val))
            (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true
            pr.val at_.val hnoatom_chain
            (by unfold ipv6Walk at hcw_ok; rw [if_f hno_mj] at hcw_ok; exact hcw_ok)
          have h40_at : 40 ≤ at_.val := (chainUpperAt_bounds _ _ _ _ _ hcu_at).1
          have hle_end : at_.val ≤ h.end.val := by
            have hbd := (chainUpperAt_bounds _ _ _ _ _ hcu_at).2
            have hwl : (wire p.val).length = p.val.length := wire_length p.val
            have hpl_l : (v6Payload (wire p.val)).length = v6PacketPayloadLength (wire p.val) := by
              unfold v6Payload slice; simp [List.length_take, List.length_drop]; omega
            rw [hlim_eq]; unfold limit6 payloadLength6; omega
          have hend_le32 : h.end.val ≤ U32.max := by
            rw [hlim_eq]; exact (hok.2.2.2.2.2.1 h40p hcond.2.2).1
          have hnot_gt32 : ¬ h.end > UScalar.cast .Usize core.num.U32.MAX := by
            have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
              rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
            intro hgt; have : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < h.end.val := by scalar_tac
            omega
          have hv6icmp : v6.ICMP6 = 58#u8 := by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; rfl
          by_cases h58 : pr = v6.ICMP6
          · have h58v : pr.val = 58 := by rw [h58, hv6icmp]; rfl
            have htl58 : h.tail = .Upper 58#u8 at_ := by rw [htl, h58, hv6icmp]
            obtain ⟨a, h', hicmp_ok, hicmp_res⟩ :=
              v6_icmp_spec mem c e4 e6 s q now link p h at_ hinv hok hdec_ok htl58 haddr
                (h58v ▸ hacc) h40p hcond.2.2 h40_at hle_end hend_le hlim_eq hsrc_eq' hdst_eq' hnofrag
            have harr_eq : v6.arrive mem s now link p = ok (a, { s with host := h' }) := by
              unfold v6.arrive v6.deliver
              refine step_bind hdec_ok (step_bind hends_eq (by
                dsimp only; exact step_bind hsrc_ok_eq (by
                  rw [if_t hsok]; exact step_bind hus_ok (by
                    rw [if_t hus, htl]; dsimp only
                    have hdel : (do
                        let i ← lift (UScalar.cast .Usize core.num.U32.MAX)
                        if h.end > i then ok (.Done, s.host)
                        else if pr = v6.ICMP6 then v6.icmp mem s.host now false p
                        else do let u ← v6.transport h pr at_ link p; ok (.Up u, s.host)) = ok (a, h') :=
                      step_bind (show lift (UScalar.cast .Usize core.num.U32.MAX) = ok _ from rfl) (by
                        rw [if_f hnot_gt32, if_t h58]; exact hicmp_ok)
                    exact step_bind hdel rfl))))
            rcases hicmp_res with ⟨out, act, owe, q', hstep, ha_read, hinv', hlast⟩ | ⟨rfl, hinv', hlast, hqne, hfull⟩
            · exact ⟨a, { s with host := h' }, harr_eq,
                Or.inl ⟨_, q', hstep, ⟨rfl, rfl, rfl, ha_read⟩, hinv', by rw [hlast]; exact le_max_left _ _,
                  by obtain ⟨_, _, _, _, _, _, hq'⟩ := hstep; rw [hq']⟩⟩
            · exact ⟨.Done, { s with host := h' }, harr_eq,
                Or.inr ⟨rfl, hinv', by rw [hlast]; exact le_max_left _ _, hqne, hfull⟩⟩
          · -- Upper transport protocol (`pr ≠ 58`, and `pr ≠ 50, 51` since `.Upper`):
            have hne58 : pr.val ≠ 58 := fun e => h58 (UScalar.eq_of_val_eq (by rw [hv6icmp]; exact e))
            have hne5051 : pr.val ≠ 50 ∧ pr.val ≠ 51 := by
              -- `walkChain` with `nh = 50` or `51` NEVER produces `.ok (.upper _ _)`!
              have hcu := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire p.val))
                (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true
                pr.val at_.val hnoatom_chain
                (by unfold ipv6Walk at hcw_ok; rw [if_f hno_mj] at hcw_ok; exact hcw_ok)
              have hne : ∀ (l : Bytes) (nh pos : Nat), chainUpperAt nh pos l = some (pr.val, at_.val) → pr.val ≠ 50 ∧ pr.val ≠ 51 := by
                intro l
                refine bytes_strong_rec (P := fun l => ∀ nh pos, chainUpperAt nh pos l = some (pr.val, at_.val) → pr.val ≠ 50 ∧ pr.val ≠ 51) (fun l ih => ?_) l
                intro nh pos h1
                rw [chainUpperAt.eq_def] at h1
                by_cases c1 : nh = nhNoNext ∨ nh = 50; · rw [if_t c1] at h1; cases h1
                rw [if_f c1] at h1
                by_cases c2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth
                · rw [if_t c2] at h1
                  by_cases hl2 : l.length < 2; · rw [if_t hl2] at h1; cases h1
                  rw [if_f hl2] at h1
                  by_cases hf : nh = nhFragment ∧ be16 l 2 / 8 ≠ 0; · rw [if_t hf] at h1; cases h1
                  rw [if_f hf] at h1
                  by_cases ha : nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0); · rw [if_t ha] at h1; cases h1
                  rw [if_f ha] at h1
                  by_cases hfit : extSize nh (byteAt l 1) ≤ l.length
                  · rw [dif_t hfit] at h1
                    have hpos : 0 < extSize nh (byteAt l 1) := by unfold extSize; split_ifs <;> omega
                    exact ih (l.drop (extSize nh (byteAt l 1))) (by simp [List.length_drop]; omega) _ _ h1
                  · rw [dif_f hfit] at h1; cases h1
                · rw [if_f c2] at h1
                  simp only [Option.some.injEq, Prod.mk.injEq] at h1
                  obtain ⟨rfl, _⟩ := h1
                  unfold nhAuth at c2; omega
              exact hne _ _ _ hcu
            -- Evaluate `v6.transport h pr at_ link p`:
            obtain ⟨bmc, hmc_ok, hmc_v⟩ := ok_of_spec (multicast_spec h.destination)
            obtain ⟨pkt, hpkt_ok, hpkt_v, _⟩ :=
              ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := h.end } p hend_le)
            dsimp only at hpkt_v
            let u : fictionet_interface_datagrams.Up
                (fictionet_interface_datagrams.Datagram (Slice U8))
                (fictionet_interface_datagrams.Errored (Slice U8)) :=
              .Upward (.Transport pr
                { packet := pkt
                  start := UScalar.cast .U32 at_
                  «end» := UScalar.cast .U32 h.end
                  specific := .Destination
                  link := link
                  reply_allowed := ((!multicast6 (natBytes 16 h.destination.val)) && !(link != .Unicast)) && (h.source != 0#u128)
                  directed_broadcast := false
                  source_directed_broadcast := false
                  from_outside := true
                  source_anycast := false })
            have htr_ok : v6.transport h pr at_ link p = ok u := by
              unfold v6.transport
              refine step_bind hmc_ok ?_
              rw [hmc_v]
              cases link <;>
                (refine step_bind rfl (step_bind hpkt_ok (step_bind (show lift _ = ok _ from rfl)
                  (step_bind (show lift _ = ok _ from rfl) ?_))); simp [u])
            have harr_eq : v6.arrive mem s now link p = ok (.Up u, s) := by
              unfold v6.arrive v6.deliver
              refine step_bind hdec_ok (step_bind hends_eq (by
                dsimp only; exact step_bind hsrc_ok_eq (by
                  rw [if_t hsok]; exact step_bind hus_ok (by
                    rw [if_t hus, htl]; dsimp only
                    have hdel : (do
                        let i ← lift (UScalar.cast .Usize core.num.U32.MAX)
                        if h.end > i then ok (fictionet_core.layer.Arrival.Done, s.host)
                        else if pr = v6.ICMP6 then v6.icmp mem s.host now false p
                        else do let u ← v6.transport h pr at_ link p; ok (fictionet_core.layer.Arrival.Up u, s.host)) = ok (.Up u, s.host) :=
                      step_bind (show lift (UScalar.cast .Usize core.num.U32.MAX) = ok _ from rfl) (by
                        rw [if_f hnot_gt32, if_f h58]; exact step_bind htr_ok rfl)
                    exact step_bind hdel rfl))))
            obtain ⟨ifaces, hifaces⟩ := interfaceAddresses_exist (hostOf c e4 e6) (hostOf_valid c e4 e6 hinv.cfgOk) true
            let rec6 := received6 (hostOf c e4 e6) (wire p.val) at_.val (link != .Unicast)
              (some (destination6 (wire p.val))) ifaces
            have hup6 : (hostOf c e4 e6).upper6 pr.val = true := by
              simp [hostOf, hne58, hne5051.1, hne5051.2]
            have hrecv6 : Recv6 (hostOf c e4 e6) (wire p.val) (link != .Unicast) (.transport pr.val rec6) :=
              ⟨at_.val, hacc, hne58, hne5051.1, hne5051.2, hup6,
                some (destination6 (wire p.val)), ifaces, rfl, hifaces, rfl⟩
            have hnot58 : ¬ ∃ pos', Accepted6 (hostOf c e4 e6) (wire p.val) 58 pos' := by
              rintro ⟨pos', hacc'⟩
              have := hacc'.2.2; rw [hwf_eq] at this; injection this with hp _
              exact hne58 hp
            have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
                (.recv6 (wire p.val) (link != .Unicast) (.transport pr.val rec6)) q :=
              ⟨hrecv6, hnot58, rfl⟩
            have hpkt_w : wire pkt.val = (wire p.val).take (limit6 (wire p.val)) := by
              rw [hpkt_v, hlim_eq]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, wire_take]
            have h40_lim : 40 ≤ limit6 (wire p.val) := by unfold limit6; omega
            have hcast_at : (UScalar.cast .U32 at_ : U32).val = at_.val := by
              rw [UScalar.cast_val_eq]
              have hlt : at_.val < 2 ^ UScalarTy.U32.numBits := by
                have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
                omega
              exact Nat.mod_eq_of_lt hlt
            have hcast_end : (UScalar.cast .U32 h.end : U32).val = limit6 (wire p.val) := by
              rw [UScalar.cast_val_eq, hlim_eq]
              have hlt : limit6 (wire p.val) < 2 ^ UScalarTy.U32.numBits := by
                have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
                omega
              exact Nat.mod_eq_of_lt hlt
            have hread : ReadUp6 u (.upward (.transport pr.val rec6)) := by
              refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, rfl, rfl⟩
              · unfold rec6 received6; dsimp only; rw [hpkt_w]; unfold source6 slice; rw [List.drop_take, List.take_take]
                simp [show min 16 (limit6 (wire p.val) - 8) = 16 by omega]
              · unfold rec6 received6; dsimp only; rw [hpkt_w]; unfold destination6 slice; rw [List.drop_take, List.take_take]
                simp [show min 16 (limit6 (wire p.val) - 24) = 16 by omega]
              · unfold rec6 received6; dsimp only; rw [hpkt_w]; unfold IpLayerV4.specOf destination6 slice
                rw [List.drop_take, List.take_take]
                simp [show min 16 (limit6 (wire p.val) - 24) = 16 by omega]
              · unfold rec6 received6; dsimp only; rw [hpkt_w, hcast_at, hcast_end]; unfold slice
                rw [List.drop_take, List.take_take, Nat.min_self]
              · unfold rec6 received6; dsimp only; rw [hpkt_w, hcast_at]; unfold extensionHeaders6 slice
                rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
              · unfold rec6 received6; dsimp only; rw [hpkt_w]; unfold trafficClass6 byteAt
                rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
              · -- `replyAllowed`: `mayReport6` vs `(!multicast6 h.destination && !(link != .Unicast) && h.source != 0)`!
                unfold rec6 received6 mayReport6; dsimp only
                have herr_lim : errorLimit6 (wire p.val) (limit6 (wire p.val)) = limit6 (wire p.val) := by
                  unfold errorLimit6
                  have hneg : ¬ (v6PayloadLength (wire p.val) = 0 ∧ byteAt (wire p.val) 6 = 0 ∧ validJumbo6 (wire p.val) = none) :=
                    fun ⟨a, b, c⟩ => hno_mj ⟨a, b, Option.map_eq_none_iff.mp c⟩
                  rw [if_f hneg]
                have hncar_i : icmpErrorPacket (hostOf c e4 e6) (wire p.val) (errorLimit6 (wire p.val) (limit6 (wire p.val))) = false := by
                  rw [herr_lim]; unfold icmpErrorPacket
                  have hcu := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire p.val))
                    (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true
                    pr.val at_.val hnoatom_chain
                    (by unfold ipv6Walk at hcw_ok; rw [if_f hno_mj] at hcw_ok; exact hcw_ok)
                  have htk_len : ((wire p.val).take (limit6 (wire p.val))).length = limit6 (wire p.val) := by
                    rw [List.length_take]; exact Nat.min_eq_left hfitp
                  have hqu := quotedUpper_eq_chainUpperAt ((wire p.val).take (limit6 (wire p.val))) (limit6 (wire p.val))
                    (byteAt (wire p.val) 6) 40 (by omega) (by omega)
                  have hdrop_eq : ((wire p.val).take (limit6 (wire p.val))).drop 40 = v6Payload (wire p.val) := by
                    unfold v6Payload slice limit6 payloadLength6; rw [List.drop_take]; congr 1; omega
                  rw [hdrop_eq] at hqu
                  rw [hqu, show byteAt (wire p.val) 6 = v6NextHeader (wire p.val) from rfl, hcu]
                  simp [hne58]
                rw [hncar_i, destination6_eq (wire p.val) hcond.1, source6_eq (wire p.val) hcond.1, ← hdst_eq', ← hsrc_eq']
                have hns0 : unspecified6 (natBytes 16 h.source.val) = decide (h.source = 0#u128) := by
                  rw [unspecified6_natBytes _ (u128_lt _)]
                  by_cases hz : h.source = 0#u128
                  · rw [hz]; rfl
                  · have hnz : h.source.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq e)
                    simp [hz, hnz]
                have hns_lb : loopback6 (natBytes 16 h.source.val) = false := (hsrc_ok_iff.mp hsok).2
                have hns_mc : multicast6 (natBytes 16 h.source.val) = false := (hsrc_ok_iff.mp hsok).1
                have hdst_sc0 : (multicast6 (natBytes 16 h.destination.val) &&
                    (byteAt (natBytes 16 h.destination.val) 1 % 16 == 0)) = false := by
                  obtain ⟨_, hsc0, _⟩ := addressed6_dst_props c e4 e6 hinv.cfgOk (wire p.val) hcond.1 haddr
                  rw [← hdst_eq'] at hsc0
                  have hsz := scopeZero6_natBytes h.destination.val (u128_lt _)
                  rw [multicast6_natBytes _ (u128_lt _), byte1_natBytes16 _ (u128_lt _), Bool.and_eq_false_iff]
                  by_cases hm : h.destination.val / 2 ^ 120 = 255
                  · right
                    simp only [beq_eq_false_iff_ne]
                    intro h0
                    exact hsc0 ⟨by unfold v6IsMulticast; rw [hm]; rfl, by unfold v6MulticastScope; omega⟩
                  · left; exact decide_eq_false hm
                have hbv0 : (h.source != 0#u128) = !decide (h.source = 0#u128) := by
                  by_cases h0 : h.source = 0#u128
                  · simp [h0, bne, BEq.beq]
                  · simp only [h0, decide_false, Bool.not_false, bne, BEq.beq, Bool.not_eq_true', decide_eq_false_iff_not]
                    exact fun e => h0 (UScalar.eq_of_val_eq (by rw [← UScalar.bv_toNat, e]; rfl))
                simp only [hostOf, hns0, hns_lb, hns_mc, hdst_sc0, hbv0,
                  Bool.false_eq_true, Bool.or_false, Bool.false_or, Bool.not_false, Bool.and_true, Bool.true_and]
              · rfl
            exact ⟨.Up u, s, harr_eq, Or.inl ⟨_, q, hstep, ⟨rfl, rfl, hread⟩, hinv, le_max_left _ _, rfl⟩⟩
      · -- Not addressed to us (`for_us6 = false`):
        have hdst_eq' : h.destination.val = v6Dst (wire p.val) := hdst_eq
        have hnot_addr : ¬ Addressed6 (hostOf c e4 e6) (wire p.val) := by
          rw [addressed6_iff c e4 e6 hinv.cfgOk (wire p.val) hcond.1, destination6_eq _ hcond.1, ← hdst_eq']
          intro ⟨_, hd⟩; rw [← hus_val] at hd; exact hus hd
        apply hquiet_recv (fun ⟨_, _, hacc, _⟩ => hnot_addr hacc.2.1) (fun ⟨_, hacc⟩ => hnot_addr hacc.2.1)
        unfold v6.arrive
        exact step_bind hdec_ok (step_bind hends_eq (by
          dsimp only; exact step_bind hsrc_ok_eq (by rw [if_t hsok]; exact step_bind hus_ok (by rw [if_f hus]))))
    · -- Bad source (`source_ok = false`):
      have hsrc_eq' : h.source.val = v6Src (wire p.val) := hsrc_eq
      have hnot_addr : ¬ Addressed6 (hostOf c e4 e6) (wire p.val) := by
        rw [addressed6_iff c e4 e6 hinv.cfgOk (wire p.val) hcond.1, source6_eq _ hcond.1, ← hsrc_eq']
        intro ⟨hso, _⟩
        exact hsok (hsrc_ok_iff.mpr hso)
      apply hquiet_recv (fun ⟨_, _, hacc, _⟩ => hnot_addr hacc.2.1) (fun ⟨_, hacc⟩ => hnot_addr hacc.2.1)
      unfold v6.arrive
      exact step_bind hdec_ok (step_bind hends_eq (by dsimp only; exact step_bind hsrc_ok_eq (by rw [if_f hsok])))

/-- Side conditions for `v6.refused`: monotonic clock, `icmp.count` doubling fits
in `Usize`, no atomic Fragment header, and the handed-back packet is an accepted
IPv6 datagram with `h.end ≤ U32.max`. -/
def Refused6Ok {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (p : Slice U8) : Prop :=
  s.host.limit.last.val ≤ now.val ∧
  s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max ∧
  NoAtomicFragment6 (wire p.val) ∧
  (∃ pr pos, Accepted6 (hostOf c e4 e6) (wire p.val) pr pos) ∧
  (40 ≤ p.length → v6Version (wire p.val) = 6 → 40 + v6PacketPayloadLength (wire p.val) ≤ U32.max)

theorem v6_refused_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (hinv : IpInv mem c e4 e6 s q) (hok : Refused6Ok c e4 e6 s now p) :
    ∃ h' owe q',
      v6.refused mem s.host now cast p why = ok h' ∧
      Whole.Step (hostOf c e4 e6) ipChoices q
        (.handBack6 now.val (wire p.val) (IpLayerV4.castOf cast)
          (match why with | .Protocol => .noTransport | .Port => .noPort) owe) q' ∧
      IpInv mem c e4 e6 { s with host := h' } q' ∧
      h'.limit.last.val ≤ max s.host.limit.last.val now.val ∧
      q'.sent4 = q.sent4 := by
  obtain ⟨hmono, hadd_cap, hnoatom, ⟨pr0, pos0, hacc0⟩, hlim32⟩ := hok
  have hcast_lg : (IpLayerV4.castOf cast != .unicast) = (cast != .Unicast) := by
    unfold IpLayerV4.castOf; cases cast <;> simp [bne, BEq.beq]
  have hcast_eq : (cast != .Unicast) = true ↔ cast ≠ .Unicast := by cases cast <;> simp
  let hb : HandBack := match why with | .Protocol => .noTransport | .Port => .noPort
  have hpast_le : ∀ t ∈ q.errors6.map (· / 1000), t ≤ now.val / 1000 := by
    intro t ht; simp only [List.mem_map] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    exact Nat.div_le_div_right (le_trans (hinv.limit.2.1 x hx) hmono)
  have hrl_past : Icmp6RateLimited 10 10 (q.errors6.map (· / 1000)) := hinv.limit.2.2.1
  -- Helper for `owe = none` (always valid because `HandBack6` has `required = False`!):
  have hnone_ok : ∀ (h' : _) (hrf : v6.refused mem s.host now cast p why = ok h'),
      h'.config = s.host.config → h'.v4 = s.host.v4 → h'.v4_len = s.host.v4_len →
      h'.v6 = s.host.v6 → h'.v6_len = s.host.v6_len → (h'.last4 = s.host.last4 ∧ h'.last6 = s.host.last6) →
      (h'.identification = s.host.identification ∧ h'.routes4_len = s.host.routes4_len ∧ h'.routes6_len = s.host.routes6_len) → h'.payload_max = s.host.payload_max →
      h'.limit.last.val ≤ max s.host.limit.last.val now.val →
      Owes mem h'.icmp q.owed → h'.icmp.count = s.host.icmp.count → h'.icmp.size = s.host.icmp.size →
      LimitInv h'.limit q.errors6 →
      ∃ h'_ owe q', v6.refused mem s.host now cast p why = ok h'_ ∧
        Whole.Step (hostOf c e4 e6) ipChoices q
          (.handBack6 now.val (wire p.val) (IpLayerV4.castOf cast) hb owe) q' ∧
        IpInv mem c e4 e6 { s with host := h'_ } q' ∧
        h'_.limit.last.val ≤ max s.host.limit.last.val now.val ∧ q'.sent4 = q.sent4 := by
    intro h' hrf h1 h2 h3 h4 h5 h6 h7 h8 hlast howes' hcnt' hsz' hlim'
    have hhb : HandBack6 (hostOf c e4 e6) ipChoices now.val q.errors6 (wire p.val)
        (IpLayerV4.castOf cast != .unicast) hb none := by
      refine ⟨pr0, pos0, hacc0, ?_⟩
      cases why with
      | Protocol =>
        dsimp only [hb]
        exact ⟨.headerError (.nextHeaderUnrecognized 0), none, (fun h => by cases h), (fun _ => ⟨0, rfl⟩),
          ⟨by decide, by decide, hpast_le, hrl_past, Or.inl (fun h => h)⟩, trivial⟩
      | Port =>
        dsimp only [hb]
        exact ⟨.portUnreachable, none, (fun _ => rfl), (fun h => by cases h),
          ⟨by decide, by decide, hpast_le, hrl_past, Or.inl (fun h => h)⟩, trivial⟩
    have hstep : Whole.Step (hostOf c e4 e6) ipChoices q
        (.handBack6 now.val (wire p.val) (IpLayerV4.castOf cast) hb none) q :=
      ⟨hhb, by cases q; simp [Whole.State.owe]⟩
    have hinv' : IpInv mem c e4 e6 { s with host := h' } q :=
      { memLaws := hinv.memLaws, cfgEq := h1.trans hinv.cfgEq, cfgOk := hinv.cfgOk,
        pmax := h8.trans hinv.pmax,
        defaults := ⟨hinv.defaults.1, by rw [h7.2.1]; exact hinv.defaults.2.1, by rw [h7.2.2]; exact hinv.defaults.2.2⟩,
        addr4 := by rw [h2, h3]; exact hinv.addr4,
        addr6 := by rw [h4, h5]; exact hinv.addr6,
        last4 := by rw [h6.1]; exact hinv.last4,
        last6 := by rw [h6.2]; exact hinv.last6,
        noReasm := hinv.noReasm, owed := howes', icmpSize := by rw [hsz']; exact hinv.icmpSize,
        owedOk := hinv.owedOk, limit := hlim', paths := hinv.paths, sent4Unique := hinv.sent4Unique,
        noIpsec := hinv.noIpsec }
    exact ⟨h', none, q, hrf, hstep, hinv', hlast, rfl⟩
  obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  cases dec with
  | Err _ =>
    apply hnone_ok s.host _ rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl (le_max_left _ _) hinv.owed rfl rfl hinv.limit
    unfold v6.refused; exact step_bind hdec_ok rfl
  | Ok h =>
    obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq⟩ := hdec_spec
    have hend_eq' : h.end.val = 40 + v6PacketPayloadLength (wire p.val) := hend_eq
    cases htl : h.tail with
    | Ipsec _ _ | NoNext _ | Fragment _ =>
      apply hnone_ok s.host _ rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl (le_max_left _ _) hinv.owed rfl rfl hinv.limit
      unfold v6.refused; exact step_bind hdec_ok (by dsimp only; rw [htl])
    | Upper pr at_ =>
      by_cases h58 : pr = v6.ICMP6
      · apply hnone_ok s.host _ rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl (le_max_left _ _) hinv.owed rfl rfl hinv.limit
        unfold v6.refused; exact step_bind hdec_ok (by dsimp only; rw [htl]; dsimp only; rw [if_t h58])
      · have hv6icmp : v6.ICMP6 = 58#u8 := by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; rfl
        have hne58 : pr.val ≠ 58 := fun e => h58 (UScalar.eq_of_val_eq (by rw [hv6icmp]; exact e))
        have hcond : (wire p.val).length ≥ 40 ∧ (wire p.val).length ≥ 40 + v6PacketPayloadLength (wire p.val) ∧
            v6Version (wire p.val) = 6 := by
          unfold ipv6Meaning at hmean
          by_contra hc
          have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6) := hc
          rw [if_f hneg] at hmean; cases hmean
        have h40p : 40 ≤ p.length := by simpa [wire_length] using hcond.1
        have hfitp : limit6 (wire p.val) ≤ (wire p.val).length := hcond.2.1
        have hend_le : h.end.val ≤ p.length := by
          rw [hend_eq']; have hwl : (wire p.val).length = p.length := wire_length p.val; omega
        have hno_mj : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
            v6ValidJumboField (wire p.val) = none) := by
          intro hmj
          have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
          have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 0 ∧
              v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = nhHopByHop ∧
              v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = none := hmj
          unfold ipv6Meaning ipv6Walk at hmean
          rw [if_t hcond', if_t hmj'] at hmean
          by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
              48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41
          · rw [if_t h48] at hmean
            dsimp only at hmean
            cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
                true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 42
                (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) 41))).stop <;>
              (rw [hws] at hmean; cases hmean)
          · rw [if_f h48] at hmean; cases hmean
        have hcw_ok : (ipv6Walk Ipv6Walk.C (wire p.val)).result = .ok (.upper pr.val at_.val) := by
          unfold ipv6Meaning at hmean
          have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) p.val) = 6 := hcond
          rw [if_t hcond'] at hmean
          cases hw : (ipv6Walk Ipv6Walk.C (wire p.val)).result with
          | error e =>
            change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
            rw [hw] at hmean; cases hmean
          | ok t =>
            change (match (ipv6Walk Ipv6Walk.C (wire p.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
            rw [hw] at hmean; simp only [Option.some.injEq] at hmean
            have ht : m.tail = t := by rw [← hmean]
            rw [← ht, hmtail, htl]
        have hwf_eq := (walkChain_to_walkFrom c e4 e6 (wire p.val) hcond.1 hfitp hno_mj hnoatom).1 pr.val at_.val hcw_ok
        have hacc : Accepted6 (hostOf c e4 e6) (wire p.val) pr.val at_.val := ⟨hacc0.1, hacc0.2.1, hwf_eq⟩
        obtain ⟨hdst_nl, hdst_nsc0, hdest_node⟩ := addressed6_dst_props c e4 e6 hinv.cfgOk (wire p.val) hcond.1 hacc0.2.1
        obtain ⟨inv, hinv_ok, hinv_v, hinv_l⟩ :=
          ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := h.end } p hend_le)
        dsimp only at hinv_v hinv_l
        have hinsp_eq : v6ErrorInspectLength (wire p.val) = h.end.val := by
          unfold v6ErrorInspectLength
          have hneg : ¬ (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
              (v6ValidJumboField (wire p.val)).isNone = true) := by
            intro ⟨a, b, c⟩; exact hno_mj ⟨a, b, Option.isNone_iff_eq_none.mp c⟩
          rw [if_f hneg, hend_eq']; omega
        have hinv_w : wire inv.val = (wire p.val).take (v6ErrorInspectLength (wire p.val)) := by
          rw [hinv_v, hinsp_eq]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, wire_take]
        have hinv_40 : 40 ≤ inv.length := by rw [hinv_l, hend_eq']; omega
        obtain ⟨hinv_v6, hinv_src, hinv_dst, _, _⟩ :=
          v6_fixed_header_prefix (wire p.val) (v6ErrorInspectLength (wire p.val)) (by rw [hinsp_eq, hend_eq']; omega)
            (by rw [hinsp_eq]; simpa [wire_length] using hend_le)
        rw [← hinv_w] at hinv_v6 hinv_src hinv_dst
        let err_msg : fictionet_proto_ip.icmp.Message :=
          Refused.casesOn why (.V6ParameterProblem 1#u8 (UScalar.cast .U32 h.field)) (.V6DestinationUnreachable 4#u8)
        let rep : v6.Report6 := { error := err_msg, group := false }
        have hrep_valid : (∃ code : U8, code.val ≤ 6 ∧ rep.error = .V6DestinationUnreachable code) ∨
            (∃ code : U8, ∃ ptr : U32, code.val ≤ 3 ∧ rep.error = .V6ParameterProblem code ptr) := by
          cases why <;> [exact Or.inr ⟨1#u8, UScalar.cast .U32 h.field, by decide, rfl⟩; exact Or.inl ⟨4#u8, by decide, rfl⟩]
        obtain ⟨h', owe, hrep_ok, h1, h2, h3, h4, h5, h6, h7, h8, hlast, howes', hcnt', hsz', hlim', hpost⟩ :=
          v6_report_spec mem c e4 e6 s.host q now cast hinv.memLaws hinv.cfgEq hinv.cfgOk hinv.addr6 hinv.defaults.2.2
            hinv.owed hinv.icmpSize hadd_cap hinv.limit hmono inv hinv_40 (hinv_v6.trans hcond.2.2) (by rw [hinv_dst]; exact hdst_nl)
            rep hrep_valid
        have href_eq : v6.refused mem s.host now cast p why = ok h' := by
          unfold v6.refused
          simp only [core.slice.index.Slice.index]
          rw [hdec_ok, bind_ok]; dsimp only
          rw [htl]; dsimp only; rw [if_f h58]
          clear hnone_ok hrep_valid hpost hb
          cases why
          · dsimp only
            rw [show lift (UScalar.cast .U32 h.field) = ok (UScalar.cast .U32 h.field) from rfl, bind_ok]
            rw [bind_ok, hinv_ok, bind_ok]
            rw [show lift (Std.Array.empty U8).to_slice = ok (Std.Array.empty U8).to_slice from rfl, bind_ok, bind_ok]
            exact hrep_ok
          · dsimp only
            rw [bind_ok, hinv_ok, bind_ok]
            rw [show lift (Std.Array.empty U8).to_slice = ok (Std.Array.empty U8).to_slice from rfl, bind_ok, bind_ok]
            exact hrep_ok
        cases owe with
        | none =>
          exact hnone_ok h' href_eq h1 h2 h3 h4 h5 h6 h7 h8 hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
        | some f =>
          obtain ⟨hs_nz, hs_nl, hs_nm, hallow, hrl', hflen, hftos, hftc, hfdst_f, howed_f, hsrc_a,
            pk, x, hx_eq, henc, hmay, hexts, htail, hi_enc⟩ := hpost
          rw [hinv_src] at hs_nz hs_nl hs_nm hfdst_f
          rw [hinv_dst] at hallow hsrc_a
          dsimp only [rep] at hallow hx_eq
          obtain ⟨hdst_nm, huni_cast⟩ := hallow.resolve_right (by decide)
          have hncar := not_carriesIcmp6ErrorOrRedirect_of_upper_ne58 (wire p.val) (IpLayerV4.castOf cast != .unicast)
            ((hostOf c e4 e6).anycast6 (source6 (wire p.val))) hcond.1 hcond.2.1 hno_mj hnoatom pr.val at_.val hcw_ok hne58
          have hnforb : ∀ ex : Bool, ¬ Icmp6ErrorForbidden
              ⟨wire p.val, IpLayerV4.castOf cast != .unicast, (hostOf c e4 e6).anycast6 (source6 (wire p.val)), false⟩ ex := by
            intro ex
            unfold Icmp6ErrorForbidden
            rintro (hcar | hsc0 | ⟨_, hm | hlg⟩ | hs0 | hsm | hany | ⟨_, hs1⟩)
            · exact hncar hcar
            · exact hdst_nsc0 hsc0
            · rw [hdst_nm] at hm; cases hm
            · rw [hcast_lg, huni_cast] at hlg; simp at hlg
            · exact hs_nz hs0
            · rw [hs_nm] at hsm; cases hsm
            · simp [hostOf] at hany
            · exact hs_nl hs1
          have hquote : Icmp6Quote (40 - 40) ((wire p.val).take (v6ErrorInspectLength (wire p.val))) ((wire inv.val).take 1232) := by
            unfold Icmp6Quote ipv6MinMtu; rw [hinv_w]; exact ⟨by omega, rfl⟩
          let q' : Whole.State := { q.owe q.paths (some f) with errors6 := q.errors6 ++ [now.val] }
          have hinv' : IpInv mem c e4 e6 { s with host := h' } q' :=
            { memLaws := hinv.memLaws, cfgEq := h1.trans hinv.cfgEq, cfgOk := hinv.cfgOk,
              pmax := h8.trans hinv.pmax,
              defaults := ⟨hinv.defaults.1, by rw [h7.2.1]; exact hinv.defaults.2.1, by rw [h7.2.2]; exact hinv.defaults.2.2⟩,
              addr4 := by rw [h2, h3]; exact hinv.addr4,
              addr6 := by rw [h4, h5]; exact hinv.addr6,
              last4 := by rw [h6.1]; exact hinv.last4,
              last6 := by rw [h6.2]; exact hinv.last6,
              noReasm := hinv.noReasm, owed := howes', icmpSize := by rw [hsz']; exact hinv.icmpSize,
              owedOk := fun g hg => by
                simp only [q', Whole.State.owe, Option.toList, List.mem_append, List.mem_singleton] at hg
                rcases hg with hg | rfl
                · exact hinv.owedOk g hg
                · exact howed_f,
              limit := hlim', paths := hinv.paths, sent4Unique := hinv.sent4Unique,
              noIpsec := hinv.noIpsec }
          cases why with
          | Protocol =>
            dsimp only [err_msg] at hx_eq
            obtain ⟨hfld_le, herr_unrec⟩ := decode_field_unrecognized c e4 e6 p h pr at_ hdec_ok htl hne58
            have hfld_le32 : h.field.val ≤ U32.max :=
              Nat.le_trans (Nat.le_of_lt hfld_le) (by rw [hend_eq']; exact hlim32 h40p hcond.2.2)
            have hfld_cast : (UScalar.cast .U32 h.field : U32).val = h.field.val := by
              rw [UScalar.cast_val_eq]
              have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
              exact Nat.mod_eq_of_lt (by omega)
            have hfld_bv : BitVec.ofNat 32 h.field.val = (UScalar.cast .U32 h.field : U32).bv :=
              BitVec.eq_of_toNat_eq (by
                rw [BitVec.toNat_ofNat, UScalar.bv_toNat, hfld_cast]
                have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
                exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using Nat.lt_of_le_of_lt hfld_le32 this))
            have herr_for : Icmp6ErrorFor
                (protocolConfig6 { hostOf c e4 e6 with upper6 := fun n => decide (n ≠ pr.val) && (hostOf c e4 e6).upper6 n })
                (wire p.val) (.headerError (.nextHeaderUnrecognized h.field.val)) x :=
              ⟨herr_unrec, ⟨(wire inv.val).take 1232, by rw [hx_eq, hfld_bv]; rfl⟩⟩
            have hresp : Icmp6ErrorResponse
                (protocolConfig6 { hostOf c e4 e6 with upper6 := fun n => decide (n ≠ pr.val) && (hostOf c e4 e6).upper6 n })
                (nodeAddresses (hostOf c e4 e6))
                ⟨wire p.val, IpLayerV4.castOf cast != .unicast, (hostOf c e4 e6).anycast6 (source6 (wire p.val)), false⟩
                (.headerError (.nextHeaderUnrecognized h.field.val)) f.bytes x := by
              refine ⟨hcond.1, hcond.2.2, hnforb _, (fun h => by cases h), herr_for,
                ⟨pk, 40, henc _ (fun _ => rfl), hmay, htail, hi_enc, ?_⟩, hfdst_f, hsrc_a⟩
              rw [hx_eq]; exact hquote
            have hhb : HandBack6 (hostOf c e4 e6) ipChoices now.val q.errors6 (wire p.val)
                (IpLayerV4.castOf cast != .unicast) .noTransport (some f) :=
              ⟨pr.val, at_.val, hacc, .headerError (.nextHeaderUnrecognized h.field.val), some (f.bytes, x),
                (fun h => by cases h), (fun _ => ⟨h.field.val, rfl⟩),
                ⟨by decide, by decide, hpast_le, hrl_past, by simpa [ipChoices, List.map_append] using hrl', hresp⟩,
                rfl, by rw [hftos, hftc]⟩
            exact ⟨h', some f, q', href_eq, ⟨hhb, rfl⟩, hinv', hlast, rfl⟩
          | Port =>
            dsimp only [err_msg] at hx_eq
            have hmean_host := ipv6Meaning_hostOf c e4 e6 (wire p.val)
            have hmean_p : ipv6Meaning (protocolConfig6 (hostOf c e4 e6)) (wire p.val) = some m := by
              rw [hmean_host]; exact hmean
            have hresp : Icmp6ErrorResponse (protocolConfig6 (hostOf c e4 e6)) (nodeAddresses (hostOf c e4 e6))
                ⟨wire p.val, IpLayerV4.castOf cast != .unicast, (hostOf c e4 e6).anycast6 (source6 (wire p.val)), false⟩
                .portUnreachable f.bytes x := by
              refine ⟨hcond.1, hcond.2.2, hnforb _,
                (fun _ => ⟨hdest_node, m, pr.val, at_.val, hmean_p, by rw [hmtail, htl]⟩),
                ⟨(wire inv.val).take 1232, by rw [hx_eq]; rfl⟩,
                ⟨pk, 40, henc _ (fun _ => rfl), hmay, htail, hi_enc, ?_⟩, hfdst_f, hsrc_a⟩
              rw [hx_eq]; exact hquote
            have hhb : HandBack6 (hostOf c e4 e6) ipChoices now.val q.errors6 (wire p.val)
                (IpLayerV4.castOf cast != .unicast) .noPort (some f) :=
              ⟨pr.val, at_.val, hacc, .portUnreachable, some (f.bytes, x),
                (fun _ => rfl), (fun h => by cases h),
                ⟨by decide, by decide, hpast_le, hrl_past, by simpa [ipChoices, List.map_append] using hrl', hresp⟩,
                rfl, by rw [hftos, hftc]⟩
            exact ⟨h', some f, q', href_eq, ⟨hhb, rfl⟩, hinv', hlast, rfl⟩

end IpLayerV6

#print axioms IpLayerV6.v6_arrive_spec
#print axioms IpLayerV6.v6_refused_spec
