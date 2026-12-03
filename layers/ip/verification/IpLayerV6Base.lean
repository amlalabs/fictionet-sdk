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


private theorem for_us6_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (hany : host.config.any_ip = false)
    {sg : Slice U128} (hsg : mem.coreconvertAsRefSelf_Groups6SliceU128Inst.as_ref host.groups6 = ok sg)
    (hg6_le : host.groups6_len.val ≤ sg.length)
    (d : U128) (s : Slice Cidr6) (hle : host.v6_len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), host.v6_len.val - k.val ≤ n →
      v6.Host.for_us6_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len host.address_limits
        host.last4 host.last4_source host.identification host.last6 host.limit host.limit4 host.icmp host.payload_max
        host.routes4_len host.routes6_len host.route_limits host.now host.last4_until host.last6_until
        host.routes4 host.routes6 host.want_wake host.redirect4_src host.redirect4_dst
        host.redirect4_tos host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
        host.groups4 host.multicast_groups host.groups6 host.pmtu6 host.path_mtu_entries host.learned_pmtu host.link_mtu6 host.acquiring4 host.pmtu4 host.random d s k ⦃ b =>
        b = (((s.val.take host.v6_len.val).drop k.val).any
              (fun c => (natBytes 16 d.val == natBytes 16 c.address.val) ||
                (natBytes 16 d.val == solicitedOf c.address)) ||
             (decide (d.val / 2 ^ 120 = 255) &&
              (sg.val.take host.groups6_len.val).any (fun g => decide (g = d)))) ⦄ := by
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
      obtain ⟨b2, hb2_ok, hb2⟩ := ok_of_spec (host_has_group6_spec mem host d hsg hg6_le)
      change (do let b2 ← Host.has_group6 mem host d; if b2 then ok true else if host.config.any_ip then v6.Host.any_ip_ours6 mem host d else ok false) ⦃ _ ⦄
      rw [hb2_ok, bind_ok]
      by_cases hb2t : b2 = true
      · simp only [hb2t, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or, hd255, decide_true, Bool.true_and]
        rw [← hb2, hb2t]
      · simp only [hb2t, Bool.false_eq_true, hany, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or, hd255, decide_true, Bool.true_and]
        rw [← hb2]; exact (Bool.eq_false_iff.mpr hb2t).symm
    · simp only [h255, hany, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or]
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
      · simp only [hhit, ↓reduceIte]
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
        obtain ⟨b2, hb2_ok, hb2⟩ := ok_of_spec (host_has_group6_spec mem host d hsg hg6_le)
        change (do let b2 ← Host.has_group6 mem host d; if b2 then ok true else if host.config.any_ip then v6.Host.any_ip_ours6 mem host d else ok false) ⦃ _ ⦄
        rw [hb2_ok, bind_ok]
        by_cases hb2t : b2 = true
        · simp only [hb2t, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or, hd255, decide_true, Bool.true_and]
          rw [← hb2, hb2t]
        · simp only [hb2t, Bool.false_eq_true, hany, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or, hd255, decide_true, Bool.true_and]
          rw [← hb2]; exact (Bool.eq_false_iff.mpr hb2t).symm
      · simp only [h255, hany, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, hnil, List.any_nil, Bool.false_or]
        have hne255 : d.val / 2 ^ 120 ≠ 255 := fun e => h255 (UScalar.eq_of_val_eq (by rw [hshv, e]; rfl))
        simp only [hne255, decide_false, Bool.false_and]

theorem for_us6_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (d : U128) :
    v6.Host.for_us6 mem s.host d ⦃ b =>
      b = ((hostOf c e4 e6 g4 g6).own6 (natBytes 16 d.val) || (hostOf c e4 e6 g4 g6).groups6 (natBytes 16 d.val)) ⦄ := by
  obtain ⟨s6, hs6, hs6le, hs6eq⟩ := hinv.addr6
  obtain ⟨sg6, hsg6, hg6_le, hg6_cap, hg6_eq⟩ := hinv.groups6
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
  · simp only [ha, ↓reduceIte, hs6, bind_ok]
    have hna : natBytes 16 d.val ≠ allNodes1 ∧ natBytes 16 d.val ≠ allNodes2 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, hall1, hall2, not_or] at ha
      exact ha
    refine WP.spec_mono (for_us6_loop_spec mem s.host (by rw [hinv.cfgEq]; exact hinv.defaults.1)
      hsg6 (Nat.le_trans hg6_le hg6_cap) d s6 hs6le s.host.v6_len.val 0#usize (by simp)) ?_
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
        exact Or.inr ⟨(hinv.cfgOk.2.2.2.2.2.2.2.2 g hg).1, g, hg, rfl⟩

theorem addressed6_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6) (P : List UInt8) (hl : 40 ≤ P.length) :
    Addressed6 (hostOf c e4 e6 g4 g6) P ↔
      (multicast6 (source6 P) = false ∧ loopback6 (source6 P) = false) ∧
      ((hostOf c e4 e6 g4 g6).own6 (destination6 P) || (hostOf c e4 e6 g4 g6).groups6 (destination6 P)) = true := by
  have hv6 := hok.2.2.2.2.2.2.1
  have hg6 := hok.2.2.2.2.2.2.2.2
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
      refine ⟨hnlb, ?_, hms, hls, hnsz⟩
      rw [hostOf_own6]; simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact Or.inl ⟨e, he, hde⟩
    · rw [hostOf_groups6] at hgrp
      simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hgrp
      rcases hgrp with ((h1 | h2) | ⟨e, he, hs⟩) | ⟨g, hg, hgd⟩
      · rw [h1]
        refine ⟨by decide, ?_, hms, hls, by decide⟩
        rw [hostOf_groups6]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact Or.inr ⟨by decide, Or.inl (Or.inl (Or.inl trivial))⟩
      · rw [h2]
        refine ⟨by decide, ?_, hms, hls, by decide⟩
        rw [hostOf_groups6]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact Or.inr ⟨by decide, Or.inl (Or.inl (Or.inr trivial))⟩
      · rw [hs]
        have hsol_b0 : byteAt (solicitedOf e.address) 0 = 255 := rfl
        have hsol_b1 : byteAt (solicitedOf e.address) 1 = 2 := rfl
        have hsol_mc : multicast6 (solicitedOf e.address) = true := by unfold multicast6; rw [hsol_b0]; rfl
        have hsol_sz : scopeZero6 (solicitedOf e.address) = false := by unfold scopeZero6; rw [hsol_mc, hsol_b1]; rfl
        have hsol_lb : loopback6 (solicitedOf e.address) = false := by
          unfold loopback6; rw [beq_eq_false_iff_ne]; intro heq
          have hb0 := congrArg (fun l => byteAt l 0) heq; rw [hsol_b0] at hb0
          have : byteAt (List.replicate 15 (0 : UInt8) ++ [1]) 0 = 0 := rfl; omega
        refine ⟨hsol_lb, ?_, hms, hls, hsol_sz⟩
        rw [hostOf_groups6]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
        exact Or.inr ⟨hsol_mc, Or.inl (Or.inr ⟨e, he, rfl⟩)⟩
      · obtain ⟨hg_mc, hg_sc, _⟩ := hg6 g hg
        rw [hgd]
        have hmc_g : multicast6 (natBytes 16 g.val) = true := by
          rw [multicast6_natBytes _ (u128_lt _)]; exact decide_eq_true hg_mc
        have hlb_g : loopback6 (natBytes 16 g.val) = false := by
          rw [loopback6_natBytes _ (u128_lt _)]; exact decide_eq_false (by omega)
        have hsz_g : scopeZero6 (natBytes 16 g.val) = false := by
          rw [scopeZero6_natBytes _ (u128_lt _)]
          have h1 : g.val / 2 ^ 112 % 256 % 16 ≠ 0 := by omega
          simp only [hg_mc, decide_true, Bool.true_and, h1, decide_false]
        refine ⟨hlb_g, ?_, hms, hls, hsz_g⟩
        rw [hostOf_groups6]; simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true]
        exact Or.inr ⟨hmc_g, Or.inr ⟨g, hg, rfl⟩⟩

/-- A stored packet's source legality is unchanged by configuration.
Current destination admission can be supplied by a newly admitted packet
with the same destination. -/
theorem addressed6_of_source_and_current_destination (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (hok : ConfigOk c e4 e6 g4 g6)
    (stored current : Bytes) (head40 : 40 ≤ stored.length)
    (sourceLegal : multicast6 (source6 stored) = false ∧ loopback6 (source6 stored) = false)
    (isAdmitted : Addressed6 (hostOf c e4 e6 g4 g6) current)
    (sameDestination : destination6 stored = destination6 current) :
    Addressed6 (hostOf c e4 e6 g4 g6) stored := by
  apply (addressed6_iff c e4 e6 g4 g6 hok stored head40).mpr
  refine ⟨sourceLegal, ?_⟩
  rw [sameDestination]
  have currentDestination := isAdmitted.2.1
  simp only [Bool.or_eq_true, Bool.and_eq_true] at currentDestination ⊢
  rcases currentDestination with own | ⟨_, group⟩
  · exact Or.inl own
  · exact Or.inr group

#print axioms addressed6_of_source_and_current_destination

theorem addressed6_of_current_destination (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (hok : ConfigOk c e4 e6 g4 g6)
    (storedCfg : HostConfig) (stored current : Bytes) (head40 : 40 ≤ stored.length)
    (wasAdmitted : Addressed6 storedCfg stored)
    (isAdmitted : Addressed6 (hostOf c e4 e6 g4 g6) current)
    (sameDestination : destination6 stored = destination6 current) :
    Addressed6 (hostOf c e4 e6 g4 g6) stored :=
  addressed6_of_source_and_current_destination c e4 e6 g4 g6 hok stored current head40
    ⟨wasAdmitted.2.2.1, wasAdmitted.2.2.2.1⟩ isAdmitted sameDestination

#print axioms addressed6_of_current_destination

/-- Address admission implies these packet facts independently of later
address or route changes. No current ownership is concluded here. -/
theorem addressed6_static_dst_props (cfg : HostConfig) (p : Bytes) (h40 : 40 ≤ p.length)
    (haddr : Addressed6 cfg p) :
    v6Dst p ≠ 1 ∧ ¬ (v6IsMulticast (v6Dst p) = true ∧ v6MulticastScope (v6Dst p) = 0) := by
  have hdst_eq : destination6 p = natBytes 16 (v6Dst p) := destination6_eq p h40
  have hdst_lt : v6Dst p < 2 ^ 128 := by unfold v6Dst; exact IpLayerWire.beNat_lt p 24 16
  obtain ⟨hnlb_d, _, _, _, hnsc0_d⟩ := haddr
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

#print axioms addressed6_static_dst_props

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
  obtain ⟨_, hd, _, _, _⟩ := haddr
  refine ⟨hne1, hnsc0, ?_⟩
  unfold Ipv6DestinedForNode; dsimp only; rw [hbv_nat]
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hd
  have hne0 : v6Dst p ≠ v6Unspecified := by
    rcases hd with hown | ⟨hmc, _⟩
    · rw [hostOf_own6] at hown; simp only [List.any_eq_true, beq_iff_eq] at hown
      obtain ⟨e, he, hde⟩ := hown
      have hnz := (hok.2.2.2.2.2.2.1 e he).2.2.1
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

/-! ## Bridge between `walkChain` (`Ipv6Walk.C`) and `walkFrom` (`hostOf`) -/

theorem walkOptions_ok_iff_options_ok (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Bytes) (mc isHbh : Bool) (hdrPos basePl : Nat) (hbase : basePl = v6PayloadLength p) :
    ∀ (n pos finish : Nat),
      finish ≤ p.length → pos ≤ finish → finish - pos ≤ n →
      ((walkOptions Ipv6Walk.C isHbh hdrPos basePl pos (Ipv6Walk.seg p pos finish)).stop = none ↔
        options (hostOf c e4 e6 g4 g6) p mc isHbh n pos finish = .ok) := by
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
              rw [v6_if_t h1, v6_if_f hne5, v6_if_f hne194, v6_if_t (Or.inl h1)]
              dsimp only; rw [hdrop_d, hlen_eq]
              exact ih (pos + 2 + byteAt p (pos + 1)) finish hfin (by omega) (by omega)
            · by_cases h5 : byteAt p pos = 5 ∧ isHbh = true
              · have hne194 : byteAt p pos ≠ 194 := fun h => by omega
                rw [v6_if_f h1, v6_if_t h5, v6_if_t h5]
                by_cases hl2 : len.toNat ≠ 2
                · have hl2' : byteAt p (pos + 1) ≠ 2 := by omega
                  rw [v6_if_t hl2, v6_if_t hl2']; simp
                · have hl2' : ¬ byteAt p (pos + 1) ≠ 2 := by omega
                  rw [v6_if_f hl2, v6_if_f hl2']
                  dsimp only; rw [hdrop_d, hlen_eq]
                  exact ih (pos + 2 + byteAt p (pos + 1)) finish hfin (by omega) (by omega)
              · by_cases h194 : byteAt p pos = 194
                · rw [v6_if_f h1, v6_if_f h5, v6_if_t h194, v6_if_f h5, v6_if_t h194]
                  by_cases hhbh : isHbh = true
                  · have hnh : ¬ (¬ isHbh = true) := not_not.mpr hhbh
                    rw [v6_if_f hnh, v6_if_f hnh]
                    by_cases hl4 : len.toNat ≠ 4
                    · have hl4' : byteAt p (pos + 1) ≠ 4 := by omega
                      rw [v6_if_t hl4, v6_if_t hl4']; simp
                    · have hl4' : ¬ byteAt p (pos + 1) ≠ 4 := by omega
                      rw [v6_if_f hl4, v6_if_f hl4', hbase]
                      by_cases hpl0 : v6PayloadLength p ≠ 0
                      · rw [v6_if_t hpl0, v6_if_t hpl0]; simp
                      · rw [v6_if_f hpl0, v6_if_f hpl0]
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
                        · rw [v6_if_t hj, v6_if_t hj]; simp
                        · rw [v6_if_f hj, v6_if_f hj]
                          dsimp only; rw [hdrop_d, hlen_eq, ← hbase]
                          exact ih (pos + 2 + byteAt p (pos + 1)) finish hfin (by omega) (by omega)
                  · conv_lhs => rw [v6_if_t hhbh]
                    conv_rhs => rw [v6_if_t hhbh]
                    cases mc <;> simp
                · rw [v6_if_f h1, v6_if_f h5, v6_if_f h194, v6_if_f h5, v6_if_f h194]
                  have hkn_f : (hostOf c e4 e6 g4 g6).knownOption6 (byteAt p pos) = false := rfl
                  have hkn_c : Ipv6Walk.C.recognizesOption (byteAt p pos) = false := rfl
                  have hn1k : ¬ (byteAt p pos = 1 ∨ (hostOf c e4 e6 g4 g6).knownOption6 (byteAt p pos) = true) := by simp [h1, hkn_f]
                  rw [v6_if_f hn1k]
                  unfold optionAction
                  by_cases ha0 : byteAt p pos / 64 = 0
                  · have hc0 : Ipv6Walk.C.recognizesOption (byteAt p pos) = true ∨ byteAt p pos / 64 = 0 := Or.inr ha0
                    rw [v6_if_t hc0, v6_if_t ha0]
                    dsimp only; rw [hdrop_d, hlen_eq]
                    exact ih (pos + 2 + byteAt p (pos + 1)) finish hfin (by omega) (by omega)
                  · have hnc0 : ¬ (Ipv6Walk.C.recognizesOption (byteAt p pos) = true ∨ byteAt p pos / 64 = 0) := by simp [hkn_c, ha0]
                    rw [v6_if_f hnc0, v6_if_f ha0]
                    by_cases ha1 : byteAt p pos / 64 = 1
                    · rw [v6_if_t ha1]; simp
                    · rw [v6_if_f ha1]
                      by_cases ha2 : byteAt p pos / 64 = 2
                      · rw [v6_if_t ha2]; simp
                      · rw [v6_if_f ha2]; cases mc <;> simp

private theorem walkChain_eq_walk_aux (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Bytes) (h40 : 40 ≤ p.length) (hfit : limit6 p ≤ p.length)
    (hno_mj : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none)) :
    ∀ (fuel nh nhPos pos : Nat) (first : Bool),
      40 ≤ pos → pos ≤ limit6 p → limit6 p - pos < fuel →
      (first = true → nh = v6NextHeader p ∧ pos = 40) →
      (∀ pr at_, (walkChain Ipv6Walk.C (payloadLength6 p) nh nhPos first pos
        (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p)).result = .ok (.upper pr at_) →
        walk (hostOf c e4 e6 g4 g6) p (limit6 p) (multicast6 (destination6 p)) fuel nh pos nhPos first = .upper pr at_) ∧
      (∀ pr at_, (walkChain Ipv6Walk.C (payloadLength6 p) nh nhPos first pos
        (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p)).result = .ok (.ipsec pr at_) →
        (pr = 50 ∨ pr = 51) ∧
        walk (hostOf c e4 e6 g4 g6) p (limit6 p) (multicast6 (destination6 p)) fuel nh pos nhPos first = .upper pr at_) ∧
      (∀ at_, (walkChain Ipv6Walk.C (payloadLength6 p) nh nhPos first pos
        (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p)).result = .ok (.noNext at_) →
        walk (hostOf c e4 e6 g4 g6) p (limit6 p) (multicast6 (destination6 p)) fuel nh pos nhPos first = .noNext) ∧
      (∀ at_, (walkChain Ipv6Walk.C (payloadLength6 p) nh nhPos first pos
        (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p)).result = .ok (.fragmentData at_) →
        ∃ pos' fld', walk (hostOf c e4 e6 g4 g6) p (limit6 p) (multicast6 (destination6 p)) fuel nh pos nhPos first = .fragment pos' fld') ∧
      (∀ errs, (walkChain Ipv6Walk.C (payloadLength6 p) nh nhPos first pos
        (Ipv6Walk.seg p pos (limit6 p)) (v6PayloadLength p)).result = .error errs →
        ∀ pr at_, walk (hostOf c e4 e6 g4 g6) p (limit6 p) (multicast6 (destination6 p)) fuel nh pos nhPos first = .upper pr at_ →
        pr = 50 ∨ pr = 51) := by
  intro fuel
  induction fuel with
  | zero => intro nh nhPos pos first _ _ h; omega
  | succ f ih =>
    intro nh nhPos pos first hpos40 hposle hfuel hfirst
    have hseglen : (Ipv6Walk.seg p pos (limit6 p)).length = limit6 p - pos :=
      Ipv6Walk.seg_length p pos (limit6 p) hfit
    have hseg_b : ∀ k, pos + k < limit6 p → byteAt (Ipv6Walk.seg p pos (limit6 p)) k = byteAt p (pos + k) :=
      fun k hk => by rw [Ipv6Walk.byteAt_seg p pos (limit6 p) k hfit]; simp [hk]
    rw [walkChain.eq_def, walk]
    by_cases h59 : nh = 59
    · have hc : nh = nhNoNext := h59
      rw [v6_if_t hc, v6_if_t h59]
      refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ => rfl,
        fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · have hne59 : nh ≠ nhNoNext := h59
      rw [v6_if_f hne59, v6_if_f h59]
      by_cases h0f : nh = 0 ∧ first = false
      · have hc : nh = nhHopByHop ∧ ¬ first = true := ⟨h0f.1, by simp [h0f.2]⟩
        rw [v6_if_t hc, v6_if_t h0f]
        refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h),
          fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
      · have hnc0f : ¬ (nh = nhHopByHop ∧ ¬ first = true) := by
          intro ⟨a, b⟩; apply h0f; exact ⟨a, Bool.eq_false_iff.mpr b⟩
        rw [v6_if_f hnc0f, v6_if_f h0f]
        by_cases h44 : nh = 44
        · have hc44 : nh = nhFragment := h44
          have hne_ext : ¬ (nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting) := by
            unfold nhHopByHop nhDestination nhRouting; omega
          rw [v6_if_f hne_ext, v6_if_t hc44, v6_if_t h44]
          by_cases hpl : payloadLength6 p > 65535
          · rw [v6_if_t hpl, v6_if_t hpl]
            refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h),
              fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
          · rw [v6_if_f hpl, v6_if_f hpl]
            by_cases hlt8 : (Ipv6Walk.seg p pos (limit6 p)).length < 8
            · have hlt8' : limit6 p < pos + 8 := by omega
              rw [v6_dif_t hlt8, v6_if_t hlt8']
              refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h),
                fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
            · have hge8 : ¬ limit6 p < pos + 8 := by omega
              have hbe2 : be16 (Ipv6Walk.seg p pos (limit6 p)) 2 = be16 p (pos + 2) := by
                rw [Ipv6Walk.be16_eq, Ipv6Walk.be16_eq, hseg_b 2 (by omega), hseg_b 3 (by omega)]
              have hb0 : byteAt (Ipv6Walk.seg p pos (limit6 p)) 0 = byteAt p pos := hseg_b 0 (by omega)
              rw [v6_dif_f hlt8, v6_if_f hge8]; dsimp only; rw [hbe2, hb0]
              by_cases h00 : be16 p (pos + 2) / 8 = 0 ∧ byteAt p pos = 0
              · have h00' : be16 p (pos + 2) / 8 = 0 ∧ byteAt p pos = nhHopByHop := h00
                rw [v6_if_t h00', v6_if_t h00]
                refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h),
                  fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
              · have hnc00 : ¬ (be16 p (pos + 2) / 8 = 0 ∧ byteAt p pos = nhHopByHop) := h00
                rw [v6_if_f hnc00, v6_if_f h00]
                by_cases hatom : be16 p (pos + 2) / 8 = 0 ∧ ¬ (be16 p (pos + 2) % 2 = 1)
                · have hatom_w : be16 p (pos + 2) / 8 = 0 ∧ be16 p (pos + 2) % 2 = 0 := ⟨hatom.1, by omega⟩
                  rw [v6_if_t hatom, v6_if_t hatom_w]
                  have hdrop8 : (Ipv6Walk.seg p pos (limit6 p)).drop 8 = Ipv6Walk.seg p (pos + 8) (limit6 p) :=
                    Ipv6Walk.seg_drop p pos (limit6 p) 8
                  rw [hdrop8]
                  exact ih (byteAt p pos) pos (pos + 8) false (by omega) (by omega) (by omega) (fun h => by cases h)
                · have hnot_atom_w : ¬ (be16 p (pos + 2) / 8 = 0 ∧ be16 p (pos + 2) % 2 = 0) := by
                    intro ⟨a, b⟩; exact hatom ⟨a, by omega⟩
                  rw [v6_if_f hatom, v6_if_f hnot_atom_w]
                  by_cases herrs : ((if be16 p (pos + 2) % 2 = 1 ∧ ((Ipv6Walk.seg p pos (limit6 p)).length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned] else []) ++
                      (if (pos - 40) + 8 * (be16 p (pos + 2) / 8) + ((Ipv6Walk.seg p pos (limit6 p)).length - 8) > 65535 then [Ipv6Error.fragmentTooLong (pos + 2)] else [])) = []
                  · rw [v6_if_t herrs]
                    refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                      fun _ h => (by cases h), fun _ _ => ⟨pos, nhPos, rfl⟩, fun _ h => (by cases h)⟩
                  · rw [v6_if_f herrs]
                    refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                      fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
        · rw [v6_if_f h44]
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
            rw [v6_if_t hcext, v6_if_t hext]
            have hmj_b' : (first && (nh == 0) && (v6PayloadLength p == 0) && (validJumbo6 p).isNone) = false := Bool.eq_false_iff.mpr hmj_b
            simp only [hmj_b', Bool.false_eq_true, ↓reduceIte]
            by_cases hl2 : (Ipv6Walk.seg p pos (limit6 p)).length < 2
            · have hlt_len : limit6 p < pos + (8 + 8 * byteAt p (pos + 1)) := by omega
              rw [v6_if_t hl2, v6_if_t hlt_len]
              refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by split at h <;> cases h)⟩
            · rw [v6_if_f hl2]
              have hb1 : byteAt (Ipv6Walk.seg p pos (limit6 p)) 1 = byteAt p (pos + 1) := hseg_b 1 (by omega)
              by_cases hfit8 : 8 + 8 * byteAt (Ipv6Walk.seg p pos (limit6 p)) 1 ≤ (Ipv6Walk.seg p pos (limit6 p)).length
              · have hge8 : ¬ limit6 p < pos + (8 + 8 * byteAt p (pos + 1)) := by rw [hb1, hseglen] at hfit8; omega
                have hb0 : byteAt (Ipv6Walk.seg p pos (limit6 p)) 0 = byteAt p pos := hseg_b 0 (by omega)
                have hdrop_eq : (Ipv6Walk.seg p pos (limit6 p)).drop (8 + 8 * byteAt p (pos + 1)) =
                    Ipv6Walk.seg p (pos + (8 + 8 * byteAt p (pos + 1))) (limit6 p) :=
                  Ipv6Walk.seg_drop p pos (limit6 p) (8 + 8 * byteAt p (pos + 1))
                rw [v6_dif_t hfit8, v6_if_f hge8]; rw [hb1, hb0, hdrop_eq]
                by_cases h43 : nh = 43
                · have h43r : nh = nhRouting := h43
                  rw [v6_if_t h43r, v6_if_t h43]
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
                    rw [v6_if_f hne0, v6_if_t hsl0]
                    exact ih (byteAt p pos) pos (pos + (8 + 8 * byteAt p (pos + 1))) false
                      (by omega) (by omega) (by omega) (fun h => (by cases h))
                  · rw [v6_if_t hsl0, v6_if_f hsl0]
                    refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                      fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩
                · have hne43 : nh ≠ nhRouting := h43
                  rw [v6_if_f hne43, v6_if_f h43]
                  have hcontent : slice (Ipv6Walk.seg p pos (limit6 p)) 2 (8 + 8 * byteAt p (pos + 1) - 2) =
                      Ipv6Walk.seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) := by
                    rw [Ipv6Walk.slice_seg]; unfold Ipv6Walk.seg
                    rw [List.take_drop, List.drop_drop, List.take_take]
                    congr 1; congr 1; omega
                  rw [hcontent]
                  have hbeqh : decide (nh = nhHopByHop) = (nh == 0) := by
                    unfold nhHopByHop; cases h : (nh == 0) <;> simp_all
                  rw [hbeqh]
                  have hopt_iff := walkOptions_ok_iff_options_ok c e4 e6 g4 g6 p (multicast6 (destination6 p)) (nh == 0)
                    pos (v6PayloadLength p) rfl (8 + 8 * byteAt p (pos + 1) - 2) (pos + 2)
                    (pos + (8 + 8 * byteAt p (pos + 1))) (by omega) (by omega) (by omega)
                  cases hws : (walkOptions Ipv6Walk.C (nh == 0) pos (v6PayloadLength p) (pos + 2)
                      (Ipv6Walk.seg p (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))))).stop with
                  | none =>
                    have hok := hopt_iff.mp hws
                    rw [hok]; dsimp only
                    exact ih (byteAt p pos) pos (pos + (8 + 8 * byteAt p (pos + 1))) false
                      (by omega) (by omega) (by omega) (fun h => (by cases h))
                  | some err =>
                    have hnok : options (hostOf c e4 e6 g4 g6) p (multicast6 (destination6 p)) (nh == 0)
                        (8 + 8 * byteAt p (pos + 1) - 2) (pos + 2) (pos + (8 + 8 * byteAt p (pos + 1))) ≠ .ok :=
                      fun h => by rw [hopt_iff.mpr h] at hws; cases hws
                    cases hw_opt : options (hostOf c e4 e6 g4 g6) p (multicast6 (destination6 p)) (nh == 0)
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
                rw [v6_dif_f hfit8, v6_if_t hlt8]
                refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                  fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ _ _ h => (by split at h <;> cases h)⟩
          · have hncext : ¬ (nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting) := by
              unfold nhHopByHop nhDestination nhRouting; omega
            have hnc44 : nh ≠ nhFragment := h44
            rw [v6_if_f hncext, v6_if_f hnc44, v6_if_f hext]
            by_cases h51 : nh = 51
            · have hc51 : nh = nhAuth := h51
              have hup51 : nh = 50 ∨ nh = 51 ∨ nh = 58 ∨ (hostOf c e4 e6 g4 g6).upper6 nh = true := Or.inr (Or.inl h51)
              rw [v6_if_t hc51, v6_if_t hup51]
              by_cases hah : (ahMeaning true (Ipv6Walk.seg p pos (limit6 p))).isSome = true
              · rw [v6_if_t hah]
                refine ⟨fun _ _ h => (by cases h), fun pr at_ h => ?_,
                  fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
                injection h with h1; injection h1 with h2 h3; subst h2; subst h3
                exact ⟨Or.inr h51, rfl⟩
              · rw [v6_if_f hah]
                refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                  fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ pr at_ h => ?_⟩
                injection h with h1 _; subst h1; exact Or.inr h51
            · have hnc51 : nh ≠ nhAuth := h51
              rw [v6_if_f hnc51]
              by_cases h50 : nh = 50
              · have hup50 : nh = 50 ∨ nh = 51 ∨ nh = 58 ∨ (hostOf c e4 e6 g4 g6).upper6 nh = true := Or.inl h50
                rw [v6_if_t h50, v6_if_t hup50]
                by_cases hesp : (espMeaning (Ipv6Walk.seg p pos (limit6 p))).isSome = true
                · rw [v6_if_t hesp]
                  refine ⟨fun _ _ h => (by cases h), fun pr at_ h => ?_,
                    fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
                  injection h with h1; injection h1 with h2 h3; subst h2; subst h3
                  exact ⟨Or.inl h50, rfl⟩
                · rw [v6_if_f hesp]
                  refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h),
                    fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ pr at_ h => ?_⟩
                  injection h with h1 _; subst h1; exact Or.inl h50
              · rw [v6_if_f h50]
                have hup_t : (nh = 50 ∨ nh = 51 ∨ nh = 58 ∨ (hostOf c e4 e6 g4 g6).upper6 nh = true) := by
                  by_cases h58 : nh = 58
                  · exact Or.inr (Or.inr (Or.inl h58))
                  · right; right; right; simp [hostOf, RfcFormIpReading.ipHostOf, h58, h50, h51]
                have hrec_c : (nh = nhIcmpv6 ∨ Ipv6Walk.C.recognizesUpper nh = true) := Or.inr rfl
                rw [v6_if_t hrec_c, v6_if_t hup_t]
                refine ⟨fun pr at_ h => ?_, fun _ _ h => (by cases h),
                  fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
                injection h with h1; injection h1 with h2 h3; subst h2; subst h3; rfl

theorem walkChain_to_walkFrom (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (p : Bytes) (h40 : 40 ≤ p.length) (hfit : limit6 p ≤ p.length)
    (hno_mj : ¬ (v6PayloadLength p = 0 ∧ v6NextHeader p = nhHopByHop ∧ v6ValidJumboField p = none)) :
    let cw := ipv6Walk Ipv6Walk.C p
    let wk := walkFrom (hostOf c e4 e6 g4 g6) p (limit6 p) (byteAt p 6) 40 6 true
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
  have hmain := walkChain_eq_walk_aux c e4 e6 g4 g6 p h40 hfit hno_mj (limit6 p + 1) (byteAt p 6) 6 40 true
    (le_refl _) (by unfold limit6; omega) (by unfold limit6; omega) (fun _ => ⟨rfl, rfl⟩)
  rw [heq_cw]
  exact hmain


theorem chainUpperAt_bounds :
    ∀ (l : Bytes) (nh pos pr at_ : Nat),
      chainUpperAt nh pos l = some (pr, at_) → pos ≤ at_ ∧ at_ ≤ pos + l.length := by
  intro l
  refine v6_bytes_strong_rec (P := fun l => ∀ nh pos pr at_,
      chainUpperAt nh pos l = some (pr, at_) → pos ≤ at_ ∧ at_ ≤ pos + l.length) (fun l ih => ?_) l
  intro nh pos pr at_ hcu
  rw [chainUpperAt.eq_def] at hcu
  by_cases c1 : nh = nhNoNext ∨ nh = 50
  · rw [v6_if_t c1] at hcu; cases hcu
  rw [v6_if_f c1] at hcu
  by_cases c2 : nh = nhHopByHop ∨ nh = nhRouting ∨ nh = nhDestination ∨ nh = nhFragment ∨ nh = nhAuth
  · rw [v6_if_t c2] at hcu
    by_cases hl2 : l.length < 2
    · rw [v6_if_t hl2] at hcu; cases hcu
    rw [v6_if_f hl2] at hcu
    by_cases hf : nh = nhFragment ∧ be16 l 2 / 8 ≠ 0
    · rw [v6_if_t hf] at hcu; cases hcu
    rw [v6_if_f hf] at hcu
    by_cases ha : nh = nhAuth ∧ (extSize nh (byteAt l 1) < 12 ∨ extSize nh (byteAt l 1) % 8 ≠ 0)
    · rw [v6_if_t ha] at hcu; cases hcu
    rw [v6_if_f ha] at hcu
    by_cases hfit : extSize nh (byteAt l 1) ≤ l.length
    · rw [v6_dif_t hfit] at hcu
      have hpos : 0 < extSize nh (byteAt l 1) := by unfold extSize; split_ifs <;> omega
      obtain ⟨h1, h2⟩ := ih (l.drop (extSize nh (byteAt l 1))) (by simp [List.length_drop]; omega)
        (byteAt l 0) (pos + extSize nh (byteAt l 1)) pr at_ hcu
      simp only [List.length_drop] at h2
      omega
    · rw [v6_dif_f hfit] at hcu; cases hcu
  · rw [v6_if_f c2] at hcu
    simp only [Option.some.injEq, Prod.mk.injEq] at hcu
    obtain ⟨_, rfl⟩ := hcu; omega

theorem chainUpper_of_chainUpperAt :
    ∀ (l : Bytes) (nh pos : Nat),
      chainUpper nh l = (chainUpperAt nh pos l).map Prod.fst := by
  intro l nh pos
  unfold chainUpper
  rw [show chainUpperAt nh pos l = (chainUpperAt nh 0 l).map (fun p => (p.1, p.2 + pos)) from by
    simpa using chainUpperAt_shift nh 0 pos l]
  simp [Option.map_map, Function.comp_def]



/-! ## Exact `v6.has_fragment_header` and `v6.packet_payload_len` specifications -/

private theorem has_fragment_header_loop_spec (payload : Slice U8) :
    ∀ (n : Nat) (nh : U8) (at_ : Usize),
      at_.val ≤ payload.length → payload.length - at_.val ≤ n →
      v6.has_fragment_header_loop payload nh at_ ⦃ b =>
        b = chainHasFragment nh.val ((wire payload.val).drop at_.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro nh at_ hle hn
    have heq : at_.val = payload.length := by omega
    rw [v6.has_fragment_header_loop, chainHasFragment.eq_def]
    by_cases h44 : nh = 44#u8
    · subst h44; simp only [nhFragment, ↓reduceIte, WP.spec_ok]; rfl
    · have hne44 : nh.val ≠ nhFragment := fun e => h44 (UScalar.eq_of_val_eq e)
      simp only [h44, hne44, ↓reduceIte]
      have hdrop_len : ((wire payload.val).drop at_.val).length = 0 := by
        rw [List.length_drop, wire_length]; show payload.length - at_.val = 0; omega
      have hsub0 : (Slice.len payload) - at_ = ok 0#usize := by
        obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len payload) (y := at_) (by scalar_tac))
        rw [hd]; congr 1; exact UScalar.eq_of_val_eq (by rw [hdv.1]; show payload.length - at_.val = 0; omega)
      have hlt2_0 : (0#usize : Usize) < 2#usize := by scalar_tac
      have h0lt2 : (0 : Nat) < 2 := by omega
      by_cases h0 : nh = 0#u8
      · subst h0; have hv : (0#u8 : U8).val = 0 := rfl
        simp only [↓reduceIte, hsub0, bind_ok, hlt2_0, WP.spec_ok, nhHopByHop, hv, hdrop_len, h0lt2, true_or]
      · by_cases h43 : nh = 43#u8
        · subst h43; have hv : (43#u8 : U8).val = 43 := rfl
          simp only [show ¬ (43#u8 : U8) = 0#u8 by decide, ↓reduceIte, hsub0, bind_ok, hlt2_0, WP.spec_ok, nhRouting, hv, hdrop_len, h0lt2, true_or, or_true]
        · by_cases h60 : nh = 60#u8
          · subst h60; have hv : (60#u8 : U8).val = 60 := rfl
            simp only [show ¬ (60#u8 : U8) = 0#u8 by decide, show ¬ (60#u8 : U8) = 43#u8 by decide, ↓reduceIte, hsub0, bind_ok, hlt2_0, WP.spec_ok, nhDestination, hv, hdrop_len, h0lt2, true_or, or_true]
          · by_cases h51 : nh = 51#u8
            · subst h51; have hv : (51#u8 : U8).val = 51 := rfl
              simp only [show ¬ (51#u8 : U8) = 0#u8 by decide, show ¬ (51#u8 : U8) = 43#u8 by decide, show ¬ (51#u8 : U8) = 60#u8 by decide, ↓reduceIte, hsub0, bind_ok, hlt2_0, WP.spec_ok, nhAuth, hv, hdrop_len, h0lt2, true_or, or_true]
            · have hnone : ¬ (nh.val = nhHopByHop ∨ nh.val = nhRouting ∨ nh.val = nhDestination ∨ nh.val = nhAuth) := by
                rintro (e | e | e | e)
                · exact h0 (UScalar.eq_of_val_eq e)
                · exact h43 (UScalar.eq_of_val_eq e)
                · exact h60 (UScalar.eq_of_val_eq e)
                · exact h51 (UScalar.eq_of_val_eq e)
              simp only [h0, h43, h60, h51, hnone, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro nh at_ hle hn
    rw [v6.has_fragment_header_loop, chainHasFragment.eq_def]
    by_cases h44 : nh = 44#u8
    · subst h44; simp only [nhFragment, ↓reduceIte, WP.spec_ok]; rfl
    · have hne44 : nh.val ≠ nhFragment := fun e => h44 (UScalar.eq_of_val_eq e)
      simp only [h44, hne44, ↓reduceIte]
      have hstep_branch : (nh.val = nhHopByHop ∨ nh.val = nhRouting ∨ nh.val = nhDestination ∨ nh.val = nhAuth) →
          (do
            let i := Slice.len payload
            let i1 ← i - at_
            if i1 < 2#usize then ok false
            else do
              let step ←
                if nh = 51#u8 then do
                  let i2 ← at_ + 1#usize
                  let i3 ← Slice.index_usize payload i2
                  let i4 ← lift (UScalar.cast .Usize i3)
                  let i5 ← i4 + 2#usize
                  i5 * 4#usize
                else do
                  let i2 ← at_ + 1#usize
                  let i3 ← Slice.index_usize payload i2
                  let i4 ← lift (UScalar.cast .Usize i3)
                  let i5 ← i4 + 1#usize
                  i5 * 8#usize
              let i2 := Slice.len payload
              let i3 ← i2 - at_
              if step > i3 then ok false
              else do
                let nh1 ← Slice.index_usize payload at_
                let at1 ← at_ + step
                v6.has_fragment_header_loop payload nh1 at1) ⦃ b =>
            b = (if ((wire payload.val).drop at_.val).length < 2 then false
                 else if _h : extSize nh.val (byteAt ((wire payload.val).drop at_.val) 1) ≤ ((wire payload.val).drop at_.val).length then
                   chainHasFragment (byteAt ((wire payload.val).drop at_.val) 0)
                     (((wire payload.val).drop at_.val).drop (extSize nh.val (byteAt ((wire payload.val).drop at_.val) 1)))
                 else false) ⦄ := by
        intro hmem
        have hdl : ((wire payload.val).drop at_.val).length = payload.length - at_.val := by
          rw [List.length_drop, wire_length]
        obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len payload) (y := at_) (by scalar_tac))
        dsimp only; rw [hrem, bind_ok]
        have hrem_eq : rem.val = payload.length - at_.val := hremv.1
        by_cases hlt2 : rem < 2#usize
        · have hlt2v : ((wire payload.val).drop at_.val).length < 2 := by rw [hdl, ← hrem_eq]; scalar_tac
          simp only [hlt2, hlt2v, ↓reduceIte, WP.spec_ok]
        · have hge2v : 2 ≤ payload.length - at_.val := by
            have : ¬ rem.val < 2 := by scalar_tac
            omega
          have hnlt2 : ¬ ((wire payload.val).drop at_.val).length < 2 := by rw [hdl]; omega
          simp only [hlt2, hnlt2, ↓reduceIte]
          obtain ⟨at1p, hat1p, hat1pv⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
          have hat1p_eq : at1p.val = at_.val + 1 := hat1pv
          obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Slice.index_usize_spec payload at1p (by omega))
          have hb1_byte : byteAt ((wire payload.val).drop at_.val) 1 = b1.val := by
            unfold byteAt wire
            rw [List.getElem?_drop, List.getElem?_map, List.getElem?_eq_getElem (by change at_.val + 1 < payload.length; omega)]
            simp only [Option.map_some, Option.getD_some, ← hat1p_eq, hb1v]; rfl
          have hb1_u : (UScalar.cast .Usize b1 : Usize).val = b1.val := U8.cast_Usize_val_eq b1
          have hb1_lt : b1.val < 256 := u8_lt b1
          have hstep_ok : ∃ stepU : Usize,
              (if nh = 51#u8 then do
                let i2 ← at_ + 1#usize
                let i3 ← Slice.index_usize payload i2
                let i4 ← lift (UScalar.cast .Usize i3)
                let i5 ← i4 + 2#usize
                i5 * 4#usize
              else do
                let i2 ← at_ + 1#usize
                let i3 ← Slice.index_usize payload i2
                let i4 ← lift (UScalar.cast .Usize i3)
                let i5 ← i4 + 1#usize
                i5 * 8#usize) = ok stepU ∧
              stepU.val = extSize nh.val (byteAt ((wire payload.val).drop at_.val) 1) := by
            rw [hb1_byte]
            by_cases h51 : nh = 51#u8
            · have h51v : nh.val = nhAuth := by rw [h51]; rfl
              obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast .Usize b1) (y := 2#usize) (by clear * - hb1_u hb1_lt; scalar_tac))
              obtain ⟨st, hst, hstv⟩ := ok_of_spec (UScalar.mul_spec (x := i5) (y := 4#usize) (by clear * - hb1_u hb1_lt hi5v; scalar_tac))
              refine ⟨st, ?_, ?_⟩
              · simp only [h51, ↓reduceIte]
                exact v6_step_bind hat1p (v6_step_bind hb1 (by simp only [lift, bind_ok]; exact v6_step_bind hi5 hst))
              · unfold extSize; rw [h51v]; simp only [nhAuth, nhFragment, show ¬ (51 : Nat) = 44 by decide, ↓reduceIte]
                rw [hstv, hi5v, hb1_u]; rfl
            · have hne51 : nh.val ≠ nhAuth := fun e => h51 (UScalar.eq_of_val_eq e)
              obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast .Usize b1) (y := 1#usize) (by clear * - hb1_u hb1_lt; scalar_tac))
              obtain ⟨st, hst, hstv⟩ := ok_of_spec (UScalar.mul_spec (x := i5) (y := 8#usize) (by clear * - hb1_u hb1_lt hi5v; scalar_tac))
              refine ⟨st, ?_, ?_⟩
              · simp only [h51, ↓reduceIte]
                exact v6_step_bind hat1p (v6_step_bind hb1 (by simp only [lift, bind_ok]; exact v6_step_bind hi5 hst))
              · unfold extSize; simp only [hne44, hne51, ↓reduceIte]
                rw [hstv, hi5v, hb1_u]; change (b1.val + 1) * 8 = 8 + 8 * b1.val; omega
          obtain ⟨stepU, hstep_eq, hstep_val⟩ := hstep_ok
          rw [hstep_eq, bind_ok, bind_ok]
          by_cases hgt : stepU > rem
          · have hnotfit : ¬ extSize nh.val (byteAt ((wire payload.val).drop at_.val) 1) ≤ ((wire payload.val).drop at_.val).length := by
              rw [hdl, ← hrem_eq, ← hstep_val]; scalar_tac
            simp only [hgt, hnotfit, ↓reduceIte, ↓reduceDIte, WP.spec_ok]
          · have hfit : extSize nh.val (byteAt ((wire payload.val).drop at_.val) 1) ≤ ((wire payload.val).drop at_.val).length := by
              rw [hdl, ← hrem_eq, ← hstep_val]; scalar_tac
            have hstep_pos : 0 < stepU.val := by rw [hstep_val]; exact extSize_pos _ _
            simp only [hgt, hfit, ↓reduceIte, ↓reduceDIte]
            obtain ⟨nh1, hnh1, hnh1v⟩ := ok_of_spec (Slice.index_usize_spec payload at_ (by omega))
            obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := stepU) (by scalar_tac))
            have hnh1_byte : byteAt ((wire payload.val).drop at_.val) 0 = nh1.val := by
              unfold byteAt wire
              rw [List.getElem?_drop, Nat.add_zero, List.getElem?_map,
                List.getElem?_eq_getElem (by change at_.val < payload.length; omega)]
              simp only [Option.map_some, Option.getD_some, hnh1v]; rfl
            rw [hnh1, bind_ok, hat1, bind_ok]
            refine WP.spec_mono (ih nh1 at1 (by omega) (by omega)) ?_
            intro b hb
            rw [hb, hnh1_byte, List.drop_drop, ← hstep_val, ← hat1v]
      by_cases h0 : nh = 0#u8
      · have h0v : nh.val = nhHopByHop := by rw [h0]; rfl
        rw [v6_if_t h0, v6_if_t (Or.inl h0v)]
        exact hstep_branch (Or.inl h0v)
      · by_cases h43 : nh = 43#u8
        · have h43v : nh.val = nhRouting := by rw [h43]; rfl
          rw [v6_if_f h0, v6_if_t h43, v6_if_t (Or.inr (Or.inl h43v))]
          exact hstep_branch (Or.inr (Or.inl h43v))
        · by_cases h60 : nh = 60#u8
          · have h60v : nh.val = nhDestination := by rw [h60]; rfl
            rw [v6_if_f h0, v6_if_f h43, v6_if_t h60, v6_if_t (Or.inr (Or.inr (Or.inl h60v)))]
            exact hstep_branch (Or.inr (Or.inr (Or.inl h60v)))
          · by_cases h51 : nh = 51#u8
            · have h51v : nh.val = nhAuth := by rw [h51]; rfl
              rw [v6_if_f h0, v6_if_f h43, v6_if_f h60, v6_if_t h51, v6_if_t (Or.inr (Or.inr (Or.inr h51v)))]
              exact hstep_branch (Or.inr (Or.inr (Or.inr h51v)))
            · have hnone : ¬ (nh.val = nhHopByHop ∨ nh.val = nhRouting ∨ nh.val = nhDestination ∨ nh.val = nhAuth) := by
                rintro (e | e | e | e)
                · exact h0 (UScalar.eq_of_val_eq e)
                · exact h43 (UScalar.eq_of_val_eq e)
                · exact h60 (UScalar.eq_of_val_eq e)
                · exact h51 (UScalar.eq_of_val_eq e)
              simp only [h0, h43, h60, h51, hnone, ↓reduceIte, WP.spec_ok]

theorem has_fragment_header_spec (first_next : U8) (payload : Slice U8) :
    v6.has_fragment_header first_next payload ⦃ b =>
      b = chainHasFragment first_next.val (wire payload.val) ⦄ := by
  unfold v6.has_fragment_header
  have h := has_fragment_header_loop_spec payload payload.length first_next 0#usize (Nat.zero_le _) (by simp)
  simpa using h

private theorem packet_payload_len_loop_spec (p : Slice U8) (end_ : Usize)
    (hend_le : end_.val ≤ p.length) (hend_sm : end_.val ≤ 2088) :
    ∀ (n : Nat) (at_ : Usize), at_.val ≤ end_.val → end_.val - at_.val ≤ n →
      v6.packet_payload_len_loop p at_ end_ 0#usize false ⦃ pl =>
        pl.val = (((findJumboPayload at_.val (Ipv6Walk.seg (wire p.val) at_.val end_.val)).filter
          (fun j => 65535 < j.2)).map Prod.snd).getD 0 ⦄ := by
  have hdone_true : ∀ (at_ r : Usize), v6.packet_payload_len_loop p at_ end_ r true = ok r := by
    intro at_ r; rw [v6.packet_payload_len_loop]; simp
  intro n
  induction n with
  | zero =>
    intro at_ hle hn
    have heq : at_.val = end_.val := by omega
    rw [v6.packet_payload_len_loop]
    have hge : ¬ at_ < end_ := by scalar_tac
    simp only [hge, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
    rw [Ipv6Walk.seg_nil (wire p.val) at_.val end_.val (by omega), findJumboPayload.eq_def]; rfl
  | succ n ih =>
    intro at_ hle hn
    rw [v6.packet_payload_len_loop]
    by_cases hlt : at_ < end_
    · have hltv : at_.val < end_.val := by scalar_tac
      have hcond : ((decide (at_ < end_)) && (decide (¬ false = true))) = true := by
        simp [hlt]
      simp only [hcond, ↓reduceIte]
      have hfitw : end_.val ≤ (wire p.val).length := by rw [wire_length]; exact hend_le
      rw [Ipv6Walk.seg_cons (wire p.val) at_.val end_.val hfitw hltv, findJumboPayload.eq_def]
      obtain ⟨kind, hkind, hkindv⟩ := ok_of_spec (Slice.index_usize_spec p at_ (by omega))
      rw [hkind, bind_ok]
      have hk_eq : ((wire p.val)[at_.val]'(by omega)).toNat = kind.val := by
        unfold wire; simp only [List.getElem_map, hkindv]; rfl
      dsimp only
      rw [hk_eq]
      by_cases hk0 : kind = 0#u8
      · have hk0v : kind.val = 0 := by rw [hk0]; rfl
        simp only [hk0, hk0v, ↓reduceIte]
        obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by clear * - hltv hend_sm; scalar_tac))
        rw [hat1, bind_ok]
        have hat1_eq : at1.val = at_.val + 1 := hat1v
        have hrec := ih at1 (by omega) (by omega)
        simpa [hat1_eq] using hrec
      · have hkn0 : kind.val ≠ 0 := fun e => hk0 (UScalar.eq_of_val_eq e)
        simp only [hk0, hkn0, ↓reduceIte]
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by clear * - hltv hend_sm; scalar_tac))
        rw [hi1, bind_ok]
        have hi1_eq : i1.val = at_.val + 1 := hi1v
        by_cases hge1 : i1 >= end_
        · simp only [hge1, ↓reduceIte, hdone_true, WP.spec_ok]
          have : end_.val ≤ at_.val + 1 := by scalar_tac
          rw [Ipv6Walk.seg_nil (wire p.val) (at_.val + 1) end_.val this]; rfl
        · simp only [hge1, ↓reduceIte]
          have hlt1 : at_.val + 1 < end_.val := by scalar_tac
          rw [Ipv6Walk.seg_cons (wire p.val) (at_.val + 1) end_.val hfitw hlt1, show at_.val + 1 + 1 = at_.val + 2 by omega]
          obtain ⟨len8, hlen8, hlen8v⟩ := ok_of_spec (Slice.index_usize_spec p i1 (by omega))
          rw [hlen8, bind_ok]; simp only [lift, bind_ok]
          have hlen_eq : ((wire p.val)[at_.val + 1]'(by omega)).toNat = len8.val := by
            unfold wire; simp only [List.getElem_map, ← hi1_eq, hlen8v]; rfl
          have hlenU_v : (UScalar.cast .Usize len8 : Usize).val = len8.val := U8.cast_Usize_val_eq len8
          have hlen8_lt : len8.val < 256 := u8_lt len8
          obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 2#usize) (by clear * - hlt1 hend_sm; scalar_tac))
          obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := i2) (y := UScalar.cast .Usize len8) (by clear * - hlt1 hend_sm hi2v hlenU_v hlen8_lt; scalar_tac))
          rw [hi2, bind_ok, hi3, bind_ok]
          have hi2_eq : i2.val = at_.val + 2 := hi2v
          have hi3_eq : i3.val = at_.val + 2 + len8.val := by rw [hi3v, hi2_eq, hlenU_v]
          have hdata_len : (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val).length = end_.val - (at_.val + 2) :=
            Ipv6Walk.seg_length (wire p.val) (at_.val + 2) end_.val hfitw
          rw [hlen_eq]
          by_cases hover : i3 > end_
          · have hoverv : len8.val > (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val).length := by
              rw [hdata_len]
              have : end_.val < i3.val := by scalar_tac
              omega
            simp only [hover, hoverv, ↓reduceIte, hdone_true, WP.spec_ok]; rfl
          · have hnoverv : ¬ len8.val > (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val).length := by
              rw [hdata_len]
              have : i3.val ≤ end_.val := by scalar_tac
              omega
            have hfit_len : at_.val + 2 + len8.val ≤ end_.val := by rw [hdata_len] at hnoverv; omega
            simp only [hover, hnoverv, ↓reduceIte]
            by_cases hk194 : kind = 194#u8
            · have hk194v : kind.val = 194 := by rw [hk194]; rfl
              rw [hk194v]
              simp only [hk194, ↓reduceIte]
              by_cases hlen4 : UScalar.cast .Usize len8 = 4#usize
              · have hlen4v : len8.val = 4 := by rw [← hlenU_v, hlen4]; rfl
                rw [hlen4v]
                simp only [hlen4, ↓reduceIte]
                obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Slice.index_usize_spec p i2 (by omega))
                obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 3#usize) (by clear * - hfit_len hlen4v hend_sm; scalar_tac))
                have hi5_eq : i5.val = at_.val + 3 := hi5v
                obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Slice.index_usize_spec p i5 (by omega))
                obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 4#usize) (by clear * - hfit_len hlen4v hend_sm; scalar_tac))
                have hi7_eq : i7.val = at_.val + 4 := hi7v
                obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec (Slice.index_usize_spec p i7 (by omega))
                obtain ⟨i9, hi9, hi9v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 5#usize) (by clear * - hfit_len hlen4v hend_sm; scalar_tac))
                have hi9_eq : i9.val = at_.val + 5 := hi9v
                obtain ⟨i10, hi10, hi10v⟩ := ok_of_spec (Slice.index_usize_spec p i9 (by omega))
                rw [hi4, bind_ok, hi5, bind_ok, hi6, bind_ok, hi7, bind_ok, hi8, bind_ok, hi9, bind_ok, hi10, bind_ok]
                set n32 : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [i4, i6, i8, i10])
                have hn32_val : n32.val = be32 (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val) 0 := by
                  rw [u32_from_be_bytes_val]
                  change be32 (wire (Array.make 4#usize [i4, i6, i8, i10]).val) 0 = _
                  rw [Ipv6Walk.be32_eq, Ipv6Walk.be32_eq]
                  have hb_at : ∀ (k : Nat) (hk : k < 4), byteAt (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val) k =
                      (p.val[at_.val + 2 + k]'(by show at_.val + 2 + k < p.length; omega)).val := by
                    intro k hk
                    rw [Ipv6Walk.byteAt_seg (wire p.val) (at_.val + 2) end_.val k hfitw]
                    simp only [show at_.val + 2 + k < end_.val by omega, ↓reduceIte]
                    unfold byteAt wire
                    rw [List.getElem?_map, List.getElem?_eq_getElem (by show at_.val + 2 + k < p.length; omega)]
                    rfl
                  have hl0 : byteAt (wire (Array.make 4#usize [i4, i6, i8, i10]).val) 0 = i4.val := rfl
                  have hl1 : byteAt (wire (Array.make 4#usize [i4, i6, i8, i10]).val) 1 = i6.val := rfl
                  have hl2 : byteAt (wire (Array.make 4#usize [i4, i6, i8, i10]).val) 2 = i8.val := rfl
                  have hl3 : byteAt (wire (Array.make 4#usize [i4, i6, i8, i10]).val) 3 = i10.val := rfl
                  rw [Nat.zero_add, hl0, hl1, hl2, hl3, hb_at 0 (by omega), hb_at 1 (by omega), hb_at 2 (by omega), hb_at 3 (by omega)]
                  simp only [hi4v, hi6v, hi8v, hi10v, hi2_eq, hi5_eq, hi7_eq, hi9_eq]
                by_cases hgt65 : n32 > 65535#u32
                · have hgt65v : 65535 < be32 (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val) 0 := by
                    rw [← hn32_val]; scalar_tac
                  simp only [hgt65, ↓reduceIte, hdone_true, WP.spec_ok, Option.filter_some, hgt65v, decide_true, Option.map_some, Option.getD_some]
                  rw [U32.cast_Usize_val_eq, hn32_val]
                · have hle65v : ¬ 65535 < be32 (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val) 0 := by
                    rw [← hn32_val]; scalar_tac
                  simp only [hgt65, ↓reduceIte, hdone_true, WP.spec_ok, Option.filter_some, hle65v, decide_false, Option.map_none, Option.getD_none]; rfl
              · have hlenne4 : len8.val ≠ 4 := fun e => hlen4 (UScalar.eq_of_val_eq (by rw [hlenU_v, e]; rfl))
                simp only [hlen4, hlenne4, ↓reduceIte, hdone_true, WP.spec_ok]; rfl
            · have hk_ne194 : kind.val ≠ 194 := fun e => hk194 (UScalar.eq_of_val_eq e)
              simp only [hk194, hk_ne194, ↓reduceIte]
              obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := 2#usize) (y := UScalar.cast .Usize len8) (by clear * - hlenU_v hlen8_lt; scalar_tac))
              obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := i4) (by clear * - hfit_len hend_sm hi4v hlenU_v; scalar_tac))
              rw [hi4, bind_ok, hat1, bind_ok]
              have hat1_eq : at1.val = at_.val + 2 + len8.val := by rw [hat1v, hi4v, hlenU_v]; omega
              have hdrop_s : (Ipv6Walk.seg (wire p.val) (at_.val + 2) end_.val).drop len8.val =
                  Ipv6Walk.seg (wire p.val) (at_.val + 2 + len8.val) end_.val :=
                Ipv6Walk.seg_drop (wire p.val) (at_.val + 2) end_.val len8.val
              rw [hdrop_s]
              have hrec := ih at1 (by omega) (by omega)
              simpa [hat1_eq] using hrec
    · have hge : end_.val ≤ at_.val := by scalar_tac
      simp only [hlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      rw [Ipv6Walk.seg_nil (wire p.val) at_.val end_.val hge, findJumboPayload.eq_def]; rfl

theorem packet_payload_len_spec (p : Slice U8) (fixed_next : U8) (fixed_pl : U16)
    (h40 : 40 ≤ p.length)
    (hnh : fixed_next.val = v6NextHeader (wire p.val))
    (hpl : fixed_pl.val = v6PayloadLength (wire p.val)) :
    v6.packet_payload_len p fixed_next fixed_pl ⦃ pl =>
      pl.val = v6PacketPayloadLength (wire p.val) ∧
      ((fixed_pl = 0#u16 ∧ fixed_next = 0#u8 ∧ pl = 0#usize) ↔
        (v6PayloadLength (wire p.val) = 0 ∧ v6NextHeader (wire p.val) = nhHopByHop ∧
          (v6ValidJumboField (wire p.val)).isNone = true)) ⦄ := by
  have h40_hdr : v6.HEADER = 40#usize := by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
  have h48_add : v6.HEADER + 8#usize = ok 48#usize := by
    rw [h40_hdr]; obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
    rw [hv, show v = 48#usize from UScalar.eq_of_val_eq hvv]
  have hiff_pl0 : fixed_pl = 0#u16 ↔ v6PayloadLength (wire p.val) = 0 :=
    ⟨fun e => by rw [← hpl, e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [hpl, e]; rfl)⟩
  have hiff_nh0 : fixed_next = 0#u8 ↔ v6NextHeader (wire p.val) = nhHopByHop :=
    ⟨fun e => by rw [← hnh, e]; rfl, fun e => UScalar.eq_of_val_eq (by rw [hnh, e]; rfl)⟩
  unfold v6.packet_payload_len
  rw [h48_add, bind_ok]
  by_cases hfast : (((fixed_pl != 0#u16) || (fixed_next != 0#u8)) || (Slice.len p < 48#usize)) = true
  · simp only [hfast, ↓reduceIte, WP.spec_ok]
    have hcast : (UScalar.cast .Usize fixed_pl : Usize).val = v6PayloadLength (wire p.val) := by
      rw [U16.cast_Usize_val_eq, hpl]
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hfast
    rcases hfast with (hpl_ne | hnh_ne) | hlt48
    · have hpl_nz : v6PayloadLength (wire p.val) ≠ 0 := fun e => hpl_ne (hiff_pl0.mpr e)
      refine ⟨by rw [hcast]; unfold v6PacketPayloadLength; simp [hpl_nz],
        ⟨fun ⟨e, _, _⟩ => absurd e hpl_ne, fun ⟨e, _, _⟩ => absurd e hpl_nz⟩⟩
    · have hnh_nz : v6NextHeader (wire p.val) ≠ nhHopByHop := fun e => hnh_ne (hiff_nh0.mpr e)
      have hvj : v6ValidJumboField (wire p.val) = none := by
        unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => hnh_nz h.1)]; rfl
      refine ⟨by rw [hcast]; unfold v6PacketPayloadLength; by_cases hz : v6PayloadLength (wire p.val) = 0 <;> simp [hz, hvj],
        ⟨fun ⟨_, e, _⟩ => absurd e hnh_ne, fun ⟨_, e, _⟩ => absurd e hnh_nz⟩⟩
    · have hlt48v : p.length < 48 := by scalar_tac
      have hvj : v6ValidJumboField (wire p.val) = none := by
        unfold v6ValidJumboField v6JumboField
        have : ¬ (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by rw [wire_length]; show ¬ p.length ≥ _; omega
        rw [v6_if_f (fun h => this h.2)]; rfl
      refine ⟨by rw [hcast]; unfold v6PacketPayloadLength; by_cases hz : v6PayloadLength (wire p.val) = 0 <;> simp [hz, hvj], ?_⟩
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨hiff_pl0.mp h1, hiff_nh0.mp h2, by simp [hvj]⟩
      · rintro ⟨h1, h2, _⟩
        exact ⟨hiff_pl0.mpr h1, hiff_nh0.mpr h2, UScalar.eq_of_val_eq (by rw [hcast, h1]; rfl)⟩
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff] at hfast
    obtain ⟨⟨hpl0_u, hnh0_u⟩, hge48_n⟩ := hfast
    have hpl0 : v6PayloadLength (wire p.val) = 0 := hiff_pl0.mp hpl0_u
    have hnh0 : v6NextHeader (wire p.val) = nhHopByHop := hiff_nh0.mp hnh0_u
    have hge48 : 48 ≤ p.length := by scalar_tac
    have h41_add : v6.HEADER + 1#usize = ok 41#usize := by
      rw [h40_hdr]; obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := 1#usize) (by scalar_tac))
      rw [hv, show v = 41#usize from UScalar.eq_of_val_eq hvv]
    rw [h41_add, bind_ok]
    obtain ⟨b41, hb41, hb41v⟩ := ok_of_spec (Slice.index_usize_spec p 41#usize (by change 41 < p.length; omega))
    rw [hb41, bind_ok]; simp only [lift, bind_ok]
    have hb41_byte : byteAt (wire p.val) 41 = b41.val := by
      unfold byteAt wire; rw [List.getElem?_map, List.getElem?_eq_getElem (by show 41 < p.length; omega), hb41v]; rfl
    have hb41_u : (UScalar.cast .Usize b41 : Usize).val = b41.val := U8.cast_Usize_val_eq b41
    have hb41_lt : b41.val < 256 := u8_lt b41
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast .Usize b41) (y := 1#usize) (by clear * - hb41_u hb41_lt; scalar_tac))
    obtain ⟨hbh_len, hhbh, hhbhv⟩ := ok_of_spec (UScalar.mul_spec (x := i5) (y := 8#usize) (by clear * - hb41_u hb41_lt hi5v; scalar_tac))
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec (UScalar.add_spec (x := v6.HEADER) (y := hbh_len) (by rw [h40_hdr]; clear * - hb41_u hb41_lt hi5v hhbhv; scalar_tac))
    rw [hi5, bind_ok, hhbh, bind_ok, hi7, bind_ok]
    have hi7_val : i7.val = 48 + 8 * byteAt (wire p.val) 41 := by
      rw [hi7v, h40_hdr, hhbhv, hi5v, hb41_u, hb41_byte]; change 40 + (b41.val + 1) * 8 = 48 + 8 * b41.val; omega
    by_cases hlt_i7 : Slice.len p < i7
    · simp only [hlt_i7, ↓reduceIte, WP.spec_ok]
      have hlt_v : p.length < 48 + 8 * byteAt (wire p.val) 41 := by rw [← hi7_val]; scalar_tac
      have hvj : v6ValidJumboField (wire p.val) = none := by
        unfold v6ValidJumboField v6JumboField
        have : ¬ (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by rw [wire_length]; show ¬ p.length ≥ _; omega
        rw [v6_if_f (fun h => this h.2)]; rfl
      refine ⟨by unfold v6PacketPayloadLength; simp [hpl0, hvj],
        ⟨fun _ => ⟨hpl0, hnh0, by simp [hvj]⟩, fun _ => ⟨hpl0_u, hnh0_u, trivial⟩⟩⟩
    · simp only [hlt_i7, ↓reduceIte]
      have hge_v : 48 + 8 * byteAt (wire p.val) 41 ≤ p.length := by rw [← hi7_val]; scalar_tac
      have h42_add : v6.HEADER + 2#usize = ok 42#usize := by
        rw [h40_hdr]; obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := 2#usize) (by scalar_tac))
        rw [hv, show v = 42#usize from UScalar.eq_of_val_eq hvv]
      rw [h42_add, bind_ok]
      refine WP.spec_mono (packet_payload_len_loop_spec p i7 (by omega) (by rw [hi7_val, hb41_byte]; omega)
        (i7.val - 42) 42#usize (by show 42 ≤ i7.val; omega) (by simp)) ?_
      intro pl hpl_loop
      have hvj_eq : v6ValidJumboField (wire p.val) =
          (findJumboPayload 42 (Ipv6Walk.seg (wire p.val) 42 i7.val)).filter (fun j => 65535 < j.2) := by
        unfold v6ValidJumboField v6JumboField
        have hlen_w : (wire p.val).length ≥ 48 + 8 * byteAt (wire p.val) 41 := by rw [wire_length]; exact hge_v
        simp only [hnh0, hlen_w, nhHopByHop, and_self, ↓reduceIte]
        congr 2
        rw [Ipv6Walk.slice_seg, hi7_val]; congr 1; omega
      have hpl_eq : pl.val = v6PacketPayloadLength (wire p.val) := by
        unfold v6PacketPayloadLength; rw [v6_if_t hpl0, hvj_eq]; exact hpl_loop
      refine ⟨hpl_eq, ?_⟩
      constructor
      · rintro ⟨_, _, hplz⟩
        refine ⟨hpl0, hnh0, ?_⟩
        cases hv : v6ValidJumboField (wire p.val) with
        | none => rfl
        | some j =>
          have hj_gt : 65535 < j.2 := by
            unfold v6ValidJumboField at hv
            cases hf : v6JumboField (wire p.val) with
            | none => rw [hf] at hv; cases hv
            | some x =>
              rw [hf] at hv; simp only [Option.filter_some] at hv
              split at hv <;> simp_all
          have h0 : pl.val = 0 := by rw [hplz]; rfl
          rw [hpl_eq] at h0; unfold v6PacketPayloadLength at h0
          rw [v6_if_t hpl0, hv] at h0; simp at h0; omega
      · rintro ⟨_, _, hisn⟩
        have hv : v6ValidJumboField (wire p.val) = none := Option.isNone_iff_eq_none.mp hisn
        refine ⟨hpl0_u, hnh0_u, UScalar.eq_of_val_eq ?_⟩
        rw [hpl_eq]; unfold v6PacketPayloadLength; simp [hpl0, hv]

end IpLayerV6
