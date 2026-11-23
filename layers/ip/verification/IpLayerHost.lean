import IpLayerWire

/-! # The IP layer's host configuration and routing, in `rfc/ip`'s terms

Reads `HostConfig` (`hostOf`) off the layer's `Config` and configured address
lists `e4 : List Cidr4`, `e6 : List Cidr6`, proves `HostConfig.Valid` under
`ConfigOk`, and proves exact functional specifications for `mask4`, `mask6`,
`payload_limits`, `Host.holds4`, `Host.holds6`, `v6.Host.own6`,
`Host.next_hop4`, `Host.route4`, and `Host.next_hop6`, plus their relation to
`rfc/ip`'s `FirstHop` and `CacheAfterSend`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerHost

/-! ## Masks, broadcasts, solicited-node groups, and `hostOf` -/

/-- The 32-bit mask of a prefix of `k` bits, as `mask4` computes it. -/
def maskOf (k : Nat) : BitVec 32 :=
  if k = 0 then 0#32 else if k ≥ 32 then BitVec.allOnes 32 else BitVec.allOnes 32 <<< (32 - k)

/-- The 128-bit mask of a prefix of `k` bits, as `mask6` computes it. -/
def mask6Of (k : Nat) : BitVec 128 :=
  if k = 0 then 0#128 else if k ≥ 128 then BitVec.allOnes 128 else BitVec.allOnes 128 <<< (128 - k)

/-- The directed broadcast of an IPv4 CIDR (prefixes shorter than 31 bits). -/
def directed (e : Cidr4) : BitVec 32 :=
  (e.address.bv &&& maskOf e.«prefix».val) ||| ~~~(maskOf e.«prefix».val)

/-- `ff01::1`, the interface-local all-nodes group (RFC 4291 2.7.1). -/
def allNodes1 : List UInt8 := [255, 1] ++ List.replicate 13 0 ++ [1]

/-- `ff02::1`, the link-local all-nodes group (RFC 4291 2.7.1). -/
def allNodes2 : List UInt8 := [255, 2] ++ List.replicate 13 0 ++ [1]

/-- The solicited-node multicast group of an IPv6 address (RFC 4291 2.7.1). -/
def solicitedOf (a : U128) : List UInt8 :=
  [255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] ++ (natBytes 16 a.val).drop 13

/-- The `rfc/ip` `HostConfig` of a layer with configuration `c` and configured
addresses `e4` (IPv4) and `e6` (IPv6). -/
def hostOf (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) : HostConfig where
  local4 := fun a => e4.any (fun e => a == natBytes 4 e.address.val)
  broadcast4 := fun a => e4.any (fun e =>
    decide (e.«prefix».val < 31) && a == natBytes 4 (directed e).toNat)
  groups4 := fun a => a == [224, 0, 0, 1]
  own6 := fun a => e6.any (fun e => a == natBytes 16 e.address.val)
  anycast6 := fun _ => false
  groups6 := fun a => a == allNodes1 || a == allNodes2 || e6.any (fun e => a == solicitedOf e.address)
  upper4 := fun n => decide (n ≠ 1)
  upper6 := fun n => decide (n ≠ 58 ∧ n ≠ 50 ∧ n ≠ 51)
  upperHeader := fun n => if n = 58 then 4 else if n = 17 then 8 else if n = 6 then 20 else 0
  knownOption6 := fun _ => false
  mask4 := fun a =>
    match e4.find? (fun e => a == natBytes 4 e.address.val) with
    | some e => maskOf e.«prefix».val
    | none => BitVec.allOnes 32
  onLink6 := fun a => e6.any (fun e =>
    (BitVec.ofNat 128 (beNat a 0 16) &&& mask6Of e.«prefix».val) ==
      (e.address.bv &&& mask6Of e.«prefix».val))
  gateways4 := if c.gateway4 = 0#u32 then [] else [natBytes 4 c.gateway4.val]
  gateways6 := if c.gateway6 = 0#u128 then [] else [natBytes 16 c.gateway6.val]
  mtu4 := c.mtu.val
  mtu6 := c.mtu.val
  emtu4 := max 576 c.mtu.val
  emtu6 := max 1500 c.mtu.val
  timeout4 := max 1 c.reassembly_timeout_ms.val
  mdl := max 120000 (max 1 c.reassembly_timeout_ms.val)
  defaultTtl := c.hop_limit.val
  defaultHopLimit := c.hop_limit.val
  unreachable6 := true
  discover4 := false
  discover6 := false

/-- The host choices fixed by `layers/ip`: no ICMP Timestamp (RFC 1122 3.2.2.8),
IPv4 Timestamp option validation (RFC 1122 3.2.1.8 (e)),
no extra ICMPv6 type handlers, and `BURST = 10`, `PER_SECOND = 10` (RFC 4443
2.4 (f)). -/
def ipChoices : Whole.Choices where
  timestamps := false
  timestampOption := true
  recognizes6 := fun _ => false
  burst := 10
  perSecond := 10

/-- Configuration facts a well-configured `Ip` host meets:
* MTU is 1280 (RFC 8200 5 minimum; without IPv6 PMTUD, RFC 8201 1 requires
  sending at most 1280 octets);
* positive default TTL/hop limit (RFC 1122 3.2.1.7);
* valid IPv4 addresses (not 0/8, 127/8, ≥ 224/4, not any configured directed
  broadcast, prefix ≤ 32);
* valid IPv6 addresses (prefix ≤ 128, unicast, non-unspecified, non-loopback),
  with at least one usable IPv6 unicast address (RFC 4291 2.8, RFC 4443 2.2). -/
def ConfigOk (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) : Prop :=
  c.mtu.val = 1280 ∧
  0 < c.hop_limit.val ∧
  (∀ e ∈ e4, e.«prefix».val ≤ 32 ∧
    e.address.val / 16777216 ≠ 0 ∧ e.address.val / 16777216 ≠ 127 ∧
    e.address.val / 16777216 < 224 ∧
    ∀ f ∈ e4, f.«prefix».val < 31 → e.address.val ≠ (directed f).toNat) ∧
  (∀ e ∈ e6, e.«prefix».val ≤ 128 ∧
    e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1) ∧
  e6 ≠ []

theorem hostOf_valid (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (hok : ConfigOk c e4 e6) : (hostOf c e4 e6).Valid := by
  obtain ⟨hmtu, httl, hv4, hv6, hne6⟩ := hok
  refine
    { mtu4 := by simp [hostOf, hmtu]
      mtu6 := by simp [hostOf, hmtu]
      emtu4 := by simp [hostOf, hmtu]
      emtu6 := by simp [hostOf, hmtu]
      timeout4 := by simp [hostOf]
      gateways := ⟨?_, ?_⟩
      mdl := by simp [hostOf]
      ttl := ⟨httl, by have := u8_lt c.hop_limit; simp only [hostOf]; omega⟩
      hopLimit := by have := u8_lt c.hop_limit; simp only [hostOf]; omega
      icmpHeader := rfl
      udpHeader := rfl
      tcpHeader := rfl
      local4 := ?_
      own6 := ?_
      source6 := ?_
      oldMtu := fun cur tot hdr h => by
        -- `legacyMtu` is `HostConfig`'s default; verify via `List.find?` properties
        unfold hostOf legacyMtu
        simp only []
        cases hf : ([65535, 32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296, 68].find?
            (fun n => decide (n < min cur (if cur ≤ tot then tot - hdr else tot)))) with
        | none => simp; omega
        | some v =>
          have hmem := List.mem_of_find?_eq_some hf
          have hpred := List.find?_some hf
          simp only [decide_eq_true_eq] at hpred
          simp only [Option.getD_some]
          have h68 : 68 ≤ v := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          omega
      oldMtuDescends := fun cur tot hdr h => by
        unfold hostOf legacyMtu
        simp only []
        cases hf : ([65535, 32000, 17914, 8166, 4352, 2002, 1492, 1006, 508, 296, 68].find?
            (fun n => decide (n < min cur (if cur ≤ tot then tot - hdr else tot)))) with
        | none => simp; omega
        | some v =>
          have hpred := List.find?_some hf
          simp only [decide_eq_true_eq] at hpred
          simp only [Option.getD_some]
          omega
      allNodes6 := by simp [hostOf, allNodes1, allNodes2]
      solicitedNodes6 := fun a ha _ => by
        simp only [hostOf, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at ha ⊢
        obtain ⟨e, he, rfl⟩ := ha
        exact Or.inr ⟨e, he, rfl⟩ }
  · intro g hg
    unfold hostOf at hg
    split_ifs at hg <;> simp_all [length_natBytes]
  · intro g hg
    unfold hostOf at hg
    split_ifs at hg <;> simp_all [length_natBytes]
  · intro a ha
    simp only [hostOf, List.any_eq_true, beq_iff_eq] at ha
    obtain ⟨e, he, rfl⟩ := ha
    obtain ⟨_, h0, h127, h224, hnb⟩ := hv4 e he
    refine ⟨length_natBytes 4 _, by rw [byte0_natBytes4 _ (u32_lt _)]; exact h0,
      by rw [byte0_natBytes4 _ (u32_lt _)]; exact h127,
      by rw [byte0_natBytes4 _ (u32_lt _)]; exact h224, ?_⟩
    simp only [hostOf, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
    intro f hf hfp heq
    exact hnb f hf hfp (natBytes4_inj _ _ (u32_lt _) (BitVec.isLt _) heq)
  · intro a ha
    simp only [hostOf, List.any_eq_true, beq_iff_eq] at ha
    obtain ⟨e, he, rfl⟩ := ha
    obtain ⟨_, hnm, hnz, _⟩ := hv6 e he
    refine ⟨length_natBytes 16 _, by rw [byte0_natBytes16 _ (u128_lt _)]; exact hnm, ?_⟩
    rw [List.all_eq_false]
    by_contra hall
    push Not at hall
    have hzero : natBytes 16 e.address.val = List.replicate 16 (0 : UInt8) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      have hz := hall _ (List.getElem_mem hi)
      simp only [beq_iff_eq] at hz
      rw [hz, List.getElem_replicate]
    rw [show List.replicate 16 (0 : UInt8) = natBytes 16 0 by decide] at hzero
    exact hnz (natBytes16_inj _ _ (u128_lt _) (by norm_num) hzero)
  · cases he6 : e6 with
    | nil => exact absurd he6 hne6
    | cons e rest =>
      have he : e ∈ e6 := by rw [he6]; exact List.mem_cons_self
      obtain ⟨_, hnm, hnz, hnl⟩ := hv6 e he
      refine ⟨natBytes 16 e.address.val, length_natBytes 16 _, ?_,
        by rw [byte0_natBytes16 _ (u128_lt _)]; exact hnm, rfl, ?_, ?_⟩
      · simp only [hostOf, List.any_eq_true, beq_iff_eq]; exact ⟨e, List.mem_cons_self, rfl⟩
      · rw [List.all_eq_false]
        by_contra hall
        push Not at hall
        have hzero : natBytes 16 e.address.val = List.replicate 16 (0 : UInt8) := by
          apply List.ext_getElem (by simp)
          intro i hi _
          have hz := hall _ (List.getElem_mem hi)
          simp only [beq_iff_eq] at hz
          rw [hz, List.getElem_replicate]
        rw [show List.replicate 16 (0 : UInt8) = natBytes 16 0 by decide] at hzero
        exact hnz (natBytes16_inj _ _ (u128_lt _) (by norm_num) hzero)
      · intro hloop
        have h1 : List.replicate 15 (0 : UInt8) ++ [1] = natBytes 16 1 := by decide
        rw [h1] at hloop
        exact hnl (natBytes16_inj _ _ (u128_lt _) (by norm_num) hloop)

/-! ## `mask4`, `mask6`, and `payload_limits` -/

theorem mask4_spec (p : U8) :
    mask4 p ⦃ r => r.bv = maskOf p.val ⦄ := by
  unfold mask4 maskOf
  by_cases h0 : p = 0#u8
  · simp [h0, WP.spec_ok]
  · have hv0 : p.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp only [h0, hv0, ↓reduceIte]
    by_cases h32 : p >= 32#u8
    · have hv32 : 32 ≤ p.val := by scalar_tac
      simp only [h32, hv32, ↓reduceIte, WP.spec_ok]
      rfl
    · have hv32 : ¬ 32 ≤ p.val := by scalar_tac
      simp only [h32, hv32, ↓reduceIte]
      step as ⟨i, hi, _⟩
      step as ⟨r, _, hrbv⟩
      exact Eq.trans hrbv (by rw [hi]; rfl)

theorem mask6_spec (p : U8) :
    mask6 p ⦃ r => r.bv = mask6Of p.val ⦄ := by
  unfold mask6 mask6Of
  by_cases h0 : p = 0#u8
  · simp [h0, WP.spec_ok]
  · have hv0 : p.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp only [h0, hv0, ↓reduceIte]
    by_cases h128 : p >= 128#u8
    · have hv128 : 128 ≤ p.val := by scalar_tac
      simp only [h128, hv128, ↓reduceIte, WP.spec_ok]
      rfl
    · have hv128 : ¬ 128 ≤ p.val := by scalar_tac
      simp only [h128, hv128, ↓reduceIte]
      step as ⟨i, hi, _⟩
      step as ⟨r, _, hrbv⟩
      exact Eq.trans hrbv (by rw [hi]; rfl)

theorem payload_limits_1280 :
    payload_limits 1280#usize = ok (1260#u32, 1240#u32) := by
  have h : payload_limits 1280#usize ⦃ p => p = (1260#u32, 1240#u32) ⦄ := by
    unfold payload_limits v4.HEADER v6.HEADER LENGTH_MAX fictionet_proto_ip.ipv4.HEADER_MIN
      fictionet_proto_ip.ipv6.HEADER fictionet_interface_datagrams.length
    simp only [lift, bind_ok]
    generalize hfour : core.num.Usize.saturating_sub 1280#usize 20#usize = four
    generalize hsix : core.num.Usize.saturating_sub 1280#usize 40#usize = six
    have hs4 : four.val = 1260 := by
      rw [← hfour, CodecMeaning.usize_sat_sub_val]; rfl
    have hs6 : six.val = 1240 := by
      rw [← hsix, CodecMeaning.usize_sat_sub_val]; rfl
    step as ⟨i, hi⟩
    have hmax32 : (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val = 4294967295 := by
      rw [UScalar.cast_val_eq]
      have h1 : core.num.U32.MAX.val = 4294967295 := rfl
      rw [h1]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    have hlt4 : four < i := by scalar_tac
    have hle4 : ¬ four > UScalar.cast UScalarTy.Usize core.num.U32.MAX := by
      show ¬ four.val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val; omega
    have hlt6 : six < 65535#usize := by scalar_tac
    have hle6 : ¬ six > UScalar.cast UScalarTy.Usize core.num.U32.MAX := by
      show ¬ six.val > (UScalar.cast UScalarTy.Usize core.num.U32.MAX : Usize).val; omega
    simp only [hlt4, hle4, hlt6, hle6, ↓reduceIte, bind_ok, WP.spec_ok]
    exact Prod.ext
      (UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, hs4]; rfl))
      (UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq, hs6]; rfl))
  obtain ⟨p, hp, rfl⟩ := ok_of_spec h
  exact hp

/-! ## `Host` loop specifications -/

theorem holds4_loop_spec (len : Usize) (addr : U32) (s : Slice Cidr4) (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n →
      Host.holds4_loop len addr s k ⦃ b =>
        b = ((s.val.take len.val).drop k.val).any (fun c => decide (c.address = addr)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [Host.holds4_loop]
    have hge : ¬ k < len := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok]
    have : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    rw [this]; rfl
  | succ n ih =>
    intro k hk
    rw [Host.holds4_loop]
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < s.length := by scalar_tac
      have hkl : k.val < (s.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (s.val.take len.val).drop k.val =
          s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec s k hklt as ⟨c, hc⟩
      by_cases heq : c.address = addr
      · simp only [heq, ↓reduceIte, WP.spec_ok]
        rw [hdrop, List.any_cons, ← hc, heq]; simp
      · simp only [heq, ↓reduceIte]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 (by omega))
        intro b hb
        rw [hb, hdrop, List.any_cons, ← hc, hat1]
        simp [heq]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : (s.val.take len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
      rw [this]; rfl

theorem holds4_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (addr : U32) :
    Host.holds4 mem h addr ⦃ b =>
      b = (s4.val.take h.v4_len.val).any (fun c => decide (c.address = addr)) ⦄ := by
  unfold Host.holds4
  rw [href]; simp only [bind_ok]
  have := holds4_loop_spec h.v4_len addr s4 hle h.v4_len.val 0#usize (by simp)
  simpa using this

theorem holds6_loop_spec (len : Usize) (addr : U128) (s : Slice Cidr6) (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n →
      Host.holds6_loop len addr s k ⦃ b =>
        b = ((s.val.take len.val).drop k.val).any (fun c => decide (c.address = addr)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [Host.holds6_loop]
    have hge : ¬ k < len := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok]
    have : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    rw [this]; rfl
  | succ n ih =>
    intro k hk
    rw [Host.holds6_loop]
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < s.length := by scalar_tac
      have hkl : k.val < (s.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (s.val.take len.val).drop k.val =
          s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec s k hklt as ⟨c, hc⟩
      by_cases heq : c.address = addr
      · simp only [heq, ↓reduceIte, WP.spec_ok]
        rw [hdrop, List.any_cons, ← hc, heq]; simp
      · simp only [heq, ↓reduceIte]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 (by omega))
        intro b hb
        rw [hb, hdrop, List.any_cons, ← hc, hat1]
        simp [heq]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : (s.val.take len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
      rw [this]; rfl

theorem holds6_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (addr : U128) :
    Host.holds6 mem h addr ⦃ b =>
      b = (s6.val.take h.v6_len.val).any (fun c => decide (c.address = addr)) ⦄ := by
  unfold Host.holds6
  rw [href]; simp only [bind_ok]
  have := holds6_loop_spec h.v6_len addr s6 hle h.v6_len.val 0#usize (by simp)
  simpa using this

theorem own6_loop_spec (len : Usize) (addr : U128) (s : Slice Cidr6) (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n →
      v6.Host.own6_loop len addr s k ⦃ b =>
        b = ((s.val.take len.val).drop k.val).any (fun c => decide (c.address = addr)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [v6.Host.own6_loop]
    have hge : ¬ k < len := by scalar_tac
    simp only [hge, ↓reduceIte, WP.spec_ok]
    have : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    rw [this]; rfl
  | succ n ih =>
    intro k hk
    rw [v6.Host.own6_loop]
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < s.length := by scalar_tac
      have hkl : k.val < (s.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (s.val.take len.val).drop k.val =
          s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec s k hklt as ⟨c, hc⟩
      by_cases heq : c.address = addr
      · simp only [heq, ↓reduceIte, WP.spec_ok]
        rw [hdrop, List.any_cons, ← hc, heq]; simp
      · simp only [heq, ↓reduceIte]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 (by omega))
        intro b hb
        rw [hb, hdrop, List.any_cons, ← hc, hat1]
        simp [heq]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : (s.val.take len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
      rw [this]; rfl

theorem own6_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (addr : U128) :
    v6.Host.own6 mem h addr ⦃ b =>
      b = (s6.val.take h.v6_len.val).any (fun c => decide (c.address = addr)) ⦄ := by
  unfold v6.Host.own6
  rw [href]; simp only [bind_ok]
  have := own6_loop_spec h.v6_len addr s6 hle h.v6_len.val 0#usize (by simp)
  simpa using this

/-! ## `next_hop4` and `next_hop6` -/

/-- Pure model of `Host.next_hop4_loop` on the remaining prefix list. -/
def hop4Loop (gw : U32) (dst : U32) : List Cidr4 → Option U32
  | [] => if gw = 0#u32 then none else some gw
  | c :: rest =>
    if (c.address.bv &&& maskOf c.«prefix».val) = (dst.bv &&& maskOf c.«prefix».val) then
      if (dst.bv ||| maskOf c.«prefix».val) = BitVec.allOnes 32 then some core.num.U32.MAX
      else some dst
    else hop4Loop gw dst rest

/-- Pure model of `Host.next_hop4`. -/
def hop4Of (gw : U32) (e4 : List Cidr4) (dst : U32) : Option U32 :=
  if dst = core.num.U32.MAX then some core.num.U32.MAX
  else if dst.val / 2 ^ 28 = 14 then some dst
  else hop4Loop gw dst e4

theorem next_hop4_v4_at_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (len : Usize) (r4 : R4) (dst : U32) (now : U64) (s : Slice Cidr4)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n →
      Host.next_hop4_v4_at_loop mem c len r4 0#usize dst now s k ⦃ r =>
        r = hop4Loop c.gateway4 dst ((s.val.take len.val).drop k.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [Host.next_hop4_v4_at_loop]
    have hge : ¬ k < len := by scalar_tac
    have hr0 : ¬ (0#usize > 0#usize) := by scalar_tac
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp only [hge, hr0, ↓reduceIte, hnil, hop4Loop]
    by_cases hg : c.gateway4 = 0#u32
    · simp [hg, WP.spec_ok]
    · simp only [hg, ↓reduceIte, WP.spec_ok]
  | succ n ih =>
    intro k hk
    rw [Host.next_hop4_v4_at_loop]
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < s.length := by scalar_tac
      have hkl : k.val < (s.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (s.val.take len.val).drop k.val =
          s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec s k hklt as ⟨cidr, hcidr⟩
      step with mask4_spec cidr.«prefix» as ⟨mask, hmask⟩
      simp only [lift, bind_ok]
      have hbv1 : (cidr.address &&& mask).bv = cidr.address.bv &&& maskOf cidr.«prefix».val := by
        rw [← hmask]; rfl
      have hbv2 : (dst &&& mask).bv = dst.bv &&& maskOf cidr.«prefix».val := by
        rw [← hmask]; rfl
      have heq_iff : (cidr.address &&& mask) = (dst &&& mask) ↔
          (cidr.address.bv &&& maskOf cidr.«prefix».val) = (dst.bv &&& maskOf cidr.«prefix».val) := by
        rw [← hbv1, ← hbv2]
        exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
      rw [hdrop, hop4Loop, ← hcidr]
      by_cases hm : (cidr.address &&& mask) = (dst &&& mask)
      · have hm' := heq_iff.mp hm
        simp only [hm, hm', ↓reduceIte]
        have hbv3 : (dst ||| mask).bv = dst.bv ||| maskOf cidr.«prefix».val := by
          rw [← hmask]; rfl
        have hmax_iff : (dst ||| mask) = core.num.U32.MAX ↔
            (dst.bv ||| maskOf cidr.«prefix».val) = BitVec.allOnes 32 := by
          rw [← hbv3]
          exact ⟨fun h => by rw [h]; rfl,
            fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
        by_cases hbc : (dst ||| mask) = core.num.U32.MAX
        · have hbc' := hmax_iff.mp hbc
          simp only [hbc, hbc', ↓reduceIte, WP.spec_ok]
        · have hbc' : ¬ (dst.bv ||| maskOf cidr.«prefix».val) = BitVec.allOnes 32 :=
            fun e => hbc (hmax_iff.mpr e)
          simp only [hbc, hbc', ↓reduceIte, WP.spec_ok]
      · have hm' : ¬ (cidr.address.bv &&& maskOf cidr.«prefix».val) =
            (dst.bv &&& maskOf cidr.«prefix».val) := fun e => hm (heq_iff.mpr e)
        simp only [hm, hm', ↓reduceIte]
        step as ⟨at1, hat1⟩
        simpa [hat1] using ih at1 (by omega)
    · have hnil : (s.val.take len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hr0 : ¬ (0#usize > 0#usize) := by scalar_tac
      simp only [hlt, hr0, ↓reduceIte, hnil, hop4Loop]
      by_cases hg : c.gateway4 = 0#u32
      · simp [hg, WP.spec_ok]
      · simp only [hg, ↓reduceIte, WP.spec_ok]

theorem next_hop4_v4_at_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (hr4 : h.routes4_len = 0#usize) (dst : U32) (now : U64) :
    Host.next_hop4_v4_at mem h dst now ⦃ r =>
      r = hop4Of h.config.gateway4 (s4.val.take h.v4_len.val) dst ⦄ := by
  unfold Host.next_hop4_v4_at hop4Of
  by_cases hm : dst = core.num.U32.MAX
  · simp only [hm, ↓reduceIte, WP.spec_ok]
  · simp only [hm, ↓reduceIte]
    step as ⟨sh, hsh⟩
    have hshv : sh.val = dst.val / 2 ^ 28 := by rw [hsh, Nat.shiftRight_eq_div_pow]
    by_cases h14 : sh = 14#u32
    · have h14' : dst.val / 2 ^ 28 = 14 := by rw [← hshv, h14]; rfl
      simp only [h14, h14', ↓reduceIte, WP.spec_ok]
    · have h14' : dst.val / 2 ^ 28 ≠ 14 := fun e =>
        h14 (UScalar.eq_of_val_eq (by rw [hshv, e]; rfl))
      simp only [h14, h14', ↓reduceIte, href, bind_ok, hr4]
      have := next_hop4_v4_at_loop_spec mem h.config h.v4_len h.routes4 dst now s4 hle h.v4_len.val 0#usize (by simp)
      simpa using this

theorem next_hop4_v4_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (hr4 : h.routes4_len = 0#usize) (dst : U32) :
    Host.next_hop4_v4 mem h dst ⦃ r =>
      r = hop4Of h.config.gateway4 (s4.val.take h.v4_len.val) dst ⦄ :=
  next_hop4_v4_at_spec mem h s4 href hle hr4 dst h.now

theorem next_hop4_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (hr4 : h.routes4_len = 0#usize) (dst : U32) :
    Host.next_hop4 mem h dst ⦃ r =>
      r = (hop4Of h.config.gateway4 (s4.val.take h.v4_len.val) dst).map
        (fun y => .V4 (core.num.U32.to_be_bytes y)) ⦄ := by
  unfold Host.next_hop4
  step with next_hop4_v4_spec mem h s4 href hle hr4 dst as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp [WP.spec_ok]
  | some hop => simp only [(addrOf_v4 hop).1, bind_ok, WP.spec_ok, Option.map_some]

/-- Pure model of `Host.next_hop6`. -/
def hop6Of (gw : U128) (e6 : List Cidr6) (dst : U128) : Option U128 :=
  if dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
      e6.any (fun c => (c.address.bv &&& mask6Of c.«prefix».val) == (dst.bv &&& mask6Of c.«prefix».val))
  then some dst
  else if gw = 0#u128 then none else some gw

theorem next_hop6_at_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (len : Usize) (r6 : R6) (dst : U128) (now : U64) (s : Slice Cidr6)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize), len.val - k.val ≤ n →
      Host.next_hop6_at_loop mem c len r6 0#usize dst now s k ⦃ r =>
        r = (if ((s.val.take len.val).drop k.val).any
            (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
              (dst.bv &&& mask6Of cidr.«prefix».val))
          then some dst
          else if c.gateway6 = 0#u128 then none else some c.gateway6).map
            (fun y => .V6 (core.num.U128.to_be_bytes y)) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [Host.next_hop6_at_loop]
    have hge : ¬ k < len := by scalar_tac
    have hr0 : ¬ (0#usize > 0#usize) := by scalar_tac
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp only [hge, hr0, ↓reduceIte, hnil, List.any_nil, Bool.false_eq_true]
    by_cases hg : c.gateway6 = 0#u128
    · simp [hg, WP.spec_ok]
    · simp only [hg, ↓reduceIte, (addrOf_v6 c.gateway6).1, bind_ok, WP.spec_ok, Option.map_some]
  | succ n ih =>
    intro k hk
    rw [Host.next_hop6_at_loop]
    by_cases hlt : k < len
    · simp only [hlt, ↓reduceIte]
      have hklt : k.val < s.length := by scalar_tac
      have hkl : k.val < (s.val.take len.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hdrop : (s.val.take len.val).drop k.val =
          s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
        rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
      step with Slice.index_usize_spec s k hklt as ⟨cidr, hcidr⟩
      step with mask6_spec cidr.«prefix» as ⟨mask, hmask⟩
      simp only [lift, bind_ok]
      have hbv1 : (cidr.address &&& mask).bv = cidr.address.bv &&& mask6Of cidr.«prefix».val := by
        rw [← hmask]; rfl
      have hbv2 : (dst &&& mask).bv = dst.bv &&& mask6Of cidr.«prefix».val := by
        rw [← hmask]; rfl
      have heq_iff : (cidr.address &&& mask) = (dst &&& mask) ↔
          (cidr.address.bv &&& mask6Of cidr.«prefix».val) = (dst.bv &&& mask6Of cidr.«prefix».val) := by
        rw [← hbv1, ← hbv2]
        exact ⟨fun h => congrArg UScalar.bv h, fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
      rw [hdrop, List.any_cons, ← hcidr]
      by_cases hm : (cidr.address &&& mask) = (dst &&& mask)
      · have hm' := heq_iff.mp hm
        simp only [hm, hm', beq_self_eq_true, Bool.true_or, ↓reduceIte,
          (addrOf_v6 dst).1, bind_ok, WP.spec_ok, Option.map_some]
      · have hm' : ((cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
            (dst.bv &&& mask6Of cidr.«prefix».val)) = false := by
          simp only [beq_eq_false_iff_ne]
          exact fun e => hm (heq_iff.mpr e)
        simp only [hm, hm', Bool.false_or, ↓reduceIte]
        step as ⟨at1, hat1⟩
        simpa [hat1] using ih at1 (by omega)
    · have hnil : (s.val.take len.val).drop k.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
      have hr0 : ¬ (0#usize > 0#usize) := by scalar_tac
      simp only [hlt, hr0, ↓reduceIte, hnil, List.any_nil, Bool.false_eq_true]
      by_cases hg : c.gateway6 = 0#u128
      · simp [hg, WP.spec_ok]
      · simp only [hg, ↓reduceIte, (addrOf_v6 c.gateway6).1, bind_ok, WP.spec_ok, Option.map_some]

theorem next_hop6_at_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (hr6 : h.routes6_len = 0#usize) (dst : U128) (now : U64) :
    Host.next_hop6_at mem h dst now ⦃ r =>
      r = (hop6Of h.config.gateway6 (s6.val.take h.v6_len.val) dst).map
        (fun y => .V6 (core.num.U128.to_be_bytes y)) ⦄ := by
  unfold Host.next_hop6_at hop6Of
  step as ⟨sh1, hsh1⟩
  have h1v : sh1.val = dst.val / 2 ^ 120 := by rw [hsh1, Nat.shiftRight_eq_div_pow]
  by_cases hm : sh1 = 255#u128
  · have hm' : dst.val / 2 ^ 120 = 255 := by rw [← h1v, hm]; rfl
    simp only [hm, hm', true_or, ↓reduceIte, (addrOf_v6 dst).1, bind_ok, WP.spec_ok, Option.map_some]
  · have hm' : dst.val / 2 ^ 120 ≠ 255 := fun e =>
      hm (UScalar.eq_of_val_eq (by rw [h1v, e]; rfl))
    simp only [hm, hm', false_or, ↓reduceIte]
    step as ⟨sh2, hsh2⟩
    have h2v : sh2.val = dst.val / 2 ^ 118 := by rw [hsh2, Nat.shiftRight_eq_div_pow]
    by_cases hll : sh2 = 1018#u128
    · have hll' : dst.val / 2 ^ 118 = 1018 := by rw [← h2v, hll]; rfl
      simp only [hll, hll', true_or, ↓reduceIte, (addrOf_v6 dst).1, bind_ok, WP.spec_ok,
        Option.map_some]
    · have hll' : dst.val / 2 ^ 118 ≠ 1018 := fun e =>
        hll (UScalar.eq_of_val_eq (by rw [h2v, e]; rfl))
      simp only [hll, hll', false_or, ↓reduceIte, href, bind_ok, hr6]
      have := next_hop6_at_loop_spec mem h.config h.v6_len h.routes6 dst now s6 hle h.v6_len.val 0#usize (by simp)
      simpa using this

theorem next_hop6_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (hr6 : h.routes6_len = 0#usize) (dst : U128) :
    Host.next_hop6 mem h dst ⦃ r =>
      r = (hop6Of h.config.gateway6 (s6.val.take h.v6_len.val) dst).map
        (fun y => .V6 (core.num.U128.to_be_bytes y)) ⦄ :=
  next_hop6_at_spec mem h s6 href hle hr6 dst h.now

/-! ## `direct6` matches `hop6Of` exactly; `HostPaths` invariant -/

theorem direct6_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (dst : U128) :
    direct6 (hostOf c e4 e6) (natBytes 16 dst.val) = true ↔
      (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
        e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
          (dst.bv &&& mask6Of cidr.«prefix».val)) = true) := by
  have hlt := u128_lt dst
  have hb0 : byteAt (natBytes 16 dst.val) 0 = dst.val / 2 ^ 120 := byte0_natBytes16 _ hlt
  have hb1 : byteAt (natBytes 16 dst.val) 1 = dst.val / 2 ^ 112 % 256 := byte1_natBytes16 _ hlt
  have hmc : multicast6 (natBytes 16 dst.val) = true ↔ dst.val / 2 ^ 120 = 255 := by
    simp [multicast6, hb0]
  have hll : ((byteAt (natBytes 16 dst.val) 0 == 254) = true ∧
      (byteAt (natBytes 16 dst.val) 1 / 64 == 2) = true) ↔ dst.val / 2 ^ 118 = 1018 := by
    rw [hb0, hb1]
    simp only [beq_iff_eq]
    have e1 : dst.val / 2 ^ 120 = (dst.val / 2 ^ 118) / 4 := by
      rw [Nat.div_div_eq_div_mul]; rfl
    have e2 : (dst.val / 2 ^ 112 % 256) / 64 = (dst.val / 2 ^ 118) % 4 := by
      have h1 : dst.val / 2 ^ 112 = (dst.val / 2 ^ 118) * 64 + (dst.val / 2 ^ 112) % 64 := by
        have : dst.val / 2 ^ 118 = (dst.val / 2 ^ 112) / 64 := by
          rw [Nat.div_div_eq_div_mul]; rfl
        omega
      omega
    omega
  have hon : (hostOf c e4 e6).onLink6 (natBytes 16 dst.val) = true ↔
      e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
        (dst.bv &&& mask6Of cidr.«prefix».val)) = true := by
    unfold hostOf
    simp only [List.any_eq_true, beq_iff_eq]
    have hbv : BitVec.ofNat 128 (beNat (natBytes 16 dst.val) 0 16) = dst.bv := by
      rw [beNat_natBytes]
      have hpow : (256 : Nat) ^ 16 = 2 ^ 128 := by norm_num
      rw [hpow, Nat.mod_eq_of_lt hlt]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rfl
    simp only [hbv]
    constructor
    · rintro ⟨x, hx, heq⟩; exact ⟨x, hx, heq.symm⟩
    · rintro ⟨x, hx, heq⟩; exact ⟨x, hx, heq.symm⟩
  unfold direct6 onLinkTo6
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  rw [hmc, hll, hon]
  tauto

/-- Routing state invariant: no failed gateways, no PMTU changes, and every
cached route entry names the host's configured nonzero default gateway. -/
def PathsInv (c : Config) (st : HostPaths) : Prop :=
  st.failed = [] ∧ st.paths = [] ∧
  ∀ e ∈ st.routes,
    (e.key.ipv6 = true → c.gateway6 ≠ 0#u128 ∧ e.gateway = natBytes 16 c.gateway6.val) ∧
    (e.key.ipv6 = false → c.gateway4 ≠ 0#u32 ∧ e.gateway = natBytes 4 c.gateway4.val)

theorem pathsInv_initial (c : Config) (st : HostPaths) (h : st.Initial) : PathsInv c st := by
  obtain ⟨hr, hf, _, hp⟩ := h
  exact ⟨hf, hp, fun e he => by simp [hr] at he⟩

theorem firstHop6_of_hop6 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (st : HostPaths)
    (hp : PathsInv c st) (src : List UInt8) (dst : U128) (tos : Nat) :
    match hop6Of c.gateway6 e6 dst with
    | some y =>
      FirstHop (hostOf c e4 e6) st ⟨true, src, natBytes 16 dst.val, tos⟩ (natBytes 16 y.val) ∧
        ∃ st', CacheAfterSend (hostOf c e4 e6) st ⟨true, src, natBytes 16 dst.val, tos⟩
          (natBytes 16 y.val) st' ∧ PathsInv c st'
    | none => ¬ ∃ hop, FirstHop (hostOf c e4 e6) st ⟨true, src, natBytes 16 dst.val, tos⟩ hop := by
  obtain ⟨hf, hpa, hrt⟩ := hp
  have hd := direct6_iff c e4 e6 dst
  unfold hop6Of
  by_cases hdir : dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
      e6.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
        (dst.bv &&& mask6Of cidr.«prefix».val)) = true
  · have hdt : direct (hostOf c e4 e6) true src (natBytes 16 dst.val) = true := by
      simpa [direct] using hd.mpr hdir
    simp only [hdir, ↓reduceIte]
    refine ⟨FirstHop.onLink hdt, st, ⟨rfl, rfl, rfl, fun _ h => Or.inl h, fun h => by simp [hdt] at h⟩,
      ⟨hf, hpa, hrt⟩⟩
  · have hdf : direct (hostOf c e4 e6) true src (natBytes 16 dst.val) = false := by
      cases h : direct (hostOf c e4 e6) true src (natBytes 16 dst.val)
      · rfl
      · exact absurd (hd.mp (by simpa [direct] using h)) hdir
    simp only [hdir, ↓reduceIte]
    by_cases hg : c.gateway6 = 0#u128
    · simp only [hg, ↓reduceIte]
      rintro ⟨hop, hfh⟩
      cases hfh with
      | onLink h => simp [hdf] at h
      | cached e _ found _ =>
        have hmem := List.mem_of_find?_eq_some found
        have hpred := List.find?_some found
        simp only [decide_eq_true_eq] at hpred
        have hgw := (hrt e hmem).1 (by rw [hpred])
        exact hgw.1 hg
      | byDefault g _ _ listed _ =>
        simp [defaultGateways, hostOf, hg] at listed
    · simp only [hg, ↓reduceIte]
      let k : PathKey := ⟨true, src, natBytes 16 dst.val, tos⟩
      have hrep : ∀ g, ¬ Replaceable (hostOf c e4 e6) st true g := by
        intro g hr; exact Bool.noConfusion hr.1
      have hfh : FirstHop (hostOf c e4 e6) st k (natBytes 16 c.gateway6.val) := by
        cases hlook : st.route k with
        | some e =>
          have hmem := List.mem_of_find?_eq_some hlook
          have hpred := List.find?_some hlook
          simp only [decide_eq_true_eq] at hpred
          have hegw : e.gateway = natBytes 16 c.gateway6.val :=
            ((hrt e hmem).1 (by rw [hpred])).2
          rw [← hegw]
          exact FirstHop.cached e hdf hlook (hrep _)
        | none =>
          refine FirstHop.byDefault (natBytes 16 c.gateway6.val) hdf
            (fun e he => by simp [hlook] at he) ?_ (hrep _)
          simp [defaultGateways, hostOf, hg, k]
      let st' : HostPaths := { st with routes := ⟨k, natBytes 16 c.gateway6.val⟩ :: st.routes }
      refine ⟨hfh, st', ⟨rfl, rfl, rfl, fun e he => ?_, fun _ => ?_⟩, ⟨hf, hpa, fun e he => ?_⟩⟩
      · simp only [st', List.mem_cons] at he
        rcases he with rfl | hm
        · exact Or.inr rfl
        · exact Or.inl hm
      · simp [st', HostPaths.route, k]
      · simp only [st', List.mem_cons] at he
        rcases he with rfl | hm
        · exact ⟨fun _ => ⟨hg, rfl⟩, fun h => by simp [k] at h⟩
        · exact hrt e hm

/-! ## `Host.route4` and IPv4 `FirstHop` (single-prefix / non-link-local / non-directed-broadcast) -/

theorem next_hop6_v6_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s6 : Slice Cidr6)
    (href : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (hle : h.v6_len.val ≤ s6.length) (hr6 : h.routes6_len = 0#usize) (src dst : U128) :
    Host.next_hop6_v6 mem h src dst ⦃ r =>
      r = if (s6.val.take h.v6_len.val).any (fun c => decide (c.address = src))
          then hop6Of h.config.gateway6 (s6.val.take h.v6_len.val) dst
          else none ⦄ := by
  unfold Host.next_hop6_v6
  step with holds6_spec mem h s6 href hle src as ⟨b, hb⟩
  rw [← hb]
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  | true =>
    simp only [↓reduceIte]
    step with next_hop6_spec mem h s6 href hle hr6 dst as ⟨o, ho⟩
    cases h6 : hop6Of h.config.gateway6 (s6.val.take h.v6_len.val) dst with
    | none =>
      rw [h6, Option.map_none] at ho
      subst ho; simp only [WP.spec_ok]
    | some y =>
      rw [h6, Option.map_some] at ho
      subst ho
      simp only [lift, bind_ok, WP.spec_ok, Option.some.injEq]
      apply UScalar.eq_of_val_eq
      rw [u128_from_be_bytes_val, u128_to_be_bytes_wire, beNat_natBytes]
      have hlt : y.val < 256 ^ 16 := by have := u128_lt y; norm_num at *; omega
      exact Nat.mod_eq_of_lt hlt

theorem route4_v4_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (hr4 : h.routes4_len = 0#usize)
    (hlast : ∀ d nh, h.last4 = (d, some nh) →
      hop4Of h.config.gateway4 (s4.val.take h.v4_len.val) d = some nh)
    (dst : U32) :
    Host.route4_v4 mem h dst ⦃ r =>
      r = hop4Of h.config.gateway4 (s4.val.take h.v4_len.val) dst ⦄ := by
  unfold Host.route4_v4
  rcases hlast_eq : h.last4 with ⟨last, hop⟩
  cases hop with
  | none => exact next_hop4_v4_spec mem h s4 href hle hr4 dst
  | some nh =>
    change (if ((last = dst) && ((h.routes4_len = 0#usize) || (h.now < h.last4_until))) = true
      then ok (some nh) else Host.next_hop4_v4 mem h dst) ⦃ _ ⦄
    simp only [hr4, decide_true, Bool.true_or, Bool.and_true]
    by_cases heq : last = dst
    · subst heq
      simp only [decide_true, ↓reduceIte, WP.spec_ok]
      exact (hlast last nh hlast_eq).symm
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact next_hop4_v4_spec mem h s4 href hle hr4 dst

theorem route4_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (hr4 : h.routes4_len = 0#usize)
    (hlast : ∀ d nh, h.last4 = (d, some nh) →
      hop4Of h.config.gateway4 (s4.val.take h.v4_len.val) d = some nh)
    (dst : U32) :
    Host.route4 mem h dst ⦃ r =>
      r = (hop4Of h.config.gateway4 (s4.val.take h.v4_len.val) dst).map
        (fun y => .V4 (core.num.U32.to_be_bytes y)) ⦄ := by
  unfold Host.route4
  step with route4_v4_spec mem h s4 href hle hr4 hlast dst as ⟨o, ho⟩
  rw [← ho]
  cases o with
  | none => simp [WP.spec_ok]
  | some hop => simp only [(addrOf_v4 hop).1, bind_ok, WP.spec_ok, Option.map_some]

/-- When `e4` is empty or a singleton `[a]` (or every `e ∈ e4` agrees on the
same network mask with `src`), and neither `src` nor `dst` is IPv4 link-local
(`169.254/16`), `dst ≠ 0`, and `dst` is not a directed broadcast (where
`next_hop4` maps to `255.255.255.255`), `hop4Of` agrees with `direct4` and
`FirstHop`. -/
theorem firstHop4_of_hop4 (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (st : HostPaths)
    (hp : PathsInv c st) (src dst : U32) (tos : Nat)
    (hnz : dst ≠ 0#u32)
    (hnll_s : linkLocal4 (natBytes 4 src.val) = false)
    (hnll_d : linkLocal4 (natBytes 4 dst.val) = false)
    (hndb : (hostOf c e4 e6).broadcast4 (natBytes 4 dst.val) = false)
    (hnet : (e4.any (fun e => decide ((e.address.bv &&& maskOf e.«prefix».val) =
        (dst.bv &&& maskOf e.«prefix».val)))) =
      ((hostOf c e4 e6).local4 (natBytes 4 src.val) &&
        sameNet4 (hostOf c e4 e6) (natBytes 4 src.val) (natBytes 4 dst.val)))
    (hnot_all1 : ∀ e ∈ e4, (e.address.bv &&& maskOf e.«prefix».val) = (dst.bv &&& maskOf e.«prefix».val) →
      (dst.bv ||| maskOf e.«prefix».val) ≠ BitVec.allOnes 32) :
    match hop4Of c.gateway4 e4 dst with
    | some y =>
      FirstHop (hostOf c e4 e6) st ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos⟩ (natBytes 4 y.val) ∧
        ∃ st', CacheAfterSend (hostOf c e4 e6) st ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos⟩
          (natBytes 4 y.val) st' ∧ PathsInv c st'
    | none => ¬ ∃ hop, FirstHop (hostOf c e4 e6) st
        ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos⟩ hop := by
  obtain ⟨hf, hpa, hrt⟩ := hp
  have hlt := u32_lt dst
  have hlim : limited4 (natBytes 4 dst.val) = true ↔ dst = core.num.U32.MAX := by
    have e : ([255, 255, 255, 255] : List UInt8) = natBytes 4 4294967295 := by decide
    simp only [limited4, beq_iff_eq, e]
    constructor
    · intro h
      have hv := natBytes4_inj _ _ hlt (by norm_num) h
      exact UScalar.eq_of_val_eq (by rw [hv]; rfl)
    · intro h; rw [h]; rfl
  have hnz0 : zero4 (natBytes 4 dst.val) = false := by
    have e : ([0, 0, 0, 0] : List UInt8) = natBytes 4 0 := by decide
    simp only [zero4, beq_eq_false_iff_ne, e]
    intro h
    have hv := natBytes4_inj _ _ hlt (by norm_num) h
    exact hnz (UScalar.eq_of_val_eq (by rw [hv]; rfl))
  have hmc : multicast4 (natBytes 4 dst.val) = true ↔ dst.val / 2 ^ 28 = 14 := by
    simp only [multicast4, beq_iff_eq, byte0_natBytes4 _ hlt]
    omega
  -- Pure characterization of `hop4Loop` under `hnot_all1`:
  have hloop : ∀ (l : List Cidr4),
      (∀ e ∈ l, (e.address.bv &&& maskOf e.«prefix».val) = (dst.bv &&& maskOf e.«prefix».val) →
        (dst.bv ||| maskOf e.«prefix».val) ≠ BitVec.allOnes 32) →
      hop4Loop c.gateway4 dst l =
        if l.any (fun e => decide ((e.address.bv &&& maskOf e.«prefix».val) =
            (dst.bv &&& maskOf e.«prefix».val)))
        then some dst
        else if c.gateway4 = 0#u32 then none else some c.gateway4 := by
    intro l
    induction l with
    | nil => intro _; simp [hop4Loop]
    | cons e rest ih =>
      intro hall
      unfold hop4Loop
      by_cases hm : (e.address.bv &&& maskOf e.«prefix».val) = (dst.bv &&& maskOf e.«prefix».val)
      · have hne := hall e (List.mem_cons_self) hm
        simp only [hm, hne, ↓reduceIte, List.any_cons, decide_true, Bool.true_or]
      · simp only [hm, ↓reduceIte, List.any_cons, decide_false, Bool.false_or]
        exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
  have hhop : hop4Of c.gateway4 e4 dst =
      if dst = core.num.U32.MAX ∨ dst.val / 2 ^ 28 = 14 ∨
        e4.any (fun e => decide ((e.address.bv &&& maskOf e.«prefix».val) =
          (dst.bv &&& maskOf e.«prefix».val))) = true
      then some dst
      else if c.gateway4 = 0#u32 then none else some c.gateway4 := by
    unfold hop4Of
    rw [hloop e4 hnot_all1]
    by_cases h1 : dst = core.num.U32.MAX
    · subst h1; simp
    · by_cases h2 : dst.val / 2 ^ 28 = 14
      · simp only [h1, h2, ↓reduceIte, true_or, false_or]
      · simp only [h1, h2, ↓reduceIte, false_or]
  have hdir_iff : direct (hostOf c e4 e6) false (natBytes 4 src.val) (natBytes 4 dst.val) = true ↔
      (dst = core.num.U32.MAX ∨ dst.val / 2 ^ 28 = 14 ∨
        e4.any (fun e => decide ((e.address.bv &&& maskOf e.«prefix».val) =
          (dst.bv &&& maskOf e.«prefix».val))) = true) := by
    simp only [direct, direct4, connected4, broadcastTo4, hnll_s, hnll_d, hndb, hnz0,
      Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.or_false, ← hnet, Bool.or_eq_true,
      hlim, hmc]
    tauto
  rw [hhop]
  by_cases hdir : dst = core.num.U32.MAX ∨ dst.val / 2 ^ 28 = 14 ∨
      e4.any (fun e => decide ((e.address.bv &&& maskOf e.«prefix».val) =
        (dst.bv &&& maskOf e.«prefix».val))) = true
  · have hdt := hdir_iff.mpr hdir
    simp only [hdir, ↓reduceIte]
    refine ⟨FirstHop.onLink hdt, st, ⟨rfl, rfl, rfl, fun _ h => Or.inl h, fun h => by simp [hdt] at h⟩,
      ⟨hf, hpa, hrt⟩⟩
  · have hdf : direct (hostOf c e4 e6) false (natBytes 4 src.val) (natBytes 4 dst.val) = false := by
      cases h : direct (hostOf c e4 e6) false (natBytes 4 src.val) (natBytes 4 dst.val)
      · rfl
      · exact absurd (hdir_iff.mp h) hdir
    simp only [hdir, ↓reduceIte]
    by_cases hg : c.gateway4 = 0#u32
    · simp only [hg, ↓reduceIte]
      rintro ⟨hop, hfh⟩
      cases hfh with
      | onLink h => simp [hdf] at h
      | cached e _ found _ =>
        have hmem := List.mem_of_find?_eq_some found
        have hpred := List.find?_some found
        simp only [decide_eq_true_eq] at hpred
        exact ((hrt e hmem).2 (by rw [hpred])).1 hg
      | byDefault g _ _ listed _ =>
        simp [defaultGateways, hostOf, hg] at listed
    · simp only [hg, ↓reduceIte]
      let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos⟩
      have hrep : ∀ g, ¬ Replaceable (hostOf c e4 e6) st false g := by
        intro g hr; unfold Replaceable at hr; rw [hf] at hr; exact List.not_mem_nil hr.2.1
      have hfh : FirstHop (hostOf c e4 e6) st k (natBytes 4 c.gateway4.val) := by
        cases hlook : st.route k with
        | some e =>
          have hmem := List.mem_of_find?_eq_some hlook
          have hpred := List.find?_some hlook
          simp only [decide_eq_true_eq] at hpred
          have hegw : e.gateway = natBytes 4 c.gateway4.val :=
            ((hrt e hmem).2 (by rw [hpred])).2
          rw [← hegw]
          exact FirstHop.cached e hdf hlook (hrep _)
        | none =>
          refine FirstHop.byDefault (natBytes 4 c.gateway4.val) hdf
            (fun e he => by simp [hlook] at he) ?_ (hrep _)
          simp [defaultGateways, hostOf, hg, k]
      let st' : HostPaths := { st with routes := ⟨k, natBytes 4 c.gateway4.val⟩ :: st.routes }
      refine ⟨hfh, st', ⟨rfl, rfl, rfl, fun e he => ?_, fun _ => ?_⟩, ⟨hf, hpa, fun e he => ?_⟩⟩
      · simp only [st', List.mem_cons] at he
        rcases he with rfl | hm
        · exact Or.inr rfl
        · exact Or.inl hm
      · simp [st', HostPaths.route, k]
      · simp only [st', List.mem_cons] at he
        rcases he with rfl | hm
        · exact ⟨fun h => by simp [k] at h, fun _ => ⟨hg, rfl⟩⟩
        · exact hrt e hm

end IpLayerHost
