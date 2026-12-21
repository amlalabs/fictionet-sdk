import StackProofs.Top.Glue.PollEgressNetworkQuiet
import StackProofs.Top.Glue.PollInitialIfaceReadback
import IpLayer.Top.LaterClock

/-! Exact refusal classification for `Link.header`, Bare IP constructor MTU
coherence and refusal exclusion (preserving the sub-1280 IPv6 qualification),
`Ip.unsent` single-entry pop framing, and post-refusal IP prepare leaves for
Lane 24 (`PollLowerRefusalReadySuccessor`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackDriven.Prepare (ipLayer linkTakes)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-! ## Section 1: Exact `Link.header` refusal classification and Bare IP exclusion -/

/-- Effective link MTU used by `Link.mtu_for` for a next-hop address. -/
def linkMtuFor (link : StackDriven.LinkState) (hop : addresses.Address) : U32 :=
  match hop with
  | .V4 _ => link.device_mtu
  | .V6 _ => link.nd.link_mtu

theorem link_mtu_for_eq (link : StackDriven.LinkState) (hop : addresses.Address) :
    fictionet_layer_link.Link.mtu_for linkMem link hop = ok (linkMtuFor link hop) := by
  cases hop <;> rfl

theorem link_supports_family_eq (link : StackDriven.LinkState) (hop : addresses.Address) :
    fictionet_layer_link.Link.supports_family linkMem link hop =
      ok (match hop with
        | .V4 _ => true
        | .V6 _ => !(decide (link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU))) := by
  unfold fictionet_layer_link.Link.supports_family fictionet_layer_link.Link.ipv6_disabled
  cases hop with
  | V4 _ => rfl
  | V6 _ =>
    rw [Std.bind_ok]
    by_cases h : link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU <;> simp [h]

theorem link_fits_mtu_eq (link : StackDriven.LinkState)
    (req : fictionet_interface_packets.Frame U32) :
    fictionet_layer_link.Link.fits_mtu linkMem link req =
      ok (decide (req.bytes ≤ linkMtuFor link req.next_hop)) := by
  unfold fictionet_layer_link.Link.fits_mtu
  rw [link_mtu_for_eq, Std.bind_ok]

/-- Exact characterization of the four `.Never` refusal exits of `Link.decide`
(and hence `linkTakes.LayerInst.header`) across Ethernet and Bare IP media. -/
inductive LinkHeaderNeverCause (link : StackDriven.LinkState)
    (req : fictionet_interface_packets.Frame U32)
    (why : fictionet_interface_datagrams.SendRefusal) : Prop where
  | unsupportedFamily (a : Array U8 16#usize)
      (hopV6 : req.next_hop = .V6 a)
      (mtuLt : link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU)
      (whyEq : why = .LocalNetwork)
  | exceedsMtu
      (supported : ∀ a, req.next_hop = .V6 a → ¬ (link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU))
      (tooLarge : (linkMtuFor link req.next_hop).val < req.bytes.val)
      (whyEq : why = .TooLarge (linkMtuFor link req.next_hop))
  | ethSpecialV6 (a : Array U8 16#usize)
      (eth : link.medium = .Ethernet)
      (hopV6 : req.next_hop = .V6 a)
      (supported : ¬ (link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU))
      (fits : req.bytes.val ≤ (linkMtuFor link req.next_hop).val)
      (special : core.num.U128.from_be_bytes a = 0#u128 ∨ core.num.U128.from_be_bytes a = 1#u128)
      (whyEq : why = .LocalNetwork)
  | ethUnresolved
      (eth : link.medium = .Ethernet)
      (supported : ∀ a, req.next_hop = .V6 a → ¬ (link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU))
      (fits : req.bytes.val ≤ (linkMtuFor link req.next_hop).val)
      (nonSpecial : ∀ a, req.next_hop = .V6 a →
        core.num.U128.from_be_bytes a ≠ 0#u128 ∧ core.num.U128.from_be_bytes a ≠ 1#u128)
      (noDest : ∃ slot, fictionet_layer_link.Link.destination_slot linkMem link req.next_hop = ok (none, slot))
      (unres : fictionet_layer_link.Link.unresolved linkMem link req.next_hop = ok (.Never why))

private theorem link_header_never_eq_decide (link link' : StackDriven.LinkState)
    (req : fictionet_interface_packets.Frame U32)
    (why : fictionet_interface_datagrams.SendRefusal) :
    linkTakes.LayerInst.header link req = ok (.Never why, link') ↔
      link' = link ∧ fictionet_layer_link.Link.decide linkMem link req = ok (.Never why) := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    linkMem link req = ok (.Never why, link') ↔ _
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    fictionet_layer_link.Link.prepare_header
  constructor
  · intro h
    obtain ⟨⟨s, l1⟩, hp, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨d, hd, hp⟩ := Library.bind_ok_inv hp
    cases d with
    | Now header =>
      rcases header with ⟨len, ⟨to_, slot⟩, least⟩
      change (if (slot != core.num.Usize.MAX) = true then _ else _) = ok (s, l1) at hp
      by_cases hslot : slot = core.num.Usize.MAX
      · have hf : (slot != core.num.Usize.MAX) = false := by simp [hslot]
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hp
        cases (Library.ok_pair_inj hp).1
        cases (Library.ok_pair_inj h).1
      · have ht : (slot != core.num.Usize.MAX) = true := by simp [hslot]
        simp only [ht, ↓reduceIte] at hp
        obtain ⟨_, _, hp⟩ := Library.bind_ok_inv hp
        cases (Library.ok_pair_inj hp).1
        cases (Library.ok_pair_inj h).1
    | Later =>
      cases (Library.ok_pair_inj hp).1
      cases (Library.ok_pair_inj h).1
    | Never w =>
      obtain ⟨h1, h2⟩ := Library.ok_pair_inj hp
      cases h1; subst h2
      obtain ⟨hw, hl⟩ := Library.ok_pair_inj h
      cases hw; exact ⟨hl.symm, hd⟩
  · rintro ⟨rfl, hd⟩
    rw [hd, Std.bind_ok, Std.bind_ok, uncurry_apply_pair]

/-- Exact necessary and sufficient characterization of
`linkTakes.LayerInst.header link req = ok (.Never why, link')` on both media. -/
theorem link_header_never_iff (link link' : StackDriven.LinkState)
    (req : fictionet_interface_packets.Frame U32)
    (why : fictionet_interface_datagrams.SendRefusal) :
    linkTakes.LayerInst.header link req = ok (.Never why, link') ↔
      link' = link ∧ LinkHeaderNeverCause link req why := by
  rw [link_header_never_eq_decide]
  refine ⟨fun ⟨hl, hd⟩ => ⟨hl, ?_⟩, fun ⟨hl, hc⟩ => ⟨hl, ?_⟩⟩
  · unfold fictionet_layer_link.Link.decide at hd
    rw [link_supports_family_eq, Std.bind_ok] at hd
    by_cases hSup : (match req.next_hop with
        | .V4 _ => true
        | .V6 _ => !(decide (link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU))) = true
    · have hSupProp : ∀ a, req.next_hop = .V6 a →
          ¬ (link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU) := by
        intro a ha; rw [ha] at hSup; simpa using hSup
      rw [ite_eq_left hSup, link_fits_mtu_eq, Std.bind_ok] at hd
      by_cases hFit : req.bytes.val ≤ (linkMtuFor link req.next_hop).val
      · have hFitB : decide (req.bytes ≤ linkMtuFor link req.next_hop) = true := by
          exact decide_eq_true hFit
        rw [ite_eq_left hFitB] at hd
        cases hMed : link.medium with
        | Ip =>
          simp only [hMed, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, ok.injEq] at hd
          cases hd
        | Ethernet =>
          have hWithEth : ({ link with medium := .Ethernet } : StackDriven.LinkState) = link := by
            cases link; simp only at hMed; subst hMed; rfl
          simp only [hMed, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hWithEth] at hd
          cases hHop : req.next_hop with
          | V4 a =>
            simp only [hHop] at hd
            obtain ⟨⟨dest, slot⟩, hDest, hd⟩ := Library.bind_ok_inv hd
            simp only [uncurry_apply_pair] at hd
            cases dest with
            | none =>
              exact .ethUnresolved hMed hSupProp hFit
                (fun _ ha => by rw [hHop] at ha; cases ha)
                ⟨slot, by rw [hHop]; exact hDest⟩
                (by rw [hHop]; exact hd)
            | some mac =>
              obtain ⟨b3, _, hd⟩ := Library.bind_ok_inv hd
              cases b3 <;> simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hd <;> cases hd
          | V6 a =>
            simp only [hHop, lift, Std.bind_ok] at hd
            by_cases hSpec : core.num.U128.from_be_bytes a = 0#u128 ∨
                core.num.U128.from_be_bytes a = 1#u128
            · have hSpecB : (decide (core.num.U128.from_be_bytes a = 0#u128) ||
                  decide (core.num.U128.from_be_bytes a = 1#u128)) = true := by
                rcases hSpec with h0 | h1
                · simp [h0]
                · simp [h1]
              rw [ite_eq_left hSpecB, ok.injEq] at hd
              cases hd
              exact .ethSpecialV6 a hMed hHop (hSupProp a hHop) hFit hSpec rfl
            · have hNonSpec : core.num.U128.from_be_bytes a ≠ 0#u128 ∧
                  core.num.U128.from_be_bytes a ≠ 1#u128 := not_or.mp hSpec
              have hSpecF : ¬ ((decide (core.num.U128.from_be_bytes a = 0#u128) ||
                  decide (core.num.U128.from_be_bytes a = 1#u128)) = true) := by
                simp [hNonSpec.1, hNonSpec.2]
              rw [ite_eq_right hSpecF] at hd
              obtain ⟨⟨dest, slot⟩, hDest, hd⟩ := Library.bind_ok_inv hd
              simp only [uncurry_apply_pair] at hd
              cases dest with
              | none =>
                exact .ethUnresolved hMed hSupProp hFit
                  (fun a' ha' => by rw [hHop] at ha'; cases ha'; exact hNonSpec)
                  ⟨slot, by rw [hHop]; exact hDest⟩
                  (by rw [hHop]; exact hd)
              | some mac =>
                obtain ⟨b3, _, hd⟩ := Library.bind_ok_inv hd
                cases b3 <;> simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hd <;> cases hd
      · have hFitF : ¬ (decide (req.bytes ≤ linkMtuFor link req.next_hop) = true) := by
          intro ht; exact hFit (of_decide_eq_true ht)
        rw [ite_eq_right hFitF, link_mtu_for_eq, Std.bind_ok, ok.injEq] at hd
        cases hd
        exact .exceedsMtu hSupProp (Nat.lt_of_not_ge hFit) rfl
    · rw [ite_eq_right hSup, ok.injEq] at hd
      cases hd
      cases hHop : req.next_hop with
      | V4 _ => simp [hHop] at hSup
      | V6 a =>
        simp only [hHop, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hSup
        exact .unsupportedFamily a hHop hSup rfl
  · unfold fictionet_layer_link.Link.decide
    rw [link_supports_family_eq, Std.bind_ok]
    cases hc with
    | unsupportedFamily a hopV6 mtuLt whyEq =>
      subst whyEq
      have hF : ¬ ((match req.next_hop with
          | .V4 _ => true
          | .V6 _ => !(decide (link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU))) = true) := by
        simp [hopV6, mtuLt]
      rw [ite_eq_right hF]
    | exceedsMtu supported tooLarge whyEq =>
      subst whyEq
      have hSup : (match req.next_hop with
          | .V4 _ => true
          | .V6 _ => !(decide (link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU))) = true := by
        cases hHop : req.next_hop with
        | V4 _ => rfl
        | V6 a => simp [supported a hHop]
      have hFitF : ¬ (decide (req.bytes ≤ linkMtuFor link req.next_hop) = true) := by
        intro ht; have : req.bytes.val ≤ (linkMtuFor link req.next_hop).val := of_decide_eq_true ht
        omega
      rw [ite_eq_left hSup, link_fits_mtu_eq, Std.bind_ok, ite_eq_right hFitF,
        link_mtu_for_eq, Std.bind_ok]
    | ethSpecialV6 a eth hopV6 supported fits special whyEq =>
      subst whyEq
      have hWithEth : ({ link with medium := .Ethernet } : StackDriven.LinkState) = link := by
        cases link; simp only at eth; subst eth; rfl
      have hSup : (match req.next_hop with
          | .V4 _ => true
          | .V6 _ => !(decide (link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU))) = true := by
        simp [hopV6, supported]
      have hFit : decide (req.bytes ≤ linkMtuFor link req.next_hop) = true := decide_eq_true fits
      have hSpecB : (decide (core.num.U128.from_be_bytes a = 0#u128) ||
          decide (core.num.U128.from_be_bytes a = 1#u128)) = true := by
        rcases special with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [ite_eq_left hSup, link_fits_mtu_eq, Std.bind_ok, ite_eq_left hFit]
      simp only [eth, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        hopV6, lift, hSpecB]
    | ethUnresolved eth supported fits nonSpecial noDest unres =>
      have hWithEth : ({ link with medium := .Ethernet } : StackDriven.LinkState) = link := by
        cases link; simp only at eth; subst eth; rfl
      have hSup : (match req.next_hop with
          | .V4 _ => true
          | .V6 _ => !(decide (link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU))) = true := by
        cases hHop : req.next_hop with
        | V4 _ => rfl
        | V6 a => simp [supported a hHop]
      have hFit : decide (req.bytes ≤ linkMtuFor link req.next_hop) = true := decide_eq_true fits
      obtain ⟨slot, hDest⟩ := noDest
      rw [ite_eq_left hSup, link_fits_mtu_eq, Std.bind_ok, ite_eq_left hFit]
      simp only [eth, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hWithEth]
      cases hHop : req.next_hop with
      | V4 a =>
        rw [hHop] at hDest unres
        simp only [hDest, Std.bind_ok, uncurry_apply_pair, unres]
      | V6 a =>
        have hns := nonSpecial a hHop
        have hSpecF : ¬ ((decide (core.num.U128.from_be_bytes a = 0#u128) ||
            decide (core.num.U128.from_be_bytes a = 1#u128)) = true) := by
          simp [hns.1, hns.2]
        rw [hHop] at hDest unres
        simp only [lift, Std.bind_ok, ite_eq_right hSpecF, hDest, uncurry_apply_pair, unres]

/-- On Bare IP (`Medium.Ip`), `Link.header` refuses a request if and only if
either the next hop is IPv6 with `device_mtu < 1280` (capturing sub-1280
`join_group6` MLDv2 heads) or the frame exceeds `linkMtuFor`. -/
theorem bareIp_header_never_iff {link : StackDriven.LinkState}
    {req : fictionet_interface_packets.Frame U32}
    (bare : link.medium = .Ip) :
    (∃ why link', linkTakes.LayerInst.header link req = ok (.Never why, link')) ↔
      ((∃ a, req.next_hop = .V6 a) ∧ link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU) ∨
      (linkMtuFor link req.next_hop).val < req.bytes.val := by
  constructor
  · rintro ⟨why, link', h⟩
    obtain ⟨_, hc⟩ := (link_header_never_iff link link' req why).mp h
    cases hc with
    | unsupportedFamily a hopV6 mtuLt _ => exact Or.inl ⟨⟨a, hopV6⟩, mtuLt⟩
    | exceedsMtu _ tooLarge _ => exact Or.inr tooLarge
    | ethSpecialV6 _ eth _ _ _ _ _ => rw [bare] at eth; cases eth
    | ethUnresolved eth _ _ _ _ _ => rw [bare] at eth; cases eth
  · rintro (⟨⟨a, hopV6⟩, mtuLt⟩ | tooLarge)
    · exact ⟨.LocalNetwork, link,
        (link_header_never_iff link link req .LocalNetwork).mpr
          ⟨rfl, .unsupportedFamily a hopV6 mtuLt rfl⟩⟩
    · by_cases hUnsup : (∃ a, req.next_hop = .V6 a) ∧
          link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU
      · rcases hUnsup with ⟨⟨a, hopV6⟩, mtuLt⟩
        exact ⟨.LocalNetwork, link,
          (link_header_never_iff link link req .LocalNetwork).mpr
            ⟨rfl, .unsupportedFamily a hopV6 mtuLt rfl⟩⟩
      · have hSup : ∀ a, req.next_hop = .V6 a →
            ¬ (link.device_mtu < fictionet_layer_link.nd.MIN_LINK_MTU) := by
          intro a ha hlt; exact hUnsup ⟨⟨a, ha⟩, hlt⟩
        exact ⟨.TooLarge (linkMtuFor link req.next_hop), link,
          (link_header_never_iff link link req (.TooLarge (linkMtuFor link req.next_hop))).mpr
            ⟨rfl, .exceedsMtu hSup tooLarge rfl⟩⟩

/-- Reusable Bare IP refusal exclusion: under `1280 ≤ link.device_mtu` (or an
IPv4 next hop on sub-1280 links) and MTU fit, `Link.header` can never return
`.Never`. -/
theorem bareIp_header_never_excluded {link : StackDriven.LinkState}
    {req : fictionet_interface_packets.Frame U32}
    (bare : link.medium = .Ip)
    (familyOk : 1280 ≤ link.device_mtu.val ∨ ∃ a, req.next_hop = .V4 a)
    (fits : req.bytes.val ≤ (linkMtuFor link req.next_hop).val) :
    ∀ why link', linkTakes.LayerInst.header link req ≠ ok (.Never why, link') := by
  intro why link' h
  rcases (bareIp_header_never_iff bare).mp ⟨why, link', h⟩ with ⟨⟨a, hopV6⟩, mtuLt⟩ | tooLarge
  · rcases familyOk with h1280 | ⟨a4, hopV4⟩
    · have hLtVal : link.device_mtu.val < (1280#u32).val := by
        simpa [fictionet_layer_link.nd.MIN_LINK_MTU] using mtuLt
      have h1280v : (1280#u32).val = 1280 := rfl
      omega
    · rw [hopV6] at hopV4; cases hopV4
  · omega

/-- Constructor-established Bare IP MTU and medium coherence from `Stack.new`
followed by `Stack.set_loopback`. -/
theorem bareIp_mtu_coherent_of_stack_new
    (address : Std.Array U8 6#usize) (mtu : Usize)
    (sources : fictionet_layer_link.Sources) (initMs : U64) (loopback : Bool)
    {st0 st : Stack R MB}
    (start : Stack.new R MB .Ip address mtu sources initMs = ok (some st0))
    (setLb : Stack.set_loopback st0 loopback = ok st) :
    st.link.medium = .Ip ∧
    st.link.device_mtu = UScalar.cast .U32 mtu ∧
    st.link.nd.link_mtu = UScalar.cast .U32 mtu ∧
    (UScalar.cast .U32 mtu : U32).val = mtu.val ∧
    st.ip.host.config.mtu = mtu := by
  obtain ⟨_, _, _, _, _, _, hMed, hDev, hNd, hCast, _, _, _, _, _, _, _, _, hCfg, _⟩ :=
    stack_new_set_loopback_parts .Ip address mtu sources initMs loopback start setLb
  exact ⟨hMed, hDev, hNd, hCast, by rw [hCfg]; rfl⟩

/-! ## Section 2: `Ip.unsent` single-entry pop frame and post-refusal IP prepare leaves -/

/-- Exact framing of `(ipLayer R MB).unsent`: it mutates only `host.icmp` via
`icmp.Icmp.pop`, decrementing `icmp.len` by 1 when nonempty (and leaving all
other IP/Host fields, including `reasm`, `deferred_at`, `retry`, and clocks,
verbatim unchanged). -/
theorem ip_unsent_pop_frame {ip ipNext : StackDriven.IpState R MB} {tick : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (h : (ipLayer R MB).unsent ip tick why = ok ipNext) :
    ipNext = { ip with host := { ip.host with icmp := ipNext.host.icmp } } ∧
    ipNext.host.icmp.queue = ip.host.icmp.queue ∧
    ipNext.host.icmp.bytes = ip.host.icmp.bytes ∧
    ipNext.host.icmp.count = ip.host.icmp.count ∧
    ipNext.host.icmp.size = ip.host.icmp.size ∧
    (ip.host.icmp.len = 0#usize → ipNext = ip) ∧
    (0 < ip.host.icmp.len.val → ipNext.host.icmp.len.val = ip.host.icmp.len.val - 1) ∧
    (ip.host.icmp.len = 1#usize → ipNext.host.icmp.len = 0#usize) := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
    (ipMem R MB) ip tick why = ok ipNext at h
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at h
  obtain ⟨ic, hic, h⟩ := Library.bind_ok_inv h
  cases Library.ok_inj h
  unfold icmp.Icmp.pop at hic
  by_cases hz : ip.host.icmp.len = 0#usize
  · simp only [hz, ↓reduceIte, ok.injEq] at hic
    subst hic
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_, ?_⟩
    · intro hpos; rw [hz] at hpos; simp at hpos
    · intro h1; rw [hz] at h1; cases h1
  · simp only [hz, ↓reduceIte] at hic
    obtain ⟨i, _, hic⟩ := Library.bind_ok_inv hic
    obtain ⟨i1, _, hic⟩ := Library.bind_ok_inv hic
    obtain ⟨i2, hi2, hic⟩ := Library.bind_ok_inv hic
    cases Library.ok_inj hic
    have hsub := Library.sub_val hi2
    have h1v : (1#usize).val = 1 := rfl
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun h0 => (hz h0).elim, ?_, ?_⟩
    · intro _; dsimp only; omega
    · intro h1; dsimp only; apply UScalar.eq_of_val_eq
      have hlen1 : ip.host.icmp.len.val = 1 := by rw [h1]; rfl
      have h0v : (0#usize).val = 0 := rfl
      omega

/-- Any `some unit` offer from `(ipLayer R MB).prepare` requires a nonempty
ICMP queue (`0 < ip.host.icmp.len.val`). -/
theorem ip_prepare_some_implies_len_pos {ip0 ip : StackDriven.IpState R MB} {tick : U64}
    {unit : layer.Header (fictionet_interface_packets.Frame U32)}
    (hprep : (ipLayer R MB).prepare ip0 tick = ok (some unit, ip)) :
    0 < ip.host.icmp.len.val := by
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) ip0 tick = ok (some unit, ip) at hprep
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at hprep
  rw [Machines.call_time_eq, Std.bind_ok] at hprep
  obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
  simp only [lift, Std.bind_ok] at hprep
  obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
  obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
  obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
  obtain ⟨_, _, hprep⟩ := Library.bind_ok_inv hprep
  obtain ⟨self1, _, hprep⟩ := Library.bind_ok_inv hprep
  obtain ⟨o, ho, hprep⟩ := Library.bind_ok_inv hprep
  cases o with
  | none => cases (Library.ok_pair_inj hprep).1
  | some _ =>
    have hpos1 : 0 < self1.host.icmp.len.val := by
      unfold icmp.Icmp.front at ho
      by_cases hz : self1.host.icmp.len = 0#usize
      · simp [hz] at ho
      · have hne0 : self1.host.icmp.len.val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq h0)
        omega
    have hIcmpEq : ip.host.icmp = self1.host.icmp := by
      cases hret : self1.retry with
      | none =>
        simp only [hret] at hprep
        split at hprep
        · cases (Library.ok_pair_inj hprep).1
        · cases (Library.ok_pair_inj hprep).2; rfl
      | some p =>
        rcases p with ⟨hop, retry⟩
        simp only [hret] at hprep
        obtain ⟨b3, _, hprep⟩ := Library.bind_ok_inv hprep
        cases b3 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hprep
          obtain ⟨self2, hunb, hprep⟩ := Library.bind_ok_inv hprep
          cases (Library.ok_pair_inj hprep).2
          unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at hunb
          cases Library.ok_inj hunb; rfl
        | true =>
          simp only [↓reduceIte] at hprep
          cases retry with
          | OnLowerProgress => cases (Library.ok_pair_inj hprep).1
          | At due =>
            by_cases hge : core.cmp.impls.OrdU64.max (Machines.callNow tick) self1.host.now ≥ due
            · simp only [hge, ↓reduceIte] at hprep
              obtain ⟨self2, hunb, hprep⟩ := Library.bind_ok_inv hprep
              cases (Library.ok_pair_inj hprep).2
              unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked at hunb
              cases Library.ok_inj hunb; rfl
            · simp only [hge, ↓reduceIte] at hprep
              cases (Library.ok_pair_inj hprep).1
    rw [hIcmpEq]; exact hpos1

private abbrev StackHost (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize) (Array reasm.Slot 4#usize)
    (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB) (Array PathMtu4 61#usize)
    (Array Pmtu6 61#usize)

private theorem host_tick_now_le {h h' : StackHost R MB} {now res : U64}
    (ht : Host.tick (ipMem R MB) h now = ok (res, h')) :
    h' = { h with now := h'.now } ∧ h'.now.val ≤ max (Machines.callNow now).val h.now.val := by
  unfold Host.tick at ht
  rw [Machines.call_time_eq, Std.bind_ok] at ht
  split at ht
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ht
    exact ⟨rfl, by dsimp only; exact Nat.le_max_left _ _⟩
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj ht
    exact ⟨rfl, Nat.le_max_right _ _⟩

private theorem callNow_idem (tick : U64) :
    Machines.callNow (Machines.callNow tick) = Machines.callNow tick := by
  apply UScalar.eq_of_val_eq
  simp only [Machines.callNow_val, min_assoc, min_self]

/-- Unconditional no-offer theorem for an empty ICMP queue with future
reassembly: regardless of `want_wake`, static routes, `ident4_wake`, PMTU, or
clock ceiling, `(ipLayer R MB).prepare ip tick` can never offer `some next`. -/
theorem ip_prepare_none_of_empty_icmp_and_reasm_future
    {ip ipReady : StackDriven.IpState R MB} {tick : U64}
    {next : layer.Header (fictionet_interface_packets.Frame U32)}
    (empty : ip.host.icmp.len = 0#usize)
    (reasmFut : ip.reasm.earliest = core.num.U64.MAX ∨
      core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now < ip.reasm.earliest) :
    (ipLayer R MB).prepare ip tick ≠ ok (some next, ipReady) := by
  intro hprep
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem R MB) ip tick = ok (some next, ipReady) at hprep
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at hprep
  rw [Machines.call_time_eq, Std.bind_ok] at hprep
  set now1 := Machines.callNow tick with hnow1
  obtain ⟨iw, _, hprep⟩ := Library.bind_ok_inv hprep
  simp only [lift, bind_ok] at hprep
  obtain ⟨hr, hhr, hprep⟩ := Library.bind_ok_inv hprep
  have hhrParts : hr.icmp = ip.host.icmp ∧ hr.now.val ≤ max now1.val ip.host.now.val := by
    split at hhr
    · unfold Host.set_now at hhr
      rw [Machines.call_time_eq, hnow1, callNow_idem, ← hnow1, Std.bind_ok] at hhr
      obtain ⟨clock, pick, hhr⟩ := Library.bind_ok_inv hhr
      have hClock := IpLayerHost.later_clock_val pick
      dsimp only at hClock
      obtain ⟨⟨_, _⟩, _, hhr⟩ := Library.bind_ok_inv hhr
      simp only [uncurry_apply_pair] at hhr
      split at hhr <;> (cases Library.ok_inj hhr; exact ⟨rfl, by dsimp only; omega⟩)
    · cases Library.ok_inj hhr; exact ⟨rfl, Nat.le_max_right _ _⟩
  obtain ⟨hid, hhid, hprep⟩ := Library.bind_ok_inv hprep
  have hhidParts : hid.2.2.2.2.2.2.2.2.2.1 = ip.host.icmp ∧
      hid.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val ≤ max now1.val ip.host.now.val := by
    split at hhid
    · split at hhid
      · obtain ⟨⟨_, hx⟩, ht, hhid⟩ := Library.bind_ok_inv hhid
        simp only [uncurry_apply_pair, ok.injEq] at hhid; subst hhid
        obtain ⟨heq, hle⟩ := host_tick_now_le ht
        rw [hnow1, callNow_idem, ← hnow1] at hle
        exact ⟨by rw [heq]; exact hhrParts.1, by dsimp only; omega⟩
      · split at hhid
        · obtain ⟨⟨_, hx⟩, ht, hhid⟩ := Library.bind_ok_inv hhid
          simp only [uncurry_apply_pair, ok.injEq] at hhid; subst hhid
          obtain ⟨heq, hle⟩ := host_tick_now_le ht
          rw [hnow1, callNow_idem, ← hnow1] at hle
          exact ⟨by rw [heq]; exact hhrParts.1, by dsimp only; omega⟩
        · cases Library.ok_inj hhid; exact hhrParts
    · cases Library.ok_inj hhid; exact hhrParts
  obtain ⟨h1, hh1, hprep⟩ := Library.bind_ok_inv hprep
  have hh1Parts : h1.icmp = ip.host.icmp ∧ h1.now.val ≤ max now1.val ip.host.now.val := by
    unfold Host.path_mtu_clock at hh1
    split at hh1
    · obtain ⟨⟨_, hx⟩, ht, hh1⟩ := Library.bind_ok_inv hh1
      cases Library.ok_inj hh1
      obtain ⟨heq, hle⟩ := host_tick_now_le ht
      rw [hnow1, callNow_idem, ← hnow1] at hle
      have hle1 : h1.now.val ≤ max now1.val hid.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val := hle
      exact ⟨by rw [heq]; exact hhidParts.1,
        Nat.le_trans hle1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _, hhidParts.2⟩)⟩
    · cases Library.ok_inj hh1; exact hhidParts
  obtain ⟨h2, hh2, hprep⟩ := Library.bind_ok_inv hprep
  have hh2Eq : h2 = h1 := by
    have h0 : h1.icmp.len = 0#usize := by rw [hh1Parts.1, empty]
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hh2
    exact hh2.symm
  rw [hh2Eq] at hprep
  obtain ⟨self1, hself1, hprep⟩ := Library.bind_ok_inv hprep
  have hself1Icmp : self1.host.icmp.len = 0#usize := by
    rcases reasmFut with hmax | hfut
    · simp only [hmax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hself1
      subst hself1; dsimp only; rw [hh1Parts.1, empty]
    · split at hself1
      · obtain ⟨eff, heff, hself1⟩ := Library.bind_ok_inv hself1
        obtain ⟨i20, hi20, hself1⟩ := Library.bind_ok_inv hself1
        have heffLe : eff.val ≤ max now1.val ip.host.now.val := by
          split at heff <;> (cases Library.ok_inj heff; omega)
        unfold reasm.Reassembly.wake at hi20
        cases Library.ok_inj hi20
        have hNotLe : ¬ (ip.reasm.earliest ≤ eff) := by
          have hfutV : (core.cmp.impls.OrdU64.max now1 ip.host.now).val < ip.reasm.earliest.val := hfut
          rw [core.cmp.impls.OrdU64.max_val] at hfutV
          intro hle; have : ip.reasm.earliest.val ≤ eff.val := hle; omega
        simp only [hNotLe, ↓reduceIte, ok.injEq] at hself1
        subst hself1; dsimp only; rw [hh1Parts.1, empty]
      · cases Library.ok_inj hself1; dsimp only; rw [hh1Parts.1, empty]
  obtain ⟨o, ho, hprep⟩ := Library.bind_ok_inv hprep
  have hoNone : o = none := by
    unfold icmp.Icmp.front at ho
    simp only [hself1Icmp, ↓reduceIte, ok.injEq] at ho
    exact ho.symm
  subst hoNone
  cases (Library.ok_pair_inj hprep).1

/-- After `Ip.unsent` pops a single-entry ICMP queue (`ip.host.icmp.len = 1`)
with future reassembly, `(ipLayer R MB).prepare ipNext tick` can never offer a
successor at the same tick. -/
theorem ip_prepare_after_unsent_single_entry_no_offer
    {ip ipNext ipReady : StackDriven.IpState R MB} {tick : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    {next : layer.Header (fictionet_interface_packets.Frame U32)}
    (discarded : (ipLayer R MB).unsent ip tick why = ok ipNext)
    (single : ip.host.icmp.len = 1#usize)
    (reasmFut : ip.reasm.earliest = core.num.U64.MAX ∨
      core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now < ip.reasm.earliest) :
    (ipLayer R MB).prepare ipNext tick ≠ ok (some next, ipReady) := by
  have hPop := ip_unsent_pop_frame discarded
  have hZero : ipNext.host.icmp.len = 0#usize := hPop.2.2.2.2.2.2.2 single
  have hReasm' : ipNext.reasm.earliest = core.num.U64.MAX ∨
      core.cmp.impls.OrdU64.max (Machines.callNow tick) ipNext.host.now < ipNext.reasm.earliest := by
    rw [hPop.1]; exact reasmFut
  exact ip_prepare_none_of_empty_icmp_and_reasm_future hZero hReasm'

/-- Necessary queue-depth lower bound for a ready successor after `Ip.unsent`:
under settled reassembly, any surviving offer `some next` forces
`2 ≤ ip.host.icmp.len.val`. -/
theorem ip_unsent_ready_successor_requires_two_entries
    {ip0 ip ipNext ipReady : StackDriven.IpState R MB} {tick : U64}
    {unit next : layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (prepared : (ipLayer R MB).prepare ip0 tick = ok (some unit, ip))
    (discarded : (ipLayer R MB).unsent ip tick why = ok ipNext)
    (reasmFut : ip.reasm.earliest = core.num.U64.MAX ∨
      core.cmp.impls.OrdU64.max (Machines.callNow tick) ip.host.now < ip.reasm.earliest)
    (nextOffer : (ipLayer R MB).prepare ipNext tick = ok (some next, ipReady)) :
    2 ≤ ip.host.icmp.len.val := by
  have hPos := ip_prepare_some_implies_len_pos prepared
  by_contra hLt2
  have hOne : ip.host.icmp.len = 1#usize := by
    apply UScalar.eq_of_val_eq
    have h1v : (1#usize).val = 1 := rfl
    omega
  exact ip_prepare_after_unsent_single_entry_no_offer discarded hOne reasmFut nextOffer

/-- When `ip.host.icmp.len = 1` and the non-head IP timers are already settled
at `tick`, `Ip.unsent` leaves `ipNext` with an empty ICMP queue satisfying
`IpPrepareQuietAt ipNext tick` and hence `(ipLayer R MB).prepare ipNext tick = ok (none, ipNext)`. -/
theorem ip_unsent_single_entry_ipPrepareQuietAt
    {ip ipNext : StackDriven.IpState R MB} {tick : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (discarded : (ipLayer R MB).unsent ip tick why = ok ipNext)
    (single : ip.host.icmp.len = 1#usize)
    (wantFuture : ip.host.want_wake = core.num.U64.MAX ∨
      (Machines.callNow tick < ip.host.want_wake ∧ ip.host.now < ip.host.want_wake))
    (routeClock : (ip.host.routes4_len ||| ip.host.routes6_len) ≠ 0#usize →
      Host.set_now (ipMem R MB) ip.host (Machines.callNow tick) = ok ip.host)
    (identFuture : ip.host.ident4_wake = 0#u64 ∨
      (Machines.callNow tick < ip.host.ident4_wake ∧ ip.host.now < ip.host.ident4_wake))
    (pathClock : Host.path_mtu_clock (ipMem R MB) ip.host (Machines.callNow tick) = ok ip.host)
    (reassemblyFuture : ip.reasm.earliest = core.num.U64.MAX ∨
      (Machines.callNow tick < ip.reasm.earliest ∧ ip.host.now < ip.reasm.earliest)) :
    IpPrepareQuietAt ipNext tick ∧ (ipLayer R MB).prepare ipNext tick = ok (none, ipNext) := by
  have hPop := ip_unsent_pop_frame discarded
  have hZero : ipNext.host.icmp.len = 0#usize := hPop.2.2.2.2.2.2.2 single
  have hHostEq : ipNext.host = { ip.host with icmp := ipNext.host.icmp } := by
    rw [hPop.1]
  have hRoute' : (ipNext.host.routes4_len ||| ipNext.host.routes6_len) ≠ 0#usize →
      Host.set_now (ipMem R MB) ipNext.host (Machines.callNow tick) = ok ipNext.host := by
    intro hne
    have hne0 : (ip.host.routes4_len ||| ip.host.routes6_len) ≠ 0#usize := by
      rwa [hHostEq] at hne
    have hsn := routeClock hne0
    unfold Host.set_now at hsn ⊢
    rw [Machines.call_time_eq, callNow_idem, Std.bind_ok] at hsn ⊢
    obtain ⟨clock, pick, hsn⟩ := Library.bind_ok_inv hsn
    obtain ⟨⟨p4, u4⟩, hp4, hsn⟩ := Library.bind_ok_inv hsn
    simp only [uncurry_apply_pair] at hsn
    rw [hHostEq]
    dsimp only
    rw [pick, Std.bind_ok, hp4, Std.bind_ok, uncurry_apply_pair]
    split at hsn
    · rename_i hle6
      simp only [hle6, ↓reduceIte, ok.injEq] at hsn ⊢
      have hnow := congrArg Host.now hsn
      have hl4 := congrArg Host.last4 hsn
      have hu4 := congrArg Host.last4_until hsn
      have hl6 := congrArg Host.last6 hsn
      have hu6 := congrArg Host.last6_until hsn
      cases ip with | mk hst _ _ _ _ =>
        cases hst; simp only at hnow hl4 hu4 hl6 hu6
        subst hnow hl4 hu4 hl6 hu6; rfl
    · rename_i hgt6
      simp only [hgt6, ↓reduceIte, ok.injEq] at hsn ⊢
      have hnow := congrArg Host.now hsn
      have hl4 := congrArg Host.last4 hsn
      have hu4 := congrArg Host.last4_until hsn
      cases ip with | mk hst _ _ _ _ =>
        cases hst; simp only at hnow hl4 hu4
        subst hnow hl4 hu4; rfl
  have hPath' : Host.path_mtu_clock (ipMem R MB) ipNext.host (Machines.callNow tick) = ok ipNext.host := by
    unfold Host.path_mtu_clock at pathClock ⊢
    rw [hHostEq]; dsimp only
    split at pathClock
    · rename_i hact
      simp only [hact, ↓reduceIte]
      obtain ⟨⟨_, h1⟩, ht, hok⟩ := Library.bind_ok_inv pathClock
      cases Library.ok_inj hok
      unfold Host.tick at ht ⊢
      rw [Machines.call_time_eq, callNow_idem, Std.bind_ok] at ht ⊢
      split at ht
      · rename_i hgt
        have hnow := congrArg Host.now (Library.ok_pair_inj ht).2
        simp only [hgt, ↓reduceIte, Std.bind_ok, uncurry_apply_pair, ok.injEq]
        cases ip with | mk hst _ _ _ _ =>
          cases hst; simp only at hnow; subst hnow; rfl
      · rename_i hng
        simp only [hng, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
    · rename_i hnact
      rw [ite_eq_right hnact]
  have hQuiet : IpPrepareQuietAt ipNext tick := by
    refine ⟨?_, hRoute', ?_, hPath', ?_, ?_, ?_⟩
    · rw [hHostEq]; exact wantFuture
    · rw [hHostEq]; exact identFuture
    · intro hne; exact (hne hZero).elim
    · rw [hPop.1]; exact reassemblyFuture
    · exact .empty (by unfold icmp.Icmp.front; simp [hZero])
  exact ⟨hQuiet, hQuiet.prepare_none⟩

#print axioms link_mtu_for_eq
#print axioms link_supports_family_eq
#print axioms link_fits_mtu_eq
#print axioms link_header_never_iff
#print axioms bareIp_header_never_iff
#print axioms bareIp_header_never_excluded
#print axioms bareIp_mtu_coherent_of_stack_new
#print axioms ip_unsent_pop_frame
#print axioms ip_prepare_some_implies_len_pos
#print axioms ip_prepare_none_of_empty_icmp_and_reasm_future
#print axioms ip_prepare_after_unsent_single_entry_no_offer
#print axioms ip_unsent_ready_successor_requires_two_entries
#print axioms ip_unsent_single_entry_ipPrepareQuietAt

end StackGlue.Poll
