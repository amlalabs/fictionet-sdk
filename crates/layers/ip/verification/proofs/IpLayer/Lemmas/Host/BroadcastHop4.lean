import IpLayer.Effect.Constants
import IpLayer.Top.Form.Broadcast4
import FictionetLayerIp.Groups.v4_broadcast_of
import FictionetLayerIp.Groups.Host_gateway4_hop
import FictionetLayerIp.Groups.v4_broadcast_hop4
import FictionetLayerIp.Groups.v4_broadcast4_loop

/-! # The IPv4 broadcast hop check (RFC 1122 3.3.6)

`v4.broadcast_of` (a prefix's directed broadcast), `v4.broadcast4` (the limited
broadcast or the directed broadcast of one of the host's prefixes),
`v4.broadcast_hop4` (such an address or 169.254.255.255, which the link sends to
its broadcast address) and `Host.gateway4_hop` (a gateway as a next hop, unless
it is one of those), read as `bcast4`, `bcastHop4` and `gatewayHop4`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Whether the link sends a datagram for the next hop `g` to its broadcast address:
`g` is a broadcast address of the prefixes `e4`, or 169.254.255.255 (RFC 3927 2.6.2). -/
def bcastHop4 (e4 : List Cidr4) (g : U32) : Bool :=
  decide (g.val = 2852061183) || bcast4 e4 g

/-- The next hop through gateway `g`: none when the link sends it to
its broadcast address (`bcastHop4`). -/
def gatewayHop4 (e4 : List Cidr4) (g : U32) : Option U32 :=
  if bcastHop4 e4 g then none else some g

theorem broadcast_of_spec (e : Cidr4) :
    v4.broadcast_of e ⦃ o =>
      match o with
      | none => ¬ e.«prefix».val < 31
      | some b => e.«prefix».val < 31 ∧ b.bv = directed e ⦄ := by
  unfold v4.broadcast_of
  by_cases h31 : e.«prefix» >= 31#u8
  · simp only [h31, ↓reduceIte, WP.spec_ok]; scalar_tac
  · simp only [h31, ↓reduceIte]
    have hlt : e.«prefix».val < 31 := by scalar_tac
    obtain ⟨m, hm, hmbv⟩ := ok_of_spec (mask4_spec e.«prefix»)
    rw [hm, bind_ok, lift, bind_ok, lift, bind_ok, lift, bind_ok, WP.spec_ok]
    refine ⟨hlt, ?_⟩
    unfold directed RfcFormIpReading.ipDirected
    simp only [UScalar.bv_or, UScalar.bv_and, UScalar.bv_not, hmbv]

private theorem broadcast4_loop_spec (len : Usize) (g : U32) (s : Slice Cidr4)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (hit : Bool), len.val - k.val ≤ n →
      v4.broadcast4_loop len g s k hit ⦃ b =>
        b = (hit || ((s.val.take len.val).drop k.val).any
          (fun e => decide (e.«prefix».val < 31 ∧ (directed e).toNat = g.val))) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hit hk
    rw [v4.broadcast4_loop]
    have hge : ¬ (k < len) := by scalar_tac
    simp only [hge]
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hnil]
  | succ n ih =>
    intro k hit hk
    rw [v4.broadcast4_loop]
    cases hit with
    | true => simp [WP.spec_ok]
    | false =>
      by_cases hlt : k < len
      · simp only [hlt, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
        have hklt : k.val < s.length := by scalar_tac
        have hkl : k.val < (s.val.take len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
        have hdrop : (s.val.take len.val).drop k.val =
            s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
          rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
        step with Slice.index_usize_spec s k hklt as ⟨e, he⟩
        step with broadcast_of_spec e as ⟨ob, hob⟩
        cases ob with
        | none =>
          simp only [bind_ok]
          step as ⟨at1, hat1⟩
          apply WP.spec_mono (ih at1 false (by omega))
          intro b hb
          rw [hb, hdrop, List.any_cons, ← he, hat1]; simp [hob]
        | some b0 =>
          obtain ⟨hp, hbv⟩ := hob
          by_cases hbe : b0 = g
          · simp only [hbe, ↓reduceIte, bind_ok]
            step as ⟨at1, hat1⟩
            apply WP.spec_mono (ih at1 true (by omega))
            intro b hb
            have hdir : (directed e).toNat = g.val := by rw [← hbv, hbe]; rfl
            rw [hb, hdrop, List.any_cons, ← he, hat1]; simp [hp, hdir]
          · simp only [hbe, ↓reduceIte, bind_ok]
            step as ⟨at1, hat1⟩
            apply WP.spec_mono (ih at1 false (by omega))
            intro b hb
            have hdir : (directed e).toNat ≠ g.val := fun h =>
              hbe (UScalar.eq_of_val_eq (by change b0.bv.toNat = g.val; rw [hbv]; exact h))
            rw [hb, hdrop, List.any_cons, ← he, hat1]; simp [hp, hdir]
      · simp only [hlt]
        have hnil : (s.val.take len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
        simp [hnil]

theorem broadcast4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (g : U32) :
    v4.broadcast4 mem h g ⦃ b => b = bcast4 (s4.val.take h.v4_len.val) g ⦄ := by
  unfold v4.broadcast4 bcast4
  by_cases hmax : g = core.num.U32.MAX
  · have hv : g.val = 4294967295 := by rw [hmax]; rfl
    simp only [hmax, ↓reduceIte, WP.spec_ok]
    rw [← hmax]
    simp [hv]
  · have hv : ¬ g.val = 4294967295 := fun e => hmax (UScalar.eq_of_val_eq (by rw [e]; rfl))
    simp only [hmax, ↓reduceIte, href, bind_ok]
    apply WP.spec_mono (broadcast4_loop_spec h.v4_len g s4 hle _ 0#usize false le_rfl)
    intro b hb
    rw [hb]
    simp [hv]

theorem broadcast_hop4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (g : U32) :
    v4.broadcast_hop4 mem h g ⦃ b => b = bcastHop4 (s4.val.take h.v4_len.val) g ⦄ := by
  unfold v4.broadcast_hop4 bcastHop4
  rw [IpEffect.link_local_broadcast_eq]
  by_cases linkLocal : g = 2852061183#u32
  · simp [linkLocal]
  · have other : g.val ≠ 2852061183 := fun h => linkLocal (UScalar.eq_of_val_eq h)
    simpa [linkLocal, other] using broadcast4_spec mem h s4 href hle g

theorem gateway4_hop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (href : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (hle : h.v4_len.val ≤ s4.length) (g : U32) :
    Host.gateway4_hop mem h g ⦃ r => r = gatewayHop4 (s4.val.take h.v4_len.val) g ⦄ := by
  unfold Host.gateway4_hop gatewayHop4
  step with broadcast_hop4_spec mem h s4 href hle g as ⟨b, hb⟩
  rw [← hb]
  cases b <;> simp [WP.spec_ok]

/-- The spec's link-broadcast hops of `hostOf` are the hops `bcastHop4` names. -/
theorem linkBroadcastHop_hostOf (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (g : U32) :
    FictionetSpec.Ip.Host.linkBroadcastHop (hostOf c e4 e6 g4 g6) false (natBytes 4 g.val) =
      bcastHop4 e4 g := by
  unfold FictionetSpec.Ip.Host.linkBroadcastHop bcastHop4 bcast4
  rw [hostOf_broadcast4]
  have hm : ([255, 255, 255, 255] : List UInt8) = natBytes 4 4294967295 := by decide
  have hl : ([169, 254, 255, 255] : List UInt8) = natBytes 4 2852061183 := by decide
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, FictionetSpec.Ip.Host.limited4,
    linkLocalBroadcast4, hm, hl, or_assoc, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro (h | h | ⟨e, he, hp, hb⟩)
    · exact .inr (.inl (natBytes4_inj g.val 4294967295 (u32_lt g) (by omega) h))
    · exact .inl (natBytes4_inj g.val 2852061183 (u32_lt g) (by omega) h)
    · exact .inr <| .inr ⟨e, he, hp, (natBytes4_inj g.val (directed e).toNat (u32_lt g) (directed e).isLt hb).symm⟩
  · rintro (h | h | ⟨e, he, hp, hd⟩)
    · exact .inr (.inl (by rw [h]))
    · exact .inl (by rw [h])
    · exact .inr <| .inr ⟨e, he, hp, by rw [hd]⟩

/-- A gateway that is no broadcast hop is a hop RFC 1122 3.3.6
allows on any IPv4 path. -/
theorem legal_of_not_bcastHop4 (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (k : FictionetSpec.Ip.Host.PathKey) (hk : k.ipv6 = false)
    (g : U32) (h : bcastHop4 e4 g = false) :
    FictionetSpec.Ip.Host.LinkBroadcastLegal (hostOf c e4 e6 g4 g6) k (natBytes 4 g.val) := by
  unfold FictionetSpec.Ip.Host.LinkBroadcastLegal FictionetSpec.Ip.Host.linkBroadcastLegal
  rw [hk, linkBroadcastHop_hostOf, h]
  rfl

/-- A gateway that is a broadcast hop is no hop RFC 1122 3.3.6 allows
for a datagram to a destination off the connected networks. -/
theorem illegal_of_bcastHop4 (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (k : FictionetSpec.Ip.Host.PathKey) (hk : k.ipv6 = false)
    (hremote : FictionetSpec.Ip.Host.direct (hostOf c e4 e6 g4 g6) false k.source k.destination = false)
    (g : U32) (h : bcastHop4 e4 g = true) :
    ¬ FictionetSpec.Ip.Host.LinkBroadcastLegal (hostOf c e4 e6 g4 g6) k (natBytes 4 g.val) := by
  unfold FictionetSpec.Ip.Host.LinkBroadcastLegal FictionetSpec.Ip.Host.linkBroadcastLegal
  rw [hk, linkBroadcastHop_hostOf, h]
  simp only [direct, Bool.false_eq_true, ↓reduceIte, direct4, connected4, broadcastTo4, Bool.or_eq_false_iff] at hremote
  obtain ⟨⟨⟨⟨⟨-, linkLocal⟩, -⟩, limited⟩, -⟩, -, -, broadcast⟩ := hremote
  have hop := linkBroadcastHop_hostOf c e4 e6 g4 g6 g
  rw [h] at hop
  suffices natBytes 4 g.val ≠ k.destination by simpa using this
  intro is
  rw [is] at hop
  have other : linkLocalBroadcast4 k.destination = false := by
    refine beq_eq_false_iff_ne.mpr fun is => ?_
    rw [is] at linkLocal
    exact absurd linkLocal (by decide)
  simp [linkBroadcastHop, limited, other, broadcast] at hop

/-- Whether RFC 1122 3.3.6 allows a hop depends on nothing of the host but its IPv4 addresses. -/
theorem legal_hostOf {c c' : Config} {e4 : List Cidr4} {e6 e6' : Addresses6} {g4 g4' : List U32} {g6 g6' : List U128}
    {k : PathKey} {hop : List UInt8} :
    LinkBroadcastLegal (hostOf c e4 e6 g4 g6) k hop ↔ LinkBroadcastLegal (hostOf c' e4 e6' g4' g6') k hop := by
  simp only [LinkBroadcastLegal, linkBroadcastLegal, linkBroadcastHop, hostOf_broadcast4]

/-- It allows every IPv6 hop. -/
theorem legal6 {cfg : HostConfig} {k : PathKey} (six : k.ipv6 = true) (hop : List UInt8) : LinkBroadcastLegal cfg k hop := by
  simp [LinkBroadcastLegal, linkBroadcastLegal, linkBroadcastHop, six]

/-- It allows every first hop: a datagram that goes straight to a broadcast address is for that address. -/
theorem _root_.FictionetSpec.Ip.Host.FirstHop.legal {cfg : HostConfig} {st : HostPaths} {k : PathKey} {hop : List UInt8}
    (first : FirstHop cfg st k hop) : LinkBroadcastLegal cfg k hop := by
  cases first with
  | onLink => simp [LinkBroadcastLegal, linkBroadcastLegal]
  | cached _ _ _ _ _ legal => exact legal
  | byDefault _ _ _ _ _ legal => exact legal

/-- A gateway RFC 1122 3.3.6 allows for a datagram to a destination off the
connected networks is no broadcast hop. -/
theorem not_bcastHop4_of_legal (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (k : FictionetSpec.Ip.Host.PathKey) (hk : k.ipv6 = false)
    (hremote : FictionetSpec.Ip.Host.direct (hostOf c e4 e6 g4 g6) false k.source k.destination = false)
    (g : U32)
    (legal : FictionetSpec.Ip.Host.LinkBroadcastLegal (hostOf c e4 e6 g4 g6) k (natBytes 4 g.val)) :
    bcastHop4 e4 g = false := by
  cases hb : bcastHop4 e4 g with
  | false => rfl
  | true => exact absurd legal (illegal_of_bcastHop4 c e4 e6 g4 g6 k hk hremote g hb)

/-- `not_bcastHop4_of_legal`, its path and gateway read off the legality fact. -/
theorem bcastHop4_false_of_legal {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {k : FictionetSpec.Ip.Host.PathKey} {g : U32}
    (legal : FictionetSpec.Ip.Host.LinkBroadcastLegal (hostOf c e4 e6 g4 g6) k (natBytes 4 g.val))
    (hk : k.ipv6 = false)
    (hremote : FictionetSpec.Ip.Host.direct (hostOf c e4 e6 g4 g6) false k.source k.destination = false) :
    bcastHop4 e4 g = false :=
  not_bcastHop4_of_legal c e4 e6 g4 g6 k hk hremote g legal

theorem broadcast4_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (x : U32) :
    v4.broadcast4 mem a x = v4.broadcast4 mem b x := by
  unfold v4.broadcast4; rw [same.v4, same.v4_len]

theorem broadcast_hop4_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (x : U32) :
    v4.broadcast_hop4 mem a x = v4.broadcast_hop4 mem b x := by
  unfold v4.broadcast_hop4; rw [broadcast4_reads mem same]

theorem gateway4_hop_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (x : U32) :
    Host.gateway4_hop mem a x = Host.gateway4_hop mem b x := by
  unfold Host.gateway4_hop; rw [broadcast_hop4_reads mem same]

end IpLayerHost
