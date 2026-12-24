import Ipv6Walk.Options

/-! # An IPv6 walk at a host without IPsec

A node with IPsec ends its walk of the extension headers at an AH or ESP. To a host without
IPsec the same header is a Next Header value it does not recognize (RFC 8200 section 4).
`ipsecField` is the field that names the header, and `withoutIpsec` the walk of that host. -/

open FictionetSpec.Ip
set_option autoImplicit false

namespace IpLayerV6

/-- The Next Header field that names the AH or ESP the walk `w` ends at, whole or
malformed: that of the last extension header before it, or `first`, the field the
walk began at. None when `w` ends at neither. -/
def ipsecField (w : ChainWalk) (first : Nat) : Option Nat :=
  match w.result with
  | .ok (.ipsec _ _) | .error [.ipsecMalformed _] => some ((w.exts.getLast?.map (·.pos)).getD first)
  | _ => none

/-- The walk `w` of a node with IPsec, as a host without IPsec takes it: an AH or ESP
is an unrecognized Next Header value (RFC 8200 section 4), and all else is the same. -/
def withoutIpsec (w : ChainWalk) (first : Nat) : ChainWalk :=
  match ipsecField w first with
  | some field => { w with result := .error [.nextHeaderUnrecognized field] }
  | none => w

theorem ipsecField_after (next : ChainWalk) (entry : Ipv6ExtEntry) (soft : List Ipv6Error) (first : Nat) :
    ipsecField { next with exts := entry :: next.exts, soft := soft } first = ipsecField next entry.pos := by
  unfold ipsecField
  cases h : next.exts.getLast? <;> simp [List.getLast?_cons, h]

theorem withoutIpsec_after (next : ChainWalk) (entry : Ipv6ExtEntry) (soft : List Ipv6Error) (first : Nat) :
    withoutIpsec { next with exts := entry :: next.exts, soft := soft } first =
      { withoutIpsec next entry.pos with exts := entry :: next.exts, soft := soft } := by
  unfold withoutIpsec
  rw [ipsecField_after]
  cases ipsecField next entry.pos <;> rfl

theorem withoutIpsec_exts (w : ChainWalk) (first : Nat) :
    (withoutIpsec w first).exts = w.exts ∧ (withoutIpsec w first).soft = w.soft := by
  unfold withoutIpsec; cases ipsecField w first <;> exact ⟨rfl, rfl⟩

/-- A malformed AH or ESP is never an error a node may pass over, and is the only error of its walk. -/
def IpsecAlone (w : ChainWalk) : Prop :=
  ∀ at_, Ipv6Error.ipsecMalformed at_ ∉ w.soft ∧
    ∀ es, w.result = .error es → Ipv6Error.ipsecMalformed at_ ∈ es → es = [.ipsecMalformed at_]

theorem walkChain_ipsecAlone (cfg : Ipv6Config) (pl nh nhPos : Nat) (fromHdr : Bool) (pos : Nat) (l : Bytes) (basePl : Nat) :
    IpsecAlone (walkChain cfg pl nh nhPos fromHdr pos l basePl) := by
  have stops := Ipv6Walk.walkOptions_stop_ne_ipsec cfg
  have softs := Ipv6Walk.walkOptions_soft_ne_ipsec cfg
  fun_induction walkChain cfg pl nh nhPos fromHdr pos l basePl <;> intro at_ <;> simp_all [IpsecAlone] <;> grind

theorem ipv6Walk_ipsecAlone (cfg : Ipv6Config) (b : Bytes) : IpsecAlone (ipv6Walk cfg b) := by
  unfold ipv6Walk
  split_ifs
  · intro at_; simp
  · intro at_; simp
  · dsimp only
    split
    · rename_i e stop
      refine fun at_ => ⟨Ipv6Walk.walkOptions_soft_ne_ipsec _ _ _ _ _ _ _, fun es h m => ?_⟩
      cases h
      rw [List.mem_singleton] at m
      exact (Ipv6Walk.walkOptions_stop_ne_ipsec _ _ _ _ _ _ _ (m ▸ stop)).elim
    · exact fun at_ => ⟨Ipv6Walk.walkOptions_soft_ne_ipsec _ _ _ _ _ _ _, fun es h m => by cases h; simp at m⟩
  · exact walkChain_ipsecAlone _ _ _ _ _ _ _ _

theorem earlyHbhError_ne_ipsec (cfg : Ipv6Config) (b : Bytes) (at_ : Nat) :
    v6EarlyHbhError cfg b ≠ some (.ipsecMalformed at_) := by
  unfold v6EarlyHbhError
  split_ifs
  · exact Ipv6Walk.walkOptions_stop_ne_ipsec _ _ _ _ _ _ _
  · simp

/-- The field that names an AH or ESP is in the packet. -/
theorem walkChain_ipsecField (cfg : Ipv6Config) (pl nh nhPos : Nat) (fromHdr : Bool) (pos : Nat) (l : Bytes) (basePl : Nat)
    (before : nhPos ≤ pos) {field : Nat} (named : ipsecField (walkChain cfg pl nh nhPos fromHdr pos l basePl) nhPos = some field) :
    field ≤ pos + l.length := by
  have stops := Ipv6Walk.walkOptions_stop_ne_ipsec cfg
  have after := ipsecField_after
  fun_induction walkChain cfg pl nh nhPos fromHdr pos l basePl <;> grind [ipsecField]

theorem ipv6Walk_ipsecField (cfg : Ipv6Config) (b : Bytes) {field : Nat} (named : ipsecField (ipv6Walk cfg b) 6 = some field) :
    field ≤ 40 + v6PacketPayloadLength b := by
  have stops := Ipv6Walk.walkOptions_stop_ne_ipsec cfg
  have size : (v6Payload b).length ≤ v6PacketPayloadLength b := by simp [v6Payload, slice]
  have chain := @walkChain_ipsecField cfg (v6PacketPayloadLength b) (v6NextHeader b) 6 true 40 (v6Payload b)
    (v6PayloadLength b) (by omega) field
  unfold ipv6Walk at named
  grind [ipsecField]

end IpLayerV6
