import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Top.Form.Broadcast4
import IpLayer.Top.Form.Taken

/-! # An address taken in, read as one held

The host that counts an IPv4 address it takes in as its own is the configured host that also
holds it, alone on its network and with its own sources accepted. So what is known of the
configured hosts is known of it. The one setting that differs is the loopback one, which no rule
of IPv4 reads. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {d : U32}

/-- The addresses with `d` held alone on its network. -/
def withTaken4 (e4 : List Cidr4) (d : U32) : List Cidr4 := e4 ++ [⟨d, 32#u8⟩]

/-- The settings of a host that accepts its own addresses as sources. -/
def ownSources (c : Config) : Config := { c with any_ip := false, loopback := true }

theorem isLocal4_withTaken4 {x : U32} : IsLocal4 (withTaken4 e4 d) x ↔ IsLocal4 e4 x ∨ d.val = x.val := by
  unfold IsLocal4 withTaken4
  simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]

theorem isBcast4_withTaken4 {x : U32} : IsBcast4 (withTaken4 e4 d) x ↔ IsBcast4 e4 x := by
  unfold IsBcast4 withTaken4
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨e, inside, short, same_⟩
    rcases List.mem_append.mp inside with old | new
    · exact ⟨e, old, short, same_⟩
    · obtain rfl := List.mem_singleton.mp new
      exact absurd short (by show ¬ (32#u8 : U8).val < 31; decide)
  · rintro ⟨e, inside, rest⟩
    exact ⟨e, List.mem_append_left _ inside, rest⟩

theorem hostOf_withTaken4 (free : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 d.val) = false) :
    hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6 =
      { hostConfigTaking (hostOf c e4 e6 g4 g6) { v4 := some d } with loopback := true } := by
  have localOf : (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6).local4 =
      fun a => (hostOf c e4 e6 g4 g6).local4 a || a == natBytes 4 d.val := by
    funext a; simp [hostOf, RfcFormIpReading.ipHostOf, withTaken4]
  have broadcastOf : (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6).broadcast4 =
      (hostOf c e4 e6 g4 g6).broadcast4 := by
    funext a; simp [hostOf, RfcFormIpReading.ipHostOf, withTaken4]
  have maskOf : (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6).masks4 =
      fun a => if a == natBytes 4 d.val then [BitVec.allOnes 32] else (hostOf c e4 e6 g4 g6).masks4 a := by
    funext a
    simp only [hostOf, RfcFormIpReading.ipHostOf, withTaken4, List.map_append, List.map_cons, List.map_nil,
      List.filter_append]
    by_cases same_ : a = natBytes 4 d.val
    · subst same_
      have none_ : (e4.map fun e => (e.address, e.«prefix»)).filter (fun e => natBytes 4 d.val == natBytes 4 e.1.val) =
          [] := by
        rw [List.filter_eq_nil_iff]
        intro e inside
        have := free
        simp only [hostOf, RfcFormIpReading.ipHostOf, List.any_eq_false] at this
        exact this e inside
      rw [none_]
      simp only [beq_self_eq_true, List.filter_cons_of_pos, List.filter_nil, List.nil_append, ↓reduceIte,
        List.map_cons, List.map_nil]
      rfl
    · have other : (a == natBytes 4 d.val) = false := beq_eq_false_iff_ne.mpr same_
      rw [other]
      simp [other]
  have netOf : (hostOf (ownSources c) (withTaken4 e4 d) e6 g4 g6).onNet4 =
      fun a => (hostOf c e4 e6 g4 g6).onNet4 a || BitVec.ofNat 32 (be32 a 0) == d.bv := by
    funext a
    simp [hostOf, RfcFormIpReading.ipHostOf, withTaken4, show RfcFormIpReading.ipMask4 32 = BitVec.allOnes 32 from rfl]
    rw [show (4294967295#32 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes]
  have split (x y : HostConfig)
      (rest : y = { x with local4 := y.local4, broadcast4 := y.broadcast4, masks4 := y.masks4, onNet4 := y.onNet4 })
      (l : x.local4 = y.local4) (b : x.broadcast4 = y.broadcast4) (m : x.masks4 = y.masks4)
      (n : x.onNet4 = y.onNet4) : x = y := by
    rw [rest, ← l, ← b, ← m, ← n]
  refine split _ _ ?_ localOf broadcastOf ?_ netOf
  · have own6 : (hostConfigTaking (hostOf c e4 e6 g4 g6) { v4 := some d }).own6 = (hostOf c e4 e6 g4 g6).own6 := by
      funext a; exact Bool.or_false _
    have reject : (hostConfigTaking (hostOf c e4 e6 g4 g6) { v4 := some d }).rejectOwnSource4 = false :=
      Bool.and_false _
    unfold hostConfigTaking at own6 reject ⊢
    dsimp only at own6 reject ⊢
    rw [own6, reject]; rfl
  · rw [maskOf]; rfl

/-- No first hop depends on the loopback setting. -/
theorem firstHop_loopback {cfg : HostConfig} {on : Bool} {paths : HostPaths} {k : PathKey} {hop : List UInt8} :
    FirstHop { cfg with loopback := on } paths k hop ↔ FirstHop cfg paths k hop := by
  constructor <;> intro first <;> cases first with
  | onLink here => exact .onLink here
  | cached e remote found stands usable legal => exact .cached e remote found stands usable legal
  | byDefault _ remote noEntry listed usable legal => exact .byDefault _ remote noEntry listed usable legal

/-- Nor does the answer to an ICMPv4 message. -/
theorem answer4_loopback {cfg : HostConfig} {on : Bool} {ch : Whole.Choices} {now : Nat} {paths next : HostPaths}
    {cache : Whole.Pmtu4Cache} {longest : Nat} {p : List UInt8} {link : StackBoundary.LinkCast} {act : Icmp4Action}
    {owe : List StackBoundary.Frame} :
    Whole.Answer4 { cfg with loopback := on } ch now paths cache longest p link act owe next ↔
      Whole.Answer4 cfg ch now paths cache longest p link act owe next := by
  simp only [Whole.Answer4, Whole.RedirectKept4, RedirectReceived4, RedirectAcceptable4, firstHop_loopback]
  exact Iff.rfl

/-- It is validly configured when `d` is a unicast address, not held, and no broadcast
address of the host. -/
theorem configOk_withTaken4 (valid : ConfigOk c e4 e6 g4 g6) (unicast : unicastSource4 d = true)
    (quiet : bcast4 e4 d = false) : ConfigOk (ownSources c) (withTaken4 e4 d) e6 g4 g6 := by
  simp only [unicastSource4, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at unicast
  obtain ⟨⟨⟨notZero, notLoop⟩, low⟩, notLinkLocal⟩ := unicast
  have no32 : ¬ (32#u8 : U8).val < 31 := by decide
  unfold bcast4 at quiet
  rw [Bool.or_eq_false_iff, List.any_eq_false] at quiet
  exact {
    mtu_ge := valid.mtu_ge, mtu_le := valid.mtu_le, hop_limit_pos := valid.hop_limit_pos
    reassembly_timeout_pos := valid.reassembly_timeout_pos
    addrs6_ok := valid.addrs6_ok, groups4_ok := valid.groups4_ok, groups6_ok := valid.groups6_ok
    addrs4_ok := by
      intro e inside
      rcases List.mem_append.mp inside with old | new
      · have ok_ := valid.addrs4_ok e old
        exact { ok_ with
          not_directed := fun f there short => by
            rcases List.mem_append.mp there with old' | new'
            · exact ok_.not_directed f old' short
            · obtain rfl := List.mem_singleton.mp new'; exact (no32 short).elim }
      · obtain rfl := List.mem_singleton.mp new
        exact {
          prefix_le := by show (32#u8 : U8).val ≤ 32; decide
          net_ne_zero := by simpa using notZero
          net_ne_loopback := by simpa using notLoop
          net_below_multicast := by show d.val / 16777216 < 224; omega
          not_link_local_broadcast := notLinkLocal
          directed_ne_max := fun short => (no32 short).elim
          not_directed := fun f there short => by
            rcases List.mem_append.mp there with old' | new'
            · intro same_; exact quiet.2 f old' (decide_eq_true ⟨short, same_.symm⟩)
            · obtain rfl := List.mem_singleton.mp new'; exact (no32 short).elim } }

end IpLayerTop
