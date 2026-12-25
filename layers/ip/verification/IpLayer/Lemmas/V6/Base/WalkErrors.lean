import Ip.Facts.EncodeUnique
import Ipv6Walk

/-! # The errors of an IPv6 walk

Which errors a walk of the extension headers can end with, where they point, and which it
only records. -/

open FictionetSpec.Ip
set_option autoImplicit false

namespace IpLayerV6

/-- The errors a node may pass over are only those it need not reject for. -/
theorem walkOptions_soft_optional (cfg : Ipv6Config) (isHbh : Bool) (hdrPos basePl pos : Nat) (b : Bytes) :
    ∀ e ∈ (walkOptions cfg isHbh hdrPos basePl pos b).soft, e.mandatory = false := by
  fun_induction walkOptions cfg isHbh hdrPos basePl pos b <;> grind [Ipv6Error.mandatory]

theorem walkChain_soft_optional (cfg : Ipv6Config) (pl nh nhPos : Nat) (fromHdr : Bool) (pos : Nat) (l : Bytes) (basePl : Nat) :
    ∀ e ∈ (walkChain cfg pl nh nhPos fromHdr pos l basePl).soft, e.mandatory = false := by
  have options := walkOptions_soft_optional cfg
  fun_induction walkChain cfg pl nh nhPos fromHdr pos l basePl <;> grind [Ipv6Error.mandatory]

/-- An option's error is reported at an octet of the options. -/
theorem walkOptions_stop_inside (cfg : Ipv6Config) (isHbh : Bool) (hdrPos basePl pos : Nat) (b : Bytes) {e : Ipv6Error}
    (stop : (walkOptions cfg isHbh hdrPos basePl pos b).stop = some e) {code pointer : Nat}
    (report : e.report = .parameterProblem code pointer) : pointer ≤ pos + b.length := by
  fun_induction walkOptions cfg isHbh hdrPos basePl pos b <;> grind [Ipv6Error.report]

/-- An error that ends a walk is reported at an octet of the packet, or at its Payload Length. -/
theorem walkChain_error_inside (cfg : Ipv6Config) (pl nh nhPos : Nat) (fromHdr : Bool) (pos : Nat) (l : Bytes) (basePl : Nat)
    (before : nhPos ≤ pos) {es : List Ipv6Error} (ends : (walkChain cfg pl nh nhPos fromHdr pos l basePl).result = .error es)
    {e : Ipv6Error} (mem : e ∈ es) {code pointer : Nat} (report : e.report = .parameterProblem code pointer) :
    pointer ≤ max 4 (pos + l.length) := by
  have options := @walkOptions_stop_inside cfg
  have short : ∀ (b : Bytes) at_ n, (slice b at_ n).length ≤ n := by intro b at_ n; simp [slice]
  fun_induction walkChain cfg pl nh nhPos fromHdr pos l basePl <;> grind [Ipv6Error.report]

/-- One error ends a walk, but for a fragment that breaks both rules on its length. -/
theorem walkChain_error_alone (cfg : Ipv6Config) (pl nh nhPos : Nat) (fromHdr : Bool) (pos : Nat) (l : Bytes) (basePl : Nat)
    {es : List Ipv6Error} (ends : (walkChain cfg pl nh nhPos fromHdr pos l basePl).result = .error es) :
    (∃ e, es = [e]) ∨ ∀ e ∈ es, e = .fragmentMisaligned ∨ ∃ at_, e = .fragmentTooLong at_ := by
  fun_induction walkChain cfg pl nh nhPos fromHdr pos l basePl <;> grind

/-- An error of the Hop-by-Hop options that are read before the length is known ends the whole walk. -/
theorem early_ends (cfg : Ipv6Config) (b : Bytes) {e : Ipv6Error} (early : v6EarlyHbhError cfg b = some e) :
    (ipv6Walk cfg b).result = .error [e] := by
  unfold v6EarlyHbhError at early
  split at early
  · rename_i first
    obtain ⟨zero, hbh, long⟩ := first
    unfold ipv6Walk
    by_cases jumbo : v6ValidJumboField b = none
    · rw [ite_eq_left ⟨zero, hbh, jumbo⟩, ite_eq_right (by omega), ite_eq_right (by omega)]
      dsimp only; rw [early]
    · rw [ite_eq_right (fun h => jumbo h.2.2)]
      have big : 65535 < v6PacketPayloadLength b := by
        by_contra small; exact jumbo ((Ipv6Walk.valid_none_iff b zero).mpr (by omega))
      have small := Witness.byteAt_lt b 41
      have one : byteAt (v6Payload b) 1 = byteAt b 41 := by
        unfold v6Payload slice byteAt; rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      have size : (v6Payload b).length = min (v6PacketPayloadLength b) (b.length - 40) := by simp [v6Payload, slice]
      have area : slice (v6Payload b) 2 (8 + 8 * byteAt b 41 - 2) = slice b 42 (6 + 8 * byteAt b 41) := by
        unfold v6Payload slice
        rw [List.drop_take, List.take_take, List.drop_drop]; congr 1; omega
      rw [hbh, walkChain.eq_def]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (Or.inl rfl), ite_eq_right (by omega), dite_eq_left (by omega)]
      dsimp only
      rw [ite_eq_right (by decide), one, area, zero]
      simp only [decide_true, show 40 + 2 = 42 from rfl, early]
  · cases early

theorem ipv6Walk_soft_optional (cfg : Ipv6Config) (b : Bytes) :
    ∀ e ∈ (ipv6Walk cfg b).soft, e.mandatory = false := by
  have options := walkOptions_soft_optional cfg
  have chain := walkChain_soft_optional cfg
  unfold ipv6Walk; grind

theorem ipv6Walk_error_alone (cfg : Ipv6Config) (b : Bytes) {es : List Ipv6Error}
    (ends : (ipv6Walk cfg b).result = .error es) :
    (∃ e, es = [e]) ∨ ∀ e ∈ es, e = .fragmentMisaligned ∨ ∃ at_, e = .fragmentTooLong at_ := by
  have chain := @walkChain_error_alone cfg
  unfold ipv6Walk at ends; grind

/-- An error that ends the walk of a whole packet is reported at one of its first 4096 octets or
inside its length. -/
theorem ipv6Walk_error_inside (cfg : Ipv6Config) (b : Bytes) {es : List Ipv6Error}
    (ends : (ipv6Walk cfg b).result = .error es) {e : Ipv6Error} (mem : e ∈ es) {code pointer : Nat}
    (report : e.report = .parameterProblem code pointer) :
    pointer ≤ max 4096 (40 + v6PacketPayloadLength b) := by
  have small := Witness.byteAt_lt b 41
  unfold ipv6Walk at ends
  split at ends
  · split at ends
    · cases ends; cases List.mem_singleton.mp mem; cases report; omega
    · split at ends
      · cases ends; cases List.mem_singleton.mp mem; cases report; omega
      · dsimp only at ends
        split at ends
        · rename_i stop
          cases ends; cases List.mem_singleton.mp mem
          have inside := walkOptions_stop_inside cfg true 40 0 42 _ stop report
          have : (slice b 42 (6 + 8 * byteAt b 41)).length ≤ 6 + 8 * byteAt b 41 := by simp [slice]
          omega
        · cases ends; cases List.mem_singleton.mp mem; cases report; omega
  · have inside := walkChain_error_inside cfg _ _ 6 true 40 _ _ (by omega) ends mem report
    have : (v6Payload b).length ≤ v6PacketPayloadLength b := by simp [v6Payload, slice]
    omega

/-- What an error other than a short packet or a wrong version says of the walk. -/
theorem error_of_walk {cfg : Ipv6Config} {b : Bytes} {e : Ipv6Error} (h : Ipv6HasError cfg b e) (must : e.mandatory = true)
    (long : e ≠ .truncated) (version : e ≠ .badVersion) :
    ∃ es, (ipv6Walk cfg b).result = .error es ∧ e ∈ es := by
  have read : v6EarlyHbhError cfg b = some e ∨ (b.length ≥ 40 + v6PacketPayloadLength b ∧
      (e ∈ (ipv6Walk cfg b).soft ∨ ∃ es, (ipv6Walk cfg b).result = .error es ∧ e ∈ es)) := by
    cases e <;> first | exact h.2.2 | exact absurd rfl long | exact absurd rfl version
  rcases read with early | ⟨-, soft | stop⟩
  · exact ⟨_, early_ends cfg b early, List.mem_singleton_self _⟩
  · rw [ipv6Walk_soft_optional cfg b e soft] at must; cases must
  · exact stop

/-- A walk past an incomplete first fragment ends at its data, or in an error: at no upper layer. -/
theorem walkChain_incomplete (cfg : Ipv6Config) (pl nh nhPos : Nat) (fromHdr : Bool) (pos : Nat) (l : Bytes) (basePl : Nat)
    (cut : Ipv6Error.firstFragmentIncomplete ∈ (walkChain cfg pl nh nhPos fromHdr pos l basePl).soft) (pr at_ : Nat) :
    (walkChain cfg pl nh nhPos fromHdr pos l basePl).result ≠ .ok (.upper pr at_) := by
  have options : ∀ isHbh hdrPos basePl pos b,
      Ipv6Error.firstFragmentIncomplete ∉ (walkOptions cfg isHbh hdrPos basePl pos b).soft := by
    intro isHbh hdrPos basePl pos b
    fun_induction walkOptions cfg isHbh hdrPos basePl pos b <;> grind
  fun_induction walkChain cfg pl nh nhPos fromHdr pos l basePl <;> grind

/-- The walk of a packet the decoder refuses ends at no upper layer. -/
theorem refused_not_upper {cfg : Ipv6Config} {b : Bytes} {e : Ipv6Error} (has : Ipv6HasError cfg b e)
    (refused : e.mandatory = true ∨ e = .firstFragmentIncomplete) (long : e ≠ .truncated) (version : e ≠ .badVersion)
    (pr at_ : Nat) : (ipv6Walk cfg b).result ≠ .ok (.upper pr at_) := by
  rcases refused with must | rfl
  · obtain ⟨es, stop, -⟩ := error_of_walk has must long version
    rw [stop]; nofun
  · rcases has.2.2 with early | ⟨-, cut | ⟨es, stop, -⟩⟩
    · rw [early_ends cfg b early]; nofun
    · have chain := walkChain_incomplete cfg
      have options := walkOptions_soft_optional cfg
      unfold ipv6Walk at cut ⊢
      grind [Ipv6Error.mandatory]
    · rw [stop]; nofun

end IpLayerV6
