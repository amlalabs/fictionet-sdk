import StackProofs.Top.Accept.PathMtuReads
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.UdpEndsRefused

/-! # The longest datagram a UDP send takes

What the interface sends whole, or what the path takes when the socket asks for `Do` and the path takes less
(`part_of_limits`). So a send finds its family disabled only on a link too narrow for IPv6 (`narrow_of_disabled`), and a
datagram too large for a reason of `DatagramRefused` (`large_of_limits`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {state : p.State} {m : PublicModel p} {s : Settings} {r : Records}
  {mode : fictionet_interface_datagrams.DfMode} {remote : addresses.Address} {limits : Usize × Usize}

/-- The longest datagram the interface sends whole. -/
private theorem part_of_interface (reached : PublicReached p state m) (holds : HoldsSettings s m) :
    (familyPart remote (udpLimits state.ifaceState.stack)).val =
      min (if isV6 remote = true ∧ s.mtu.val < 1280 then 0 else s.mtu.val - (headers (isV6 remote) - 8))
        (if isV6 remote then 65535 else 65515) - 8 := by
  have length4 : LENGTH4_MAX.val = 65515 := by unfold LENGTH4_MAX; rfl
  have length6 : LENGTH6_MAX.val = 65535 := by unfold LENGTH6_MAX; rfl
  obtain ⟨size4, size6⟩ := reached.lower.sizesCopied
  rw [← holds.mtu] at size4 size6
  cases remote <;> simp only [familyPart, udpLimits, payloadMax_val, isV6, headers, length4, length6, size4, size6] <;> simp

/-- The part of the limits for the destination is the interface's, or under `Do` the path's, with the headers off. -/
private theorem part_of_limits (reached : PublicReached p state m) (holds : HoldsSettings s m)
    (found : sockets.udp_calls.limits_to p.link.mem p.ip.mem state.ifaceState.stack mode remote = ok limits) :
    familyPart remote limits = familyPart remote (udpLimits state.ifaceState.stack) ∨
      mode = .Do ∧ ∃ st mtu, Machines.Rfc.Runs (ipStart s) (IpLayerTop.IpNativeRoutedStep s.ip) m.ipLog st ∧
        (∀ from_, mtu = min 65575 (pathTakes s.ip st from_ remote)) ∧ (isV6 remote = true → min s.mtu.val 1280 ≤ mtu) ∧
        (familyPart remote limits).val =
          min (mtu - (headers (isV6 remote) - 8)) (if isV6 remote then 65535 else 65515) - 8 := by
  have length4 : LENGTH4_MAX.val = 65515 := by unfold LENGTH4_MAX; rfl
  have length6 : LENGTH6_MAX.val = 65535 := by unfold LENGTH6_MAX; rfl
  have header4 : fictionet_layer_ip.v4.HEADER.val = 20 := by rw [IpEffect.v4_HEADER_eq]; rfl
  have header6 : fictionet_layer_ip.v6.HEADER.val = 40 := by rw [IpLayerTop.v6_header_eq]; rfl
  by_cases asks : mode = .Do
  · subst asks
    rw [limits_to_do, path_limits_eq] at found
    obtain ⟨st, mtu, runs, path, takes, floor⟩ := pathMtu_reads reached holds.ip remote
    rw [path, Std.bind_ok] at found
    rw [(m.base.device_mtus reached.lower.lower).1, ← holds.mtu] at floor
    have cast : (UScalar.cast .Usize mtu).val = mtu.val :=
      UScalar.cast_val_mod_pow_greater_numBits_eq .Usize mtu (by cases System.Platform.numBits_eq <;> simp_all)
    cases remote <;>
    · obtain ⟨most, is_, found⟩ := Library.bind_ok_inv found
      obtain rfl := Library.ok_inj found
      have value := payload_max_val is_
      rw [Library.usize_saturating_sub_val, cast] at value
      simp only [familyPart]
      split
      · refine .inr ⟨trivial, st, mtu.val, runs, takes, floor, ?_⟩
        simp only [value, isV6, headers, length4, length6, header4, header6]
        simp
      · exact .inl rfl
  · obtain rfl := Library.ok_inj ((limits_to_of_not_do _ asks remote).symm.trans found)
    exact .inl rfl

/-- What the interface sends whole fits in one IP datagram. -/
theorem fits_of_interface (reached : PublicReached p state m) (holds : HoldsSettings s m) {len : Usize}
    (inside : len ≤ familyPart remote (udpLimits state.ifaceState.stack)) :
    (if isV6 remote then 8 else 28) + len.val ≤ 65535 := by
  have interface_ := part_of_interface (remote := remote) reached holds
  have inside : len.val ≤ (familyPart remote _).val := inside
  rw [interface_] at inside
  cases remote <;> simp only [isV6, headers, ↓reduceIte, Bool.false_eq_true] at inside ⊢ <;> omega

/-- IPv6 is disabled on a link that is narrower than IPv6 requires. -/
theorem narrow_of_disabled (reached : PublicReached p state m) (holds : HoldsSettings s m)
    (found : sockets.udp_calls.limits_to p.link.mem p.ip.mem state.ifaceState.stack mode remote = ok limits)
    (off : ¬ familyEnabled remote limits) : isV6 remote = true ∧ s.mtu.val < 1280 := by
  have interface_ := part_of_interface (remote := remote) reached holds
  have part := part_of_limits reached holds found
  cases remote with
  | V4 => exact (off trivial).elim
  | V6 a =>
    have zero : (familyPart (.V6 a) limits).val = 0 := congrArg (·.val) (not_not.mp off)
    refine ⟨rfl, ?_⟩
    by_contra wide
    rcases part with same | ⟨-, _, mtu, -, -, floor, value⟩
    · rw [← same, zero] at interface_
      simp [isV6, headers, wide] at interface_
      omega
    · have := floor rfl
      rw [zero] at value
      simp [isV6, headers] at value
      omega

/-- A datagram over the limit is more than the interface sends whole, or under `Do` more than the path takes. -/
theorem large_of_limits (reached : PublicReached p state m) (holds : HoldsSettings s m) (log : r.ipLog = m.ipLog)
    (found : sockets.udp_calls.limits_to p.link.mem p.ip.mem state.ifaceState.stack mode remote = ok limits) {len : Usize}
    (enabled : familyEnabled remote limits) (over : len > familyPart remote limits) :
    (s.mtu.val < headers (isV6 remote) + len.val ∨ 65535 < headers (isV6 remote) + len.val) ∨
      mode = .Do ∧ ∀ from_, PathTakesLess s r from_ remote len.val := by
  have interface_ := part_of_interface (remote := remote) reached holds
  have over : (familyPart remote limits).val < len.val := over
  rcases part_of_limits reached holds found with same | ⟨asks, st, mtu, runs, takes, -, value⟩
  · left
    rw [same, interface_] at over
    cases remote with
    | V4 => simp [isV6, headers] at over ⊢; omega
    | V6 a =>
      have some_ : (familyPart (.V6 a) limits).val ≠ 0 := fun zero => enabled (UScalar.eq_of_val_eq zero)
      rw [same, interface_] at some_
      simp only [isV6, headers, true_and, ↓reduceIte] at over some_ ⊢
      split at some_ <;> simp_all
      omega
  · by_cases long : 65535 < headers (isV6 remote) + len.val
    · exact .inl (.inr long)
    · refine .inr ⟨asks, fun from_ => ⟨st, log ▸ runs, ?_⟩⟩
      change pathTakes s.ip st from_ remote < _
      have := takes from_
      rw [value] at over
      cases remote <;> simp [isV6, headers] at over long ⊢ <;> omega

#print axioms narrow_of_disabled
#print axioms large_of_limits

end StackAccept
