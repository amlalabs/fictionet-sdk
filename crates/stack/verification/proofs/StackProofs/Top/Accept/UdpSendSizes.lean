import StackProofs.Top.Accept.PathMtuReads
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.StaysNow
import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.UdpEndsRefused

/-! # The longest datagram a UDP send takes

On the link it is what the interface sends whole, or what the path takes when the socket asks for `Do` and the path takes less
(`part_of_path`). To the host itself it is what the host receives.
So a send finds its family disabled only on a link too narrow for IPv6 (`narrow_of_disabled`), and a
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

/-- Under `Do` the part of the limits for a destination on the link is the interface's, or the path's with the headers off. -/
private theorem part_of_path (reached : PublicReached p state m) (holds : HoldsSettings s m)
    (found : sockets.udp_calls.path_limits p.link.mem p.ip.mem state.ifaceState.stack remote (udpLimits state.ifaceState.stack) =
      ok limits) :
    familyPart remote limits = familyPart remote (udpLimits state.ifaceState.stack) ∨
      ∃ st mtu, Machines.Rfc.Runs (ipStart s) (IpLayerTop.IpNativeRoutedStep s.ip) m.ipLog st ∧
        (∀ from_, mtu = min 65575 (pathTakes s.ip st
          ⟨isV6 remote, RfcFormIpReading.ipAddrOf from_, RfcFormIpReading.ipAddrOf remote, 0⟩)) ∧
        (isV6 remote = true → min s.mtu.val 1280 ≤ mtu) ∧
        (familyPart remote limits).val =
          min (mtu - (headers (isV6 remote) - 8)) (if isV6 remote then 65535 else 65515) - 8 := by
  have length4 : LENGTH4_MAX.val = 65515 := by unfold LENGTH4_MAX; rfl
  have length6 : LENGTH6_MAX.val = 65535 := by unfold LENGTH6_MAX; rfl
  have header4 : fictionet_layer_ip.v4.HEADER.val = 20 := by rw [IpEffect.v4_HEADER_eq]; rfl
  have header6 : fictionet_layer_ip.v6.HEADER.val = 40 := by rw [IpLayerTop.v6_header_eq]; rfl
  rw [path_limits_eq] at found
  obtain ⟨st, mtu, runs, path, takes, floor⟩ := pathMtu_reads reached holds remote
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
    · refine .inr ⟨st, mtu.val, runs, takes, floor, ?_⟩
      simp only [value, isV6, headers, length4, length6, header4, header6]
      simp
    · exact .inl rfl

/-- What UDP's Length field allows fits in one IP datagram. -/
theorem fits_of_most {len : Usize} (inside : len ≤ familyPart remote udpMost) :
    (if isV6 remote then 8 else 28) + len.val ≤ 65535 := by
  have most := udpMost_val
  cases remote <;> simp only [familyPart, isV6, ↓reduceIte, Bool.false_eq_true] at inside ⊢ <;> scalar_tac

/-- IPv6 is disabled on a link that is narrower than IPv6 requires. -/
theorem narrow_of_disabled (reached : PublicReached p state m) (holds : HoldsSettings s m) {len : Usize}
    (found : UdpLimitsFound state.ifaceState.stack mode remote len limits)
    (off : ¬ familyEnabled remote limits) : isV6 remote = true ∧ s.mtu.val < 1280 := by
  have interface_ := part_of_interface (remote := remote) reached holds
  cases remote with
  | V4 => exact (off trivial).elim
  | V6 a =>
    have zero : familyPart (.V6 a) limits = 0#usize := not_not.mp off
    refine ⟨rfl, ?_⟩
    by_contra wide
    have some_ : familyPart (.V6 a) (udpLimits state.ifaceState.stack) ≠ 0#usize := fun none_ => by
      rw [none_] at interface_
      simp [isV6, headers, wide] at interface_
      omega
    cases found with
    | link => exact some_ zero
    | path _ _ found =>
      obtain same | ⟨_, mtu, -, -, floor, value⟩ := part_of_path reached holds found
      · exact some_ (same.symm.trans zero)
      · have := floor rfl
        rw [zero] at value
        simp [isV6, headers] at value
        omega
    | inside home found =>
      obtain ⟨-, st, -, size⟩ := stays_of_turned (r := { ipLog := m.ipLog }) reached holds rfl home found
      have least : 1280 ≤ hostTakes s.ip st true := by
        have mtu : (st.hostConfig s.ip).mtu6 = s.mtu.val := by rw [holds.ip, holds.mtu]; exact m.base.ipMtu
        simp only [hostTakes, IpLayerTop.receives6, ↓reduceIte, mtu]
        omega
      have value := payloadMax_val _ _ |>.symm.trans (congrArg UScalar.val ((ite_eq_right some_).symm.trans zero))
      simp [isV6, headers, UdpLayerTop.length6_max_val] at size value
      omega

/-- A datagram over the limit that goes on the link is more than the interface sends whole, or under `Do` more than the path takes.
One for the host itself is more than the host receives. -/
theorem large_of_limits (reached : PublicReached p state m) (holds : HoldsSettings s m) (log : r.ipLog = m.ipLog) {len : Usize}
    (found : UdpLimitsFound state.ifaceState.stack mode remote len limits)
    (enabled : familyEnabled remote limits) (over : len > familyPart remote limits) :
    let stays := StaysHere s r state.ifaceState.stack.last_now.val (RfcFormIpReading.ipAddrOf remote)
    (¬ stays ∧ (s.mtu.val < headers (isV6 remote) + len.val ∨ 65535 < headers (isV6 remote) + len.val)) ∨
      (¬ stays ∧ mode = .Do ∧ ∀ from_, PathTakesLess s r from_ remote len.val) ∨
      (stays ∧ (IpNow s r (MoreThanReceived s (isV6 remote) len.val) ∨ 65535 < headers (isV6 remote) + len.val)) := by
  have interface_ := part_of_interface (remote := remote) reached holds
  have more (same : familyPart remote limits = familyPart remote (udpLimits state.ifaceState.stack)) :
      s.mtu.val < headers (isV6 remote) + len.val ∨ 65535 < headers (isV6 remote) + len.val := by
    have over : (familyPart remote limits).val < len.val := over
    rw [same, interface_] at over
    cases remote with
    | V4 => simp [isV6, headers] at over ⊢; omega
    | V6 a =>
      have some_ : (familyPart (.V6 a) limits).val ≠ 0 := fun zero => enabled (UScalar.eq_of_val_eq zero)
      rw [same, interface_] at some_
      simp only [isV6, headers, true_and, ↓reduceIte] at over some_ ⊢
      split at some_ <;> simp_all
      omega
  cases found with
  | link _ why =>
    exact .inl ⟨leaves_of_turned reached holds log (why.resolve_left (not_le.mpr over)), more rfl⟩
  | path asks away found =>
    have leaves := leaves_of_turned reached holds log away
    obtain same | ⟨st, mtu, runs, takes, -, value⟩ := part_of_path reached holds found
    · exact .inl ⟨leaves, more same⟩
    · by_cases long : 65535 < headers (isV6 remote) + len.val
      · exact .inl ⟨leaves, .inr long⟩
      · refine .inr (.inl ⟨leaves, asks, fun from_ => ⟨st, log ▸ runs, ?_⟩⟩)
        have := takes from_
        have over : (familyPart remote limits).val < len.val := over
        rw [value] at over
        cases remote <;> simp [isV6, headers] at over long this ⊢ <;> omega
  | @inside sizes home found =>
    obtain ⟨stays, st, run, size⟩ := stays_of_turned reached holds log home found
    refine .inr (.inr ⟨stays, ?_⟩)
    by_cases long : 65535 < headers (isV6 remote) + len.val
    · exact .inr long
    refine .inl ⟨st, run, ?_⟩
    unfold MoreThanReceived
    rw [← size]
    cases remote with
    | V4 =>
      have over : (payloadMax sizes.2 LENGTH4_MAX).val < len.val := over
      rw [payloadMax_val, UdpLayerTop.length4_max_val] at over
      simp only [isV6, headers, Bool.false_eq_true, ↓reduceIte] at long ⊢
      omega
    | V6 =>
      have over : len > if (udpLimits state.ifaceState.stack).2 = 0#usize then 0#usize else payloadMax sizes.2 LENGTH6_MAX := over
      rw [ite_eq_right fun none_ => enabled (ite_eq_left none_), gt_iff_lt, UScalar.lt_equiv, payloadMax_val,
        UdpLayerTop.length6_max_val] at over
      simp only [isV6, headers, ↓reduceIte] at long ⊢
      omega

#print axioms narrow_of_disabled
#print axioms large_of_limits

end StackAccept
