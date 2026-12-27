import DhcpDecode

/-! # The rest of the translated functions

One theorem per remaining function of the translation: the derived impls
(`clone` of a `Copy` value is the value, `eq` is equality, Eq's
`assert_fields_are_eq` does nothing) and the accessors the decoder does not
call (`Header::broadcast`, `Header::reserved_flags`, `Area::stop`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpRead DhcpDecode

namespace DhcpDerived

theorem reject_clone (r : dhcp.Reject) : dhcp.Reject.Insts.CoreCloneClone.clone r = ok r := by
  cases r <;> rfl
theorem header_clone (h : dhcp.Header) : dhcp.Header.Insts.CoreCloneClone.clone h = ok h := rfl
theorem overload_clone (o : dhcp.Overload) : dhcp.Overload.Insts.CoreCloneClone.clone o = ok o := by
  cases o <;> rfl
theorem kind_clone (k : dhcp.MessageType) :
    dhcp.MessageType.Insts.CoreCloneClone.clone k = ok k := by
  cases k <;> rfl
theorem joined_clone (j : dhcp.Joined) : dhcp.Joined.Insts.CoreCloneClone.clone j = ok j := rfl
theorem phase_clone (p : dhcp.Phase) : dhcp.Phase.Insts.CoreCloneClone.clone p = ok p := by
  cases p <;> rfl
theorem stop_clone (s : dhcp.Stop) : dhcp.Stop.Insts.CoreCloneClone.clone s = ok s := by
  cases s <;> rfl
theorem area_clone (a : dhcp.Area) : dhcp.Area.Insts.CoreCloneClone.clone a = ok a := rfl
theorem message_clone (m : dhcp.Message) : dhcp.Message.Insts.CoreCloneClone.clone m = ok m := rfl

theorem header_assert_fields (h : dhcp.Header) :
    dhcp.Header.Insts.CoreCmpEq.assert_fields_are_eq h = ok () := rfl
theorem joined_assert_fields (j : dhcp.Joined) :
    dhcp.Joined.Insts.CoreCmpEq.assert_fields_are_eq j = ok () := rfl
theorem area_assert_fields (a : dhcp.Area) :
    dhcp.Area.Insts.CoreCmpEq.assert_fields_are_eq a = ok () := rfl
theorem message_assert_fields (m : dhcp.Message) :
    dhcp.Message.Insts.CoreCmpEq.assert_fields_are_eq m = ok () := rfl

/-- `m` returns, and returns `true` exactly when `p` holds. -/
def Decides (m : Result Bool) (p : Prop) : Prop := ∃ r, m = ok r ∧ (r = true ↔ p)

theorem reject_eq (a b : dhcp.Reject) :
    Decides (dhcp.Reject.Insts.CoreCmpPartialEqReject.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, dhcp.Reject.Insts.CoreCmpPartialEqReject.eq, dhcp.Reject.read_discriminant]

theorem overload_eq (a b : dhcp.Overload) :
    Decides (dhcp.Overload.Insts.CoreCmpPartialEqOverload.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, dhcp.Overload.Insts.CoreCmpPartialEqOverload.eq,
      dhcp.Overload.read_discriminant]

theorem kind_eq (a b : dhcp.MessageType) :
    Decides (dhcp.MessageType.Insts.CoreCmpPartialEqMessageType.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, dhcp.MessageType.Insts.CoreCmpPartialEqMessageType.eq,
      dhcp.MessageType.read_discriminant]

theorem phase_eq (a b : dhcp.Phase) :
    Decides (dhcp.Phase.Insts.CoreCmpPartialEqPhase.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, dhcp.Phase.Insts.CoreCmpPartialEqPhase.eq, dhcp.Phase.read_discriminant]

theorem stop_eq (a b : dhcp.Stop) :
    Decides (dhcp.Stop.Insts.CoreCmpPartialEqStop.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, dhcp.Stop.Insts.CoreCmpPartialEqStop.eq, dhcp.Stop.read_discriminant]

theorem joined_eq (a b : dhcp.Joined) :
    Decides (dhcp.Joined.Insts.CoreCmpPartialEqJoined.eq a b) (a = b) := by
  rcases a with ⟨s, f, l⟩
  rcases b with ⟨s', f', l'⟩
  simp only [Decides, dhcp.Joined.Insts.CoreCmpPartialEqJoined.eq, dhcp.Joined.mk.injEq]
  by_cases h1 : s = s' <;> by_cases h2 : f = f' <;> by_cases h3 : l = l' <;> simp_all

theorem header_eq (a b : dhcp.Header) :
    Decides (dhcp.Header.Insts.CoreCmpPartialEqHeader.eq a b) (a = b) := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
  unfold Decides dhcp.Header.Insts.CoreCmpPartialEqHeader.eq
  simp only [dhcp.Header.mk.injEq]
  repeat' split
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals simp_all

theorem area_eq (a b : dhcp.Area) :
    Decides (dhcp.Area.Insts.CoreCmpPartialEqArea.eq a b) (a = b) := by
  rcases a with ⟨p, c, l, o, k⟩
  rcases b with ⟨p', c', l', o', k'⟩
  obtain ⟨x, hx, hxv⟩ := phase_eq p p'
  obtain ⟨y, hy, hyv⟩ := joined_eq o o'
  obtain ⟨z, hz, hzv⟩ := joined_eq k k'
  simp only [Decides, dhcp.Area.Insts.CoreCmpPartialEqArea.eq, hx, hy, hz, bind_ok,
    dhcp.Area.mk.injEq]
  by_cases hc : c = c' <;> by_cases hl : l = l' <;> cases x <;> cases y <;> cases z <;> simp_all

theorem message_eq (a b : dhcp.Message) :
    Decides (dhcp.Message.Insts.CoreCmpPartialEqMessage.eq a b) (a = b) := by
  rcases a with ⟨h, o, k⟩
  rcases b with ⟨h', o', k'⟩
  obtain ⟨x, hx, hxv⟩ := header_eq h h'
  obtain ⟨y, hy, hyv⟩ := overload_eq o o'
  obtain ⟨z, hz, hzv⟩ := kind_eq k k'
  simp only [Decides, dhcp.Message.Insts.CoreCmpPartialEqMessage.eq, hx, hy, hz, bind_ok,
    dhcp.Message.mk.injEq]
  cases x <;> cases y <;> cases z <;> simp_all

#print axioms message_eq

/-- The BROADCAST bit (RFC 2131 Figure 2) is the spec's `broadcast`. -/
theorem broadcast_spec (h : dhcp.Header) :
    dhcp.Header.broadcast h = ok (decide (32768 ≤ h.flags.val)) := by
  unfold dhcp.Header.broadcast
  simp only [ok.injEq, decide_eq_decide]
  constructor <;> intro hh <;> scalar_tac

/-- The other 15 bits of 'flags' are the spec's `reservedFlags`. -/
theorem reserved_flags_spec (h : dhcp.Header) :
    ∃ r, dhcp.Header.reserved_flags h = ok r ∧ r.val = h.flags.val % 32768 := by
  unfold dhcp.Header.reserved_flags
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (U16.rem_spec (x := h.flags) (y := 32768#u16)
    (by simp))
  exact ⟨r, hr, by simpa using hrv⟩

/-- How the scan stopped, as the phase it ended in names it. -/
theorem stop_spec (a : dhcp.Area) :
    dhcp.Area.stop a = ok (match a.phase with
      | .Ended => .Ended
      | .Code => .Unterminated
      | .Length => .Overrun
      | .Value => .Overrun) := by
  unfold dhcp.Area.stop
  cases a.phase <;> rfl

end DhcpDerived
