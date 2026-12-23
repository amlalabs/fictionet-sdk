import StackProofs.Top.Glue.PollIpPrepareIdleRing
import StackProofs.Effect.CutToFit

/-! Preservation of `IpExpireHostFrame`, `IpIcmpRingWf`, and `IpHeadFitsAt`
across `v4.send`, `v6.send`, `v4.timed_out`, `v6.report`, and `v6.timed_out`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev StackHostState (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R)
    (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)
private abbrev StackReasm (R MB : Usize) :=
  reasm.Reassembly (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R)
    (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section SendTimeoutLeaves

variable {R MB : Usize}

private theorem v4_send_keeps_frame_and_head
    {h h' : StackHostState R MB} {ends : U32 × U32}
    {msg : fictionet_proto_ip.icmp.Message} {data : Slice U8}
    {entries : Slice Pmtu6} {eff : U64}
    (hData : data.length ≤ 68)
    (hRun : v4.send (ipMem R MB) h ends msg data = ok h') :
    IpExpireHostFrame h h' ∧ h'.now = h.now ∧
    (IpPmtu6Floor h →
      (∀ (j : Nat) (hj : j < entries.val.length),
        (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val) →
      IpIcmpRingWf h.icmp →
      IpHeadFitsAt (ipMem R MB) h.icmp entries h.payload_max.2 eff h.config.path_mtu_expiry_ms.2 →
      IpIcmpRingWf h'.icmp ∧
      IpHeadFitsAt (ipMem R MB) h'.icmp entries h'.payload_max.2 eff h'.config.path_mtu_expiry_ms.2) := by
  unfold v4.send at hRun
  obtain ⟨i, hi, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨len, hLen, hRun⟩ := Library.bind_ok_inv hRun
  have hiVal : i.val = 28 := by
    obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
      (Usize.add_spec (x := v4.HEADER) (y := 8#usize)
        (by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; scalar_tac))
    cases Library.ok_inj (hi.symm.trans hZ)
    unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN at hVal
    simpa using hVal
  have hLenVal : len.val = 28 + data.length := by
    obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
      (Usize.add_spec (x := i) (y := Slice.len data) (by scalar_tac))
    cases Library.ok_inj (hLen.symm.trans hZ)
    simpa [hiVal, Slice.len] using hVal
  by_cases hMtu : len > h.config.mtu
  · simp only [hMtu, ↓reduceIte, ok.injEq] at hRun; subst hRun
    exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
  · simp only [hMtu, ↓reduceIte] at hRun
    obtain ⟨o, _, hRun⟩ := Library.bind_ok_inv hRun
    cases o with
    | none => cases Library.ok_inj hRun; exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
    | some hop =>
      obtain ⟨⟨o1, slotBack⟩, hSlot, hRun⟩ := Library.bind_ok_inv hRun
      simp only [uncurry_apply_pair] at hRun
      cases o1 with
      | none =>
        cases Library.ok_inj hRun
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
          fun hFl hEnt hWf hHd =>
            icmp_slot_push_keeps_head (h := h) (q1 := h.icmp) hFl hEnt hWf hHd hSlot (Or.inl ⟨rfl, rfl⟩)⟩
      | some place =>
        by_cases hBig : len > Slice.len place
        · simp only [hBig, ↓reduceIte, ok.injEq] at hRun; subst hRun
          exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
            fun hFl hEnt hWf hHd =>
              icmp_slot_push_keeps_head (h := h) hFl hEnt hWf hHd hSlot
                (Or.inr ⟨place, place, rfl, rfl, rfl, Or.inl rfl⟩)⟩
        · simp only [hBig, ↓reduceIte] at hRun
          have hLenPlace : len.val ≤ place.length := Nat.le_of_not_gt hBig
          obtain ⟨⟨out, idxBack⟩, hIdx, hRun⟩ := Library.bind_ok_inv hRun
          simp only [uncurry_apply_pair] at hRun
          have hBackLen := range_to_back_len hLenPlace hIdx
          obtain ⟨⟨_, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
          simp only [uncurry_apply_pair] at hRun
          obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
          obtain ⟨⟨_, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
          simp only [uncurry_apply_pair] at hRun
          obtain ⟨⟨_, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
          simp only [uncurry_apply_pair] at hRun
          obtain ⟨⟨b, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
          simp only [uncurry_apply_pair] at hRun
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun; subst hRun
            exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
              fun hFl hEnt hWf hHd =>
                icmp_slot_push_keeps_head (h := h) hFl hEnt hWf hHd hSlot
                  (Or.inr ⟨place, idxBack _, rfl, hBackLen _, rfl, Or.inl rfl⟩)⟩
          | true =>
            simp only [↓reduceIte] at hRun
            obtain ⟨⟨_, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
            simp only [uncurry_apply_pair] at hRun
            obtain ⟨⟨_, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
            simp only [uncurry_apply_pair] at hRun
            obtain ⟨⟨b1, out4⟩, _, hRun⟩ := Library.bind_ok_inv hRun
            simp only [uncurry_apply_pair] at hRun
            cases b1 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun; subst hRun
              exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
                fun hFl hEnt hWf hHd =>
                  icmp_slot_push_keeps_head (h := h) hFl hEnt hWf hHd hSlot
                    (Or.inr ⟨place, idxBack out4, rfl, hBackLen out4, rfl, Or.inl rfl⟩)⟩
            | true =>
              simp only [↓reduceIte] at hRun
              obtain ⟨i4, hPush, hOk⟩ := Library.bind_ok_inv hRun
              cases Library.ok_inj hOk
              exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
                fun hFl hEnt hWf hHd =>
                  icmp_slot_push_keeps_head (h := h) hFl hEnt hWf hHd hSlot
                    (Or.inr ⟨place, idxBack out4, rfl, hBackLen out4, rfl,
                      Or.inr ⟨len, hop, hLenPlace, by omega, hPush⟩⟩)⟩

private theorem v6_send_keeps_frame_and_head
    {h h' : StackHostState R MB} {ends : U128 × U128}
    {msg : fictionet_proto_ip.icmp.Message} {data : Array (Slice U8) 3#usize} {room : Usize}
    {entries : Slice Pmtu6} {eff : U64}
    (hRoom : room.val ≤ 1232)
    (hRun : v6.send (ipMem R MB) h ends msg data room = ok h') :
    IpExpireHostFrame h h' ∧ h'.now = h.now ∧
    (IpPmtu6Floor h →
      (∀ (j : Nat) (hj : j < entries.val.length),
        (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val) →
      IpIcmpRingWf h.icmp →
      IpHeadFitsAt (ipMem R MB) h.icmp entries h.payload_max.2 eff h.config.path_mtu_expiry_ms.2 →
      IpIcmpRingWf h'.icmp ∧
      IpHeadFitsAt (ipMem R MB) h'.icmp entries h'.payload_max.2 eff h'.config.path_mtu_expiry_ms.2) := by
  unfold v6.send at hRun
  obtain ⟨s, _, hRun⟩ := Library.bind_ok_inv hRun
  by_cases hc0 : Slice.len s > room
  · simp only [hc0, ↓reduceIte, ok.injEq] at hRun; subst hRun; exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
  · simp only [hc0, ↓reduceIte] at hRun
    obtain ⟨s1, _, hRun⟩ := Library.bind_ok_inv hRun
    obtain ⟨i3, hi3, hRun⟩ := Library.bind_ok_inv hRun
    by_cases hc1 : Slice.len s1 > i3
    · simp only [hc1, ↓reduceIte, ok.injEq] at hRun; subst hRun; exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
    · simp only [hc1, ↓reduceIte] at hRun
      obtain ⟨s2, _, hRun⟩ := Library.bind_ok_inv hRun
      obtain ⟨i6, hi6, hRun⟩ := Library.bind_ok_inv hRun
      obtain ⟨i8, hi8, hRun⟩ := Library.bind_ok_inv hRun
      by_cases hc2 : Slice.len s2 > i8
      · simp only [hc2, ↓reduceIte, ok.injEq] at hRun; subst hRun; exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
      · simp only [hc2, ↓reduceIte] at hRun
        obtain ⟨i9, hi9, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨i11, hi11, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨i13, hi13, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨len, hLen, hRun⟩ := Library.bind_ok_inv hRun
        have hLen1280 : len.val ≤ 1280 := by
          have hs0 : s.length ≤ room.val := Nat.le_of_not_gt hc0
          have hi3v : i3.val = room.val - s.length := by
            obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
              (Usize.sub_spec (x := room) (y := Slice.len s) (by simp [Slice.len]; omega))
            cases Library.ok_inj (hi3.symm.trans hZ); simpa [Slice.len] using hVal.1
          have hs1 : s1.length ≤ room.val - s.length := by
            have : s1.length ≤ i3.val := Nat.le_of_not_gt hc1; omega
          have hi6v : i6.val = room.val - s.length := by
            obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
              (Usize.sub_spec (x := room) (y := Slice.len s) (by simp [Slice.len]; omega))
            cases Library.ok_inj (hi6.symm.trans hZ); simpa [Slice.len] using hVal.1
          have hi8v : i8.val = room.val - s.length - s1.length := by
            obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
              (Usize.sub_spec (x := i6) (y := Slice.len s1) (by rw [hi6v]; simp [Slice.len]; omega))
            cases Library.ok_inj (hi8.symm.trans hZ); simpa [Slice.len, hi6v] using hVal.1
          have hs2 : s2.length ≤ room.val - s.length - s1.length := by
            have : s2.length ≤ i8.val := Nat.le_of_not_gt hc2; omega
          have hi9v : i9.val = 48 := by
            obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
              (Usize.add_spec (x := v6.HEADER) (y := 8#usize)
                (by unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; scalar_tac))
            cases Library.ok_inj (hi9.symm.trans hZ)
            unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER at hVal
            simpa using hVal
          have hi11v : i11.val = 48 + s.length := by
            obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
              (Usize.add_spec (x := i9) (y := Slice.len s) (by scalar_tac))
            cases Library.ok_inj (hi11.symm.trans hZ); simpa [hi9v, Slice.len] using hVal
          have hi13v : i13.val = 48 + s.length + s1.length := by
            obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
              (Usize.add_spec (x := i11) (y := Slice.len s1) (by scalar_tac))
            cases Library.ok_inj (hi13.symm.trans hZ); simpa [hi11v, Slice.len] using hVal
          have hLenV : len.val = 48 + s.length + s1.length + s2.length := by
            obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
              (Usize.add_spec (x := i13) (y := Slice.len s2) (by scalar_tac))
            cases Library.ok_inj (hLen.symm.trans hZ); simpa [hi13v, Slice.len] using hVal
          omega
        obtain ⟨o, _, hRun⟩ := Library.bind_ok_inv hRun
        cases o with
        | none => cases Library.ok_inj hRun; exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
        | some hop =>
          obtain ⟨⟨o1, slotBack⟩, hSlot, hRun⟩ := Library.bind_ok_inv hRun
          simp only [uncurry_apply_pair] at hRun
          cases o1 with
          | none =>
            cases Library.ok_inj hRun
            exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
              fun hFl hEnt hWf hHd =>
                icmp_slot_push_keeps_head (h := h) (q1 := h.icmp) hFl hEnt hWf hHd hSlot (Or.inl ⟨rfl, rfl⟩)⟩
          | some place =>
            by_cases hBig : len > Slice.len place
            · simp only [hBig, ↓reduceIte, ok.injEq] at hRun; subst hRun
              exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
                fun hFl hEnt hWf hHd =>
                  icmp_slot_push_keeps_head (h := h) hFl hEnt hWf hHd hSlot
                    (Or.inr ⟨place, place, rfl, rfl, rfl, Or.inl rfl⟩)⟩
            · simp only [hBig, ↓reduceIte] at hRun
              have hLenPlace : len.val ≤ place.length := Nat.le_of_not_gt hBig
              obtain ⟨⟨out, idxBack⟩, hIdx, hRun⟩ := Library.bind_ok_inv hRun
              simp only [uncurry_apply_pair] at hRun
              have hBackLen := range_to_back_len hLenPlace hIdx
              obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
              obtain ⟨⟨_, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
              simp only [uncurry_apply_pair] at hRun
              obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
              obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
              obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
              obtain ⟨⟨_, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
              simp only [uncurry_apply_pair] at hRun
              obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
              obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
              obtain ⟨⟨_, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
              simp only [uncurry_apply_pair] at hRun
              obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
              obtain ⟨⟨_, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
              simp only [uncurry_apply_pair] at hRun
              obtain ⟨⟨r, s10⟩, _, hRun⟩ := Library.bind_ok_inv hRun
              simp only [uncurry_apply_pair] at hRun
              cases r with
              | Err _ =>
                cases Library.ok_inj hRun
                exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
                  fun hFl hEnt hWf hHd =>
                    icmp_slot_push_keeps_head (h := h) hFl hEnt hWf hHd hSlot
                      (Or.inr ⟨place, idxBack _, rfl, hBackLen _, rfl, Or.inl rfl⟩)⟩
              | Ok i22 =>
                dsimp only at hRun
                split at hRun
                · obtain ⟨⟨_, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
                  simp only [uncurry_apply_pair] at hRun
                  obtain ⟨⟨_, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
                  simp only [uncurry_apply_pair] at hRun
                  obtain ⟨⟨b, out6⟩, _, hRun⟩ := Library.bind_ok_inv hRun
                  simp only [uncurry_apply_pair] at hRun
                  cases b with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun; subst hRun
                    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
                      fun hFl hEnt hWf hHd =>
                        icmp_slot_push_keeps_head (h := h) hFl hEnt hWf hHd hSlot
                          (Or.inr ⟨place, idxBack out6, rfl, hBackLen out6, rfl, Or.inl rfl⟩)⟩
                  | true =>
                    simp only [↓reduceIte] at hRun
                    obtain ⟨i24, hPush, hOk⟩ := Library.bind_ok_inv hRun
                    cases Library.ok_inj hOk
                    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
                      fun hFl hEnt hWf hHd =>
                        icmp_slot_push_keeps_head (h := h) hFl hEnt hWf hHd hSlot
                          (Or.inr ⟨place, idxBack out6, rfl, hBackLen out6, rfl,
                            Or.inr ⟨len, hop, hLenPlace, hLen1280, hPush⟩⟩)⟩
                · cases Library.ok_inj hRun
                  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
                    fun hFl hEnt hWf hHd =>
                      icmp_slot_push_keeps_head (h := h) hFl hEnt hWf hHd hSlot
                        (Or.inr ⟨place, idxBack _, rfl, hBackLen _, rfl, Or.inl rfl⟩)⟩

private theorem cut_length_le {mtu : Usize} {quote cut : Slice U8}
    (ran : v4.cut_to_fit mtu quote = ok cut) : cut.length ≤ quote.length := by
  obtain ⟨_, ran', value⟩ := StackEffect.cut_to_fit_runs mtu quote
  cases Library.ok_inj (ran.symm.trans ran')
  show cut.val.length ≤ quote.val.length
  rw [value]; exact List.length_take_le' _ _

theorem v4_timed_out_keeps_frame_and_head
    {h h' : StackHostState R MB} {g : StackReasm R MB} {atIdx : Usize} {now : U64}
    {entries : Slice Pmtu6} {eff : U64}
    (hRun : v4.timed_out (ipMem R MB) h g atIdx now = ok h') :
    IpExpireHostFrame h h' ∧ h'.now = h.now ∧
    (IpPmtu6Floor h →
      (∀ (j : Nat) (hj : j < entries.val.length),
        (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val) →
      IpIcmpRingWf h.icmp →
      IpHeadFitsAt (ipMem R MB) h.icmp entries h.payload_max.2 eff h.config.path_mtu_expiry_ms.2 →
      IpIcmpRingWf h'.icmp ∧
      IpHeadFitsAt (ipMem R MB) h'.icmp entries h'.payload_max.2 eff h'.config.path_mtu_expiry_ms.2) := by
  unfold v4.timed_out at hRun
  obtain ⟨slot, _, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨⟨lc, b⟩, _, hRun⟩ := Library.bind_ok_inv hRun
  simp only [uncurry_apply_pair] at hRun
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun; subst hRun
    exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
  | true =>
    simp only [↓reduceIte] at hRun
    by_cases hHd : (slot.head < v4.HEADER || slot.head > 60#usize) = true
    · simp only [hHd, ↓reduceIte, ok.injEq] at hRun; subst hRun
      exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
    · simp only [hHd, Bool.false_eq_true, ↓reduceIte] at hRun
      obtain ⟨unit, _, hRun⟩ := Library.bind_ok_inv hRun
      by_cases hU : Slice.len unit < slot.head
      · simp only [hU, ↓reduceIte, ok.injEq] at hRun; subst hRun
        exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
      · simp only [hU, ↓reduceIte] at hRun
        obtain ⟨qlen, hQlen, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨total, hTot, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨⟨_, _⟩, _, hRun⟩ := Library.bind_ok_inv hRun
        simp only [uncurry_apply_pair] at hRun
        obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨⟨_, idxBack1⟩, _, hRun⟩ := Library.bind_ok_inv hRun
        simp only [uncurry_apply_pair] at hRun
        obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨s5, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨quote, hQuote, hRun⟩ := Library.bind_ok_inv hRun
        have hQuoteLen : quote.length ≤ 68 := by
          have hHeadLe : slot.head.val ≤ 60 := by
            have h1 : ¬ (slot.head > 60#usize) := by
              intro hGt; exact hHd (Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true hGt)))
            exact Nat.le_of_not_gt h1
          have h8 : (8#usize).val = 8 := rfl
          have hQL : qlen.val ≤ 8 := by
            split at hQlen
            · rename_i hLt; cases Library.ok_inj hQlen; have : slot.zero.val < 8 := hLt; omega
            · cases Library.ok_inj hQlen; omega
          have hTotV : total.val = slot.head.val + qlen.val := by
            obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
              (Usize.add_spec (x := slot.head) (y := qlen) (by scalar_tac))
            cases Library.ok_inj (hTot.symm.trans hZ); exact hVal
          obtain ⟨q', hQOk, _, hQLen⟩ := Library.ok_of_spec
            (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
              { «end» := total } (idxBack1 s5).to_slice
              (by simp [Slice.length, Array.to_slice]; omega))
          cases Library.ok_inj (hQuote.symm.trans hQOk)
          dsimp only at hQLen; omega
        simp only [lift, bind_ok] at hRun
        obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨b1, _, hRun⟩ := Library.bind_ok_inv hRun
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun; subst hRun
          exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
        | true =>
          simp only [↓reduceIte] at hRun
          by_cases hIcmp : slot.key.protocol = v4.ICMP
          · simp only [hIcmp, ↓reduceIte] at hRun
            obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
            obtain ⟨b2, _, hRun⟩ := Library.bind_ok_inv hRun
            cases b2 with
            | true =>
              simp only [↓reduceIte, ok.injEq] at hRun; subst hRun
              exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hRun
              obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
              obtain ⟨_, hCut, hSend⟩ := Library.bind_ok_inv hRun
              exact v4_send_keeps_frame_and_head (Nat.le_trans (cut_length_le hCut) hQuoteLen) hSend
          · simp only [hIcmp, ↓reduceIte] at hRun
            obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
            obtain ⟨_, hCut, hSend⟩ := Library.bind_ok_inv hRun
            exact v4_send_keeps_frame_and_head (Nat.le_trans (cut_length_le hCut) hQuoteLen) hSend

private theorem v6_report_send_tail
    {h h' : StackHostState R MB} {s : Slice U8} {invoking : Array (Slice U8) 3#usize}
    {ends : U128 × U128} {err : fictionet_proto_ip.icmp.Message} {now : U64}
    {entries : Slice Pmtu6} {eff : U64}
    (hRun :
      (do
        let (b4, l) ← icmp.Limit.take h.limit now
        if b4 then
          let i ← v6.MTU_MIN - v6.HEADER
          let room ← i - 8#usize
          let first ← v6.cut s room
          let s1 ← Array.index_usize invoking 1#usize
          let i1 := Slice.len first
          let i2 ← room - i1
          let second ← v6.cut s1 i2
          let s2 ← Array.index_usize invoking 2#usize
          let i3 := Slice.len first
          let i4 ← room - i3
          let i5 := Slice.len second
          let i6 ← i4 - i5
          let third ← v6.cut s2 i6
          v6.send (ipMem R MB) { h with limit := l } ends err
            (Array.make 3#usize [first, second, third]) room
        else ok { h with limit := l }) = ok h') :
    IpExpireHostFrame h h' ∧ h'.now = h.now ∧
    (IpPmtu6Floor h →
      (∀ (j : Nat) (hj : j < entries.val.length),
        (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val) →
      IpIcmpRingWf h.icmp →
      IpHeadFitsAt (ipMem R MB) h.icmp entries h.payload_max.2 eff h.config.path_mtu_expiry_ms.2 →
      IpIcmpRingWf h'.icmp ∧
      IpHeadFitsAt (ipMem R MB) h'.icmp entries h'.payload_max.2 eff h'.config.path_mtu_expiry_ms.2) := by
  obtain ⟨⟨b4, l⟩, _, hRun⟩ := Library.bind_ok_inv hRun
  simp only [uncurry_apply_pair] at hRun
  cases b4 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun
    cases hRun
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      fun _ _ hw hf => ⟨hw, hf⟩⟩
  | true =>
    simp only [↓reduceIte] at hRun
    obtain ⟨i, hi, hRun⟩ := Library.bind_ok_inv hRun
    obtain ⟨room, hRm, hRun⟩ := Library.bind_ok_inv hRun
    obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
    obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
    obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
    obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
    obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
    obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
    obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
    obtain ⟨_, _, hSend⟩ := Library.bind_ok_inv hRun
    have hRmVal : room.val ≤ 1232 := by
      have hiV : i.val = 1240 := by
        obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
          (Usize.sub_spec (x := v6.MTU_MIN) (y := v6.HEADER)
            (by unfold v6.MTU_MIN v6.HEADER fictionet_proto_ip.ipv6.HEADER; scalar_tac))
        cases Library.ok_inj (hi.symm.trans hZ)
        unfold v6.MTU_MIN v6.HEADER fictionet_proto_ip.ipv6.HEADER at hVal
        simpa using hVal.1
      obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := i) (y := 8#usize) (by scalar_tac))
      cases Library.ok_inj (hRm.symm.trans hZ)
      have h8 : (8#usize).val = 8 := rfl
      omega
    obtain ⟨hFr, hNow, hRest⟩ := v6_send_keeps_frame_and_head (h := { h with limit := l }) hRmVal hSend
    exact ⟨⟨hFr.config, hFr.last4, hFr.last6, hFr.payload_max, hFr.routes4_len, hFr.routes6_len,
        hFr.last4_until, hFr.last6_until, hFr.want_wake, hFr.pmtu6, hFr.path_mtu_entries,
        hFr.has_pmtu4, hFr.has_pmtu6, hFr.ident4_wake⟩,
      hNow, fun hFl hEnt hWf hHd =>
        hRest ⟨hFl.payloadFloor, hFl.payloadAdd, hFl.pmtu6Entries⟩ hEnt hWf hHd⟩

private theorem v6_report_branch
    {h h' : StackHostState R MB} {s : Slice U8} {invoking : Array (Slice U8) 3#usize}
    {fixed : fictionet_proto_ip.ipv6.Fixed} {rep : v6.Report6} {now : U64}
    {entries : Slice Pmtu6} {eff : U64} {c : Bool}
    (hRun :
      (if c = true then ok h
       else do
         let b2 ← v6.Host.own6 (ipMem R MB) h fixed.destination
         if b2 then
           let o1 ← Host.next_hop6 (ipMem R MB) h fixed.source
           let b3 := core.option.Option.is_none o1
           if b3 then ok h
           else if h.icmp.len >= h.icmp.count then ok h
           else do
             let (b4, l) ← icmp.Limit.take h.limit now
             if b4 then
               let i ← v6.MTU_MIN - v6.HEADER
               let room ← i - 8#usize
               let first ← v6.cut s room
               let s1 ← Array.index_usize invoking 1#usize
               let i1 := Slice.len first
               let i2 ← room - i1
               let second ← v6.cut s1 i2
               let s2 ← Array.index_usize invoking 2#usize
               let i3 := Slice.len first
               let i4 ← room - i3
               let i5 := Slice.len second
               let i6 ← i4 - i5
               let third ← v6.cut s2 i6
               v6.send (ipMem R MB) { h with limit := l } (fixed.source, fixed.destination) rep.error
                 (Array.make 3#usize [first, second, third]) room
             else ok { h with limit := l }
         else if h.v6_len > 0#usize then do
           let s1 ← (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6
           let c1 ← Slice.index_usize s1 0#usize
           let o1 ← Host.next_hop6 (ipMem R MB) h fixed.source
           let b3 := core.option.Option.is_none o1
           if b3 then ok h
           else if h.icmp.len >= h.icmp.count then ok h
           else do
             let (b4, l) ← icmp.Limit.take h.limit now
             if b4 then
               let i ← v6.MTU_MIN - v6.HEADER
               let room ← i - 8#usize
               let first ← v6.cut s room
               let s2 ← Array.index_usize invoking 1#usize
               let i1 := Slice.len first
               let i2 ← room - i1
               let second ← v6.cut s2 i2
               let s3 ← Array.index_usize invoking 2#usize
               let i3 := Slice.len first
               let i4 ← room - i3
               let i5 := Slice.len second
               let i6 ← i4 - i5
               let third ← v6.cut s3 i6
               v6.send (ipMem R MB) { h with limit := l } (fixed.source, c1.address) rep.error
                 (Array.make 3#usize [first, second, third]) room
             else ok { h with limit := l }
         else ok h) = ok h') :
    IpExpireHostFrame h h' ∧ h'.now = h.now ∧
    (IpPmtu6Floor h →
      (∀ (j : Nat) (hj : j < entries.val.length),
        (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val) →
      IpIcmpRingWf h.icmp →
      IpHeadFitsAt (ipMem R MB) h.icmp entries h.payload_max.2 eff h.config.path_mtu_expiry_ms.2 →
      IpIcmpRingWf h'.icmp ∧
      IpHeadFitsAt (ipMem R MB) h'.icmp entries h'.payload_max.2 eff h'.config.path_mtu_expiry_ms.2) := by
  cases c with
  | true =>
    simp only [↓reduceIte, ok.injEq] at hRun; subst hRun
    exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hRun
    obtain ⟨b2, _, hRun⟩ := Library.bind_ok_inv hRun
    cases b2 with
    | true =>
      simp only [↓reduceIte] at hRun
      obtain ⟨o1, _, hRun⟩ := Library.bind_ok_inv hRun
      by_cases hb3 : core.option.Option.is_none o1 = true
      · simp only [hb3, ↓reduceIte, ok.injEq] at hRun; subst hRun
        exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
      · simp only [hb3, Bool.false_eq_true, ↓reduceIte] at hRun
        by_cases hFull : h.icmp.len >= h.icmp.count
        · simp only [hFull, ↓reduceIte, ok.injEq] at hRun; subst hRun
          exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
        · simp only [hFull, ↓reduceIte] at hRun
          exact v6_report_send_tail hRun
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hRun
      by_cases hV6 : h.v6_len > 0#usize
      · simp only [hV6, ↓reduceIte] at hRun
        obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
        obtain ⟨o1, _, hRun⟩ := Library.bind_ok_inv hRun
        by_cases hb3 : core.option.Option.is_none o1 = true
        · simp only [hb3, ↓reduceIte, ok.injEq] at hRun; subst hRun
          exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
        · simp only [hb3, Bool.false_eq_true, ↓reduceIte] at hRun
          by_cases hFull : h.icmp.len >= h.icmp.count
          · simp only [hFull, ↓reduceIte, ok.injEq] at hRun; subst hRun
            exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
          · simp only [hFull, ↓reduceIte] at hRun
            exact v6_report_send_tail hRun
      · simp only [hV6, ↓reduceIte, ok.injEq] at hRun; subst hRun
        exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩

private theorem v6_report_keeps_frame_and_head
    {h h' : StackHostState R MB} {now : U64} {cast : fictionet_interface_packets.LinkCast}
    {invoking : Array (Slice U8) 3#usize} {rep : v6.Report6}
    {entries : Slice Pmtu6} {eff : U64}
    (hRun : v6.report (ipMem R MB) h now cast invoking rep = ok h') :
    IpExpireHostFrame h h' ∧ h'.now = h.now ∧
    (IpPmtu6Floor h →
      (∀ (j : Nat) (hj : j < entries.val.length),
        (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val) →
      IpIcmpRingWf h.icmp →
      IpHeadFitsAt (ipMem R MB) h.icmp entries h.payload_max.2 eff h.config.path_mtu_expiry_ms.2 →
      IpIcmpRingWf h'.icmp ∧
      IpHeadFitsAt (ipMem R MB) h'.icmp entries h'.payload_max.2 eff h'.config.path_mtu_expiry_ms.2) := by
  unfold v6.report at hRun
  obtain ⟨s, _, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨o, _, hRun⟩ := Library.bind_ok_inv hRun
  cases o with
  | none => cases Library.ok_inj hRun; exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
  | some fixed =>
    obtain ⟨b, _, hRun⟩ := Library.bind_ok_inv hRun
    by_cases hBad : ((fixed.source = 0#u128 || fixed.source = 1#u128) || b) = true
    · simp only [hBad, ↓reduceIte, ok.injEq] at hRun; subst hRun
      exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
    · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hRun
      obtain ⟨b1, _, hRun⟩ := Library.bind_ok_inv hRun
      cases cast <;> exact v6_report_branch hRun

theorem v6_timed_out_keeps_frame_and_head
    {h h' : StackHostState R MB} {g : StackReasm R MB} {atIdx : Usize} {now : U64}
    {entries : Slice Pmtu6} {eff : U64}
    (hRun : v6.timed_out (ipMem R MB) h g atIdx now = ok h') :
    IpExpireHostFrame h h' ∧ h'.now = h.now ∧
    (IpPmtu6Floor h →
      (∀ (j : Nat) (hj : j < entries.val.length),
        (entries.val[j]'hj).mtu ≠ 0#u32 → 1280 ≤ (entries.val[j]'hj).mtu.val) →
      IpIcmpRingWf h.icmp →
      IpHeadFitsAt (ipMem R MB) h.icmp entries h.payload_max.2 eff h.config.path_mtu_expiry_ms.2 →
      IpIcmpRingWf h'.icmp ∧
      IpHeadFitsAt (ipMem R MB) h'.icmp entries h'.payload_max.2 eff h'.config.path_mtu_expiry_ms.2) := by
  unfold v6.timed_out at hRun
  obtain ⟨slot, _, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨unit, _, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨_, _, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨tail, _, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨o, _, hRun⟩ := Library.bind_ok_inv hRun
  cases o with
  | none =>
    simp only [lift, bind_ok] at hRun
    exact v6_report_keeps_frame_and_head hRun
  | some p =>
    rcases p with ⟨i1, upper⟩
    simp only [uncurry_apply_pair] at hRun
    split at hRun
    · by_cases hLt : upper < Slice.len tail
      · simp only [hLt, ↓reduceIte] at hRun
        obtain ⟨i3, _, hRun⟩ := Library.bind_ok_inv hRun
        by_cases hErr : ((i3 < 128#u8) || (i3 = 137#u8)) = true
        · simp only [hErr, ↓reduceIte, ok.injEq] at hRun; subst hRun
          exact ⟨.refl h, rfl, fun _ _ hw hf => ⟨hw, hf⟩⟩
        · simp only [hErr, Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at hRun
          exact v6_report_keeps_frame_and_head hRun
      · simp only [hLt, ↓reduceIte, lift, bind_ok] at hRun
        exact v6_report_keeps_frame_and_head hRun
    · simp only [lift, bind_ok] at hRun
      exact v6_report_keeps_frame_and_head hRun

end SendTimeoutLeaves

#print axioms v4_timed_out_keeps_frame_and_head
#print axioms v6_timed_out_keeps_frame_and_head

end StackGlue.Poll
