import TcpProtoSpec.SendStream

/-! # The highest offered edge stays ahead of the effective send window

On every log whose events meet `EventOk`, with `E` the distance from SND.UNA to the highest edge
the peer offered (`maxOfferedEdge`):

* no edge is offered before ISS is chosen, and before the first offer the effective width
  (`SndState.effWnd`) is 0;
* once an edge is offered, `E < 2^30` and the effective width is at most `E`.

Every ACK that moves SND.UNA lies in [SND.UNA, SND.NXT] and offers SEG.ACK + SEG.WND, so SND.UNA
never passes the highest edge; SND.NXT - SND.UNA < 2^30 (`sndFlight_le_window_max_of_eventOk`) and
SEG.WND < 2^30 (`peerWindow_le`) keep every offer within 2^31 of SND.UNA, where `lt32` orders
edges by their distance from SND.UNA (`lt32_offer_iff`).

* `inv_of_events`: the invariant `Inv` over the log.
* `effEdge_of_events`: every octet of the effective window `[SND.UNA, SND.UNA + effWnd)` lies
  `lt32`-before the highest offered edge. -/

open TcpProtoSpec
open TcpProtoSpec.SendStream (u32_sub_toNat u32_add_toNat u32_ofNat_toNat lt32_iff le32_iff)

set_option autoImplicit false

namespace TcpLayerTopEmitOfferedEdgeInv

/-! ## Sequence-number arithmetic -/

theorem toNat_lt (x : UInt32) : x.toNat < 4294967296 := x.toBitVec.isLt

/-- Measured from a common base `u`, with the retained edge and the ACK within 2^30 of it and
a width below 2^30, `lt32` orders the retained edge and the offer by distance from `u`. -/
theorem lt32_offer_iff (u e k : UInt32) (w : Nat)
    (hE : (e - u).toNat < 1073741824) (hK : (k - u).toNat < 1073741824) (hw : w < 1073741824) :
    lt32 e (k + UInt32.ofNat w) = true ↔ (e - u).toNat < (k - u).toNat + w := by
  have he := toNat_lt e
  have hu := toNat_lt u
  have hk := toNat_lt k
  rw [lt32_iff]
  simp only [u32_sub_toNat, u32_add_toNat, u32_ofNat_toNat] at hE hK ⊢
  omega

/-- An offer lies its width past its ACK. -/
theorem sub_offer (k : UInt32) (w : Nat) (hw : w < 4294967296) :
    ((k + UInt32.ofNat w) - k).toNat = w := by
  have hk := toNat_lt k
  simp only [u32_sub_toNat, u32_add_toNat, u32_ofNat_toNat]
  omega

/-- Moving the base forward by `k - u` takes that much off the distance to `e`. -/
theorem sub_base_shift (u e k : UInt32) (h : (k - u).toNat ≤ (e - u).toNat) :
    (e - k).toNat = (e - u).toNat - (k - u).toNat := by
  have he := toNat_lt e
  have hu := toNat_lt u
  have hk := toNat_lt k
  simp only [u32_sub_toNat] at h ⊢
  omega

/-- An ACK in [SND.UNA, SND.NXT] lies no farther from SND.UNA than SND.NXT. -/
theorem ack_le_flight (u k x : UInt32) (h1 : le32 u k = true) (h2 : le32 k x = true)
    (hx : (x - u).toNat < 2147483648) : (k - u).toNat ≤ (x - u).toNat := by
  rw [le32_iff] at h1 h2
  have hxn := toNat_lt x
  have hu := toNat_lt u
  have hk := toNat_lt k
  simp only [u32_sub_toNat] at h1 h2 hx ⊢
  omega

/-- An octet nearer to `u` than `e` lies `lt32`-before `e`. -/
theorem lt32_in_window (u e : UInt32) (j : Nat) (hE : (e - u).toNat < 1073741824)
    (hj : j < (e - u).toNat) : lt32 (u + UInt32.ofNat j) e = true := by
  have he := toNat_lt e
  have hu := toNat_lt u
  rw [lt32_iff]
  simp only [u32_sub_toNat, u32_add_toNat, u32_ofNat_toNat] at hE hj ⊢
  omega

theorem sub_self_toNat (k : UInt32) : (k - k).toNat = 0 := by
  have hk := toNat_lt k
  simp only [u32_sub_toNat]
  omega

/-! ## The edge after one more event -/

theorem maxOfferedEdge_append (a : Agreed) (p : List Event) (e : Event) :
    maxOfferedEdge a (p ++ [e]) = laterEdge (maxOfferedEdge a p) (offeredEdge a (p, e)) := by
  unfold maxOfferedEdge
  rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append]
  rfl

theorem laterEdge_none (m : Option UInt32) : laterEdge m none = m := by
  cases m <;> rfl

/-! ## The invariant -/

/-- The send variables `st` and the highest offered edge `m`: no edge before ISS, a zero
effective width before any edge, and once there is one, the edge within 2^30 of SND.UNA and the
effective width within the edge. -/
structure Inv (st : SndState) (m : Option UInt32) : Prop where
  iss_none : st.iss = none → m = none
  none_eff : m = none → st.effWnd = 0
  some_lt : ∀ e, m = some e → (e - st.una).toNat < 1073741824
  some_eff : ∀ e, m = some e → st.effWnd ≤ (e - st.una).toNat

/-- A step that offers no edge and keeps the effective width, ISS once chosen, and SND.UNA once
an edge is offered. -/
theorem inv_quiet {st st' : SndState} {m : Option UInt32} (I : Inv st m)
    (heff : st'.effWnd = st.effWnd) (huna : st'.una = st.una ∨ m = none)
    (hiss : st'.iss = none → st.iss = none) : Inv st' m := by
  refine ⟨fun h => I.iss_none (hiss h), fun h => heff ▸ I.none_eff h, ?_, ?_⟩
  · intro e he
    rcases huna with hu | hn
    · rw [hu]; exact I.some_lt e he
    · rw [hn] at he; cases he
  · intro e he
    rcases huna with hu | hn
    · rw [hu, heff]; exact I.some_eff e he
    · rw [hn] at he; cases he

/-- A step that offers the edge `k + w`, moves SND.UNA to `k`, and sets the effective width to
`w` or takes `k - SND.UNA` off it. -/
theorem inv_offer {st st' : SndState} {m : Option UInt32} (I : Inv st m) (k : UInt32) (w : Nat)
    (hsel : st.iss.isSome = true) (hw : w < 1073741824)
    (hK : (k - st.una).toNat < 1073741824)
    (huna : st'.una = k) (hiss : st'.iss = st.iss)
    (heff : st'.effWnd = w ∨ st'.effWnd = st.effWnd - (k - st.una).toNat) :
    Inv st' (laterEdge m (some (k + UInt32.ofNat w))) := by
  have hc : ((k + UInt32.ofNat w) - k).toNat = w := sub_offer k w (by omega)
  have f1 : st'.iss = none → laterEdge m (some (k + UInt32.ofNat w)) = none := by
    intro h
    rw [hiss] at h
    rw [h] at hsel
    cases hsel
  have f2 : laterEdge m (some (k + UInt32.ofNat w)) = none → st'.effWnd = 0 := by
    intro h
    cases m <;> simp [laterEdge] at h
  refine ⟨f1, f2, ?_, ?_⟩
  · intro e he
    cases m with
    | none =>
      simp only [laterEdge, Option.some.injEq] at he
      subst he
      rw [huna, hc]
      exact hw
    | some e0 =>
      have hE := I.some_lt e0 rfl
      have hiff := lt32_offer_iff st.una e0 k w hE hK hw
      simp only [laterEdge, Option.some.injEq] at he
      subst he
      rw [huna]
      by_cases hlt : lt32 e0 (k + UInt32.ofNat w) = true
      · rw [ite_eq_left hlt, hc]
        exact hw
      · rw [ite_eq_right hlt]
        have hge : ¬ (e0 - st.una).toNat < (k - st.una).toNat + w := fun h => hlt (hiff.2 h)
        rw [sub_base_shift st.una e0 k (by omega)]
        omega
  · intro e he
    cases m with
    | none =>
      have h0 := I.none_eff rfl
      simp only [laterEdge, Option.some.injEq] at he
      subst he
      rw [huna, hc]
      rcases heff with h | h <;> omega
    | some e0 =>
      have hE := I.some_lt e0 rfl
      have hEff := I.some_eff e0 rfl
      have hiff := lt32_offer_iff st.una e0 k w hE hK hw
      simp only [laterEdge, Option.some.injEq] at he
      subst he
      rw [huna]
      by_cases hlt : lt32 e0 (k + UInt32.ofNat w) = true
      · rw [ite_eq_left hlt, hc]
        have hl := hiff.1 hlt
        rcases heff with h | h <;> omega
      · rw [ite_eq_right hlt]
        have hge : ¬ (e0 - st.una).toNat < (k - st.una).toNat + w := fun h => hlt (hiff.2 h)
        rw [sub_base_shift st.una e0 k (by omega)]
        rcases heff with h | h <;> omega

theorem ite_or {α : Type} (c : Prop) [Decidable c] (x y : α) :
    (if c then x else y) = x ∨ (if c then x else y) = y := by
  by_cases h : c
  · exact Or.inl (ite_eq_left h)
  · exact Or.inr (ite_eq_right h)

/-! ## The send variables after one more event -/

theorem sent_fields (a : Agreed) (st : SndState) (p : List Event) (t : Tx) :
    (sndStep a st (p, .sent t)).effWnd = st.effWnd ∧
    ((sndStep a st (p, .sent t)).una = st.una ∨ st.iss = none) ∧
    ((sndStep a st (p, .sent t)).iss = none → st.iss = none) := by
  unfold sndStep
  dsimp only
  split
  · exact ⟨rfl, Or.inl rfl, id⟩
  · cases h : st.iss with
    | none =>
      dsimp only
      split
      · exact ⟨rfl, Or.inr rfl, fun _ => rfl⟩
      · exact ⟨rfl, Or.inl rfl, fun _ => rfl⟩
    | some s =>
      dsimp only
      refine ⟨rfl, Or.inl rfl, fun h' => ?_⟩
      simp_all

theorem recv_ack_step (a : Agreed) (st : SndState) (p : List Event) (r : Rx)
    (hA : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true) :
    (sndStep a st (p, .received r)).iss = st.iss ∧
    (sndStep a st (p, .received r)).una =
      (if (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = true then
        r.seg.header.ack else st.una) ∧
    ((sndStep a st (p, .received r)).effWnd = peerWindow r.seg (sndShiftNow a p) ∨
      (sndStep a st (p, .received r)).effWnd =
        (if (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = true then
          st.effWnd - (r.seg.header.ack - st.una).toNat else st.effWnd)) := by
  unfold sndStep
  dsimp only
  rw [ite_eq_left hA]
  exact ⟨rfl, rfl, ite_or _ _ _⟩

theorem recv_ack_out (a : Agreed) (st : SndState) (p : List Event) (r : Rx)
    (hA : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true)
    (hR : (le32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = false) :
    (sndStep a st (p, .received r)).una = st.una ∧
    (sndStep a st (p, .received r)).effWnd = st.effWnd := by
  have hadv : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = false := by
    cases h1 : lt32 st.una r.seg.header.ack <;> cases h2 : le32 r.seg.header.ack st.nxt <;>
      simp_all [le32]
  unfold sndStep
  dsimp only
  rw [ite_eq_left hA]
  dsimp only
  simp [hR, hadv]

theorem recv_syn_step (a : Agreed) (st : SndState) (p : List Event) (r : Rx)
    (hA : ¬ (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true)
    (hB : (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = true) :
    (sndStep a st (p, .received r)).iss = st.iss ∧
    (sndStep a st (p, .received r)).una = st.una ∧
    (sndStep a st (p, .received r)).effWnd = peerWindow r.seg 0 := by
  unfold sndStep
  dsimp only
  rw [ite_eq_right hA, ite_eq_left hB]
  exact ⟨rfl, rfl, rfl⟩

theorem recv_quiet_step (a : Agreed) (st : SndState) (p : List Event) (r : Rx)
    (hA : ¬ (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true)
    (hB : ¬ (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome && st.wnd.isNone) = true) :
    sndStep a st (p, .received r) = st := by
  unfold sndStep
  dsimp only
  rw [ite_eq_right hA, ite_eq_right hB]

/-- The edge a received segment offers, written out with the send variables before it. -/
theorem offeredEdge_received (a : Agreed) (p : List Event) (r : Rx) :
    offeredEdge a (p, .received r) =
      (if (r.d.action == .process && r.seg.header.flags.ack && (sndState a p).iss.isSome) = true then
        (if (le32 (sndState a p).una r.seg.header.ack && le32 r.seg.header.ack (sndState a p).nxt) = true
          then some (r.seg.header.ack + UInt32.ofNat (peerWindow r.seg (sndShiftNow a p)))
          else none)
      else if (r.d.action == .process && r.seg.isInitialSyn && (sndState a p).iss.isSome &&
          (sndState a p).wnd.isNone) = true then
        some ((sndState a p).una + UInt32.ofNat (peerWindow r.seg 0))
      else none) := rfl

theorem inv_received (a : Agreed) (p : List Event) (r : Rx)
    (I : Inv (sndState a p) (maxOfferedEdge a p))
    (hflight : (sndState a p).iss.isSome = true →
      ((sndState a p).nxt - (sndState a p).una).toNat < 1073741824)
    (hshift : sndShiftNow a p ≤ maxShift) :
    Inv (sndStep a (sndState a p) (p, .received r))
      (laterEdge (maxOfferedEdge a p) (offeredEdge a (p, .received r))) := by
  rw [offeredEdge_received]
  have hw1 : peerWindow r.seg (sndShiftNow a p) < 1073741824 :=
    Nat.lt_of_le_of_lt (TcpProtoSpec.SendStream.peerWindow_le r.seg hshift) (by decide)
  have hw0 : peerWindow r.seg 0 < 1073741824 :=
    Nat.lt_of_le_of_lt (TcpProtoSpec.SendStream.peerWindow_le r.seg (Nat.zero_le _)) (by decide)
  generalize sndState a p = st at I hflight ⊢
  generalize maxOfferedEdge a p = m at I ⊢
  by_cases hA : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
  · have hsel : st.iss.isSome = true := by
      simp only [Bool.and_eq_true] at hA
      exact hA.2
    rw [ite_eq_left hA]
    obtain ⟨hiss, huna, heff⟩ := recv_ack_step a st p r hA
    by_cases hR : (le32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = true
    · rw [ite_eq_left hR]
      have h12 : le32 st.una r.seg.header.ack = true ∧ le32 r.seg.header.ack st.nxt = true := by
        simpa only [Bool.and_eq_true] using hR
      have hfl := hflight hsel
      have hK : (r.seg.header.ack - st.una).toNat < 1073741824 := by
        have := ack_le_flight st.una r.seg.header.ack st.nxt h12.1 h12.2 (by omega)
        omega
      have hu : (sndStep a st (p, .received r)).una = r.seg.header.ack := by
        rw [huna]
        cases hlt : lt32 st.una r.seg.header.ack
        · have heq : st.una = r.seg.header.ack := by
            have h1 := h12.1
            simp only [le32, hlt, Bool.or_false, beq_iff_eq] at h1
            exact h1
          rw [heq]
          split <;> rfl
        · rw [ite_eq_left (by simp [h12.2])]
      refine inv_offer I r.seg.header.ack _ hsel hw1 hK hu hiss ?_
      rcases heff with h | h
      · exact Or.inl h
      · right
        rw [h]
        cases hlt : lt32 st.una r.seg.header.ack
        · have heq : st.una = r.seg.header.ack := by
            have h1 := h12.1
            simp only [le32, hlt, Bool.or_false, beq_iff_eq] at h1
            exact h1
          rw [ite_eq_right (by simp), heq, sub_self_toNat, Nat.sub_zero]
        · rw [ite_eq_left (by simp [h12.2])]
    · rw [ite_eq_right hR, laterEdge_none]
      have hRf : (le32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = false := by
        revert hR
        cases (le32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) <;> simp
      obtain ⟨hu, he⟩ := recv_ack_out a st p r hA hRf
      exact inv_quiet I he (Or.inl hu) (fun h => by rw [hiss] at h; exact h)
  · rw [ite_eq_right hA]
    by_cases hB : (r.d.action == .process && r.seg.isInitialSyn && st.iss.isSome &&
        st.wnd.isNone) = true
    · rw [ite_eq_left hB]
      have hsel : st.iss.isSome = true := by
        simp only [Bool.and_eq_true] at hB
        exact hB.1.2
      obtain ⟨hiss, huna, heff⟩ := recv_syn_step a st p r hA hB
      have hK : (st.una - st.una).toNat < 1073741824 := by rw [sub_self_toNat]; decide
      exact inv_offer I st.una _ hsel hw0 hK huna hiss (Or.inl heff)
    · rw [ite_eq_right hB, laterEdge_none, recv_quiet_step a st p r hA hB]
      exact I

theorem inv_step (a : Agreed) (p : List Event) (ev : Event)
    (I : Inv (sndState a p) (maxOfferedEdge a p))
    (hflight : (sndState a p).iss.isSome = true →
      ((sndState a p).nxt - (sndState a p).una).toNat < 1073741824)
    (hshift : sndShiftNow a p ≤ maxShift) :
    Inv (sndState a (p ++ [ev])) (maxOfferedEdge a (p ++ [ev])) := by
  rw [ZeroWindow.sndState_append, maxOfferedEdge_append]
  cases ev with
  | sent t =>
    have hc : offeredEdge a (p, .sent t) = none := rfl
    rw [hc, laterEdge_none]
    obtain ⟨he, hu, hi⟩ := sent_fields a (sndState a p) p t
    refine inv_quiet I he ?_ hi
    rcases hu with hu | hn
    · exact Or.inl hu
    · exact Or.inr (I.iss_none hn)
  | received r => exact inv_received a p r I hflight hshift
  | _ =>
    show Inv (sndState a p) (laterEdge (maxOfferedEdge a p) none)
    rw [laterEdge_none]
    exact I

/-- `Inv` over every log whose events meet `EventOk`. -/
theorem inv_of_events {net : Network} {cfg : LocalConfig} {a : Agreed} :
    ∀ p : List Event, (∀ pe ∈ withPrefix p, EventOk net cfg a pe) →
      Inv (sndState a p) (maxOfferedEdge a p) := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro _
    exact ⟨fun _ => rfl, fun _ => rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | append_singleton pre ev ih =>
    intro hevs
    have hpre : ∀ pe ∈ withPrefix pre, EventOk net cfg a pe := fun pe hpe =>
      hevs pe (by rw [TcpProtoSpec.Progress.withPrefix_append]; exact List.mem_append_left _ hpe)
    refine inv_step a pre ev (ih hpre) ?_ (TcpProtoSpec.SendStream.sndShift_le pre hpre)
    intro hsel
    have hb := TcpProtoSpec.SendStream.sndFlight_le_window_max_of_eventOk hpre hsel
    split_ifs at hb <;> omega

/-- Every octet of the effective send window lies `lt32`-before the highest edge the peer
offered. -/
theorem effEdge_of_events {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (hevs : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) :
    ∀ e, maxOfferedEdge a p = some e →
      ∀ j < (sndState a p).effWnd,
        lt32 ((sndState a p).una + UInt32.ofNat j) e = true := by
  intro e he j hj
  have I := inv_of_events p hevs
  exact lt32_in_window _ _ j (I.some_lt e he) (Nat.lt_of_lt_of_le hj (I.some_eff e he))

end TcpLayerTopEmitOfferedEdgeInv
