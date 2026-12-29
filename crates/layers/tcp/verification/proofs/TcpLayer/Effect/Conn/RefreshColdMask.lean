module

public import FictionetLayerTcp.Groups.conn_COLD_DEFERRED
public import FictionetLayerTcp.Groups.conn_COLD_LIMITED
import Library
import all FictionetLayerTcp.Groups.conn_COLD_DEFERRED
import all FictionetLayerTcp.Groups.conn_COLD_LIMITED

/-! # `Conn::refresh_cold_mask`, the one place proofs read it

`refresh_cold_mask_eq` states what the translation computes, exactly. It is
the only proof that unfolds `conn.Conn.refresh_cold_mask`; every other proof
rewrites with it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `Conn::refresh_cold_mask`. -/
theorem conn.Conn.refresh_cold_mask_eq
  {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) :
  conn.Conn.refresh_cold_mask coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self = (do
  let (r, in_fast) ←
    match self.incarnation.congestion.recovery with
    | congestion.Recovery.None => ok (congestion.Recovery.None, false)
    | congestion.Recovery.Fast => ok (congestion.Recovery.Fast, true)
    | congestion.Recovery.Timeout => ok (congestion.Recovery.Timeout, false)
  let in_timeout ←
    match r with
    | congestion.Recovery.None => ok false
    | congestion.Recovery.Fast => ok false
    | congestion.Recovery.Timeout => ok true
  let (o, b) ←
    match self.settings.hop_limit with
    | none => ok (none, false)
    | some _ => ok (self.settings.hop_limit, true)
  let (e, b1) ←
    match self.incarnation.ecn.enabled with
    | conn.Ecn.Off => ok (conn.Ecn.Off, false)
    | conn.Ecn.On => ok (conn.Ecn.On, true)
  let (e1, b2) ←
    match self.incarnation.agreed.ecn with
    | conn.Ecn.Off => ok (conn.Ecn.Off, false)
    | conn.Ecn.On => ok (conn.Ecn.On, true)
  let (s, b3) ←
    match self.incarnation.state with
    | conn.State.Closed => ok (conn.State.Closed, true)
    | conn.State.Listen => ok (conn.State.Listen, true)
    | conn.State.SynSent => ok (conn.State.SynSent, true)
    | conn.State.SynReceived => ok (conn.State.SynReceived, false)
    | conn.State.Established => ok (conn.State.Established, false)
    | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
    | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
    | conn.State.CloseWait => ok (conn.State.CloseWait, false)
    | conn.State.Closing => ok (conn.State.Closing, false)
    | conn.State.LastAck => ok (conn.State.LastAck, false)
    | conn.State.TimeWait => ok (conn.State.TimeWait, false)
  let (s1, b4) ←
    match self.incarnation.agreed.stamps with
    | conn.Stamps.Off => ok (conn.Stamps.Off, false)
    | conn.Stamps.On => ok (conn.Stamps.On, true)
  let (a, b5) ←
    match self.settings.algorithm with
    | congestion.Algorithm.Reno => ok (congestion.Algorithm.Reno, true)
    | congestion.Algorithm.Cubic => ok (congestion.Algorithm.Cubic, false)
  let b6 ← match e1 with
             | conn.Ecn.Off => ok false
             | conn.Ecn.On => ok true
  let b7 ←
    match a with
    | congestion.Algorithm.Reno => ok true
    | congestion.Algorithm.Cubic => ok false
  let i ←
    lift (UScalar.cast_fromBool .U8 ((((((((((((((((self.settings.tos != 0#u8)
      || b) || b1) || b2) || self.incarnation.ecn.timer_hold) ||
      self.incarnation.ecn.ece_owed) || self.incarnation.ecn.cwr_owed) ||
      self.incarnation.send_cold.urgent_active) ||
      (self.incarnation.send_cold.prev_loss_end != 0#u64)) || in_fast) ||
      in_timeout) || ((¬ b3) && (self.incarnation.send.window = 0#u64))) ||
      (self.early.len > 0#usize)) || (self.sacked.len > 0#usize)) || b4) || (¬
      b5)))
  let i1 ←
    lift (UScalar.cast_fromBool .U8
      ((((((((((self.incarnation.send_cold.urgent_active ||
      (self.incarnation.send_cold.prev_loss_end != 0#u64)) || in_fast) ||
      (self.sacked.len > 0#usize)) || (self.incarnation.send_cold.sack_dups >
      0#u8)) || self.reopen.from_tw) || self.incarnation.retrans.r1_advised) ||
      self.incarnation.ecn.timer_hold) || b6) || (¬ b7)) ||
      self.incarnation.recv_cold.urgent_signaled))
  let i2 ← i1 <<< 1#i32
  let i3 ← lift (i ||| i2)
  let i4 ← lift (conn.COLD_DEFERRED ||| conn.COLD_IW)
  let i5 ← lift (i4 ||| conn.COLD_LIMITED)
  let i6 ← lift (self.incarnation.cold_mask &&& i5)
  let i7 ← lift (i3 ||| i6)
  ok
    {
      self
        with
        incarnation :=
          {
            self.incarnation
              with
              state := s,
              cold_mask := i7,
              agreed :=
                { self.incarnation.agreed with stamps := s1, ecn := e1 },
              congestion := { self.incarnation.congestion with recovery := r },
              ecn := { self.incarnation.ecn with enabled := e }
          },
        settings := { self.settings with hop_limit := o, algorithm := a }
    }) := by
  unfold conn.Conn.refresh_cold_mask; rfl

end fictionet_layer_tcp

namespace TcpLayerTier1

open fictionet_layer_tcp
open Library (bind_ok_inv ok_of_spec)

/-- Refreshing the cold mask changes only that stored mask. -/
theorem refresh_cold_mask_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ mask : U8, conn.Conn.refresh_cold_mask iR iM eR eM c = ok { c with incarnation.cold_mask := mask } := by
  have hex : ∃ d, conn.Conn.refresh_cold_mask iR iM eR eM c = ok d := by
    simp only [conn.Conn.refresh_cold_mask_eq]
    have mkMatch : ∀ {α β : Type} (r : Result α) (f : α → Result β),
        (∃ a, r = ok a ∧ ∃ d, f a = ok d) → ∃ d, (r >>= f) = ok d := by
      rintro α β r f ⟨a, ha, d, hd⟩
      refine ⟨d, ?_⟩
      rw [ha]
      simpa [Bind.bind, bind_ok] using hd
    apply mkMatch
    · refine ⟨(c.incarnation.congestion.recovery, match c.incarnation.congestion.recovery with | .Fast => true | _ => false),
        by cases c.incarnation.congestion.recovery <;> rfl, ?_⟩
      have htimeout : (match c.incarnation.congestion.recovery with
          | .None => ok false
          | .Fast => ok false
          | .Timeout => ok true : Result Bool) =
          ok (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false) := by
        cases c.incarnation.congestion.recovery <;> rfl
      apply mkMatch
      · refine ⟨_, htimeout, ?_⟩
        apply mkMatch
        · refine ⟨(c.settings.hop_limit, c.settings.hop_limit.isSome), by cases c.settings.hop_limit <;> rfl, ?_⟩
          apply mkMatch
          · refine ⟨(c.incarnation.ecn.enabled, match c.incarnation.ecn.enabled with | .Off => false | .On => true),
              by cases c.incarnation.ecn.enabled <;> rfl, ?_⟩
            apply mkMatch
            · refine ⟨(c.incarnation.agreed.ecn, match c.incarnation.agreed.ecn with | .Off => false | .On => true),
                by cases c.incarnation.agreed.ecn <;> rfl, ?_⟩
              apply mkMatch
              · refine ⟨(c.incarnation.state, match c.incarnation.state with | .Closed | .Listen | .SynSent => true | _ => false),
                  by cases c.incarnation.state <;> rfl, ?_⟩
                apply mkMatch
                · refine ⟨(c.incarnation.agreed.stamps, match c.incarnation.agreed.stamps with | .Off => false | .On => true),
                    by cases c.incarnation.agreed.stamps <;> rfl, ?_⟩
                  apply mkMatch
                  · refine ⟨(c.settings.algorithm, match c.settings.algorithm with | .Reno => true | .Cubic => false),
                      by cases c.settings.algorithm <;> rfl, ?_⟩
                    apply mkMatch
                    · refine ⟨match c.incarnation.agreed.ecn with | .Off => false | .On => true,
                        by cases c.incarnation.agreed.ecn <;> rfl, ?_⟩
                      apply mkMatch
                      · refine ⟨match c.settings.algorithm with | .Reno => true | .Cubic => false,
                          by cases c.settings.algorithm <;> rfl, ?_⟩
                        simp only [lift, bind_ok]
                        obtain ⟨y, hy, _⟩ := ok_of_spec
                          (UScalar.ShiftLeft_IScalar_spec _ 1#i32 (UScalar.size .U8) (by decide) (by decide) rfl)
                        rw [hy, bind_ok]
                        exact ⟨_, rfl⟩
  obtain ⟨d, hd⟩ := hex
  have hmask : ∃ mask : U8, d = { c with incarnation.cold_mask := mask } := by
    simp only [conn.Conn.refresh_cold_mask_eq] at hd
    obtain ⟨⟨r, _⟩, hr, hd⟩ := bind_ok_inv hd
    have hr_eq : r = c.incarnation.congestion.recovery := by
      cases hx : c.incarnation.congestion.recovery <;> rw [hx] at hr <;> exact (Prod.mk.inj (Result.ok_injective hr)).1.symm
    subst hr_eq
    obtain ⟨_, _, hd⟩ := bind_ok_inv hd
    obtain ⟨⟨o, b⟩, ho, hd⟩ := bind_ok_inv hd
    have ho_eq : o = c.settings.hop_limit := by
      cases hx : c.settings.hop_limit <;> rw [hx] at ho <;> exact (Prod.mk.inj (Result.ok_injective ho)).1.symm
    subst ho_eq
    obtain ⟨⟨e, b1⟩, he, hd⟩ := bind_ok_inv hd
    have he_eq : e = c.incarnation.ecn.enabled := by
      cases hx : c.incarnation.ecn.enabled <;> rw [hx] at he <;> exact (Prod.mk.inj (Result.ok_injective he)).1.symm
    subst he_eq
    obtain ⟨⟨e1, b2⟩, he1, hd⟩ := bind_ok_inv hd
    have he1_eq : e1 = c.incarnation.agreed.ecn := by
      cases hx : c.incarnation.agreed.ecn <;> rw [hx] at he1 <;> exact (Prod.mk.inj (Result.ok_injective he1)).1.symm
    subst he1_eq
    obtain ⟨⟨s, _⟩, hs, hd⟩ := bind_ok_inv hd
    have hs_eq : s = c.incarnation.state := by
      cases hx : c.incarnation.state <;> rw [hx] at hs <;> exact (Prod.mk.inj (Result.ok_injective hs)).1.symm
    subst hs_eq
    obtain ⟨⟨s1, _⟩, hs1, hd⟩ := bind_ok_inv hd
    have hs1_eq : s1 = c.incarnation.agreed.stamps := by
      cases hx : c.incarnation.agreed.stamps <;> rw [hx] at hs1 <;> exact (Prod.mk.inj (Result.ok_injective hs1)).1.symm
    subst hs1_eq
    obtain ⟨⟨a, b3⟩, ha, hd⟩ := bind_ok_inv hd
    have ha_eq : a = c.settings.algorithm := by
      cases hx : c.settings.algorithm <;> rw [hx] at ha <;> exact (Prod.mk.inj (Result.ok_injective ha)).1.symm
    subst ha_eq
    obtain ⟨b4, -, hd⟩ := bind_ok_inv hd
    obtain ⟨b5, -, hd⟩ := bind_ok_inv hd
    simp only [lift, bind_ok] at hd
    obtain ⟨i2, -, hd⟩ := bind_ok_inv hd
    exact ⟨_, (Result.ok_injective hd).symm⟩
  obtain ⟨mask, rfl⟩ := hmask
  exact ⟨mask, hd⟩

end TcpLayerTier1

end
