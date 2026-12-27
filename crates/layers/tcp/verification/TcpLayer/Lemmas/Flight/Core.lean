import TcpLayer.Inv.TopInv.RowDefs.FlightWf
import TcpLayer.Effect.Flight.Index
import TcpLayer.Effect.Flight.Packet
import TcpLayer.Effect.Flight.Pack
import TcpLayer.Effect.Flight.Unpack
import TcpLayer.Effect.Flight.Group
import TcpLayer.Effect.Flight.FirstAfter
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import Library

/-! # Core totality and readback lemmas for `flight.Flight`

Proves totality and exact natural-number semantics for:
- `flight.index`
- `flight.PacketRun.packet`
- `flight.PacketRun.pack` and `flight.PacketRun.unpack`
- `flight.Flight.group`
- `flight.Flight.first_after`

All proofs read the translated functions exclusively through `TcpLayer.Effect.Flight.*`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

theorem u64_max_eq : UScalar.max .U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; decide

theorem u32_max_val : core.num.U32.MAX.val = 2 ^ 32 - 1 := by
  unfold core.num.U32.MAX; decide

theorem usize_le_max (x : Usize) : x.val ≤ Usize.max := by
  scalar_tac

theorem flight_index_total (head capacity offset : Usize)
    (hhead : head.val < capacity.val) (hoff : offset.val < capacity.val) :
    ∃ idx : Usize, flight.index head capacity offset = ok idx ∧
      idx.val = (head.val + offset.val) % capacity.val ∧ idx.val < capacity.val := by
  obtain ⟨room, hroom, hroomv⟩ := Library.sub_ok capacity head (by omega)
  by_cases hlt : offset < room
  · have hltv : offset.val < room.val := hlt
    have hcap := usize_le_max capacity
    obtain ⟨idx, hadd, hidxv⟩ := Library.usize_add_ok head offset (by omega)
    have hmod : (head.val + offset.val) % capacity.val = head.val + offset.val :=
      Nat.mod_eq_of_lt (by omega)
    exact ⟨idx, (flight_index_effect head capacity offset idx).mpr (.lower hroom hlt hadd),
      by omega, by omega⟩
  · have hgev : room.val ≤ offset.val := by
      change ¬ offset.val < room.val at hlt; omega
    obtain ⟨idx, hsub, hidxv⟩ := Library.sub_ok offset room hgev
    have hmod : (head.val + offset.val) % capacity.val = offset.val - room.val := by
      have h1 : head.val + offset.val = capacity.val + (offset.val - room.val) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact ⟨idx, (flight_index_effect head capacity offset idx).mpr (.wrap hroom hlt hsub),
      by omega, by omega⟩

theorem packet_run_packet_total (g : flight.PacketRun) (position : U64)
    (hplen_pos : 0 < g.packet_len.val)
    (hplen_le : g.packet_len.val ≤ 1073741826)
    (hstart_lt : g.start.val < g.end.val)
    (hdiv_len : g.packet_len.val ∣ (g.end.val - g.start.val))
    (hend_le : g.end.val < seq.LIMIT.val)
    (hpos_lt : position.val < g.end.val) :
    ∃ pkt : assemble.Run, flight.PacketRun.packet g position = ok pkt ∧
      g.start.val ≤ pkt.start.val ∧
      pkt.start.val < pkt.end.val ∧
      pkt.end.val ≤ g.end.val ∧
      pkt.end.val - pkt.start.val = g.packet_len.val ∧
      g.packet_len.val ∣ (pkt.start.val - g.start.val) ∧
      g.packet_len.val ∣ (g.end.val - pkt.end.val) ∧
      (g.start.val ≤ position.val → pkt.start.val ≤ position.val ∧ position.val < pkt.end.val) := by
  have hlim : seq.LIMIT.val < 2 ^ 64 - 1 - 1073741826 := by
    rw [seq.LIMIT_val]; omega
  set off := core.num.U64.saturating_sub position g.start
  have hoffv : off.val = position.val - g.start.val := Library.u64_saturating_sub_val position g.start
  obtain ⟨step, hdiv, hstepv⟩ := UScalar.div_spec (x := off) (y := g.packet_len) (by omega)
  have hmul_le : step.val * g.packet_len.val ≤ off.val := by
    rw [hstepv]; exact Nat.div_mul_le_self _ _
  have hmul_bound : step.val * g.packet_len.val ≤ UScalar.max .U64 := by
    rw [u64_max_eq]; omega
  obtain ⟨span, hmul, hspanv⟩ := Library.ok_of_spec
    (UScalar.mul_spec (x := step) (y := g.packet_len) hmul_bound)
  have hst_bound : g.start.val + span.val ≤ UScalar.max .U64 := by
    rw [u64_max_eq]; omega
  obtain ⟨st, hst, hstv⟩ := Library.add_ok g.start span hst_bound
  have hhi_bound : st.val + g.packet_len.val ≤ UScalar.max .U64 := by
    rw [u64_max_eq]; omega
  obtain ⟨hi, hhi, hhiv⟩ := Library.add_ok st g.packet_len hhi_bound
  have hlt_rem : off.val < (step.val + 1) * g.packet_len.val := by
    rw [hstepv, Nat.add_mul, Nat.one_mul]
    have hdm := Nat.div_add_mod off.val g.packet_len.val
    have hml := Nat.mod_lt off.val hplen_pos
    rw [Nat.mul_comm] at hdm
    omega
  obtain ⟨q, hq⟩ := hdiv_len
  have hstep_lt_q : step.val < q := by
    by_contra hge
    have hge' : q ≤ step.val := by omega
    have hmulq : q * g.packet_len.val ≤ step.val * g.packet_len.val := Nat.mul_le_mul_right _ hge'
    rw [Nat.mul_comm] at hq
    omega
  have hhi_le_end : hi.val ≤ g.end.val := by
    have h1 : (step.val + 1) * g.packet_len.val ≤ q * g.packet_len.val :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [Nat.mul_comm] at hq
    omega
  have hdiv_left : g.packet_len.val ∣ (st.val - g.start.val) := by
    refine ⟨step.val, ?_⟩
    rw [Nat.mul_comm]; omega
  have hdiv_right : g.packet_len.val ∣ (g.end.val - hi.val) := by
    refine ⟨q - (step.val + 1), ?_⟩
    have hmul_sub : g.packet_len.val * (q - (step.val + 1)) =
        g.packet_len.val * q - g.packet_len.val * (step.val + 1) := Nat.mul_sub_left_distrib _ _ _
    rw [hmul_sub, ← hq, Nat.mul_add, Nat.mul_one, Nat.mul_comm g.packet_len.val step.val]
    omega
  refine ⟨{ start := st, «end» := hi },
    (packet_run_packet_effect g position _).mpr (.mk hdiv hmul hst hhi),
    ?_, ?_, ?_, ?_, ?_, ?_, fun hge => ?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; exact hhi_le_end
  · dsimp only; omega
  · dsimp only; exact hdiv_left
  · dsimp only; exact hdiv_right
  · dsimp only; rw [Nat.add_mul, Nat.one_mul] at hlt_rem; omega

theorem packet_run_unpack_total (slot : assemble.Run)
    (hno_wrap : slot.start.val + slot.end.val / 2 ^ 32 ≤ UScalar.max .U64) :
    ∃ g : flight.PacketRun, flight.PacketRun.unpack slot = ok g ∧
      g.start.val = slot.start.val ∧
      g.end.val = slot.start.val + slot.end.val / 2 ^ 32 ∧
      g.packet_len.val = slot.end.val % 2 ^ 32 := by
  obtain ⟨width, hsh, hshv⟩ := Library.ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := slot.end) (y := 32#i32) (by decide) (by decide))
  have h32 : (32#i32).toNat = 32 := by decide
  have hwv : width.val = slot.end.val / 2 ^ 32 := by
    rw [hshv.1, h32, Nat.shiftRight_eq_div_pow]
  obtain ⟨en, hen, henv⟩ := Library.add_ok slot.start width (by omega)
  have hmask : (slot.end &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val =
      slot.end.val % 2 ^ 32 := by
    have hfrom : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 2 ^ 32 - 1 := by
      change (UScalar.cast .U64 core.num.U32.MAX).val = 2 ^ 32 - 1
      rw [UScalar.cast_val_eq, u32_max_val]; decide
    have hland : (slot.end &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val =
        slot.end.val &&& (core.convert.num.FromU64U32.from core.num.U32.MAX).val := by
      change (slot.end.bv &&& (core.convert.num.FromU64U32.from core.num.U32.MAX).bv).toNat =
        slot.end.bv.toNat &&& (core.convert.num.FromU64U32.from core.num.U32.MAX).bv.toNat
      exact BitVec.toNat_and _ _
    rw [hland, hfrom, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨_, (packet_run_unpack_effect slot _).mpr (.mk hsh hen), rfl, ?_, hmask⟩
  dsimp only; omega

theorem packet_run_pack_total (g : flight.PacketRun) (una : U64)
    {maxBound textBound : Nat}
    (hwf : PacketGroupWf (g.start.val, g.end.val, g.packet_len.val) maxBound textBound)
    (hroom : maxBound - una.val ≤ 2147483647)
    (hlim : maxBound < seq.LIMIT.val) :
    ∃ slot : assemble.Run, flight.PacketRun.pack g una = ok slot ∧
      PacketGroupWf (flightSlotUnpack slot) maxBound textBound ∧
      g.start.val ≤ (flightSlotUnpack slot).1 ∧
      (flightSlotUnpack slot).2.1 = g.end.val ∧
      (flightSlotUnpack slot).2.2 = g.packet_len.val := by
  dsimp only [PacketGroupWf] at hwf
  obtain ⟨hplen_pos, hplen_le, hstart_lt, hdiv_len, hend_le, htext_le⟩ := hwf
  obtain ⟨span, hspan, hspanv⟩ := Library.sub_ok g.end g.start (by omega)
  have hmax32 : (UScalar.cast .U64 core.num.U32.MAX).val = 2 ^ 32 - 1 := by
    rw [UScalar.cast_val_eq, u32_max_val]; decide
  have hlim64 : seq.LIMIT.val < 2 ^ 64 - 1 - 2147483647 := by rw [seq.LIMIT_val]; omega
  have hfinish : ∀ (st : U64), g.start.val ≤ st.val → st.val < g.end.val →
      g.end.val - st.val < 2 ^ 32 →
      ∃ width shifted : U64, g.end - st = ok width ∧ width <<< 32#i32 = ok shifted ∧
        let slot : assemble.Run := { start := st, «end» := shifted ||| g.packet_len }
        flightSlotUnpack slot = (st.val, g.end.val, g.packet_len.val) := by
    intro st hge hlt hsmall
    obtain ⟨width, hwidth, hwidthv⟩ := Library.sub_ok g.end st (by omega)
    obtain ⟨shifted, hsh, hshv⟩ := Library.ok_of_spec
      (UScalar.ShiftLeft_IScalar_spec width 32#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    have h32 : (32#i32).toNat = 32 := by decide
    have hsz : UScalar.size UScalarTy.U64 = 2 ^ 64 := by
      rw [UScalar.size_def]; simp [UScalarTy.numBits]
    have hshval : shifted.val = width.val * 2 ^ 32 := by
      have h1 : shifted.val = (width.val <<< 32) % 2 ^ 64 := by
        simpa [h32, hsz] using hshv.1
      rw [h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    have hor_val : (shifted ||| g.packet_len).val = (width.val * 2 ^ 32) ||| g.packet_len.val := by
      rw [UScalar.val_or, hshval]
    have hlt32 : g.packet_len.val < 2 ^ 32 := by omega
    have hdiv : ((width.val * 2 ^ 32) ||| g.packet_len.val) / 2 ^ 32 = width.val := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_or, ← Nat.shiftLeft_eq,
        Nat.testBit_shiftLeft]
      have hge : 32 ≤ 32 + i := by omega
      have hb0 : g.packet_len.val.testBit (32 + i) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt32 (Nat.pow_le_pow_right (by decide) hge))
      simp [hge, hb0]
    have hmod : ((width.val * 2 ^ 32) ||| g.packet_len.val) % 2 ^ 32 = g.packet_len.val := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      by_cases hi : i < 32
      · have hnge : ¬ (32 ≤ i) := by omega
        simp [hi, hnge]
      · have hge : 32 ≤ i := by omega
        have hb0 : g.packet_len.val.testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt32 (Nat.pow_le_pow_right (by decide) hge))
        simp [hi, hb0]
    refine ⟨width, shifted, hwidth, hsh, ?_⟩
    unfold flightSlotUnpack
    simp only [hor_val, hdiv, hmod]
    exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
  by_cases hgt : span > UScalar.cast .U64 core.num.U32.MAX
  · have hgtv : 2 ^ 32 - 1 < span.val := by
      change (UScalar.cast .U64 core.num.U32.MAX).val < span.val at hgt; omega
    have h1u64 : (1#u64).val = 1 := rfl
    obtain ⟨end1, hend1, hend1v⟩ := Library.sub_ok g.end 1#u64 (by omega)
    have hpos : seq.min64 una end1 = ok (lesser una end1) := min64_eq una end1
    have hposv : (lesser una end1).val = min una.val end1.val := lesser_val una end1
    have hpos_ge : g.start.val ≤ (lesser una end1).val := by omega
    have hpos_lt : (lesser una end1).val < g.end.val := by omega
    obtain ⟨pkt, hpkt, hpkt_ge, hpkt_lt, hpkt_end, hpkt_len, hpkt_divl, hpkt_divr, hpkt_cov⟩ :=
      packet_run_packet_total g (lesser una end1) hplen_pos hplen_le hstart_lt
        hdiv_len (by omega) hpos_lt
    have hpos_in := hpkt_cov hpos_ge
    have hdiff_small : g.end.val - pkt.start.val < 2 ^ 32 := by omega
    have hdiv_new : g.packet_len.val ∣ (g.end.val - pkt.start.val) := by
      obtain ⟨k, hk⟩ := hpkt_divr
      refine ⟨k + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]; omega
    obtain ⟨width, shifted, hwidth, hsh, hunpack⟩ := hfinish pkt.start hpkt_ge (by omega) hdiff_small
    have hpack : flight.PacketRun.pack g una = ok { start := pkt.start, «end» := shifted ||| g.packet_len } :=
      (packet_run_pack_effect g una _).mpr (.trimmed hspan hgt hend1 hpos hpkt hwidth hsh)
    refine ⟨_, hpack, ?_, ?_, ?_, ?_⟩
    · rw [hunpack]; dsimp only [PacketGroupWf]; exact ⟨hplen_pos, hplen_le, by omega, hdiv_new, hend_le, htext_le⟩
    · rw [hunpack]; exact hpkt_ge
    · rw [hunpack]
    · rw [hunpack]
  · have hlev : span.val ≤ 2 ^ 32 - 1 := by
      change ¬ (UScalar.cast .U64 core.num.U32.MAX).val < span.val at hgt; omega
    obtain ⟨width, shifted, hwidth, hsh, hunpack⟩ := hfinish g.start (le_refl _) hstart_lt (by omega)
    have hpack : flight.PacketRun.pack g una = ok { start := g.start, «end» := shifted ||| g.packet_len } :=
      (packet_run_pack_effect g una _).mpr (.direct hspan hgt hwidth hsh)
    refine ⟨_, hpack, ?_, ?_, ?_, ?_⟩
    · rw [hunpack]; exact ⟨hplen_pos, hplen_le, hstart_lt, hdiv_len, hend_le, htext_le⟩
    · rw [hunpack]
    · rw [hunpack]
    · rw [hunpack]

theorem flight_group_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    (offset : Usize) (hlt : offset.val < f.len.val) :
    ∃ g : flight.PacketRun, flight.Flight.group eR eM f offset = ok g ∧
      (g.start.val, g.end.val, g.packet_len.val) = flightGroupAt lw f offset.val := by
  have h1u : (1#usize).val = 1 := rfl
  have hlim64 : seq.LIMIT.val ≤ UScalar.max .U64 := by rw [seq.LIMIT_val, u64_max_eq]; omega
  have hflen := usize_le_max f.len
  obtain ⟨next, hadd, haddv⟩ := Library.usize_add_ok offset 1#usize (by omega)
  by_cases hlast : next = f.len
  · have hEq : offset.val + 1 = f.len.val := by rw [← hlast]; omega
    exact ⟨f.tail, (flight_group_effect eR eM f offset f.tail).mpr (.tail hadd hlast),
      by simp [flightGroupAt, hEq]⟩
  · have hne : offset.val + 1 ≠ f.len.val := by
      intro heq; apply hlast; apply UScalar.eq_of_val_eq; omega
    obtain ⟨a, ha, hcap_len, hcap_pos, hhead_lt, hlen_le⟩ := hwf.cap.arena_of_pos (by omega)
    have href : eR.as_ref a = ok (lw.view a) := lw.as_ref a
    obtain ⟨idx, hidx, hidxv, hidx_lt⟩ := flight_index_total f.head f.capacity offset hhead_lt (by omega)
    have hidx_len : idx.val < (lw.view a).val.length := by
      simpa [Slice.length] using hidx_lt.trans_eq hcap_len
    obtain ⟨slot, hread, hslot_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec (lw.view a) idx (by omega))
    have hgetD : (lw.view a).val.getD ((f.head.val + offset.val) % f.capacity.val)
        { start := 0#u64, «end» := 0#u64 } = slot := by
      rw [← hidxv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_len, Option.getD_some]
      exact hslot_eq.symm
    have hgw := hwf.groups_wf offset.val hlt
    simp only [flightGroupAt, hne, ↓reduceIte, ha, hgetD, PacketGroupWf, flightSlotUnpack] at hgw
    obtain ⟨g, hunpack, hgs, hge, hgp⟩ := packet_run_unpack_total slot (by omega)
    refine ⟨g, (flight_group_effect eR eM f offset g).mpr
      (.from_arena hadd hlast ha href hidx hread hunpack), ?_⟩
    simp only [flightGroupAt, hne, ↓reduceIte, ha, hgetD, flightSlotUnpack, hgs, hge, hgp]

theorem flight_first_after_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val) (position : U64) :
    ∃ off : Usize, flight.Flight.first_after eR eM f position = ok off ∧
      off.val ≤ f.len.val ∧
      (∀ i, i < off.val → (flightGroupAt lw f i).2.1 ≤ position.val) ∧
      (∀ i, off.val ≤ i → i < f.len.val → position.val < (flightGroupAt lw f i).2.1) := by
  have h1u : (1#usize).val = 1 := rfl
  suffices hloop : ∀ (d : Nat) (low high : Usize), high.val - low.val ≤ d →
      low.val ≤ high.val → high.val ≤ f.len.val →
      (∀ i, i < low.val → (flightGroupAt lw f i).2.1 ≤ position.val) →
      (∀ i, high.val ≤ i → i < f.len.val → position.val < (flightGroupAt lw f i).2.1) →
      ∃ off : Usize, FirstAfterRun eR eM f position low high off ∧
        off.val ≤ f.len.val ∧
        (∀ i, i < off.val → (flightGroupAt lw f i).2.1 ≤ position.val) ∧
        (∀ i, off.val ≤ i → i < f.len.val → position.val < (flightGroupAt lw f i).2.1) by
    obtain ⟨off, hrun, hle, hlo, hhi⟩ := hloop f.len.val 0#usize f.len (by simp) (by simp) (le_refl _)
      (fun i hi => by simp at hi) (fun i hi hlt => by omega)
    exact ⟨off, (flight_first_after_effect eR eM f position off).mpr hrun, hle, hlo, hhi⟩
  intro d
  induction d with
  | zero =>
    intro low high hd hle_lh hhi hlo hup
    have hge : ¬ low < high := by change ¬ low.val < high.val; omega
    exact ⟨low, .done (.mk hge), by omega, hlo, fun i hi hlt => hup i (by omega) hlt⟩
  | succ d ih =>
    intro low high hd hle_lh hhi hlo hup
    by_cases hlt : low < high
    · have hltv : low.val < high.val := hlt
      have hhigh := usize_le_max high
      obtain ⟨span, hsub, hsubv⟩ := Library.sub_ok high low (by omega)
      obtain ⟨half, hdiv, hhalfv⟩ := UScalar.div_spec (x := span) (y := 2#usize) (by decide)
      have hhalfv' : half.val = span.val / 2 := by simpa using hhalfv
      obtain ⟨mid, hmid, hmidv⟩ := Library.usize_add_ok low half (by omega)
      have hmid_lt : mid.val < f.len.val := by omega
      obtain ⟨g, hgrp, hgv⟩ := flight_group_total hwf hlim mid hmid_lt
      have hg_end : (flightGroupAt lw f mid.val).2.1 = g.end.val := by rw [← hgv]
      by_cases hle : g.end ≤ position
      · have hlev : (flightGroupAt lw f mid.val).2.1 ≤ position.val := by
          rw [hg_end]; exact hle
        obtain ⟨low1, hnext, hlow1v⟩ := Library.usize_add_ok mid 1#usize (by omega)
        have hlo1 : ∀ i, i < low1.val → (flightGroupAt lw f i).2.1 ≤ position.val := by
          intro i hi
          by_cases him : i = mid.val
          · rw [him]; exact hlev
          · have hltm : i < mid.val := by omega
            have hs := hwf.groups_sorted i mid.val hltm hmid_lt
            have hgw := hwf.groups_wf mid.val hmid_lt
            dsimp only [PacketGroupWf] at hgw
            omega
        obtain ⟨off, hrest, h1, h2, h3⟩ := ih low1 high (by omega) (by omega) hhi hlo1 hup
        exact ⟨off, .step (.upper hlt hsub hdiv hmid hgrp hle hnext) hrest, h1, h2, h3⟩
      · have hgtv : position.val < (flightGroupAt lw f mid.val).2.1 := by
          rw [hg_end]; change ¬ g.end.val ≤ position.val at hle; omega
        have hup1 : ∀ i, mid.val ≤ i → i < f.len.val → position.val < (flightGroupAt lw f i).2.1 := by
          intro i hi hlti
          by_cases him : i = mid.val
          · rw [him]; exact hgtv
          · have hltm : mid.val < i := by omega
            have hs := hwf.groups_sorted mid.val i hltm hlti
            have hgw := hwf.groups_wf i hlti
            dsimp only [PacketGroupWf] at hgw
            omega
        obtain ⟨off, hrest, h1, h2, h3⟩ := ih low mid (by omega) (by omega) (by omega) hlo hup1
        exact ⟨off, .step (.lower hlt hsub hdiv hmid hgrp hle) hrest, h1, h2, h3⟩
    · exact ⟨low, .done (.mk hlt), by omega, hlo, fun i hi hlti => hup i (by
        change ¬ low.val < high.val at hlt; omega) hlti⟩

end TcpLayerFlight
