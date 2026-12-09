import TcpLayer.Lemmas.Flight.Query
import TcpLayer.Effect.Flight.InitializeCapacity
import TcpLayer.Effect.Flight.DiscardAckedGroups
import TcpLayer.Effect.Flight.BeginRetry
import TcpLayer.Effect.Flight.HasRetry
import TcpLayer.Effect.Flight.AcknowledgeRetry
import TcpLayer.Effect.Flight.Acknowledge
import TcpLayer.Effect.Flight.AppendGroup
import TcpLayer.Effect.Flight.RecordPacket
import TcpLayer.Effect.Flight.Record
import TcpLayer.Effect.Flight.SmallestMss
import Library

/-! # Totality and `FlightWf` preservation for flight mutation operations

Proves totality and `FlightWf` preservation for:
- `flight.Flight.initialize_capacity`
- `flight.Flight.discard_acked_groups`
- `flight.Flight.begin_retry`
- `flight.Flight.acknowledge_retry` and `flight.Flight.acknowledge`
- `flight.Flight.append_group`
- `flight.Flight.record_packet` and `flight.Flight.record`

All proofs read translated functions exclusively through `TcpLayer.Effect.Flight.*`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

theorem ring_idx_inj {h cap i j : Nat} (hcap : 0 < cap) (hi : i < cap) (hj : j < cap)
    (heq : (h + i) % cap = (h + j) % cap) : i = j := by
  have h1 : (h % cap + i) % cap = (h % cap + j) % cap := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact heq
  have hm : h % cap < cap := Nat.mod_lt h hcap
  by_cases hc1 : h % cap + i < cap
  · by_cases hc2 : h % cap + j < cap
    · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h1; omega
    · have hm2 : (h % cap + j) % cap = h % cap + j - cap := by
        have hsub : h % cap + j = cap + (h % cap + j - cap) := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt hc1, hm2] at h1; omega
  · have hm1 : (h % cap + i) % cap = h % cap + i - cap := by
      have hsub : h % cap + i = cap + (h % cap + i - cap) := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    by_cases hc2 : h % cap + j < cap
    · rw [hm1, Nat.mod_eq_of_lt hc2] at h1; omega
    · have hm2 : (h % cap + j) % cap = h % cap + j - cap := by
        have hsub : h % cap + j = cap + (h % cap + j - cap) := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2] at h1; omega

theorem flight_initialize_capacity_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound) :
    ∃ f' : flight.Flight E,
      flight.Flight.initialize_capacity eR eM f = ok f' ∧
      FlightWf lw f' iss una maxBound textBound ∧
      f'.len = f.len ∧ f'.head = f.head ∧ f'.tail = f.tail ∧ f'.arena = f.arena ∧
      f'.retry_at = f.retry_at ∧ f'.retry_end = f.retry_end ∧
      f'.pending_packet_end = f.pending_packet_end ∧
      (∀ i, i < f'.len.val → flightGroupAt lw f' i = flightGroupAt lw f i) ∧
      (∀ a, f'.arena = some a → f'.capacity.val = (lw.view a).length) := by
  have hc := hwf.cap.cap_ok
  cases ha : f.arena with
  | none =>
    refine ⟨f, (flight_initialize_capacity_effect eR eM f f).mpr (.no_arena ha),
      hwf, rfl, rfl, rfl, ha, rfl, rfl, rfl, fun _ _ => rfl, fun a h => by rw [ha] at h; cases h⟩
  | some a =>
    rw [ha] at hc
    let f' : flight.Flight E := { f with capacity := Slice.len (lw.view a) }
    have hcapv : f'.capacity.val = (lw.view a).length := by
      simp [f', Slice.len, Slice.length]
    have hrun : flight.Flight.initialize_capacity eR eM f = ok f' :=
      (flight_initialize_capacity_effect eR eM f f').mpr (.with_arena ha (lw.as_ref a))
    have hcap' : FlightCapWf lw f' := by
      refine ⟨?_⟩
      show match f.arena with | none => _ | some a' => _
      rw [ha]
      rcases hc with ⟨_, hhead, hlen⟩ | ⟨hlen_eq, h0, hpos⟩
      · right
        refine ⟨hcapv, fun _ => ⟨hhead, hlen⟩, fun hp =>
          ⟨by change f.head.val < f'.capacity.val; omega,
           by change f.len.val ≤ f'.capacity.val; omega⟩⟩
      · right
        have heq : f'.capacity.val = f.capacity.val := by omega
        refine ⟨hcapv, fun hz => h0 (by omega), fun hp => by
          have := hpos (by omega)
          exact ⟨by change f.head.val < f'.capacity.val; omega,
                 by change f.len.val ≤ f'.capacity.val; omega⟩⟩
    have hgrp_eq : ∀ i, i < f'.len.val → flightGroupAt lw f' i = flightGroupAt lw f i := by
      intro i hi
      rcases hc with ⟨_, _, hlen⟩ | ⟨hlen_eq, _, _⟩
      · simp [f'] at hi; omega
      · have heq : f'.capacity.val = f.capacity.val := by omega
        simp only [flightGroupAt, f', ha, heq]
    have hwf' : FlightWf lw f' iss una maxBound textBound :=
      { cap := hcap'
        empty_tail := hwf.empty_tail
        groups_wf := fun i hi => by rw [hgrp_eq i hi]; exact hwf.groups_wf i hi
        groups_sorted := fun i j hij hj => by
          rw [hgrp_eq i (by omega), hgrp_eq j hj]
          exact hwf.groups_sorted i j hij hj
        retry_end_le := hwf.retry_end_le
        retry_after_syn := hwf.retry_after_syn
        fin_storage := hwf.fin_storage }
    refine ⟨f', hrun, hwf', rfl, rfl, rfl, ha, rfl, rfl, rfl, hgrp_eq, fun a' ha' => ?_⟩
    simp only [f', ha, Option.some.injEq] at ha'
    subst ha'; exact hcapv

theorem flight_ensure_capacity_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound) :
    ∃ f' : flight.Flight E,
      EnsureCapacity eR eM f f' ∧
      FlightWf lw f' iss una maxBound textBound ∧
      f'.len = f.len ∧ f'.head = f.head ∧ f'.tail = f.tail ∧ f'.arena = f.arena ∧
      f'.retry_at = f.retry_at ∧ f'.retry_end = f.retry_end ∧
      f'.pending_packet_end = f.pending_packet_end ∧
      (∀ i, i < f'.len.val → flightGroupAt lw f' i = flightGroupAt lw f i) ∧
      (∀ a, f'.arena = some a → f'.capacity.val = (lw.view a).length) := by
  by_cases hmax : f.capacity = core.num.Usize.MAX
  · obtain ⟨f', hinit, hwf', h1, h2, h3, h4, h5, h6, h7, hgrp, hcap⟩ :=
      flight_initialize_capacity_total hwf
    exact ⟨f', .init hmax hinit, hwf', h1, h2, h3, h4, h5, h6, h7, hgrp, hcap⟩
  · refine ⟨f, .ready hmax, hwf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun a ha => ?_⟩
    have hc := hwf.cap.cap_ok
    rw [ha] at hc
    rcases hc with ⟨hm, _, _⟩ | ⟨hlen, _, _⟩
    · exact absurd hm hmax
    · exact hlen

theorem flight_discard_acked_groups_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound ≤ seq.LIMIT.val) (una_ : U64) :
    ∃ f' : flight.Flight E,
      flight.Flight.discard_acked_groups eR eM f una_ = ok f' ∧
      FlightWf lw f' iss una maxBound textBound ∧
      f'.capacity = f.capacity ∧ f'.arena = f.arena ∧
      f'.retry_at = f.retry_at ∧ f'.retry_end = f.retry_end ∧
      f'.pending_packet_end = f.pending_packet_end ∧
      f'.len.val ≤ f.len.val ∧
      (∀ i, i < f'.len.val →
        flightGroupAt lw f' i = flightGroupAt lw f (f.len.val - f'.len.val + i)) := by
  have h1u : (1#usize).val = 1 := rfl
  have hlim64 : seq.LIMIT.val ≤ UScalar.max .U64 := by rw [seq.LIMIT_val, u64_max_eq]; omega
  by_cases htail : f.tail.end ≤ una_
  · let f' : flight.Flight E := { f with len := 0#usize, tail := { f.tail with packet_len := 0#u64 } }
    have hcl : flight.Flight.clear_groups f = ok f' := flight_clear_groups_eq f
    exact ⟨f', (flight_discard_acked_groups_effect eR eM f una_ f').mpr (.clear htail hcl),
      hwf.of_clear_groups, rfl, rfl, rfl, rfl, rfl, by simp [f'], fun i hi => by simp [f'] at hi⟩
  · cases ha : f.arena with
    | none =>
      refine ⟨f, (flight_discard_acked_groups_effect eR eM f una_ f).mpr (.no_arena htail ha),
        hwf, rfl, ha, rfl, rfl, rfl, le_refl _, fun i _ => by simp⟩
    | some a =>
      have href : eR.as_ref a = ok (lw.view a) := lw.as_ref a
      suffices hloop : ∀ (d : Nat) (head len : Usize), len.val ≤ d → len.val ≤ f.len.val →
          (0 < f.len.val →
            head.val = (f.head.val + (f.len.val - len.val)) % f.capacity.val ∧
            head.val < f.capacity.val) →
          (f.len.val = 0 → head = f.head ∧ len = f.len) →
          ∃ head' len' : Usize,
            Loop.LoopWhile (DiscardAckedStep f.capacity una_ (lw.view a))
              (DiscardAckedDone una_ (lw.view a)) (head, len) (head', len') ∧
            len'.val ≤ f.len.val ∧
            (0 < f.len.val →
              head'.val = (f.head.val + (f.len.val - len'.val)) % f.capacity.val ∧
              head'.val < f.capacity.val) ∧
            (f.len.val = 0 → head' = f.head ∧ len' = f.len) by
        obtain ⟨head', len', hrun, hle', hpos', hzero'⟩ :=
          hloop f.len.val f.head f.len (le_refl _) (le_refl _)
            (fun hp => by
              obtain ⟨a', ha', _, hcap_pos, hhead_lt, _⟩ := hwf.cap.arena_of_pos hp
              exact ⟨by simp [Nat.mod_eq_of_lt hhead_lt], hhead_lt⟩)
            (fun _ => ⟨rfl, rfl⟩)
        let f' : flight.Flight E := { f with head := head', len := len' }
        have hcap' : FlightCapWf lw f' := by
          refine ⟨?_⟩
          show match f.arena with | none => _ | some a' => _
          rw [ha]
          have hc := hwf.cap.cap_ok; rw [ha] at hc
          rcases hc with ⟨hmax, hhd, hln⟩ | ⟨hlen_eq, h0, hgt⟩
          · left
            obtain ⟨hh', hl'⟩ := hzero' hln
            exact ⟨hmax, by simpa [f', hh'] using hhd, by simpa [f', hl'] using hln⟩
          · right
            refine ⟨hlen_eq, fun hz => ?_, fun hcp => ?_⟩
            · have hln0 : f.len.val = 0 := (h0 hz).2
              obtain ⟨hh', hl'⟩ := hzero' hln0
              exact ⟨by simpa [f', hh'] using (h0 hz).1, by simpa [f', hl'] using hln0⟩
            · by_cases hfl0 : f.len.val = 0
              · obtain ⟨hh', hl'⟩ := hzero' hfl0
                exact ⟨by simpa [f', hh'] using (hgt hcp).1, by simpa [f', hl'] using (hgt hcp).2⟩
              · have hp := hpos' (by omega)
                have := (hgt hcp).2
                exact ⟨hp.2, by dsimp only [f']; omega⟩
        have hgrp_eq : ∀ i, i < f'.len.val →
            flightGroupAt lw f' i = flightGroupAt lw f (f.len.val - f'.len.val + i) := by
          intro i hi
          have hfl_pos : 0 < f.len.val := by simp [f'] at hi; omega
          have ⟨hh_eq, _⟩ := hpos' hfl_pos
          have hshift_eq : (i + 1 = f'.len.val) ↔ (f.len.val - f'.len.val + i + 1 = f.len.val) := by
            simp only [f']; omega
          by_cases hlast : i + 1 = f'.len.val
          · have hlast2 : f.len.val - f'.len.val + i + 1 = f.len.val := hshift_eq.mp hlast
            simp only [flightGroupAt, hlast, hlast2, ↓reduceIte, f']
          · have hlast2 : ¬ (f.len.val - f'.len.val + i + 1 = f.len.val) := fun h => hlast (hshift_eq.mpr h)
            simp only [flightGroupAt, hlast, hlast2, ↓reduceIte, f', ha]
            have hmod : (head'.val + i) % f.capacity.val =
                (f.head.val + (f.len.val - len'.val + i)) % f.capacity.val := by
              rw [hh_eq, Nat.mod_add_mod, Nat.add_assoc]
            rw [hmod]
        have hwf' : FlightWf lw f' iss una maxBound textBound :=
          { cap := hcap'
            empty_tail := fun hz => by
              by_cases hfl0 : f.len.val = 0
              · exact hwf.empty_tail hfl0
              · exfalso
                have hgt_one : ∀ (p q : Usize × Usize),
                    Loop.LoopWhile (DiscardAckedStep f.capacity una_ (lw.view a))
                      (DiscardAckedDone una_ (lw.view a)) p q →
                    0 < p.2.val → 0 < q.2.val := by
                  intro p q hr
                  induction hr with
                  | done d =>
                    match d with
                    | .le_one .. => intro hp'; exact hp'
                    | .unacked .. => intro hp'; exact hp'
                  | step st _ ih =>
                    match st with
                    | .pop (len := l) (gt_one := hgt) (next_len_ok := hnl) .. =>
                      intro _
                      have hgtv : 1 < l.val := hgt
                      have hnlv := Library.sub_val hnl
                      exact ih (by omega)
                have hpos_len : 0 < len'.val :=
                  hgt_one (f.head, f.len) (head', len') hrun (by show 0 < f.len.val; omega)
                simp [f'] at hz; omega
            groups_wf := fun i hi => by
              rw [hgrp_eq i hi]
              exact hwf.groups_wf (f.len.val - f'.len.val + i) (by simp [f'] at hi ⊢; omega)
            groups_sorted := fun i j hij hj => by
              rw [hgrp_eq i (by omega), hgrp_eq j hj]
              exact hwf.groups_sorted _ _ (by omega) (by simp [f'] at hj ⊢; omega)
            retry_end_le := hwf.retry_end_le
            retry_after_syn := hwf.retry_after_syn
            fin_storage := hwf.fin_storage }
        exact ⟨f', (flight_discard_acked_groups_effect eR eM f una_ f').mpr (.trim htail ha href hrun),
          hwf', rfl, ha, rfl, rfl, rfl, hle', hgrp_eq⟩
      intro d
      induction d with
      | zero =>
        intro head len hd hle hpos hzero
        have hng : ¬ len > 1#usize := by change ¬ (1#usize).val < len.val; omega
        exact ⟨head, len, .done (.le_one hng), hle, hpos, hzero⟩
      | succ d ih =>
        intro head len hd hle hpos hzero
        by_cases hgt : len > 1#usize
        · have hgtv : 1 < len.val := hgt
          have hfl_pos : 0 < f.len.val := by omega
          obtain ⟨a', ha', hcap_len, hcap_pos, hhead_lt, hlen_le⟩ := hwf.cap.arena_of_pos hfl_pos
          rw [ha, Option.some.injEq] at ha'; subst ha'
          obtain ⟨hhead_eq, hhead_cap⟩ := hpos hfl_pos
          have hidx_len : head.val < (lw.view a).val.length := by
            simpa [Slice.length] using hhead_cap.trans_eq hcap_len
          obtain ⟨slot, hread, hslot_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec (lw.view a) head hidx_len)
          set off := f.len.val - len.val
          have hoff_lt : off < f.len.val := by omega
          have hoff_ne : off + 1 ≠ f.len.val := by omega
          have hgetD : (lw.view a).val.getD ((f.head.val + off) % f.capacity.val)
              { start := 0#u64, «end» := 0#u64 } = slot := by
            rw [← hhead_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_len, Option.getD_some]
            exact hslot_eq.symm
          have hgw := hwf.groups_wf off hoff_lt
          simp only [flightGroupAt, hoff_ne, ↓reduceIte, ha, hgetD, PacketGroupWf, flightSlotUnpack] at hgw
          obtain ⟨pr, hunpack, _, _, _⟩ := packet_run_unpack_total slot (by omega)
          by_cases hack : pr.end ≤ una_
          · obtain ⟨head1, hidx, hidxv, hidx_lt⟩ := flight_index_total head f.capacity 1#usize
              hhead_cap (by omega)
            obtain ⟨len1, hsub, hsubv⟩ := Library.sub_ok len 1#usize (by omega)
            have hhead1_eq : head1.val = (f.head.val + (f.len.val - len1.val)) % f.capacity.val := by
              rw [hidxv, hhead_eq, h1u, Nat.mod_add_mod]
              congr 1; omega
            obtain ⟨head', len', hrest, h1, h2, h3⟩ := ih head1 len1 (by omega) (by omega)
              (fun _ => ⟨hhead1_eq, hidx_lt⟩) (fun hz => by omega)
            exact ⟨head', len', .step (.pop hgt hread hunpack hack hidx hsub) hrest, h1, h2, h3⟩
          · exact ⟨head, len, .done (.unacked hgt hread hunpack hack), hle, hpos, hzero⟩
        · exact ⟨head, len, .done (.le_one hgt), hle, hpos, hzero⟩

theorem flight_begin_retry_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    (una_ max_ mss : U64) (retryFin : Bool)
    (hmax_le : max_.val ≤ maxBound)
    (hsyn : max_.val ≠ 0 → iss < una)
    (finStored : retryFin = true → FlightStoresFin lw f) :
    ∃ f' : flight.Flight E,
      flight.Flight.begin_retry eR eM f una_ max_ mss retryFin = ok f' ∧
      FlightWf lw f' iss una maxBound textBound := by
  obtain ⟨f1, hdisc, hwf1, _, arena, _, _, _, _, _⟩ :=
    flight_discard_acked_groups_total hwf (Nat.le_of_lt hlim) una_
  let f2 : flight.Flight E := { f1 with retry_at := una_, retry_end := max_, retry_fin := retryFin }
  have hwf2 : FlightWf lw f2 iss una maxBound textBound :=
    { cap := ⟨hwf1.cap.cap_ok⟩
      empty_tail := hwf1.empty_tail
      groups_wf := fun i hi => by simpa [flightGroupAt, f2] using hwf1.groups_wf i hi
      groups_sorted := fun i j hij hj => by simpa [flightGroupAt, f2] using hwf1.groups_sorted i j hij hj
      retry_end_le := hmax_le
      retry_after_syn := hsyn
      fin_storage := by
        intro retained
        rcases retained with packet | pending
        · exact hwf1.fin_storage (Or.inl packet)
        · have storage := finStored pending
          simpa only [FlightStoresFin, f2, arena] using storage }
  cases retryFin with
  | true =>
    exact ⟨f2, (flight_begin_retry_effect eR eM f una_ max_ mss true f2).mpr (.fin hdisc), hwf2⟩
  | false =>
    obtain ⟨o, hover, _⟩ := flight_oversized_total hwf2 hlim una_ una_ mss
    cases o with
    | none =>
      let f3 := flightCancelled f2
      exact ⟨f3, (flight_begin_retry_effect eR eM f una_ max_ mss false f3).mpr
        (.none_oversized hdisc hover (flight_cancel_retry_eq f2)), hwf2.of_cancel_retry⟩
    | some pkt =>
      exact ⟨f2, (flight_begin_retry_effect eR eM f una_ max_ mss false f2).mpr
        (.active hdisc hover), hwf2⟩

theorem flight_acknowledge_retry_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound ≤ seq.LIMIT.val) (una_ : U64) :
    ∃ (active : Bool) (f' : flight.Flight E),
      flight.Flight.acknowledge_retry eR eM f una_ = ok (active, f') ∧
      FlightWf lw f' iss una maxBound textBound ∧ f'.len.val ≤ f.len.val := by
  obtain ⟨f1, hdisc, hwf1, _, _, _, _, _, hlen1, _⟩ := flight_discard_acked_groups_total hwf hlim una_
  by_cases hempty : f1.len = 0#usize ∧ f1.retry_fin = false
  · let f2 := flightCancelled f1
    exact ⟨false, f2, (flight_acknowledge_retry_effect eR eM f una_ (false, f2)).mpr
      (.empty hdisc hempty (flight_cancel_retry_eq f1)), hwf1.of_cancel_retry, hlen1⟩
  · by_cases hge : una_ ≥ f1.retry_end
    · let f2 := flightCancelled f1
      exact ⟨false, f2, (flight_acknowledge_retry_effect eR eM f una_ (false, f2)).mpr
        (.past_end hdisc hempty hge (flight_cancel_retry_eq f1)), hwf1.of_cancel_retry, hlen1⟩
    · set na := greater f1.retry_at una_
      have hmax : seq.max64 f1.retry_at una_ = ok na := max64_eq f1.retry_at una_
      by_cases hp : f1.pending_packet_end ≤ una_
      · let f2 : flight.Flight E := { f1 with retry_at := na, pending_packet_end := 0#u64 }
        have hwf2 : FlightWf lw f2 iss una maxBound textBound :=
          { cap := ⟨hwf1.cap.cap_ok⟩
            empty_tail := hwf1.empty_tail
            groups_wf := fun i hi => by simpa [flightGroupAt, f2] using hwf1.groups_wf i hi
            groups_sorted := fun i j hij hj => by simpa [flightGroupAt, f2] using hwf1.groups_sorted i j hij hj
            retry_end_le := hwf1.retry_end_le
            retry_after_syn := hwf1.retry_after_syn
            fin_storage := hwf1.fin_storage }
        exact ⟨true, f2, (flight_acknowledge_retry_effect eR eM f una_ (true, f2)).mpr
          (.active_clear_pending hdisc hempty hge hmax hp), hwf2, hlen1⟩
      · let f2 : flight.Flight E := { f1 with retry_at := na }
        have hwf2 : FlightWf lw f2 iss una maxBound textBound :=
          { cap := ⟨hwf1.cap.cap_ok⟩
            empty_tail := hwf1.empty_tail
            groups_wf := fun i hi => by simpa [flightGroupAt, f2] using hwf1.groups_wf i hi
            groups_sorted := fun i j hij hj => by simpa [flightGroupAt, f2] using hwf1.groups_sorted i j hij hj
            retry_end_le := hwf1.retry_end_le
            retry_after_syn := hwf1.retry_after_syn
            fin_storage := hwf1.fin_storage }
        exact ⟨true, f2, (flight_acknowledge_retry_effect eR eM f una_ (true, f2)).mpr
          (.active_keep_pending hdisc hempty hge hmax hp), hwf2, hlen1⟩

theorem flight_acknowledge_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound ≤ seq.LIMIT.val) (una_ : U64) :
    ∃ (active : Bool) (f' : flight.Flight E),
      flight.Flight.acknowledge eR eM f una_ = ok (active, f') ∧
      FlightWf lw f' iss una maxBound textBound ∧ f'.len.val ≤ f.len.val := by
  have hhr := flight_has_retry_eq f
  cases hb : (f.retry_end != 0#u64) with
  | false =>
    rw [hb] at hhr
    exact ⟨false, f, (flight_acknowledge_effect eR eM f una_ (false, f)).mpr (.inactive hhr),
      hwf, le_refl _⟩
  | true =>
    rw [hb] at hhr
    obtain ⟨act, f', hret, hwf', hlen'⟩ := flight_acknowledge_retry_total hwf hlim una_
    exact ⟨act, f', (flight_acknowledge_effect eR eM f una_ (act, f')).mpr (.active hhr hret),
      hwf', hlen'⟩

/-- Record a new packet without changing the current path retry. A group
is kept with any acknowledged prefix removed, extended, or made for the
new packet. -/
structure FlightRecordPost {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (before after : flight.Flight E)
    (start finish packetLen : Nat) : Prop where
  retry_at_eq : after.retry_at = before.retry_at
  retry_end_eq : after.retry_end = before.retry_end
  pending_end_eq : after.pending_packet_end = before.pending_packet_end
  group_origin : ∀ i, i < after.len.val →
    let group := flightGroupAt lw after i
    (∃ k, k < before.len.val ∧
      let prior := flightGroupAt lw before k
      prior.1 ≤ group.1 ∧ group.2.1 = prior.2.1 ∧ group.2.2 = prior.2.2) ∨
    (∃ k, k < before.len.val ∧
      let prior := flightGroupAt lw before k
      group.1 = prior.1 ∧ prior.2.1 = start ∧ group.2.1 = finish ∧
        group.2.2 = prior.2.2 ∧ group.2.2 = packetLen) ∨
    group = (start, finish, packetLen)

theorem flight_append_group_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    (start end_ plen una_ : U64)
    (hroom : maxBound - una_.val ≤ 2147483647)
    (hpwf : PacketGroupWf (start.val, end_.val, plen.val) maxBound textBound)
    (hafter : ∀ i, i < f.len.val → (flightGroupAt lw f i).2.1 ≤ start.val) :
    ∃ f' : flight.Flight E,
      flight.Flight.append_group eR eM f start end_ plen una_ = ok f' ∧
      FlightWf lw f' iss una maxBound textBound ∧
      FlightRecordPost lw f f' start.val end_.val plen.val := by
  have h1u : (1#usize).val = 1 := rfl
  obtain ⟨f1, hcap_step, hwf1, hf1_len, _, _, _, hf1_retry_at, hf1_retry_end, hf1_pending, hf1_grp, hf1_cap⟩ :=
    flight_ensure_capacity_total hwf
  obtain ⟨f2, hdisc, hwf2, hf2_cap_eq, hf2_ar_eq, hf2_retry_at, hf2_retry_end, hf2_pending, hf2_len_le, hf2_grp⟩ :=
    flight_discard_acked_groups_total hwf1 (Nat.le_of_lt hlim) una_
  have hf2_after : ∀ i, i < f2.len.val → (flightGroupAt lw f2 i).2.1 ≤ start.val := by
    intro i hi
    rw [hf2_grp i hi, hf1_grp _ (by omega)]
    exact hafter _ (by rw [← hf1_len]; omega)
  have hf2_origin (i : Nat) (hi : i < f2.len.val) :
      ∃ k, k < f.len.val ∧ flightGroupAt lw f2 i = flightGroupAt lw f k := by
    refine ⟨f1.len.val - f2.len.val + i, by rw [← hf1_len]; omega, ?_⟩
    rw [hf2_grp i hi, hf1_grp _ (by omega)]
  have keptRetryAt := hf2_retry_at.trans hf1_retry_at
  have keptRetryEnd := hf2_retry_end.trans hf1_retry_end
  have keptPending := hf2_pending.trans hf1_pending
  by_cases hfull : f2.len = f2.capacity
  · refine ⟨f2, (flight_append_group_effect eR eM f start end_ plen una_ f2).mpr
      (.full hcap_step hdisc hfull), hwf2, keptRetryAt, keptRetryEnd, keptPending, ?_⟩
    intro i hi
    obtain ⟨k, hk, sameGroup⟩ := hf2_origin i hi
    refine Or.inl ⟨k, hk, ?_⟩
    rw [sameGroup]
    exact ⟨le_refl _, rfl, rfl⟩
  · have hlen_le_cap := hwf2.cap.len_le_cap
    have hlen_lt_cap : f2.len.val < f2.capacity.val := by
      have : f2.len.val ≠ f2.capacity.val := fun h => hfull (UScalar.eq_of_val_eq h)
      omega
    have hcap_u := usize_le_max f2.capacity
    obtain ⟨len1, hadd, hlen1v⟩ := Library.usize_add_ok f2.len 1#usize (by omega)
    have hcap2_ar : ∀ a, f2.arena = some a → f2.capacity.val = (lw.view a).length := by
      intro a ha; rw [hf2_cap_eq]; exact hf1_cap a (by rw [← hf2_ar_eq]; exact ha)
    by_cases hempty : f2.len = 0#usize
    · have hf2_len0 : f2.len.val = 0 := by rw [hempty]; rfl
      let f' : flight.Flight E := { f2 with len := len1, tail := { start, «end» := end_, packet_len := plen } }
      have hcap' : FlightCapWf lw f' := by
        refine ⟨?_⟩
        have hc := hwf2.cap.cap_ok
        show match f2.arena with | none => _ | some a => _
        cases ha : f2.arena with
        | none => rw [ha] at hc; omega
        | some a =>
          rw [ha] at hc
          have hcl := hcap2_ar a ha
          rcases hc with ⟨hmax, hhd, _⟩ | ⟨_, h0, hgt⟩
          · right; refine ⟨hcl, fun hz => by dsimp only [f'] at hz; omega,
              fun _ => ⟨by dsimp only [f']; omega, by dsimp only [f']; omega⟩⟩
          · right; refine ⟨hcl, fun hz => by dsimp only [f'] at hz; omega,
              fun hp => ⟨(hgt (by dsimp only [f'] at hp; omega)).1, by dsimp only [f']; omega⟩⟩
      have hwf' : FlightWf lw f' iss una maxBound textBound :=
        { cap := hcap'
          empty_tail := fun hz => by simp [f'] at hz; omega
          groups_wf := fun i hi => by
            have hi0 : i = 0 := by simp [f'] at hi; omega
            subst hi0
            have h1 : 0 + 1 = f'.len.val := by simp [f']; omega
            simpa [flightGroupAt, h1, f'] using hpwf
          groups_sorted := fun i j hij hj => by simp [f'] at hj; omega
          retry_end_le := hwf2.retry_end_le
          retry_after_syn := hwf2.retry_after_syn
          fin_storage := hwf2.fin_storage }
      refine ⟨f', (flight_append_group_effect eR eM f start end_ plen una_ f').mpr
        (.into_empty hcap_step hdisc hfull hempty hadd), hwf', keptRetryAt, keptRetryEnd,
        keptPending, ?_⟩
      intro i hi
      have lastSlot : i + 1 = len1.val := by dsimp only [f'] at hi; omega
      exact Or.inr (Or.inr (by simp only [flightGroupAt, f', lastSlot, ↓reduceIte]))
    · have hf2_pos : 0 < f2.len.val := by
        by_contra hle; exact hempty (UScalar.eq_of_val_eq (by change f2.len.val = 0; omega))
      obtain ⟨a, ha, hcap_len, hcap_pos, hhead_lt, _⟩ := hwf2.cap.arena_of_pos hf2_pos
      have htail_wf : PacketGroupWf (f2.tail.start.val, f2.tail.end.val, f2.tail.packet_len.val)
          maxBound textBound := by
        have h := hwf2.groups_wf (f2.len.val - 1) (by omega)
        have hlast : f2.len.val - 1 + 1 = f2.len.val := by omega
        simpa [flightGroupAt, hlast] using h
      obtain ⟨packed, hpack, hpack_wf, hpack_st, hpack_en, hpack_pl⟩ :=
        packet_run_pack_total f2.tail una_ htail_wf hroom hlim
      obtain ⟨back, hmut, hview_back⟩ := lw.as_mut a
      obtain ⟨poff, hsub, hpoffv⟩ := Library.sub_ok f2.len 1#usize (by omega)
      obtain ⟨idx, hidx, hidxv, hidx_lt⟩ := flight_index_total f2.head f2.capacity poff hhead_lt (by omega)
      have hidx_len : idx.val < (lw.view a).val.length := by
        simpa [Slice.length] using hidx_lt.trans_eq hcap_len
      obtain ⟨s1, hupd, hs1_eq⟩ := Library.ok_of_spec (Slice.update_spec (lw.view a) idx packed hidx_len)
      have hs1_val : s1.val = (lw.view a).val.set idx.val packed := by
        rw [hs1_eq]; exact Slice.set_val_eq _ _ _
      have hs1_len : s1.length = (lw.view a).length := by
        show s1.val.length = (lw.view a).val.length
        rw [hs1_val, List.length_set]
      have hvb : lw.view (back s1) = s1 := hview_back s1 hs1_len
      let f' : flight.Flight E :=
        { f2 with
          arena := some (back s1), len := len1,
          tail := { start := start, «end» := end_, packet_len := plen } }
      have hcap' : FlightCapWf lw f' := by
        refine ⟨?_⟩
        show (f2.capacity = core.num.Usize.MAX ∧ _) ∨ _
        right
        refine ⟨by rw [hvb, hs1_len]; exact hcap_len, fun hz => by dsimp only [f'] at hz; omega,
          fun _ => ⟨hhead_lt, by simp [f']; omega⟩⟩
      have hslot_new : ∀ i, i < f2.len.val - 1 →
          flightGroupAt lw f' i = flightGroupAt lw f2 i := by
        intro i hi
        have hne1 : ¬ (i + 1 = f'.len.val) := by simp [f']; omega
        have hne2 : ¬ (i + 1 = f2.len.val) := by omega
        simp only [flightGroupAt, hne1, hne2, ↓reduceIte, f', ha, hvb]
        have hne_idx : (f2.head.val + i) % f2.capacity.val ≠ idx.val := by
          rw [hidxv]
          intro heq
          have := ring_idx_inj hcap_pos (by omega) (by omega) heq
          omega
        have hlt_s1 : (f2.head.val + i) % f2.capacity.val < s1.val.length := by
          have := Nat.mod_lt (f2.head.val + i) hcap_pos
          rw [hs1_val, List.length_set]; simpa [Slice.length] using this.trans_eq hcap_len
        have hlt_va : (f2.head.val + i) % f2.capacity.val < (lw.view a).val.length := by
          have := Nat.mod_lt (f2.head.val + i) hcap_pos
          simpa [Slice.length] using this.trans_eq hcap_len
        have hget : s1.val.getD ((f2.head.val + i) % f2.capacity.val) { start := 0#u64, «end» := 0#u64 } =
            (lw.view a).val.getD ((f2.head.val + i) % f2.capacity.val) { start := 0#u64, «end» := 0#u64 } := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt_s1, List.getElem?_eq_getElem hlt_va,
            Option.getD_some, Option.getD_some]
          simp only [hs1_val, List.getElem_set_ne (Ne.symm hne_idx)]
        rw [hget]
      have hslot_prev : flightGroupAt lw f' (f2.len.val - 1) = flightSlotUnpack packed := by
        have hne1 : ¬ (f2.len.val - 1 + 1 = f'.len.val) := by simp [f']; omega
        simp only [flightGroupAt, hne1, ↓reduceIte, f', hvb]
        have heq_idx : (f2.head.val + (f2.len.val - 1)) % f2.capacity.val = idx.val := by
          rw [hidxv]; congr 1; omega
        rw [heq_idx, List.getD_eq_getElem?_getD]
        have hlt_s1 : idx.val < s1.val.length := by rw [hs1_val, List.length_set]; exact hidx_len
        rw [List.getElem?_eq_getElem hlt_s1, Option.getD_some]
        simp only [hs1_val, List.getElem_set_self]
      have hslot_tail : flightGroupAt lw f' f2.len.val = (start.val, end_.val, plen.val) := by
        have heq : f2.len.val + 1 = f'.len.val := by simp [f']; omega
        simp only [flightGroupAt, heq, ↓reduceIte, f']
      have hwf' : FlightWf lw f' iss una maxBound textBound :=
        { cap := hcap'
          empty_tail := fun hz => by simp [f'] at hz; omega
          groups_wf := fun i hi => by
            have hi' : i < f2.len.val + 1 := by simp [f'] at hi; omega
            by_cases h1 : i = f2.len.val
            · subst h1; rw [hslot_tail]; exact hpwf
            · by_cases h2 : i = f2.len.val - 1
              · subst h2; rw [hslot_prev]; exact hpack_wf
              · rw [hslot_new i (by omega)]; exact hwf2.groups_wf i (by omega)
          groups_sorted := fun i j hij hj => by
            have hj' : j < f2.len.val + 1 := by simp [f'] at hj; omega
            by_cases hj_tail : j = f2.len.val
            · subst hj_tail; rw [hslot_tail]
              by_cases hi_prev : i = f2.len.val - 1
              · subst hi_prev; rw [hslot_prev, hpack_en]
                have h := hf2_after (f2.len.val - 1) (by omega)
                have hlast : f2.len.val - 1 + 1 = f2.len.val := by omega
                simpa [flightGroupAt, hlast] using h
              · rw [hslot_new i (by omega)]; exact hf2_after i (by omega)
            · by_cases hj_prev : j = f2.len.val - 1
              · subst hj_prev; rw [hslot_prev, hslot_new i (by omega)]
                have hs := hwf2.groups_sorted i (f2.len.val - 1) (by omega) (by omega)
                have hlast : f2.len.val - 1 + 1 = f2.len.val := by omega
                simp only [flightGroupAt, hlast, ↓reduceIte] at hs
                exact le_trans hs hpack_st
              · rw [hslot_new i (by omega), hslot_new j (by omega)]
                exact hwf2.groups_sorted i j hij (by omega)
          retry_end_le := hwf2.retry_end_le
          retry_after_syn := hwf2.retry_after_syn
          fin_storage := fun _ => by
            change 0 < (lw.view (back s1)).length
            rw [hvb, hs1_len, ← hcap_len]
            exact hcap_pos }
      refine ⟨f', (flight_append_group_effect eR eM f start end_ plen una_ f').mpr
        (.spilled hcap_step hdisc hfull hempty ha hpack hmut hsub hidx hupd hadd), hwf',
        keptRetryAt, keptRetryEnd, keptPending, ?_⟩
      intro i hi
      dsimp only [f'] at hi
      by_cases newTail : i = f2.len.val
      · subst i
        exact Or.inr (Or.inr hslot_tail)
      by_cases oldTail : i = f2.len.val - 1
      · subst i
        obtain ⟨k, hk, oldGroup⟩ := hf2_origin (f2.len.val - 1) (by omega)
        refine Or.inl ⟨k, hk, ?_⟩
        rw [hslot_prev, ← oldGroup]
        simp only [flightGroupAt, show f2.len.val - 1 + 1 = f2.len.val by omega, ↓reduceIte]
        exact ⟨hpack_st, hpack_en, hpack_pl⟩
      · have earlier : i < f2.len.val - 1 := by omega
        obtain ⟨k, hk, oldGroup⟩ := hf2_origin i (by omega)
        refine Or.inl ⟨k, hk, ?_⟩
        rw [hslot_new i earlier, oldGroup]
        exact ⟨le_refl _, rfl, rfl⟩

theorem flight_record_packet_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (hlim : maxBound < seq.LIMIT.val)
    (start end_ una_ plen : U64)
    (hroom : maxBound - una_.val ≤ 2147483647)
    (hpwf : PacketGroupWf (start.val, end_.val, plen.val) maxBound textBound)
    (hafter : ∀ i, i < f.len.val → (flightGroupAt lw f i).2.1 ≤ start.val) :
    ∃ f' : flight.Flight E,
      flight.Flight.record_packet eR eM f start end_ una_ plen = ok f' ∧
      FlightWf lw f' iss una maxBound textBound ∧
      FlightRecordPost lw f f' start.val end_.val plen.val := by
  by_cases hext : f.tail.end = start ∧ f.tail.packet_len = plen
  · rcases hext with ⟨hadj, hsl⟩
    dsimp only [PacketGroupWf] at hpwf
    obtain ⟨hplen_pos, hplen_le, hst_lt, hdiv_new, hend_le, htext_le⟩ := hpwf
    have hfl_pos : 0 < f.len.val := by
      by_contra hle
      have hz := hwf.empty_tail (by omega)
      rw [hsl] at hz; omega
    have htail_wf := hwf.groups_wf (f.len.val - 1) (by omega)
    have hlast : f.len.val - 1 + 1 = f.len.val := by omega
    simp only [flightGroupAt, hlast, ↓reduceIte, PacketGroupWf] at htail_wf
    obtain ⟨_, _, hts_lt, hdiv_old, _, _⟩ := htail_wf
    have hdiv_ext : plen.val ∣ (end_.val - f.tail.start.val) := by
      have h1 : plen.val ∣ (start.val - f.tail.start.val) := by
        rw [← hsl, ← hadj]; exact hdiv_old
      have h2 := Nat.dvd_add h1 hdiv_new
      have heq : (start.val - f.tail.start.val) + (end_.val - start.val) = end_.val - f.tail.start.val := by
        have : f.tail.start.val < start.val := by rw [← hadj]; exact hts_lt
        omega
      rwa [heq] at h2
    let f' : flight.Flight E := { f with tail := { f.tail with «end» := end_ } }
    have hgrp_ne : ∀ i, i < f.len.val - 1 → flightGroupAt lw f' i = flightGroupAt lw f i := by
      intro i hi
      have hne : ¬ (i + 1 = f.len.val) := by omega
      simp only [flightGroupAt, hne, ↓reduceIte, f']
    have hwf' : FlightWf lw f' iss una maxBound textBound :=
      { cap := ⟨hwf.cap.cap_ok⟩
        empty_tail := fun hz => by dsimp only [f'] at hz; omega
        groups_wf := fun i hi => by
          by_cases h1 : i = f.len.val - 1
          · subst h1
            simp only [flightGroupAt, hlast, ↓reduceIte, f', PacketGroupWf]
            have hst_lt' : f.tail.start.val < end_.val := by
              have : f.tail.start.val < start.val := by rw [← hadj]; exact hts_lt
              omega
            refine ⟨by rw [hsl]; exact hplen_pos, by rw [hsl]; exact hplen_le, hst_lt',
              by rw [hsl]; exact hdiv_ext, hend_le, htext_le⟩
          · dsimp only [f'] at hi
            rw [hgrp_ne i (by omega)]; exact hwf.groups_wf i hi
        groups_sorted := fun i j hij hj => by
          dsimp only [f'] at hj
          by_cases h1 : j = f.len.val - 1
          · subst h1
            rw [hgrp_ne i (by omega)]
            have hs := hwf.groups_sorted i (f.len.val - 1) hij hj
            simpa [flightGroupAt, hlast, f'] using hs
          · rw [hgrp_ne i (by omega), hgrp_ne j (by omega)]
            exact hwf.groups_sorted i j hij hj
        retry_end_le := hwf.retry_end_le
        retry_after_syn := hwf.retry_after_syn
        fin_storage := hwf.fin_storage }
    refine ⟨f', (flight_record_packet_effect eR eM f start end_ una_ plen f').mpr (.extend hadj hsl),
      hwf', rfl, rfl, rfl, ?_⟩
    intro i hi
    change i < f.len.val at hi
    by_cases tail : i + 1 = f.len.val
    · refine Or.inr (Or.inl ⟨i, hi, ?_⟩)
      simp only [flightGroupAt, f', tail, ↓reduceIte]
      exact ⟨True.intro, congrArg UScalar.val hadj, True.intro, True.intro, congrArg UScalar.val hsl⟩
    · refine Or.inl ⟨i, hi, ?_⟩
      rw [hgrp_ne i (by omega)]
      exact ⟨le_refl _, rfl, rfl⟩
  · obtain ⟨f', happ, hwf', recorded⟩ := flight_append_group_total hwf hlim start end_ plen una_ hroom hpwf hafter
    exact ⟨f', (flight_record_packet_effect eR eM f start end_ una_ plen f').mpr (.append hext happ), hwf', recorded⟩

theorem flight_record_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una oldMax oldText newMax newText : Nat}
    (hwf : FlightWf lw f iss una oldMax oldText)
    (hmax_le : oldMax ≤ newMax) (htext_le : oldText ≤ newText)
    (hlim : newMax < seq.LIMIT.val)
    (start end_ una_ : U64)
    (hroom : newMax - una_.val ≤ 2147483647)
    (hstart_ge : oldMax ≤ start.val)
    (hend_le_max : end_.val ≤ newMax)
    (hend_le_text : end_.val ≤ newText)
    (hlen_le : end_.val - start.val ≤ 1073741826) :
    ∃ f' : flight.Flight E,
      flight.Flight.record eR eM f start end_ una_ = ok f' ∧
      FlightWf lw f' iss una newMax newText ∧
      FlightRecordPost lw f f' start.val end_.val (end_.val - start.val) := by
  have hwf_new : FlightWf lw f iss una newMax newText := hwf.mono hmax_le htext_le id
  have hmin := flight_smallest_mss_eq
  set plen := core.num.U64.saturating_sub end_ start
  have hplenv : plen.val = end_.val - start.val := Library.u64_saturating_sub_val end_ start
  by_cases hgt : plen > 16#u64
  · have hgtv : 16 < plen.val := hgt
    have hpwf : PacketGroupWf (start.val, end_.val, plen.val) newMax newText := by
      dsimp only [PacketGroupWf]
      refine ⟨by omega, by omega, by omega, ?_, hend_le_max, hend_le_text⟩
      rw [hplenv]
    have hafter : ∀ i, i < f.len.val → (flightGroupAt lw f i).2.1 ≤ start.val := by
      intro i hi
      have h := hwf.groups_wf i hi
      dsimp only [PacketGroupWf] at h
      omega
    obtain ⟨f', hrec, hwf', recorded⟩ :=
      flight_record_packet_total hwf_new hlim start end_ una_ plen hroom hpwf hafter
    exact ⟨f', (flight_record_effect eR eM f start end_ una_ f').mpr (.kept hmin hgt hrec), hwf', hplenv ▸ recorded⟩
  · refine ⟨f, (flight_record_effect eR eM f start end_ una_ f).mpr (.small hmin hgt),
      hwf_new, rfl, rfl, rfl, ?_⟩
    exact fun i hi => Or.inl ⟨i, hi, le_refl _, rfl, rfl⟩

/-- Read back the packet group origins from a successful record operation. -/
theorem flight_record_origin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f f' : flight.Flight E}
    {iss una oldMax oldText newMax newText : Nat}
    (hwf : FlightWf lw f iss una oldMax oldText)
    (hmax_le : oldMax ≤ newMax) (htext_le : oldText ≤ newText)
    (hlim : newMax < seq.LIMIT.val)
    {start end_ una_ : U64}
    (hroom : newMax - una_.val ≤ 2147483647)
    (hstart_ge : oldMax ≤ start.val)
    (hend_le_max : end_.val ≤ newMax)
    (hend_le_text : end_.val ≤ newText)
    (hlen_le : end_.val - start.val ≤ 1073741826)
    (run : flight.Flight.record eR eM f start end_ una_ = ok f') :
    FlightRecordPost lw f f' start.val end_.val (end_.val - start.val) := by
  obtain ⟨out, outOk, _, readback⟩ := flight_record_total hwf hmax_le htext_le hlim
    start end_ una_ hroom hstart_ge hend_le_max hend_le_text hlen_le
  rw [run] at outOk
  have outEq : out = f' := (Library.ok_inj outOk).symm
  subst out
  exact readback

end TcpLayerFlight
