import TcpLayer.Lemmas.Flight.Query
import TcpLayer.Effect.Flight.InitializeCapacity
import TcpLayer.Effect.Flight.DiscardAckedGroups
import TcpLayer.Effect.Flight.BeginRetry
import TcpLayer.Effect.Flight.HasRetry
import TcpLayer.Effect.Flight.AcknowledgeRetry
import TcpLayer.Effect.Flight.Acknowledge
import Library

/-! # Totality and `FlightWf` preservation for flight mutation operations

Proves totality and `FlightWf` preservation for:
- `flight.Flight.initialize_capacity`
- `flight.Flight.discard_acked_groups`
- `flight.Flight.begin_retry`
- `flight.Flight.acknowledge_retry` and `flight.Flight.acknowledge`

All proofs read translated functions exclusively through `TcpLayer.Effect.Flight.*`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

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
      (∀ i, i < f'.len.val → flightRunAt lw f' i = flightRunAt lw f i) ∧
      (∀ a, f'.arena = some a → f'.capacity.val = (lw.view a).length / 2) := by
  have hc := hwf.cap.cap_ok
  cases ha : f.arena with
  | none =>
    refine ⟨f, (flight_initialize_capacity_effect eR eM f f).mpr (.no_arena ha),
      hwf, rfl, rfl, rfl, ha, rfl, rfl, rfl, fun _ _ => rfl, fun a h => by rw [ha] at h; cases h⟩
  | some a =>
    rw [ha] at hc
    obtain ⟨half, hhalf, vhalf⟩ :=
      UScalar.div_spec (x := Slice.len (lw.view a)) (y := 2#usize) (by decide)
    let f' : flight.Flight E := { f with capacity := half }
    have hcapv : f'.capacity.val = (lw.view a).length / 2 := by
      simpa [f', Slice.len, Slice.length] using vhalf
    have hrun : flight.Flight.initialize_capacity eR eM f = ok f' :=
      (flight_initialize_capacity_effect eR eM f f').mpr (.with_arena ha (lw.as_ref a) hhalf)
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
    have hgrp_eq : ∀ i, i < f'.len.val → flightRunAt lw f' i = flightRunAt lw f i := by
      intro i hi
      rcases hc with ⟨_, _, hlen⟩ | ⟨hlen_eq, _, _⟩
      · simp [f'] at hi; omega
      · have heq : f'.capacity.val = f.capacity.val := by omega
        simp only [flightRunAt, f', ha, heq]
    have hwf' : FlightWf lw f' iss una maxBound textBound :=
      hwf.of_groups_from hcap' hwf.empty_tail id (fun _ hi => hi) (fun _ _ hij _ => hij)
        (fun i hi => by simp only [flightGroupAt, hgrp_eq i hi, id])
        hwf.retry_end_le hwf.retry_after_syn hwf.fin_storage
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
      (∀ i, i < f'.len.val → flightRunAt lw f' i = flightRunAt lw f i) ∧
      (∀ a, f'.arena = some a → f'.capacity.val = (lw.view a).length / 2) := by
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
    (una_ : U64) :
    ∃ f' : flight.Flight E,
      flight.Flight.discard_acked_groups eR eM f una_ = ok f' ∧
      FlightWf lw f' iss una maxBound textBound ∧
      f'.capacity = f.capacity ∧ f'.arena = f.arena ∧
      f'.retry_at = f.retry_at ∧ f'.retry_end = f.retry_end ∧
      f'.pending_packet_end = f.pending_packet_end ∧
      f'.len.val ≤ f.len.val ∧
      (∀ i, i < f'.len.val →
        flightRunAt lw f' i = flightRunAt lw f (f.len.val - f'.len.val + i)) := by
  have h1u : (1#usize).val = 1 := rfl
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
            flightRunAt lw f' i = flightRunAt lw f (f.len.val - f'.len.val + i) := by
          intro i hi
          have hfl_pos : 0 < f.len.val := by simp [f'] at hi; omega
          have ⟨hh_eq, _⟩ := hpos' hfl_pos
          have hshift_eq : (i + 1 = f'.len.val) ↔ (f.len.val - f'.len.val + i + 1 = f.len.val) := by
            simp only [f']; omega
          by_cases hlast : i + 1 = f'.len.val
          · have hlast2 : f.len.val - f'.len.val + i + 1 = f.len.val := hshift_eq.mp hlast
            simp only [flightRunAt, hlast, hlast2, ↓reduceIte, f']
          · have hlast2 : ¬ (f.len.val - f'.len.val + i + 1 = f.len.val) := fun h => hlast (hshift_eq.mpr h)
            simp only [flightRunAt, hlast, hlast2, ↓reduceIte, f', ha]
            have hmod : (head'.val + i) % f.capacity.val =
                (f.head.val + (f.len.val - len'.val + i)) % f.capacity.val := by
              rw [hh_eq, Nat.mod_add_mod, Nat.add_assoc]
            rw [hmod]
        have hwf' : FlightWf lw f' iss una maxBound textBound :=
          hwf.of_groups_from hcap' (fun hz => by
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
                simp [f'] at hz; omega)
            (fun i => f.len.val - f'.len.val + i) (fun i hi => by simp [f'] at hi ⊢; omega)
            (fun _ _ hij _ => by omega) (fun i hi => by simp only [flightGroupAt, hgrp_eq i hi])
            hwf.retry_end_le hwf.retry_after_syn hwf.fin_storage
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
          have hload := (flight_load_effect (lw.view a) head _).mpr ⟨by omega, rfl⟩
          by_cases hack : (flightSlot (lw.view a).val head.val).end ≤ una_
          · obtain ⟨head1, hidx, hidxv, hidx_lt⟩ := flight_index_total head f.capacity 1#usize
              hhead_cap (by omega)
            obtain ⟨len1, hsub, hsubv⟩ := Library.sub_ok len 1#usize (by omega)
            have hhead1_eq : head1.val = (f.head.val + (f.len.val - len1.val)) % f.capacity.val := by
              rw [hidxv, hhead_eq, h1u, Nat.mod_add_mod]
              congr 1; omega
            obtain ⟨head', len', hrest, h1, h2, h3⟩ := ih head1 len1 (by omega) (by omega)
              (fun _ => ⟨hhead1_eq, hidx_lt⟩) (fun hz => by omega)
            exact ⟨head', len', .step (.pop hgt hload hack hidx hsub) hrest, h1, h2, h3⟩
          · exact ⟨head, len, .done (.unacked hgt hload hack), hle, hpos, hzero⟩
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
    flight_discard_acked_groups_total hwf una_
  let f2 : flight.Flight E := { f1 with retry_at := una_, retry_end := max_, retry_fin := retryFin }
  have hwf2 : FlightWf lw f2 iss una maxBound textBound :=
    hwf1.of_marks hmax_le hsyn (by
      intro retained
      rcases retained with packet | pending
      · exact hwf1.fin_storage (Or.inl packet)
      · have storage := finStored pending
        simpa only [FlightStoresFin, f2, arena] using storage)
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
    (una_ : U64) :
    ∃ (active : Bool) (f' : flight.Flight E),
      flight.Flight.acknowledge_retry eR eM f una_ = ok (active, f') ∧
      FlightWf lw f' iss una maxBound textBound ∧ f'.len.val ≤ f.len.val := by
  obtain ⟨f1, hdisc, hwf1, _, _, _, _, _, hlen1, _⟩ := flight_discard_acked_groups_total hwf una_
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
          hwf1.of_marks hwf1.retry_end_le hwf1.retry_after_syn hwf1.fin_storage
        exact ⟨true, f2, (flight_acknowledge_retry_effect eR eM f una_ (true, f2)).mpr
          (.active_clear_pending hdisc hempty hge hmax hp), hwf2, hlen1⟩
      · let f2 : flight.Flight E := { f1 with retry_at := na }
        have hwf2 : FlightWf lw f2 iss una maxBound textBound :=
          hwf1.of_marks hwf1.retry_end_le hwf1.retry_after_syn hwf1.fin_storage
        exact ⟨true, f2, (flight_acknowledge_retry_effect eR eM f una_ (true, f2)).mpr
          (.active_keep_pending hdisc hempty hge hmax hp), hwf2, hlen1⟩

theorem flight_acknowledge_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {f : flight.Flight E}
    {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound)
    (una_ : U64) :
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
    obtain ⟨act, f', hret, hwf', hlen'⟩ := flight_acknowledge_retry_total hwf una_
    exact ⟨act, f', (flight_acknowledge_effect eR eM f una_ (act, f')).mpr (.active hhr hret),
      hwf', hlen'⟩

end TcpLayerFlight
