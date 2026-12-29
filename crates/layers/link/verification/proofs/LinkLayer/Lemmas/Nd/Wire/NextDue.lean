import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Constants

/-! # Link layer ND wire encoding, on-demand ND emission, and IPv6 send path

This file: `dadRefusedPassed`, `dadReadyPred`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdWire

variable {lm : _root_.Link.Calls.LinkMemory}

/-! ### `ready_dad`, `ready_ns`, `ready_rs`, `nd_ready_len` -/

/-- A refused solicitation of `o` was refused at least `retrans` before `now`
(true when none was refused). -/
def dadRefusedPassed (retrans now : U64) (o : nd.Own) : Prop :=
  ∀ t : U64, o.refused = .At t → t.val + retrans.val ≤ now.val

def dadReadyPred (retrans now : U64) (transmits : U32) (o : nd.Own) : Prop :=
  o.state = .Tentative ∧ o.dad.sent.val < transmits.val ∧
    (o.dad.sent.val = 0 ∨ o.last.val + retrans.val ≤ now.val) ∧
    dadRefusedPassed retrans now o

theorem dad_ready_cond (retrans now : U64) (transmits : U32) (o : nd.Own)
    (hst : o.state = .Tentative) :
    (decide (o.dad.sent < transmits) &&
      ((decide (o.dad.sent = 0#u32) || decide (o.last.val + retrans.val ≤ now.val)) &&
        (match o.refused with
         | .Never => true
         | .At t => decide (t.val + retrans.val ≤ now.val)))) = true ↔
      dadReadyPred retrans now transmits o := by
  unfold dadReadyPred dadRefusedPassed
  have hs : (o.dad.sent = 0#u32) ↔ o.dad.sent.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have hl : (o.dad.sent < transmits) ↔ o.dad.sent.val < transmits.val := by
    constructor <;> intro h <;> scalar_tac
  cases hr : o.refused <;> simp [hs, hl, hst]

/-- What `ready_dad_loop_spec` gives about `idx`. -/
structure ReadyDadLoopSpecPost (now : U64) (transmits : U32) (retrans : U64) (owned : Slice nd.Own) (k : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : discovery.Link.ready_dad_loop now transmits retrans owned k = ok idx
  k_le : k.val ≤ idx.val
  idx_le : idx.val ≤ owned.val.length
  found : (idx.val < owned.val.length → ∃ o, owned.val[idx.val]? = some o ∧
      dadReadyPred retrans now transmits o)
  none_between : (∀ j, k.val ≤ j → j < idx.val → ∀ o, owned.val[j]? = some o →
      ¬ dadReadyPred retrans now transmits o)

theorem ready_dad_loop_spec (now : U64) (transmits : U32) (retrans : U64) (owned : Slice nd.Own)
    (k : Usize) (hk : k.val ≤ owned.val.length) :
    ∃ idx, ReadyDadLoopSpecPost now transmits retrans owned k idx := by
  generalize hm : owned.val.length - k.val = m
  induction m generalizing k with
  | zero =>
    have hge : ¬ (k < Slice.len owned) := by
      intro hlt; have : k.val < (Slice.len owned).val := by scalar_tac
      simp only [Slice.len_val, Slice.length] at this; omega
    have hlen_eq : (Slice.len owned).val = owned.val.length := by simp
    refine ⟨Slice.len owned, { run := ?_, k_le := by omega, idx_le := by omega,
                               found := fun h => by omega, none_between := fun j h1 h2 => by omega }⟩
    unfold discovery.Link.ready_dad_loop
    simp only [hge, ↓reduceIte]
  | succ m' ih =>
    have hlt_nat : k.val < owned.val.length := by omega
    have hlt : k < Slice.len owned := by
      have : k.val < (Slice.len owned).val := by simp only [Slice.len_val, Slice.length]; exact hlt_nat
      scalar_tac
    obtain ⟨o, hidx, ho_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec owned k (by simpa [Slice.length] using hlt_nat))
    have ho_get : owned.val[k.val]? = some o := by
      rw [List.getElem?_eq_getElem hlt_nat, ho_eq]
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1_eq : k1.val = k.val + 1 := hk1v
    by_cases hc : dadReadyPred retrans now transmits o
    · have hst : o.state = .Tentative := hc.1
      refine ⟨k, { run := ?_, k_le := le_refl _, idx_le := by omega,
                   found := fun _ => ⟨o, ho_get, hc⟩, none_between := fun j h1 h2 => by omega }⟩
      unfold discovery.Link.ready_dad_loop
      simp only [hlt, ↓reduceIte]
      rw [hidx, Std.bind_ok, elapsed_spec, Std.bind_ok, when_elapsed_spec, Std.bind_ok]
      cases hst' : o.state with
      | Tentative =>
        simp only [Std.bind_ok, Bool.true_and]
        split_ifs with hcond
        · rfl
        · exact absurd ((dad_ready_cond retrans now transmits o hst).mpr hc) hcond
      | Assigned => rw [hst] at hst'; cases hst'
      | Duplicate => rw [hst] at hst'; cases hst'
    · obtain ⟨idx, post⟩ := ih k1 (by omega) (by omega)
      have hki := post.k_le
      have hprev := post.none_between
      refine ⟨idx, { run := ?_, k_le := by omega, idx_le := post.idx_le, found := post.found,
                     none_between := fun j hkj hjidx o' ho' => ?_ }⟩
      · unfold discovery.Link.ready_dad_loop
        simp only [hlt, ↓reduceIte]
        rw [hidx, Std.bind_ok, elapsed_spec, Std.bind_ok, when_elapsed_spec, Std.bind_ok]
        cases hst : o.state with
        | Tentative =>
          simp only [Std.bind_ok, Bool.true_and]
          split_ifs with hcond
          · exact absurd ((dad_ready_cond retrans now transmits o hst).mp hcond) hc
          · (try simp only [hk1, Std.bind_ok])
            exact post.run
        | Assigned =>
          simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk1]
          exact post.run
        | Duplicate =>
          simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hk1]
          exact post.run
      · by_cases hjk : j = k.val
        · subst hjk; rw [ho_get] at ho'; cases ho'; exact hc
        · exact hprev j (by omega) hjidx o' ho'

/-- What `ready_dad_spec` gives about `idx`. -/
structure ReadyDadSpecPost (s : lm.State) (now : U64) (idx : Aeneas.Std.Usize) : Prop where
  run : discovery.Link.ready_dad lm.mem s now = ok idx
  le : idx.val ≤ s.nd.own_len.val
  found : (idx.val < s.nd.own_len.val → ∃ o, s.nd.own.val[idx.val]? = some o ∧
      o.state = .Tentative ∧ o.dad.sent.val < s.nd.dad_transmits.val ∧
      (o.dad.sent.val = 0 ∨ o.last.val + s.nd.retrans_ms.val ≤ now.val) ∧
      dadRefusedPassed s.nd.retrans_ms now o)
  before : (∀ j < idx.val, ∀ o, s.nd.own.val[j]? = some o →
      ¬ (o.state = .Tentative ∧ o.dad.sent.val < s.nd.dad_transmits.val ∧
        (o.dad.sent.val = 0 ∨ o.last.val + s.nd.retrans_ms.val ≤ now.val) ∧
        dadRefusedPassed s.nd.retrans_ms now o))

theorem ready_dad_spec (s : lm.State) (now : U64) (hlen : s.nd.own_len.val ≤ 4) :
    ∃ idx, ReadyDadSpecPost s now idx := by
  let tr : U32 := core.convert.num.FromU32U8.from s.nd.dad_transmits
  have htr : tr.val = s.nd.dad_transmits.val := by
    simp only [tr, core.convert.num.FromU32U8.from, UScalar.val, BitVec.toNat_setWidth, UScalarTy.numBits]
    have hlt8 := s.nd.dad_transmits.hBounds
    simp only [UScalarTy.numBits] at hlt8
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨owned, hown, hownv, hownl⟩ := LinkLayerNdCore.owned_spec s.nd hlen
  have hownl : owned.val.length = s.nd.own_len.val := hownl
  obtain ⟨idx, loop_post⟩ :=
    ready_dad_loop_spec now tr s.nd.retrans_ms owned 0#usize (by simp)
  have hile := loop_post.idx_le
  have hfound := loop_post.found
  have hprev := loop_post.none_between
  refine ⟨idx, { run := ?_, le := by omega, found := ?_, before := ?_ }⟩
  · unfold discovery.Link.ready_dad
    simp only [lift, Std.bind_ok]
    rw [hown, Std.bind_ok]
    exact loop_post.run
  · intro hlt
    obtain ⟨o, ho, h1, h2, h3, h4⟩ := hfound (by omega)
    rw [hownv, List.getElem?_take_of_lt hlt] at ho
    exact ⟨o, ho, h1, by omega, h3, h4⟩
  · intro j hj o ho hpred
    have hj_lt : j < s.nd.own_len.val := by omega
    have ho' : owned.val[j]? = some o := by rw [hownv, List.getElem?_take_of_lt hj_lt]; exact ho
    exact hprev j (by simp) hj o ho' ⟨hpred.1, by omega, hpred.2.2.1, hpred.2.2.2⟩

def nsReadyPred (s : lm.State) (now : U64) (n : nd.Neighbour6) : Prop :=
  n.address ≠ 0#u128 ∧ n.want_ns ≠ .Nothing ∧
    match n.ns_spaced_from with
    | .Never => True
    | .At t => t.val + s.nd.retrans_ms.val ≤ now.val

/-- What `ready_ns_loop_spec` gives about `idx`. -/
structure ReadyNsLoopSpecPost (s : lm.State) (now : U64) (count : Usize) (cache : Slice nd.Neighbour6) (k : Usize) (idx : Aeneas.Std.Usize) : Prop where
  run : discovery.Link.ready_ns_loop lm.mem s.medium s.receive_limit s.device_mtu s.address s.addresses s.addresses_len
      s.ipv4_broadcasts s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers
      s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit
      s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations s.nd.solicit_at
      s.nd.random s.nd.nonces s.nd.generation s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay
      s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len
      s.owed_up s.owed_up_start s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral
      now count cache k = ok idx
  k_le : k.val ≤ idx.val
  idx_le : idx.val ≤ count.val
  found : (idx.val < count.val → ∃ n, cache.val[idx.val]? = some n ∧ nsReadyPred s now n)
  none_between : (∀ j, k.val ≤ j → j < idx.val → ∀ n, cache.val[j]? = some n → ¬ nsReadyPred s now n)

theorem ready_ns_loop_spec (s : lm.State) (now : U64) (count : Usize) (cache : Slice nd.Neighbour6)
    (k : Usize) (hcnt : count.val = cache.val.length) (hk : k.val ≤ count.val) :
    ∃ idx, ReadyNsLoopSpecPost s now count cache k idx := by
  generalize hm : count.val - k.val = m
  induction m generalizing k with
  | zero =>
    have hge : ¬ (k < count) := by
      intro hlt
      have : k.val < count.val := by scalar_tac
      omega
    refine ⟨count, { run := ?_, k_le := by omega, idx_le := le_refl _,
                     found := fun h => by omega, none_between := fun j h1 h2 => by omega }⟩
    unfold discovery.Link.ready_ns_loop
    simp only [hge, ↓reduceIte]
  | succ m' ih =>
    have hlt_nat : k.val < count.val := by omega
    have hlt : k < count := by scalar_tac
    obtain ⟨n, hidx, hn_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec cache k (by simp [Slice.length]; omega))
    have hn_get : cache.val[k.val]? = some n := by
      rw [List.getElem?_eq_getElem (by omega), hn_eq]
    have hnsr : discovery.Link.ns_ready lm.mem
        { medium := s.medium, receive_limit := s.receive_limit, device_mtu := s.device_mtu, address := s.address, addresses := s.addresses,
          addresses_len := s.addresses_len, ipv4_broadcasts := s.ipv4_broadcasts, broadcasts_capacity := s.broadcasts_capacity, broadcasts_len := s.broadcasts_len,
              neighbours := s.neighbours, neighbours_used := s.neighbours_used, neighbour_hint := s.neighbour_hint, keep_ms := s.keep_ms, unreachable_ms := s.unreachable_ms,
          nd :=
            { own := s.nd.own, own_len := s.nd.own_len, cache := s.nd.cache,
              routers := s.nd.routers, base_reachable_ms := s.nd.base_reachable_ms,
              reachable_ms := s.nd.reachable_ms, retrans_ms := s.nd.retrans_ms,
              cur_hop_limit := s.nd.cur_hop_limit, link_mtu := s.nd.link_mtu,
              dad_transmits := s.nd.dad_transmits,
              solicitations := s.nd.solicitations, solicit_at := s.nd.solicit_at,
              random := s.nd.random, nonces := s.nd.nonces, generation := s.nd.generation, router_told := s.nd.router_told, router_next := s.nd.router_next, dests := s.nd.dests,
              enabled := s.nd.enabled, enabled_at := s.nd.enabled_at, rs_delay := s.nd.rs_delay,
              last_rs := s.nd.last_rs, ns_unheld := s.nd.ns_unheld, dest_next := s.nd.dest_next },
          owed := s.owed, owed_start := s.owed_start, owed_len := s.owed_len,
          owed_up := s.owed_up, owed_up_start := s.owed_up_start, owed_up_len := s.owed_up_len,
          upward_notices := s.upward_notices,
          now := s.now, due := s.due, arp_due := s.arp_due, deferred := s.deferred, last_deferral := s.last_deferral, prior_deferral := s.prior_deferral }
        n.ns_spaced_from now =
        ok (match n.ns_spaced_from with
          | .Never => true
          | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) := ns_ready_spec s n.ns_spaced_from now
    cases hwn : n.want_ns with
    | Nothing =>
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1_eq : k1.val = k.val + 1 := hk1v
      obtain ⟨idx, post⟩ := ih k1 (by omega) (by omega)
      have hki := post.k_le
      have hprev := post.none_between
      refine ⟨idx, { run := ?_, k_le := by omega, idx_le := post.idx_le, found := post.found,
                     none_between := fun j hkj hjidx n' hn' => ?_ }⟩
      · unfold discovery.Link.ready_ns_loop
        simp only [hlt, ↓reduceIte]
        rw [hidx, Std.bind_ok, hwn]
        simp only [Std.bind_ok, hnsr, not_true_eq_false, decide_false, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [hk1, Std.bind_ok]
        exact post.run
      by_cases hjk : j = k.val
      · subst hjk; rw [hn_get] at hn'; cases hn'; rintro ⟨-, h, -⟩; exact h hwn
      · exact hprev j (by omega) hjidx n' hn'
    | Multicast =>
      let b1 := match n.ns_spaced_from with
        | .Never => true
        | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)
      have hb1_iff : b1 = true ↔ match n.ns_spaced_from with
          | .Never => True | .At t => t.val + s.nd.retrans_ms.val ≤ now.val := by
        dsimp only [b1]; cases n.ns_spaced_from <;> simp
      by_cases hc : ((n.address != 0#u128) && b1) = true
      · have hc' := hc
        simp only [Bool.and_eq_true, bne_iff_ne] at hc'
        refine ⟨k, { run := ?_, k_le := le_refl _, idx_le := by omega,
                     found := fun _ => ⟨n, hn_get, hc'.1, (by rw [hwn]; intro h; cases h), hb1_iff.mp hc'.2⟩,
                     none_between := fun j h1 h2 => by omega }⟩
        unfold discovery.Link.ready_ns_loop
        simp only [hlt, ↓reduceIte]
        rw [hidx, Std.bind_ok, hwn]
        simp only [Std.bind_ok, hnsr, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true]
        simp only [show ((n.address != 0#u128) && match n.ns_spaced_from with
            | .Never => true | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) = true from hc,
          ↓reduceIte]
      · have hcf : ((n.address != 0#u128) && b1) = false := by
          cases hb : ((n.address != 0#u128) && b1)
          · rfl
          · exact absurd hb hc
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have hk1_eq : k1.val = k.val + 1 := hk1v
        obtain ⟨idx, post⟩ := ih k1 (by omega) (by omega)
        have hki := post.k_le
        have hprev := post.none_between
        refine ⟨idx, { run := ?_, k_le := by omega, idx_le := post.idx_le, found := post.found,
                       none_between := fun j hkj hjidx n' hn' => ?_ }⟩
        · unfold discovery.Link.ready_ns_loop
          simp only [hlt, ↓reduceIte]
          rw [hidx, Std.bind_ok, hwn]
          simp only [Std.bind_ok, hnsr, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true]
          simp only [show ((n.address != 0#u128) && match n.ns_spaced_from with
              | .Never => true | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) = false from hcf,
            Bool.false_eq_true, ↓reduceIte]
          rw [hk1, Std.bind_ok]
          exact post.run
        by_cases hjk : j = k.val
        · subst hjk; rw [hn_get] at hn'; cases hn'
          rintro ⟨h1, -, h3⟩
          apply hc; simp [bne_iff_ne.mpr h1, hb1_iff.mpr h3]
        · exact hprev j (by omega) hjidx n' hn'
    | Unicast =>
      let b1 := match n.ns_spaced_from with
        | .Never => true
        | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)
      have hb1_iff : b1 = true ↔ match n.ns_spaced_from with
          | .Never => True | .At t => t.val + s.nd.retrans_ms.val ≤ now.val := by
        dsimp only [b1]; cases n.ns_spaced_from <;> simp
      by_cases hc : ((n.address != 0#u128) && b1) = true
      · have hc' := hc
        simp only [Bool.and_eq_true, bne_iff_ne] at hc'
        refine ⟨k, { run := ?_, k_le := le_refl _, idx_le := by omega,
                     found := fun _ => ⟨n, hn_get, hc'.1, (by rw [hwn]; intro h; cases h), hb1_iff.mp hc'.2⟩,
                     none_between := fun j h1 h2 => by omega }⟩
        unfold discovery.Link.ready_ns_loop
        simp only [hlt, ↓reduceIte]
        rw [hidx, Std.bind_ok, hwn]
        simp only [Std.bind_ok, hnsr, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true]
        simp only [show ((n.address != 0#u128) && match n.ns_spaced_from with
            | .Never => true | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) = true from hc,
          ↓reduceIte]
      · have hcf : ((n.address != 0#u128) && b1) = false := by
          cases hb : ((n.address != 0#u128) && b1)
          · rfl
          · exact absurd hb hc
        obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
        have hk1_eq : k1.val = k.val + 1 := hk1v
        obtain ⟨idx, post⟩ := ih k1 (by omega) (by omega)
        have hki := post.k_le
        have hprev := post.none_between
        refine ⟨idx, { run := ?_, k_le := by omega, idx_le := post.idx_le, found := post.found,
                       none_between := fun j hkj hjidx n' hn' => ?_ }⟩
        · unfold discovery.Link.ready_ns_loop
          simp only [hlt, ↓reduceIte]
          rw [hidx, Std.bind_ok, hwn]
          simp only [Std.bind_ok, hnsr, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true]
          simp only [show ((n.address != 0#u128) && match n.ns_spaced_from with
              | .Never => true | .At t => decide (t.val + s.nd.retrans_ms.val ≤ now.val)) = false from hcf,
            Bool.false_eq_true, ↓reduceIte]
          rw [hk1, Std.bind_ok]
          exact post.run
        by_cases hjk : j = k.val
        · subst hjk; rw [hn_get] at hn'; cases hn'
          rintro ⟨h1, -, h3⟩
          apply hc; simp [bne_iff_ne.mpr h1, hb1_iff.mpr h3]
        · exact hprev j (by omega) hjidx n' hn'

/-- What `ready_ns_spec` gives about `idx`, `src`. -/
structure ReadyNsSpecPost (s : lm.State) (now : U64) (idx : Aeneas.Std.Usize) (src : Aeneas.Std.U128) : Prop where
  assigned : nd.Nd.assigned_source lm.mem s.nd = ok src
  run : discovery.Link.ready_ns lm.mem s now = ok idx
  idx_le : idx.val ≤ s.nd.cache.val.length
  found : (idx.val < s.nd.cache.val.length → src ≠ 0#u128 ∧ ∃ n, s.nd.cache.val[idx.val]? = some n ∧ nsReadyPred s now n)
  none : (idx.val = s.nd.cache.val.length → src = 0#u128 ∨
      ∀ j < s.nd.cache.val.length, ∀ n, s.nd.cache.val[j]? = some n → ¬ nsReadyPred s now n)

theorem ready_ns_spec (s : lm.State) (now : U64) (hlen : s.nd.own_len.val ≤ 4) :
    ∃ idx src, ReadyNsSpecPost s now idx src := by
  obtain ⟨src, hsrc, -⟩ := LinkLayerNdCore.assigned_source_first s.nd hlen
  by_cases h0 : src = 0#u128
  · refine ⟨s.nd.cache.to_slice.len, 0#u128, { assigned := by rw [← h0]; exact hsrc,
                                               run := ?_,
                                               idx_le := (by simp),
                                               found := fun h => by simp at h,
                                               none := fun _ => Or.inl rfl }⟩
    unfold discovery.Link.ready_ns
    rw [LinkLayerNdCore.cache_len_eq, Std.bind_ok, hsrc, Std.bind_ok]
    simp only [h0, ↓reduceIte]
  · obtain ⟨idx, ready_ns_loop_post⟩ := ready_ns_loop_spec s now s.nd.cache.to_slice.len
      s.nd.cache.to_slice 0#usize (by simp [cache_slice_val]) (Nat.zero_le _)
    have hloop := ready_ns_loop_post.run
    have hile := ready_ns_loop_post.idx_le
    have hfound := ready_ns_loop_post.found
    have hprev := ready_ns_loop_post.none_between
    refine ⟨idx, src, { assigned := hsrc, run := ?_, idx_le := by simpa using hile, found := ?_, none := ?_ }⟩
    · unfold discovery.Link.ready_ns
      rw [LinkLayerNdCore.cache_len_eq, Std.bind_ok, hsrc, Std.bind_ok]
      simp only [h0, ↓reduceIte, link_places, Std.bind_ok]
      exact hloop
    · intro hlt
      obtain ⟨n, hn, hp⟩ := hfound (by simpa using hlt)
      exact ⟨h0, n, by simpa [cache_slice_val] using hn, hp⟩
    · intro heq
      right; intro j hj n hn
      exact hprev j (by simp) (by omega) n (by simpa [cache_slice_val] using hn)

def rsReadyPred (s : lm.State) (now : U64) : Prop :=
  s.nd.solicit_at ≠ core.num.U64.MAX ∧
  s.nd.solicitations.val < 3 ∧
  ((s.nd.solicitations = 0#u8 ∧
    s.nd.enabled_at.val + s.nd.rs_delay.val ≤ now.val) ∨
   (s.nd.solicitations ≠ 0#u8 ∧
    match s.nd.last_rs with
    | .Never => True
    | .At t => t.val + 4000 ≤ now.val))

theorem ready_rs_spec (s : lm.State) (now : U64) :
    ∃ b, discovery.Link.ready_rs lm.mem s now = ok b ∧
      (b = true ↔ rsReadyPred s now) := by
  unfold discovery.Link.ready_rs
  have hmax3 : nd.MAX_RTR_SOLICITATIONS = 3#u8 := by simp [LinkEffect.max_rtr_solicitations_eq]
  have hint4000 : nd.RTR_SOLICITATION_INTERVAL_MS = 4000#u64 := by
    simp [LinkEffect.rtr_solicitation_interval_ms_eq]
  by_cases hstop : (s.nd.solicit_at = core.num.U64.MAX) ∨ (s.nd.solicitations ≥ nd.MAX_RTR_SOLICITATIONS)
  · have hcond : (decide (s.nd.solicit_at = core.num.U64.MAX) ||
        decide (s.nd.solicitations ≥ nd.MAX_RTR_SOLICITATIONS)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hstop
    simp only [hcond, ↓reduceIte]
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    intro hp
    rcases hstop with h1 | h2
    · exact hp.1 h1
    · rw [hmax3] at h2
      have hge3 : 3 ≤ s.nd.solicitations.val := by scalar_tac
      have := hp.2.1; omega
  · obtain ⟨hstop1, hstop2⟩ := not_or.mp hstop
    have hcond : (decide (s.nd.solicit_at = core.num.U64.MAX) ||
        decide (s.nd.solicitations ≥ nd.MAX_RTR_SOLICITATIONS)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨hstop1, hstop2⟩
    have hlt3 : s.nd.solicitations.val < 3 := by
      rw [hmax3] at hstop2; by_contra h; apply hstop2; scalar_tac
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    by_cases hs0 : s.nd.solicitations = 0#u8
    · simp only [hs0, ↓reduceIte, elapsed_spec]
      refine ⟨_, rfl, ?_⟩
      simp [rsReadyPred, hs0, hstop1]
    · simp only [hs0, ↓reduceIte, when_elapsed_spec]
      refine ⟨match s.nd.last_rs with
          | .Never => true
          | .At t => decide (t.val + nd.RTR_SOLICITATION_INTERVAL_MS.val ≤ now.val), rfl, ?_⟩
      simp only [rsReadyPred, hs0, false_and, false_or, ne_eq, not_false_eq_true, true_and]
      have h4000v : nd.RTR_SOLICITATION_INTERVAL_MS.val = 4000 := by rw [hint4000]; rfl
      rw [h4000v]
      cases hlr : s.nd.last_rs <;> simp [hstop1, hlt3]

/-- What `nd_ready_len_spec` gives about `len`, `dad`, `ns`, `src`, `rs`. -/
structure NdReadyLenSpecPost (s : lm.State) (now : U64) (len : Aeneas.Std.Usize) (dad : Aeneas.Std.Usize) (ns : Aeneas.Std.Usize) (src : Aeneas.Std.U128) (rs : Bool) : Prop where
  dad_run : discovery.Link.ready_dad lm.mem s now = ok dad
  ns_run : discovery.Link.ready_ns lm.mem s now = ok ns
  assigned : nd.Nd.assigned_source lm.mem s.nd = ok src
  rs_run : discovery.Link.ready_rs lm.mem s now = ok rs
  len_run : discovery.Link.nd_ready_len lm.mem s now = ok len
  len_le : len.val ≤ 86
  len_dad : (dad.val < s.nd.own_len.val → ∀ o, s.nd.own.val[dad.val]? = some o →
      len.val = if o.nonce = 0#u64 then 78 else 86)
  len_ns : (dad.val = s.nd.own_len.val → ns.val < s.nd.cache.val.length → len.val = 86)
  len_rs : (dad.val = s.nd.own_len.val → ns.val = s.nd.cache.val.length → rs = true →
      len.val = if src = 0#u128 then 62 else 70)
  len_idle : (dad.val = s.nd.own_len.val → ns.val = s.nd.cache.val.length → rs = false → len.val = 0)
  len_zero_iff : (len.val = 0 ↔ dad.val = s.nd.own_len.val ∧ ns.val = s.nd.cache.val.length ∧ rs = false)

theorem nd_ready_len_spec (s : lm.State) (now : U64) (hlen : s.nd.own_len.val ≤ 4) :
    ∃ len dad ns src rs, NdReadyLenSpecPost s now len dad ns src rs := by
  obtain ⟨dad, ready_dad_post⟩ := ready_dad_spec s now hlen
  have hdad := ready_dad_post.run
  have hdad_le := ready_dad_post.le
  obtain ⟨ns, src, ready_ns_post⟩ := ready_ns_spec s now hlen
  have hsrc := ready_ns_post.assigned
  have hns := ready_ns_post.run
  have hns_le := ready_ns_post.idx_le
  obtain ⟨rs, hrs, -⟩ := ready_rs_spec s now
  have h14 : HEADER.val = 14 := by simp [LinkEffect.header_eq]
  have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [LinkEffect.ipv6_header_eq]
  by_cases h1 : dad < s.nd.own_len
  · have h1v : dad.val < s.nd.own_len.val := by scalar_tac
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    obtain ⟨o, ho_idx, ho_eq⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice dad (by simp [Slice.length, Array.val_to_slice, hown4]; omega))
    have ho_some : s.nd.own.val[dad.val]? = some o := by
      rw [List.getElem?_eq_getElem (by omega)]
      congr 1; simpa [Array.val_to_slice] using ho_eq.symm
    obtain ⟨group, groupPost⟩ := solicited_node_spec o.address
    obtain ⟨mac, macRun, -⟩ := group_link_spec group
    let msg : ndwire.NdOut :=
      { header := .NeighborSolicitation o.address
        source := 0#u128, destination := group, «to» := mac,
        option := if o.nonce != 0#u64 then .Nonce else .Nothing
        anycast_at := .Never }
    have probe : discovery.dad_probe o = ok msg := dad_probe_eq o group mac groupPost.run macRun
    obtain ⟨packetLen, packet⟩ := ndwire_packet_len_spec msg
    have packetSize : packetLen.val = 64 + (if o.nonce = 0#u64 then 0 else 8) := by
      rw [packet.len_val, dad_probe_opt_len o group mac]
      rfl
    obtain ⟨len, sum, sumVal⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := packetLen) (by have := packet.len_le; scalar_tac))
    have length : len.val = if o.nonce = 0#u64 then 78 else 86 := by
      rw [sumVal, h14, packetSize]
      split <;> rfl
    have positive : 0 < len.val := by rw [length]; split <;> decide
    refine ⟨len, dad, ns, src, rs,
      { dad_run := hdad
        ns_run := hns
        assigned := hsrc
        rs_run := hrs
        len_run := ?_
        len_le := ?_
        len_dad := fun _ o' ho' => by rw [ho_some, Option.some.injEq] at ho'; rwa [← ho']
        len_ns := fun h => by omega
        len_rs := fun h => by omega
        len_idle := fun h => by omega
        len_zero_iff := by omega }⟩
    · unfold discovery.Link.nd_ready_len
      rw [hdad, Std.bind_ok]
      simp only [h1, ↓reduceIte, link_places, Std.bind_ok, ho_idx, probe, packet.run, sum]
    · rw [length]; split <;> decide
  · have h1v : dad.val = s.nd.own_len.val := by
      have : ¬ dad.val < s.nd.own_len.val := fun h => h1 (by scalar_tac)
      omega
    by_cases h2 : ns < s.nd.cache.to_slice.len
    · have h2v : ns.val < s.nd.cache.val.length := by scalar_tac
      obtain ⟨i54, hi54, hi54v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
      obtain ⟨i78, hi78, hi78v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := i54) (y := 24#usize) (by scalar_tac))
      obtain ⟨i86, hi86, hi86v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := i78) (y := 8#usize) (by scalar_tac))
      have h86 : i86.val = 86 := by simp at hi78v hi86v; omega
      refine ⟨i86, dad, ns, src, rs, { dad_run := hdad,
                                       ns_run := hns,
                                       assigned := hsrc,
                                       rs_run := hrs,
                                       len_run := ?_,
                                       len_le := by omega,
                                       len_dad := fun h => by omega,
                                       len_ns := fun _ _ => h86,
                                       len_rs := fun _ h => by omega,
                                       len_idle := fun _ h => by omega,
                                       len_zero_iff := by omega }⟩
      unfold discovery.Link.nd_ready_len
      rw [hdad, Std.bind_ok]
      simp only [h1, ↓reduceIte]
      rw [hns, Std.bind_ok, LinkLayerNdCore.cache_len_eq, Std.bind_ok]
      simp only [h2, ↓reduceIte, hi54, Std.bind_ok, hi78, hi86]
    · have h2v : ns.val = s.nd.cache.val.length := by
        have : ¬ ns.val < s.nd.cache.val.length := fun h => h2 (by scalar_tac)
        omega
      cases hrs_val : rs
      · refine ⟨0#usize, dad, ns, src, false, { dad_run := hdad,
                                                ns_run := hns,
                                                assigned := hsrc,
                                                rs_run := by simpa [hrs_val] using hrs,
                                                len_run := ?_,
                                                len_le := (by simp),
                                                len_dad := (fun h => by omega),
                                                len_ns := (fun _ h => by omega),
                                                len_rs := (fun _ _ h => by cases h),
                                                len_idle := (fun _ _ _ => rfl),
                                                len_zero_iff := (by simp [h1v, h2v]) }⟩
        unfold discovery.Link.nd_ready_len
        rw [hdad, Std.bind_ok]
        simp only [h1, ↓reduceIte]
        rw [hns, Std.bind_ok, LinkLayerNdCore.cache_len_eq, Std.bind_ok]
        simp only [h2, ↓reduceIte]
        rw [hrs, Std.bind_ok, hrs_val]; rfl
      · let opt : Usize := if src = 0#u128 then 0#usize else 8#usize
        have hopt_ok : (if src = 0#u128 then ok 0#usize else ok 8#usize) = ok opt := by
          dsimp only [opt]; split <;> rfl
        have hoptv : opt.val = if src = 0#u128 then 0 else 8 := by
          dsimp only [opt]; split <;> rfl
        obtain ⟨i54, hi54, hi54v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := HEADER) (y := ndwire.IPV6_HEADER) (by scalar_tac))
        obtain ⟨i62, hi62, hi62v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := i54) (y := 8#usize) (by scalar_tac))
        obtain ⟨ilen, hilen, hilenv⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := i62) (y := opt) (by
            have : opt.val ≤ 8 := by rw [hoptv]; split <;> omega
            scalar_tac))
        have hlv : ilen.val = if src = 0#u128 then 62 else 70 := by
          simp at hi62v; rw [hilenv, hoptv]; split <;> omega
        refine ⟨ilen, dad, ns, src, true, { dad_run := hdad,
                                            ns_run := hns,
                                            assigned := hsrc,
                                            rs_run := by simpa [hrs_val] using hrs,
                                            len_run := ?_,
                                            len_le := (by rw [hlv]; split <;> omega),
                                            len_dad := (fun h => by omega),
                                            len_ns := (fun _ h => by omega),
                                            len_rs := (fun _ _ _ => hlv),
                                            len_idle := (fun _ _ h => by cases h),
                                            len_zero_iff := (by rw [hlv]; split <;> simp) }⟩
        unfold discovery.Link.nd_ready_len
        rw [hdad, Std.bind_ok]
        simp only [h1, ↓reduceIte]
        rw [hns, Std.bind_ok, LinkLayerNdCore.cache_len_eq, Std.bind_ok]
        simp only [h2, ↓reduceIte]
        rw [hrs, Std.bind_ok, hrs_val]
        simp only [↓reduceIte, hsrc, Std.bind_ok, hopt_ok, hi54, hi62, hilen]

end LinkLayerNdWire
