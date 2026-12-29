import LinkLayer.Effect.ReadyAt
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.Constants
import Library

/-! # `Link::next_arp`: when the next ARP request is due -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

theorem ready_at_spec (s : lm.State) (at' : Usize) (hlt : at'.val < s.neighbours.val.length) :
    ∃ r, fictionet_layer_link.Link.ready_at lm.mem s at' = ok r ∧
      ∀ n, s.neighbours.val[at'.val]? = some n →
        r.val = whenReady n.asked 1000 := by
  have hat8 : at'.val < s.neighbours.val.length := hlt
  obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, nb_slice_val]; exact hlt))
  have hget : s.neighbours.val[at'.val]? = some n := by
    rw [List.getElem?_eq_getElem hat8]; simp only [nb_slice_val] at hnv; rw [hnv]
  refine ⟨readyTime n,
    (ready_at_effect lm.mem s at' _).mpr (.ready (mem_nb_ref s.neighbours) hn), fun n' hn' => ?_⟩
  rw [hget] at hn'
  cases hn'
  exact readyTime_val n

/-- What `next_arp_loop_spec` gives about `res`. -/
structure NextArpLoopSpecPost (s : lm.State) (due : U64) (at' : Usize) (res : Aeneas.Std.U64) : Prop where
  run : fictionet_layer_link.Link.next_arp_loop lm.mem s.medium s.receive_limit s.device_mtu s.address s.addresses s.addresses_len s.ipv4_broadcasts
      s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms s.unreachable_ms s.nd s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
      s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral s.neighbours.to_slice.len due at' = ok res
  le : res.val ≤ due.val
  before : (∀ j, at'.val ≤ j → j < s.neighbours.val.length → ∀ n, s.neighbours.val[j]? = some n →
      isPending n.kept → n.want = .Yes →
      res.val ≤ activeAt (arpRetryAt n))
  found : (res.val = due.val ∨
      ∃ j, at'.val ≤ j ∧ j < s.neighbours.val.length ∧ ∃ n, s.neighbours.val[j]? = some n ∧
        isPending n.kept ∧ n.want = .Yes ∧
        res.val = activeAt (arpRetryAt n))

theorem next_arp_loop_spec (s : lm.State) :
    ∀ (k : Nat) (due : U64) (at' : Usize), s.neighbours.val.length - at'.val = k → at'.val ≤ s.neighbours.val.length →
      ∃ res, NextArpLoopSpecPost s due at' res := by
  intro k
  induction k with
  | zero =>
    intro due at' hk hle
    have hnot : ¬ (at' < s.neighbours.to_slice.len) := by scalar_tac
    refine ⟨due, { run := ?_, le := le_refl _, before := fun j h1 h2 => by omega, found := Or.inl rfl }⟩
    rw [fictionet_layer_link.Link.next_arp_loop.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro due at' hk hle
    have hlt : at' < s.neighbours.to_slice.len := by scalar_tac
    have hat8 : at'.val < s.neighbours.val.length := by omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice at' (by simp [Slice.length, nb_slice_val]; omega))
    have hget : s.neighbours.val[at'.val]? = some n := by
      rw [List.getElem?_eq_getElem hat8]; simp only [nb_slice_val] at hnv; rw [hnv]
    cases hk' : isPending n.kept <;> cases hw' : n.want
    case true.Yes =>
      have hs_eta : (Link.mk s.medium s.receive_limit s.device_mtu s.address s.addresses s.addresses_len s.ipv4_broadcasts
          s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint
          s.keep_ms s.unreachable_ms s.nd s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
          s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral s.prior_deferral : lm.State) = s := rfl
      obtain ⟨rdy, hrdy, hrdy'⟩ : ∃ rdy,
          (do let ready ← fictionet_layer_link.Link.ready_at lm.mem s at'
              if (n.sent = ARP_ATTEMPTS) && (n.failed.until > ready) then ok n.failed.until else ok ready) = ok rdy ∧
          rdy.val = arpRetryAt n := by
        obtain ⟨ready, run, value⟩ := ready_at_spec s at' (by omega)
        have value := value n hget
        have spent : n.sent = ARP_ATTEMPTS ↔ n.sent.val = 3 := by
          have three : ARP_ATTEMPTS.val = 3 := by simp [LinkEffect.arp_attempts_eq]
          exact ⟨fun eq => by rw [eq, three], fun eq => UScalar.eq_of_val_eq (eq.trans three.symm)⟩
        have later : n.failed.until > ready ↔ whenReady n.asked 1000 < n.failed.until.val := by
          rw [← value]; exact Iff.rfl
        rw [run, Std.bind_ok]
        unfold arpRetryAt
        by_cases all : n.sent.val = 3
        · by_cases held : whenReady n.asked 1000 < n.failed.until.val
          · refine ⟨n.failed.until, by simp [spent.mpr all, later.mpr held], ?_⟩
            rw [ite_eq_left all]; omega
          · refine ⟨ready, ite_eq_right (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using fun h => held (later.mp h.2)), ?_⟩
            rw [ite_eq_left all]; omega
        · exact ⟨ready, ite_eq_right (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using fun h => all (spent.mp h.1)),
            by rw [ite_eq_right all]; exact value⟩
      have hmax := u64_max_val
      have hnat := u64_max_nat
      obtain ⟨rdy1, hrdy1, hrdy1v⟩ : ∃ rdy1 : U64,
          (if rdy = core.num.U64.MAX then core.num.U64.MAX - 1#u64 else ok rdy) = ok rdy1 ∧
          rdy1.val = activeAt rdy.val := by
        by_cases hm : rdy = core.num.U64.MAX
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
            (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by scalar_tac))
          exact ⟨r, hr, by unfold activeAt; rw [hm, hmax]; scalar_tac⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
          have hne : rdy.val ≠ U64.max := fun e => hm (UScalar.eq_of_val_eq (by rw [e, hmax]))
          have hlt' : rdy.val < U64.max := by have := rdy.hBounds; simp [UScalarTy.numBits] at *; omega
          exact ⟨rdy, rfl, by unfold activeAt; omega⟩
      let due1 := if rdy1 < due then rdy1 else due
      have hdue1_eq : (if rdy1 < due then ok rdy1 else ok due) = ok due1 := by
        by_cases h : rdy1 < due <;> simp [due1, h]
      have hdue1_val : due1.val = min rdy1.val due.val := by
        by_cases h : rdy1 < due
        · simp [due1, h]; scalar_tac
        · simp [due1, h]
          have : ¬ (rdy1.val < due.val) := fun hc => h (by scalar_tac)
          omega
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      obtain ⟨res, post⟩ := ih due1 at1 (by scalar_tac) (by scalar_tac)
      have hle1 := post.le
      have hall1 := post.before
      have hex1 := post.found
      refine ⟨res, { run := ?_, le := by omega, before := fun j hj1 hj2 n' hn' hku hwy => ?_,
                     found := ?_ }⟩
      · rw [fictionet_layer_link.Link.next_arp_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        simp only [link_places, Std.bind_ok]
        rw [hn, Std.bind_ok]
        simp only [pending_eq, hk', hw', Std.bind_ok, Bool.and_self, ↓reduceIte]
        rw [hs_eta]
        obtain ⟨ready, readyRun, picked⟩ := Library.bind_ok_inv hrdy
        rw [readyRun, Std.bind_ok, picked, Std.bind_ok, hrdy1, Std.bind_ok, hdue1_eq, Std.bind_ok, hat1, Std.bind_ok]
        exact post.run
      · by_cases hj : j = at'.val
        · subst hj; rw [hget] at hn'; cases hn'; rw [← hrdy', ← hrdy1v]; omega
        · exact hall1 j (by scalar_tac) hj2 n' hn' hku hwy
      · rcases hex1 with heq | ⟨j, hj1, hj2, n', hn', hku, hwy, heq⟩
        · by_cases h : rdy1 < due
          · right; refine ⟨at'.val, le_refl _, by omega, n, hget, hk', hw', ?_⟩
            have : due1 = rdy1 := by simp [due1, h]
            rw [heq, this, hrdy1v, hrdy']
          · left
            have : due1 = due := by simp [due1, h]
            rw [heq, this]
        · exact Or.inr ⟨j, by omega, hj2, n', hn', hku, hwy, heq⟩
    all_goals (
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      obtain ⟨res, post⟩ := ih due at1 (by scalar_tac) (by scalar_tac)
      have hall1 := post.before
      have hex1 := post.found
      refine ⟨res, { run := ?_, le := post.le, before := fun j hj1 hj2 n' hn' hku hwy => ?_,
                     found := ?_ }⟩
      · rw [fictionet_layer_link.Link.next_arp_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        simp only [link_places, Std.bind_ok]
        rw [hn, Std.bind_ok]
        simp only [pending_eq, hk', hw', Std.bind_ok, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [hat1, Std.bind_ok]
        exact post.run
      · by_cases hj : j = at'.val
        · subst hj; rw [hget] at hn'; cases hn'; simp_all
        · exact hall1 j (by scalar_tac) hj2 n' hn' hku hwy
      · rcases hex1 with heq | ⟨j, hj1, hj2, n', hn', hku, hwy, heq⟩
        · exact Or.inl heq
        · exact Or.inr ⟨j, by omega, hj2, n', hn', hku, hwy, heq⟩)

/-- What `next_arp` answers while the link has an IPv4 address: a time no
later than any wanted unresolved place's next request, and either
`u64::MAX` or one such place's time. -/
structure NextArpAddressed (s : lm.State) (res : U64) : Prop where
  below : ∀ n ∈ s.neighbours.val, isPending n.kept → n.want = .Yes →
    res.val ≤ activeAt (arpRetryAt n)
  reached : res.val = U64.max ∨
    ∃ n ∈ s.neighbours.val, isPending n.kept ∧ n.want = .Yes ∧
      res.val = activeAt (arpRetryAt n)

theorem next_arp_spec (s : lm.State) :
    ∃ res, fictionet_layer_link.Link.next_arp lm.mem s = ok res ∧
      (s.addresses_len.val = 0 → res.val = U64.max) ∧
      (s.addresses_len.val > 0 → NextArpAddressed s res) := by
  unfold fictionet_layer_link.Link.next_arp
  by_cases h0 : s.addresses_len = 0#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
    exact ⟨core.num.U64.MAX, rfl, fun _ => u64_max_val, fun h => by rw [h0] at h; simp at h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0), neighbours_len_eq, Std.bind_ok]
    obtain ⟨res, next_arp_loop_post⟩ := next_arp_loop_spec s s.neighbours.val.length core.num.U64.MAX 0#usize (by simp) (by simp)
    have hres := next_arp_loop_post.run
    have hall := next_arp_loop_post.before
    have hex := next_arp_loop_post.found
    refine ⟨res, hres, fun hz => absurd (UScalar.eq_of_val_eq hz) h0, fun _ => ⟨fun n hn hku hwy => ?_, ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have hj8 : j < s.neighbours.val.length := hj
      exact hall j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj) hku hwy
    · rcases hex with heq | ⟨j, -, hj8, n, hn, hku, hwy, heq⟩
      · exact Or.inl (heq.trans u64_max_val)
      · exact Or.inr ⟨n, List.mem_of_getElem? hn, hku, hwy, heq⟩

/-- `next_arp` reads the ARP table and the number of addresses alone. -/
theorem next_arp_same {s t : lm.State} (rows : t.neighbours = s.neighbours)
    (count : t.addresses_len = s.addresses_len) :
    fictionet_layer_link.Link.next_arp lm.mem t = fictionet_layer_link.Link.next_arp lm.mem s := by
  obtain ⟨r1, run1, none1, some1⟩ := next_arp_spec t
  obtain ⟨r2, run2, none2, some2⟩ := next_arp_spec s
  rw [run1, run2]
  congr 1
  apply UScalar.eq_of_val_eq
  rcases Nat.eq_zero_or_pos s.addresses_len.val with zero | pos
  · rw [none1 (by rw [count]; exact zero), none2 zero]
  · have p1 := some1 (by rw [count]; exact pos)
    have p2 := some2 pos
    have max1 : r1.val ≤ U64.max := by scalar_tac
    have max2 : r2.val ≤ U64.max := by scalar_tac
    apply Nat.le_antisymm
    · rcases p2.reached with last | ⟨n, member, waits, wanted, at'⟩
      · rw [last]; exact max1
      · rw [at']; exact p1.below n (by rw [rows]; exact member) waits wanted
    · rcases p1.reached with last | ⟨n, member, waits, wanted, at'⟩
      · rw [last]; exact max2
      · rw [at']; exact p2.below n (by rw [← rows]; exact member) waits wanted

end LinkLayerArp
