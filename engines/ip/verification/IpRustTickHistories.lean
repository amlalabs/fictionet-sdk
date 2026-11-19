import IpRustTick

open Aeneas Aeneas.Std Result
open fictionet_engine_ip

namespace IpRust

variable {B : Type} (bytes : B → List U8)

/-- The spec machine with its two histories expired at `now`, as
`Machine.tick` expires them, and every other field as it was. -/
def keptHistories (m : IpSpec.Machine) (now : Nat) : IpSpec.Machine :=
  { m with recent := m.recent.filter (fun e => decide (now < e.2))
           sent := m.sent.filter (fun p => decide (now < p.expires)) }

private theorem storageList_live_expired {α : Type} (size : α → Nat)
    (expires : α → Nat) (xs : List α) (now : Nat) :
    IpSpec.storageList size (xs.filter (fun x => decide (now < expires x))) +
      IpSpec.storageList size (xs.filter (fun x => decide (expires x ≤ now))) =
        IpSpec.storageList size xs := by
  simpa only [IpSpec.storageList, ← decide_not, Nat.not_lt] using
    Admission.charge_filter_add_filter_not (fun x => 1 + size x)
      (fun x => decide (now < expires x)) xs

/-- `tick`'s first two calls: the recent Identifications and the sent
packets whose lifetime is over at `now` are released, and the engine is then
related to the spec machine with the histories expired; the clock, the
configuration and every other field are as they were. -/
theorem expire_histories_rel {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (now : U64) :
    ∃ s1 s2, engine.Ip.expire_recent inst s now = ok s1 ∧
      engine.Ip.expire_sent inst s1 now = ok s2 ∧
      (∃ f g v, s2 = { s with recent := f, sent := g, storage := v }) ∧
      HandlesStep s s2 ∧
      Rel bytes s2 (keptHistories m now.val) ∧
      (keptHistories m now.val).tick (conf s.config Q S F H) now.val =
        m.tick (conf s.config Q S F H) now.val ∧
      (keptHistories m now.val).expire (conf s.config Q S F H) now.val =
        m.expire (conf s.config Q S F H) now.val := by
  obtain ⟨rs, rh, rm, ro, rt⟩ := rel.recent
  obtain ⟨ss, sh, sm, so, si, st⟩ := rel.sent
  have recentSplit := storageList_live_expired (fun e : IpSpec.Key × Nat => e.1.storage)
    Prod.snd m.recent now.val
  have sentSplit := storageList_live_expired (fun p : IpSpec.SentPacket => p.bytes.length)
    IpSpec.SentPacket.expires m.sent now.val
  have recentDue : IpSpec.storageList (fun e => e.1.storage)
      (m.recent.filter (fun e => decide (e.2 ≤ now.val))) =
      recentCharges (conf s.config Q S F H).mdl
        (rs.filter (fun e => decide (e.at.val + (conf s.config Q S F H).mdl ≤ now.val))) := by
    rw [rm, List.filter_map]
    rfl
  have sentDue : IpSpec.storageList (fun p => p.bytes.length)
      (m.sent.filter (fun p => decide (p.expires ≤ now.val))) =
      sentCharges bytes (2 * (conf s.config Q S F H).mdl)
        (ss.filter (fun p => decide (p.at.val + 2 * (conf s.config Q S F H).mdl ≤ now.val))) := by
    rw [sm, List.filter_map]
    rfl
  rw [recentDue] at recentSplit
  rw [sentDue] at sentSplit
  have storageSplit : (keptHistories m now.val).storage +
      recentCharges (conf s.config Q S F H).mdl
        (rs.filter (fun e => decide (e.at.val + (conf s.config Q S F H).mdl ≤ now.val))) +
      sentCharges bytes (2 * (conf s.config Q S F H).mdl)
        (ss.filter (fun p => decide (p.at.val + 2 * (conf s.config Q S F H).mdl ≤ now.val))) =
      s.storage.val := by
    rw [← rel.storage]
    simp only [keptHistories, IpSpec.Machine.storage]
    omega
  obtain ⟨f, v, recentCall, recentHeld, recentStorage⟩ :=
    expire_recent_loop_spec inst now rs s rh ro (by omega)
  obtain ⟨g, w, sentCall, sentHeld, sentStorage⟩ :=
    expire_sent_loop_spec bytes inst now ss { s with recent := f, storage := v }
      sh so si (by simp only at recentStorage ⊢; omega)
  refine ⟨{ s with recent := f, storage := v },
    { s with recent := f, sent := g, storage := w },
    recentCall, sentCall, ⟨f, g, w, rfl⟩,
    HandlesStep.of_same rfl rfl rfl rfl, ?_, ?_, ?_⟩
  · refine { rel with recent := ?_, sent := ?_, storage := ?_, fits := ?_ }
    · refine ⟨_, recentHeld, ?_, ro.filter _, ?_⟩
      · simp only [keptHistories, rm, List.filter_map]
        rfl
      · intro e he
        exact rt e (List.mem_filter.mp he).1
    · refine ⟨_, sentHeld, ?_, so.filter _, ?_, ?_⟩
      · simp only [keptHistories, sm, List.filter_map]
        rfl
      · intro p hp
        exact si p (List.mem_filter.mp hp).1
      · intro p hp
        exact st p (List.mem_filter.mp hp).1
    · change (keptHistories m now.val).storage = w.val
      dsimp only at sentStorage
      omega
    · have fits := rel.fits
      have storageLe : (keptHistories m now.val).storage ≤ m.storage := by
        rw [rel.storage]
        omega
      have recentLength := List.length_filter_le (fun e : IpSpec.Key × Nat =>
        decide (now.val < e.2)) m.recent
      unfold IpSpec.Machine.Fits at fits ⊢
      dsimp only [keptHistories] at storageLe ⊢
      omega
  · simp only [IpSpec.Machine.tick_eq, keptHistories, List.filter_filter, Bool.and_self]
    rfl
  · simp only [IpSpec.Machine.expire_eq, keptHistories, List.filter_filter, Bool.and_self]

end IpRust

#print axioms IpRust.expire_histories_rel
