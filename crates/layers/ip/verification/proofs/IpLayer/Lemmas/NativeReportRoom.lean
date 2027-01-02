import IpLayer.Effect.Host.Room
import IpLayer.Lemmas.FrontFitting
import IpLayer.Top.Join.HostParts

/-! # Native room check before a reply or an ICMP error -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerTop Machines

set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

private theorem settle_room_frame (run : Host.settle_owed mem host now = ok after) :
    after = { host with icmp := after.icmp, now := after.now } ∧
    host.now.val ≤ after.now.val ∧ after.now.val ≤ max (callNow now).val host.now.val := by
  have picked : (if host.has_pmtu6 then ok (host.path_mtu_entries, host.path_mtu_entries.2)
      else ok (host.path_mtu_entries, 0#usize)) =
      ok (host.path_mtu_entries, if host.has_pmtu6 then host.path_mtu_entries.2 else 0#usize) := by
    split <;> rfl
  unfold Host.settle_owed at run
  replace run := (congrArg (Std.bind · _) picked).symm.trans run
  rw [bind_ok] at run
  rcases sizes : host.payload_max with ⟨_, _⟩
  rcases times : host.config.path_mtu_expiry_ms with ⟨_, _⟩
  simp only [Std.uncurry_apply_pair, sizes, times, lift, bind_ok] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, ring⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  rw [← sizes] at run ⊢
  split at run
  · obtain ⟨⟨_, _⟩, tick, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨_, _, post⟩ := host_tick_val mem { host with icmp := ring } now
    cases Library.ok_inj (post.run.symm.trans tick)
    cases Library.ok_inj run
    obtain rfl := post.host_eq
    have value := post.eff_val
    dsimp only at value ⊢
    rw [← callNow_val] at value
    refine ⟨rfl, ?_, ?_⟩ <;> rw [value] <;> omega
  · cases Library.ok_inj run
    exact ⟨rfl, le_rfl, Nat.le_max_right _ _⟩

/-- Making a place changes only the ring and may advance the clock. Dropping
fragments of the head can advance it while the message count stays equal. -/
private theorem place_for_answer_frame {room : Bool}
    (run : Host.place_for_answer mem host now = ok (room, after)) :
    after = { host with icmp := after.icmp, now := after.now } ∧
    host.now.val ≤ after.now.val ∧ after.now.val ≤ max (callNow now).val host.now.val := by
  rw [IpEffect.place_for_answer_eq] at run
  simp only [IpLayerTop.ite_bind] at run
  split at run
  · obtain ⟨settled, settles, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact settle_room_frame settles
  · rw [bind_ok] at run
    cases (Library.ok_pair_inj run).2
    exact ⟨rfl, le_rfl, Nat.le_max_right _ _⟩

/-- And so does an answer that asks for room. -/
theorem room_for_answer_frame {len : Usize} {room : Bool}
    (run : Host.room_for_answer mem host now len = ok (room, after)) :
    after = { host with icmp := after.icmp, now := after.now } ∧
    host.now.val ≤ after.now.val ∧ after.now.val ≤ max (callNow now).val host.now.val := by
  rw [IpEffect.room_for_answer_eq] at run
  obtain ⟨⟨place, placed⟩, places, run⟩ := Library.bind_ok_inv run
  obtain ⟨frame, clock⟩ := place_for_answer_frame places
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · obtain ⟨⟨_, ring⟩, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact ⟨congrArg (fun placed => { placed with icmp := ring }) frame, clock⟩
  · cases (Library.ok_pair_inj run).2
    exact ⟨frame, clock⟩

theorem room_for_answer_readback (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Host.room_for_answer mem host now = fun len =>
      Std.bind (Host.room_for_answer mem host now len) (fun (room, after) =>
        ok (room, { host with icmp := after.icmp, now := after.now })) := by
  funext len
  cases ran : Host.room_for_answer mem host now len with
  | ret pair =>
    obtain ⟨room, after⟩ := pair
    rw [bind_ok]
    exact congrArg (fun r => ok (room, r)) (room_for_answer_frame ran).1
  | vis eff next =>
    rw [Std.bind_vis]
    congr
    funext impossible
    cases eff
    cases impossible
  | div => exact (Std.bind_div _).symm

theorem room_for_answer_readback_at_clock
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (clock : (callNow now).val ≤ host.now.val) :
    Host.room_for_answer mem host now = fun len =>
      Std.bind (Host.room_for_answer mem host now len) (fun (room, after) =>
        ok (room, { host with icmp := after.icmp })) := by
  funext len
  cases ran : Host.room_for_answer mem host now len with
  | ret pair =>
    obtain ⟨room, after⟩ := pair
    obtain ⟨frame, earlier, later⟩ := room_for_answer_frame ran
    have same : after.now = host.now := UScalar.eq_of_val_eq (by omega)
    rw [bind_ok]
    have fixed : after = { host with icmp := after.icmp } := by simpa only [same] using frame
    exact congrArg (fun r => ok (room, r)) fixed
  | vis eff next =>
    rw [Std.bind_vis]
    congr
    funext impossible
    cases eff
    cases impossible
  | div => exact (Std.bind_div _).symm

theorem owed_frame_after_clock
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {x : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (frame : x = Std.bind x (fun r => ok (withOwedSameLimit4 a r)))
    (same : ∀ r, withOwedSameLimit4 a r = withOwedSameLimit4 { b with now := a.now } r) :
    x = Std.bind x (fun r => ok (withOwedSameLimit4 { b with now := r.now } r)) := by
  conv_rhs => rw [frame]
  rw [Std.bind_assoc]
  refine frame.trans (bind_congr_fun fun r => ?_)
  rw [bind_ok]
  exact congrArg ok (same r)

end IpLayerMoves
