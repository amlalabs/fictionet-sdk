import LinkLayer.Effect.ReceiveLimit.Receive
import LinkLayer.Effect.ArpFrame
import LinkLayer.Effect.ReceiveLimit.Learn
import LinkLayer.Effect.Arp

/-! ARP work after the native receive-limit check. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkReceiveLimit

variable (limit : Usize)

private theorem unbounded_owe {link out : ArrayLink} {item : Owed} {placed : Bool}
    (run : Link.owe Mem link item = ok (placed, out)) :
    Link.owe Mem (withLimit limit link) item = ok (placed, withLimit limit out) ∧
      out.receive_limit = link.receive_limit := by
  unfold Link.owe at run ⊢
  have queue : (withLimit limit link).owed = link.owed := rfl
  have start : (withLimit limit link).owed_start = link.owed_start := rfl
  have len : (withLimit limit link).owed_len = link.owed_len := rfl
  rw [queue, start, len]
  obtain ⟨⟨_, _⟩, read, run⟩ := Library.bind_ok_inv run
  rw [read, Std.bind_ok]
  simp only [Std.uncurry_apply_pair] at run ⊢
  split at run <;> rename_i room <;> simp only [room, ↓reduceIte]
  · iterate 4
      obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
      rw [read, Std.bind_ok]
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, rfl⟩

theorem unbounded_receive_learn_neighbour
    {link out : ArrayLink} {peer : U32} {mac : Std.Array U8 6#usize}
    {now : U64} {insert : Insert} {announced : Announced} {merged : Bool}
    (run : Link.learn Mem link peer mac now insert announced = ok (merged, out)) :
    Link.learn Mem (withLimit limit link) peer mac now insert announced =
      ok (merged, withLimit limit out) ∧ out.receive_limit = link.receive_limit := by
  exact ⟨by rw [learn_withLimit, run, bind_tc_ok]; rfl,
    congrArg (·.receive_limit) ((learn_effect Mem link peer mac now insert announced merged out).mp run).frame⟩

theorem unbounded_receive_arp {link out : ArrayLink} {bytes : Slice U8} {now : U64}
    (run : Link.arp Mem link now bytes = ok out) :
    Link.arp Mem (withLimit limit link) now bytes = ok (withLimit limit out) ∧
      out.receive_limit = link.receive_limit := by
  have native := (arp_effect Mem link now bytes out).mp run
  have project := (arp_effect Mem (withLimit limit link) now bytes (withLimit limit out)).mpr
  cases native with
  | undecoded decode => exact ⟨project (.undecoded decode), rfl⟩
  | refused decode hardware protocol refused =>
    exact ⟨project (.refused decode hardware protocol refused), rfl⟩
  | unaddressed decode hardware protocol accepted empty =>
    exact ⟨project (.unaddressed decode hardware protocol accepted empty), rfl⟩
  | badSender header bad => exact ⟨project (.badSender { header with } bad), rfl⟩
  | groupSender header good source target group =>
    exact ⟨project (.groupSender { header with } good source target group), rfl⟩
  | groupTarget header good source target unicast group =>
    exact ⟨project (.groupTarget { header with } good source target unicast group), rfl⟩
  | elsewhere header good source target sg tg learned ours =>
    obtain ⟨step, same⟩ := unbounded_receive_learn_neighbour limit learned
    exact ⟨project (.elsewhere { header with } good source target sg tg step ours), same⟩
  | @toUs decoded hardware protocol senderMac sender target merged first second final
      header good src dst sg tg learned ours add answer =>
    obtain ⟨step, one⟩ := unbounded_receive_learn_neighbour limit learned
    have added : ArpAdd Mem (withLimit limit first) now sender senderMac
        (arpAnnounced sender target) merged (withLimit limit second) ∧
        second.receive_limit = first.receive_limit := by
      cases add with
      | merged => exact ⟨.merged, rfl⟩
      | added learn =>
        obtain ⟨more, same⟩ := unbounded_receive_learn_neighbour limit learn
        exact ⟨.added more, same⟩
    cases answer with
    | request opcode owe =>
      obtain ⟨owed, three⟩ := unbounded_owe limit owe
      exact ⟨project (.toUs { header with } good src dst sg tg step ours added.1 (.request opcode owed)),
        three.trans (added.2.trans one)⟩
    | other opcode noRequest =>
      exact ⟨project (.toUs { header with } good src dst sg tg step ours added.1 (.other opcode noRequest)),
        added.2.trans one⟩

/-- Projection commutes with a clocked Link transform and retains the actual
receive limit in its return. -/
def ReceivePolicyClockOp (op : ArrayLink → U64 → Result ArrayLink) : Prop :=
  ∀ {before after : ArrayLink} {now : U64}, op before now = ok after →
    op (withLimit limit before) now = ok (withLimit limit after) ∧
      after.receive_limit = before.receive_limit

/-- ARP admission projects through the actual timers and pruning when the
ring is full, and through the native ARP receive otherwise. -/
theorem unbounded_receive_arp_frame
    (timers : ReceivePolicyClockOp limit (discovery.Link.timers Mem))
    (prune : ReceivePolicyClockOp limit (discovery.Link.prune_owed Mem))
    {link out : ArrayLink} {bytes : Slice U8} (run : Link.arp_frame Mem link bytes = ok out) :
    Link.arp_frame Mem (withLimit limit link) bytes = ok (withLimit limit out) ∧
      out.receive_limit = link.receive_limit := by
  have asks (before : ArrayLink) :
      Link.asked_by Mem (withLimit limit before) bytes = Link.asked_by Mem before bytes := rfl
  rw [arp_frame_eq] at run ⊢
  obtain ⟨settled, settle, finished⟩ := Library.bind_ok_inv run
  have next : arpSettle (withLimit limit link) = ok (withLimit limit settled) ∧
      settled.receive_limit = link.receive_limit := by
    unfold arpSettle at settle ⊢
    change (if link.owed_len = 8#usize then do
        let timed ← if link.now ≥ link.due then
          discovery.Link.timers Mem (withLimit limit link) link.now
        else ok (withLimit limit link)
        discovery.Link.prune_owed Mem timed link.now
      else ok (withLimit limit link)) = _ ∧ _
    split at settle <;> rename_i full <;> simp only [full, ↓reduceIte]
    · obtain ⟨timed, tick, pruned⟩ := Library.bind_ok_inv settle
      have ready :
          (if link.now ≥ link.due then discovery.Link.timers Mem (withLimit limit link) link.now
            else ok (withLimit limit link)) = ok (withLimit limit timed) ∧
          timed.receive_limit = link.receive_limit := by
        split at tick <;> rename_i due <;> simp only [due, ↓reduceIte]
        · exact timers tick
        · obtain rfl := (Library.ok_inj tick).symm
          exact ⟨rfl, rfl⟩
      rw [ready.1, Std.bind_ok]
      obtain ⟨step, same⟩ := prune pruned
      exact ⟨step, same.trans ready.2⟩
    · obtain rfl := (Library.ok_inj settle).symm
      exact ⟨rfl, rfl⟩
  have reads (finished : Link.arp Mem settled link.now bytes = ok out) :
      Link.arp Mem (withLimit limit settled) link.now bytes = ok (withLimit limit out) ∧
        out.receive_limit = link.receive_limit := by
    obtain ⟨step, same⟩ := unbounded_receive_arp limit finished
    exact ⟨step, same.trans next.2⟩
  rw [next.1, Std.bind_ok, asks]
  change (if settled.owed_len = 8#usize then _ else _) = _ ∧ _
  split at finished <;> rename_i full <;> simp only [full, ↓reduceIte]
  · obtain ⟨asked, asked_run, finished⟩ := Library.bind_ok_inv finished
    rw [asked_run, Std.bind_ok]
    cases asked with
    | true =>
      obtain rfl := (Library.ok_inj finished).symm
      exact ⟨rfl, next.2⟩
    | false => exact reads finished
  · exact reads finished

end LinkReceiveLimit
