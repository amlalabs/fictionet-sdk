import StackProofs.Top.Glue.PollNetTraceReceiveLimit
import LinkLayer.Effect.ArpFrame
import LinkLayer.Effect.Arp

/-! ARP work after the native receive-limit check. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace StackGlue.Poll

private theorem unbounded_remember {link out : ArrayLink} {slot : Usize}
    (run : Link.remember_neighbour Mem link slot = ok out) :
    Link.remember_neighbour Mem (unboundedReceive link) slot = ok (unboundedReceive out) ∧
      out.receive_limit = link.receive_limit := by
  unfold Link.remember_neighbour at run ⊢
  obtain ⟨_, read, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, sought, run⟩ := Library.bind_ok_inv run
  have same : (unboundedReceive link).neighbours = link.neighbours := rfl
  rw [same, read, Std.bind_ok, sought, Std.bind_ok]
  obtain rfl := (Library.ok_inj run).symm
  exact ⟨rfl, rfl⟩

private theorem unbounded_owe {link out : ArrayLink} {item : Owed} {placed : Bool}
    (run : Link.owe Mem link item = ok (placed, out)) :
    Link.owe Mem (unboundedReceive link) item = ok (placed, unboundedReceive out) ∧
      out.receive_limit = link.receive_limit := by
  unfold Link.owe at run ⊢
  have queue : (unboundedReceive link).owed = link.owed := rfl
  have start : (unboundedReceive link).owed_start = link.owed_start := rfl
  have len : (unboundedReceive link).owed_len = link.owed_len := rfl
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

private theorem unbounded_first_free (link : ArrayLink) (now : U64) (count : Usize) :
    ∀ (left : Nat) (slot : Usize), slot.val ≤ count.val → count.val - slot.val = left →
      Link.first_free_loop Mem (unboundedReceive link) now count slot =
        Link.first_free_loop Mem link now count slot := by
  intro left
  induction left with
  | zero =>
    intro slot within exhausted
    have stop : ¬ slot < count := fun before => by
      have : slot.val < count.val := before
      omega
    rw [Link.first_free_loop.eq_1, Link.first_free_loop.eq_1, ite_eq_right stop, ite_eq_right stop]
  | succ left next =>
    intro slot within remaining
    have more : slot < count := show slot.val < count.val by omega
    rw [Link.first_free_loop.eq_1, Link.first_free_loop.eq_1, ite_eq_left more, ite_eq_left more]
    have free : Link.free Mem (unboundedReceive link) slot now = Link.free Mem link slot now := rfl
    rw [free]
    congr 1
    funext available
    cases available with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨after, increment, _⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := slot) (y := 1#usize) (by have := count.hBounds; scalar_tac))
      rw [increment, Std.bind_ok]
      simpa only [Std.bind_ok] using next after (by scalar_tac) (by scalar_tac)

private theorem unbounded_place_for (link : ArrayLink) (now : U64) (origin : Origin) :
    Link.place_for Mem (unboundedReceive link) now origin = Link.place_for Mem link now origin := by
  have free : Link.free_place Mem (unboundedReceive link) now = Link.free_place Mem link now := by
    unfold Link.free_place Link.first_empty Link.first_free Link.neighbours_len
    dsimp only [unboundedReceive]
    congr 1
    funext empty
    congr 1
    funext count
    split_ifs
    · rfl
    · congr 1
      funext capacity
      exact unbounded_first_free link now capacity capacity.val 0#usize (Nat.zero_le _) (by simp)
  unfold Link.place_for Link.oldest_of
  rw [free]
  rfl

theorem unbounded_receive_learn_neighbour
    {link out : ArrayLink} {peer : U32} {mac : Std.Array U8 6#usize}
    {now : U64} {insert : Insert} {announced : Announced} {merged : Bool}
    (run : Link.learn Mem link peer mac now insert announced = ok (merged, out)) :
    Link.learn Mem (unboundedReceive link) peer mac now insert announced =
      ok (merged, unboundedReceive out) ∧ out.receive_limit = link.receive_limit := by
  have before {slot count : Usize} {value} (seen : LearnBefore Mem link slot count value) :
      LearnBefore Mem (unboundedReceive link) slot count value := by
    cases seen with
    | own inside read value => exact .own inside read value
    | none outside => exact .none outside
  have place {slot count found : Usize} (picked : LearnPlace Mem link now slot count found) :
      LearnPlace Mem (unboundedReceive link) now slot count found := by
    cases picked with
    | own some => exact .own some
    | other lacks picked => exact .other lacks (unbounded_place_for link now .Peer ▸ picked)
  have native := (learn_effect Mem link peer mac now insert announced merged out).mp run
  have project := (learn_effect Mem (unboundedReceive link) peer mac now insert announced merged
    (unboundedReceive out)).mpr
  cases native with
  | group grouped => exact ⟨project (.group grouped), rfl⟩
  | merged grouped len slot held read write unlocked remembered =>
    obtain ⟨step, same⟩ := unbounded_remember remembered
    exact ⟨project (.merged grouped len slot held read write unlocked step), same⟩
  | locked grouped len slot held read write lock =>
    exact ⟨project (.locked grouped len slot held read write lock), rfl⟩
  | refused grouped len slot held refusal => exact ⟨project (.refused grouped len slot held refusal), rfl⟩
  | full grouped len slot held add read noRoom =>
    exact ⟨project (.full grouped len slot held add (before read) (place noRoom)), rfl⟩
  | added grouped len slot held add read picked room more write stored remembered =>
    obtain ⟨step, same⟩ := unbounded_remember remembered
    exact ⟨project (.added grouped len slot held add (before read) (place picked) room more write stored step), same⟩

theorem unbounded_receive_arp {link out : ArrayLink} {bytes : Slice U8} {now : U64}
    (run : Link.arp Mem link now bytes = ok out) :
    Link.arp Mem (unboundedReceive link) now bytes = ok (unboundedReceive out) ∧
      out.receive_limit = link.receive_limit := by
  have native := (arp_effect Mem link now bytes out).mp run
  have project := (arp_effect Mem (unboundedReceive link) now bytes (unboundedReceive out)).mpr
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
    obtain ⟨step, same⟩ := unbounded_receive_learn_neighbour learned
    exact ⟨project (.elsewhere { header with } good source target sg tg step ours), same⟩
  | @toUs decoded hardware protocol senderMac sender target merged first second final
      header good src dst sg tg learned ours add answer =>
    obtain ⟨step, one⟩ := unbounded_receive_learn_neighbour learned
    have added : ArpAdd Mem (unboundedReceive first) now sender senderMac
        (arpAnnounced sender target) merged (unboundedReceive second) ∧
        second.receive_limit = first.receive_limit := by
      cases add with
      | merged => exact ⟨.merged, rfl⟩
      | added learn =>
        obtain ⟨more, same⟩ := unbounded_receive_learn_neighbour learn
        exact ⟨.added more, same⟩
    cases answer with
    | request opcode owe =>
      obtain ⟨owed, three⟩ := unbounded_owe owe
      exact ⟨project (.toUs { header with } good src dst sg tg step ours added.1 (.request opcode owed)),
        three.trans (added.2.trans one)⟩
    | other opcode noRequest =>
      exact ⟨project (.toUs { header with } good src dst sg tg step ours added.1 (.other opcode noRequest)),
        added.2.trans one⟩

/-- Projection commutes with a clocked Link transform and retains the actual
receive limit in its return. -/
def ReceivePolicyClockOp (op : ArrayLink → U64 → Result ArrayLink) : Prop :=
  ∀ {before after : ArrayLink} {now : U64}, op before now = ok after →
    op (unboundedReceive before) now = ok (unboundedReceive after) ∧
      after.receive_limit = before.receive_limit

/-- ARP admission projects through the actual timers and pruning when the
ring is full, and through the native ARP receive otherwise. -/
theorem unbounded_receive_arp_frame
    (timers : ReceivePolicyClockOp (discovery.Link.timers Mem))
    (prune : ReceivePolicyClockOp (discovery.Link.prune_owed Mem))
    {link out : ArrayLink} {bytes : Slice U8} (run : Link.arp_frame Mem link bytes = ok out) :
    Link.arp_frame Mem (unboundedReceive link) bytes = ok (unboundedReceive out) ∧
      out.receive_limit = link.receive_limit := by
  rw [arp_frame_eq] at run ⊢
  have len (before : ArrayLink) : (unboundedReceive before).owed_len = before.owed_len := rfl
  have clock (before : ArrayLink) : (unboundedReceive before).now = before.now := rfl
  have due : (unboundedReceive link).due = link.due := rfl
  simp only [len, clock, due]
  obtain ⟨settled, checked, finished⟩ := Library.bind_ok_inv run
  have next :
      (if link.owed_len = 8#usize then do
        let timed ← if link.now ≥ link.due then
          discovery.Link.timers Mem (unboundedReceive link) link.now
        else ok (unboundedReceive link)
        discovery.Link.prune_owed Mem timed link.now
      else ok (unboundedReceive link)) = ok (unboundedReceive settled) ∧
        settled.receive_limit = link.receive_limit := by
    split at checked <;> rename_i full <;> simp only [full, ↓reduceIte]
    · obtain ⟨timed, tick, pruned⟩ := Library.bind_ok_inv checked
      have ready :
          (if link.now ≥ link.due then discovery.Link.timers Mem (unboundedReceive link) link.now
            else ok (unboundedReceive link)) = ok (unboundedReceive timed) ∧
          timed.receive_limit = link.receive_limit := by
        split at tick <;> rename_i due <;> simp only [due, ↓reduceIte]
        · exact timers tick
        · obtain rfl := (Library.ok_inj tick).symm
          exact ⟨rfl, rfl⟩
      rw [ready.1, Std.bind_ok]
      obtain ⟨step, same⟩ := prune pruned
      exact ⟨step, same.trans ready.2⟩
    · obtain rfl := (Library.ok_inj checked).symm
      exact ⟨rfl, rfl⟩
  rw [next.1, Std.bind_ok, len]
  split at finished <;> rename_i full <;> simp only [full, ↓reduceIte]
  · obtain rfl := (Library.ok_inj finished).symm
    exact ⟨rfl, next.2⟩
  · obtain ⟨step, same⟩ := unbounded_receive_arp finished
    exact ⟨step, same.trans next.2⟩

#print axioms unbounded_receive_learn_neighbour
#print axioms unbounded_receive_arp
#print axioms unbounded_receive_arp_frame

end StackGlue.Poll
