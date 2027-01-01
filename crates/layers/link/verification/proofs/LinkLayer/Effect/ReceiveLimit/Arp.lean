import LinkLayer.Effect.Learn
import LinkLayer.Effect.Merge
import LinkLayer.Effect.ReceiveLimit.Receive
import LinkLayer.Effect.ArpFrame
import LinkLayer.Effect.ReceiveLimit.Merge
import LinkLayer.Effect.Arp

/-! ARP work after the native receive-limit check. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkReceiveLimit

open LinkLayerTop (limited)
unseal limited

variable {lm : _root_.Link.Calls.LinkMemory}

variable (limit : Usize)

private theorem limited_owe {link out : lm.State} {item : Owed} {placed : Bool}
    (run : Link.owe lm.mem link item = ok (placed, out)) :
    Link.owe lm.mem (limited limit link) item = ok (placed, limited limit out) ∧
      out.receive_limit = link.receive_limit := by
  unfold Link.owe at run ⊢
  have queue : (limited limit link).owed = link.owed := rfl
  have start : (limited limit link).owed_start = link.owed_start := rfl
  have len : (limited limit link).owed_len = link.owed_len := rfl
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

private theorem limited_merge
    {link out : lm.State} {peer : U32} {mac : Std.Array U8 6#usize}
    {now : U64} {insert : Insert} {heard : Heard} {merged : Bool}
    (run : Link.merge lm.mem link peer mac now insert heard = ok (merged, out)) :
    Link.merge lm.mem (limited limit link) peer mac now insert heard =
      ok (merged, limited limit out) ∧ out.receive_limit = link.receive_limit := by
  exact ⟨by rw [merge_limited, run, bind_tc_ok]; rfl,
    congrArg (·.receive_limit) ((merge_effect lm.mem link peer mac now insert heard merged out).mp run).frame⟩

theorem limited_learn_neighbour
    {link out : lm.State} {peer : U32} {mac : Std.Array U8 6#usize}
    {now : U64} {insert : Insert} {heard : Heard} {merged : Bool}
    (run : Link.learn lm.mem link peer mac now insert heard = ok (merged, out)) :
    Link.learn lm.mem (limited limit link) peer mac now insert heard =
      ok (merged, limited limit out) ∧ out.receive_limit = link.receive_limit := by
  rw [learn_eq] at run ⊢
  exact limited_merge limit run

theorem limited_arp {link out : lm.State} {bytes : Slice U8} {now : U64}
    (run : Link.arp lm.mem link now bytes = ok out) :
    Link.arp lm.mem (limited limit link) now bytes = ok (limited limit out) ∧
      out.receive_limit = link.receive_limit := by
  have native := (arp_effect lm.mem link now bytes out).mp run
  have project := (arp_effect lm.mem (limited limit link) now bytes (limited limit out)).mpr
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
  | elsewhere header good source target sg tg learned reads =>
    obtain ⟨step, same⟩ := limited_merge limit learned
    exact ⟨project (.elsewhere { header with } good source target sg tg step (reads.moved lm.mem rfl)), same⟩
  | @toUs decoded hardware protocol senderMac sender target merged first second final heard
      header good src dst sg tg learned reads add answer =>
    obtain ⟨step, one⟩ := limited_merge limit learned
    have added : ArpAdd lm.mem (limited limit first) now sender senderMac
        heard merged (limited limit second) ∧
        second.receive_limit = first.receive_limit := by
      cases add with
      | merged => exact ⟨.merged, rfl⟩
      | added learn =>
        obtain ⟨more, same⟩ := limited_merge limit learn
        exact ⟨.added more, same⟩
    cases answer with
    | request opcode owe =>
      obtain ⟨owed, three⟩ := limited_owe limit owe
      exact ⟨project (.toUs { header with } good src dst sg tg step (reads.moved lm.mem rfl) added.1 (.request opcode owed)),
        three.trans (added.2.trans one)⟩
    | other opcode noRequest =>
      exact ⟨project (.toUs { header with } good src dst sg tg step (reads.moved lm.mem rfl) added.1 (.other opcode noRequest)),
        added.2.trans one⟩

/-- Projection commutes with a clocked Link transform and retains the actual
receive limit in its return. -/
def ReceivePolicyClockOp (op : lm.State → U64 → Result lm.State) : Prop :=
  ∀ {before after : lm.State} {now : U64}, op before now = ok after →
    op (limited limit before) now = ok (limited limit after) ∧
      after.receive_limit = before.receive_limit

/-- ARP admission projects through the actual timers and pruning when the
ring is full, and through the native ARP receive otherwise. -/
theorem limited_arp_frame
    (timers : ReceivePolicyClockOp limit (discovery.Link.timers lm.mem))
    (prune : ReceivePolicyClockOp limit (discovery.Link.prune_owed lm.mem))
    {link out : lm.State} {bytes : Slice U8} (run : Link.arp_frame lm.mem link bytes = ok out) :
    Link.arp_frame lm.mem (limited limit link) bytes = ok (limited limit out) ∧
      out.receive_limit = link.receive_limit := by
  have asks (before : lm.State) :
      Link.asked_by lm.mem (limited limit before) bytes = Link.asked_by lm.mem before bytes := rfl
  rw [arp_frame_eq] at run ⊢
  obtain ⟨settled, settle, finished⟩ := Library.bind_ok_inv run
  have next : arpSettle (limited limit link) = ok (limited limit settled) ∧
      settled.receive_limit = link.receive_limit := by
    unfold arpSettle at settle ⊢
    change (if link.owed_len = 8#usize then do
        let timed ← if link.now ≥ link.due then
          discovery.Link.timers lm.mem (limited limit link) link.now
        else ok (limited limit link)
        discovery.Link.prune_owed lm.mem timed link.now
      else ok (limited limit link)) = _ ∧ _
    split at settle <;> rename_i full <;> simp only [full, ↓reduceIte]
    · obtain ⟨timed, tick, pruned⟩ := Library.bind_ok_inv settle
      have ready :
          (if link.now ≥ link.due then discovery.Link.timers lm.mem (limited limit link) link.now
            else ok (limited limit link)) = ok (limited limit timed) ∧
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
  have reads (finished : Link.arp lm.mem settled link.now bytes = ok out) :
      Link.arp lm.mem (limited limit settled) link.now bytes = ok (limited limit out) ∧
        out.receive_limit = link.receive_limit := by
    obtain ⟨step, same⟩ := limited_arp limit finished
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
