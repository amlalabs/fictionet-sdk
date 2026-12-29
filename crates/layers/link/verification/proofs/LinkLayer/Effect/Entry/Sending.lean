import LinkLayer.Effect.Discovery.ArpKeptRx
import LinkLayer.Effect.EmitSteps
import LinkLayer.Effect.Medium
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.Pull
import LinkLayer.Effect.Wrap
import LinkLayer.Top.Deps.NdReady
import LinkLayer.Top.Deps.SolicitAtInv

/-! # The calls of the sending side keep what their steps keep

`wrap_resolved`, `wrap`, `want`, `prepare`, `emit` and `unsent` first advance the link's clock to `now`. Each
then takes steps at the link's clock (`SendStep`). A property `P` that the advance and these steps keep
(`SendKeeper now P`) is kept by the calls at `now`. Only `want` looks an IPv6 hop up: with `False` for `looks` the
steps are those of the other calls. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- A step of the sending side that leaves the ARP table, at the link's clock. It looks an IPv6 hop up only if `looks`. -/
inductive QuietStepIf (looks : Prop) (s : lm.State) : lm.State → Prop
  | due (due : U64) : QuietStepIf looks s { s with due }
  | timers {s' : lm.State} (run : discovery.Link.timers lm.mem s s.now = ok s') : QuietStepIf looks s s'
  | prune {s' : lm.State} (run : discovery.Link.prune_owed lm.mem s s.now = ok s') : QuietStepIf looks s s'
  | sending6 {s' : lm.State} {hop destination : U128}
      (run : discovery.Link.sending6 lm.mem s s.now hop destination = ok s') : QuietStepIf looks s s'
  | resolve6 {s' : lm.State} {hop : U128} (run : discovery.Link.resolve6 lm.mem s s.now hop = ok s') (asked : looks) :
      QuietStepIf looks s s'
  | writeNd {s' : lm.State} {out out' : Slice U8} {sent : Bool}
      (run : discovery.Link.write_nd_ready lm.mem s s.now out = ok (sent, s', out')) : QuietStepIf looks s s'
  | popOwed {s' : lm.State} {offset : Usize} {item : Owed} (run : Link.pop_owed lm.mem s offset = ok (item, s')) :
      QuietStepIf looks s s'
  | dadRefused {s' : lm.State} {at_ : Usize} (run : discovery.Link.dad_refused lm.mem s s.now at_ = ok s') : QuietStepIf looks s s'

/-- A step of any call of the sending side that leaves the ARP table. -/
abbrev QuietStep := QuietStepIf (lm := lm) True

variable {looks : Prop}

theorem QuietStepIf.any {a b : lm.State} (step : QuietStepIf looks a b) : QuietStep a b := by
  cases step with
  | due due => exact .due due
  | timers run => exact .timers run
  | prune run => exact .prune run
  | sending6 run => exact .sending6 run
  | resolve6 run => exact .resolve6 run trivial
  | writeNd run => exact .writeNd run
  | popOwed run => exact .popOwed run
  | dadRefused run => exact .dadRefused run

theorem QuietStepIf.kept {a b : lm.State} (step : QuietStepIf looks a b) : StepKept a b := by
  cases step with
  | due => exact .kept rfl
  | timers run => exact timers_step_kept run
  | prune run => exact prune_owed_step_kept run
  | sending6 run => exact sending6_step_kept run
  | resolve6 run => exact resolve6_step_kept run
  | writeNd run => exact write_nd_ready_step_kept run
  | popOwed run => exact pop_owed_step_kept run
  | dadRefused run => exact dad_refused_step_kept run

/-- A step of the sending side, at the link's clock. -/
inductive SendStepIf (looks : Prop) (s : lm.State) : lm.State → Prop
  | quiet {s' : lm.State} (step : QuietStepIf looks s s') : SendStepIf looks s s'
  | resolve4 {s' : lm.State} {address : U32} (run : Link.resolve4 lm.mem s s.now address = ok s') : SendStepIf looks s s'
  | requestHeader {s' : lm.State} {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
      (run : Link.request_header lm.mem s = ok (o, s')) : SendStepIf looks s s'
  | writeRequest {s' : lm.State} {out out' : Slice U8} (run : Link.write_request lm.mem s out = ok (s', out')) :
      SendStepIf looks s s'
  | failDueArp {s' : lm.State} {now : U64} (clock : now.val ≤ s.now.val) (due : s.arp_due.val ≤ now.val)
      (run : Link.fail_due_arp lm.mem s now = ok s') :
      SendStepIf looks s s'

/-- A step of any call of the sending side. -/
abbrev SendStep := SendStepIf (lm := lm) True

theorem SendStepIf.any {a b : lm.State} (step : SendStepIf looks a b) : SendStep a b := by
  cases step with
  | quiet step => exact .quiet step.any
  | resolve4 run => exact .resolve4 run
  | requestHeader run => exact .requestHeader run
  | writeRequest run => exact .writeRequest run
  | failDueArp clock due run => exact .failDueArp clock due run

/-- What the calls of the sending side at `now` keep: kept when the link's clock advances to `now`, when the hint of
an IPv4 neighbour is set, and by each step once the clock advanced. -/
structure SendKeeperIf (looks : Prop) (now : U64) (P : lm.State → Prop) : Prop where
  advance : ∀ {s : lm.State}, P s → P (LinkEffect.advancedLink s now)
  dfs : ∀ {a b : lm.State} {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)},
    P a → Link.destination_for_send lm.mem a hop = ok (o, b) → P b
  step : ∀ {a b : lm.State}, min now.val (U64.max - 1) ≤ a.now.val → P a → SendStepIf looks a b → P b

/-- What every call of the sending side keeps. -/
abbrev SendKeeper := SendKeeperIf (lm := lm) True

/-- `P` holds of a link whose clock advanced to `now`. -/
structure Advanced (now : U64) (P : lm.State → Prop) (s : lm.State) : Prop where
  clock : min now.val (U64.max - 1) ≤ s.now.val
  holds : P s

namespace SendKeeperIf

variable {now : U64} {P : lm.State → Prop}

theorem start (K : SendKeeperIf looks now P) {s s' : lm.State} (old : P s) (run : Link.advance lm.mem s now = ok s') :
    Advanced now P s' := by
  obtain rfl := Library.ok_inj ((LinkEffect.advance_eq lm.mem s now).symm.trans run)
  exact ⟨LinkEffect.advancedLink_reaches s now, K.advance old⟩

theorem next (K : SendKeeperIf looks now P) {a b : lm.State} (old : Advanced now P a) (step : QuietStepIf looks a b) :
    Advanced now P b :=
  ⟨old.clock.trans (congrArg (·.val) step.kept.clock).ge, K.step old.clock old.holds (.quiet step)⟩

/-- The timers that are due, or nothing. -/
theorem timed (K : SendKeeperIf looks now P) {a b : lm.State} (old : Advanced now P a)
    (run : (if a.now ≥ a.due then discovery.Link.timers lm.mem a a.now else ok a) = ok b) : Advanced now P b := by
  split at run
  · exact K.next old (.timers run)
  · obtain rfl := Library.ok_inj run
    exact old

end SendKeeperIf

variable {now : U64} {P : lm.State → Prop}

theorem wrap_resolved_preserves (K : SendKeeperIf looks now P) {s s' : lm.State}
    {req : fictionet_interface_packets.Frame U32} {to_ : Std.Array U8 6#usize}
    {out out' : Slice U8} (old : P s)
    (h : Link.wrap_resolved lm.mem s now req to_ out = ok (s', out')) : P s' := by
  unfold Link.wrap_resolved at h
  obtain ⟨medium, _, read, h⟩ := bind_pair_ok_elim h
  rw [LinkEffect.medium_read read] at h
  split at h
  · exact (Library.ok_pair_inj h).1 ▸ old
  · cases hop : req.next_hop with
    | V4 hop4 =>
      rw [hop] at h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      exact (Library.ok_pair_inj h).1 ▸ old
    | V6 hop6 =>
      rw [hop] at h
      obtain ⟨called, call, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨wrapped, wrap, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [← (Library.ok_pair_inj h).1]
      unfold Link.wrapping6 at wrap
      obtain ⟨_, advance, wrap⟩ := bind_ok_elim wrap
      obtain ⟨_, -, wrap⟩ := bind_ok_elim wrap
      rw [Machines.call_time_eq, ok.injEq] at call
      rw [← call, LinkEffect.advance_eq, LinkEffect.advancedLink_callNow, ← LinkEffect.advance_eq lm.mem] at advance
      exact (K.next (K.start old advance) (.sending6 wrap)).holds

theorem wrap_preserves (K : SendKeeperIf looks now P) {s s' : lm.State}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8} (old : P s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap lm.mem s now req out =
      ok (s', out')) : P s' := by
  cases LinkEffect.wrap_to_run lm.mem h with
  | bare _ => exact old
  | unknown _ asked => exact K.dfs old asked
  | resolved _ asked wrote => exact wrap_resolved_preserves K (K.dfs old asked) wrote

theorem want_preserves (K : SendKeeperIf looks now P) {s s' : lm.State}
    {req : fictionet_interface_packets.Frame U32} (old : P s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want lm.mem s now req = ok s')
    (asks : s.medium = .Ethernet → ∀ hop, req.next_hop = .V6 hop → looks := by exact fun _ _ _ => trivial) : P s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
  obtain ⟨medium, _, read, h⟩ := bind_pair_ok_elim h
  rw [LinkEffect.medium_read read] at h
  split at h
  · rw [← Library.ok_inj h]; exact old
  · rename_i framed
    obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
    have advanced := K.start old hs1
    cases hh : req.next_hop <;> rw [hh] at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      exact K.step advanced.clock advanced.holds (.resolve4 h)
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      have ethernet : s.medium = .Ethernet := by
        cases is : s.medium with
        | Ethernet => rfl
        | Ip => rw [is] at read; exact absurd (Library.ok_pair_inj read).2.symm framed
      exact (K.next advanced (.resolve6 h (asks ethernet _ hh))).holds

/-- A datagram for an IPv4 next hop on Ethernet resolves its address, at the later of the two clocks. -/
theorem want_v4_eq {s : lm.State} {now : U64} {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 4#usize}
    (ethernet : s.medium = .Ethernet) (to_ : request.next_hop = .V4 hop) :
    lm.layer.want s now request = Link.resolve4 lm.mem { s with now := LinkEffect.advancedNow s.now now }
      (LinkEffect.advancedNow s.now now) (core.num.U32.from_be_bytes hop) := by
  show Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want lm.mem s now request = _
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
  simp [ethernet, to_, LinkEffect.advance_eq, LinkEffect.advancedLink, lift]

theorem want_v6_eq {s : lm.State} {now : U64} {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize}
    (ethernet : s.medium = .Ethernet) (to_ : request.next_hop = .V6 hop) :
    lm.layer.want s now request = discovery.Link.resolve6 lm.mem { s with now := LinkEffect.advancedNow s.now now }
      (LinkEffect.advancedNow s.now now) (core.num.U128.from_be_bytes hop) := by
  show Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want lm.mem s now request = _
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
  simp [ethernet, to_, LinkEffect.advance_eq, LinkEffect.advancedLink, lift]

theorem prepare_preserves (K : SendKeeperIf looks now P) {s s' : lm.State}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (old : P s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare lm.mem s now =
      ok (o, s')) : P s' := by
  have settled {s1 s2 s3 : lm.State} (settle : LinkEffect.PrepareSettle lm.mem s now s1 s2 s3) : Advanced now P s3 := by
    have advanced := K.start old settle.advance
    have timed : Advanced now P s2 ∧ (s2.owed_len > 0#usize → s2.now = s1.now) := by
      cases settle.timers with
      | due _ run => exact ⟨K.next advanced (.timers run), fun _ => (timers_now_solicit run).1⟩
      | early _ => exact ⟨advanced, fun _ => rfl⟩
    cases settle.prune with
    | owed owed run => exact K.next timed.1 (.prune (by rw [timed.2 owed]; exact run))
    | empty _ => exact timed.1
  have arp {at_ : U64} {t s'' : lm.State} {hd : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
      (ready : Advanced now P t) (tail : LinkEffect.PrepareArp lm.mem at_ t hd s'') : P s'' := by
    cases tail with
    | quiet _ => exact ready.holds
    | request _ run => exact K.step ready.clock ready.holds (.requestHeader run)
  cases (LinkEffect.prepare_effect lm.mem s now o s').mp h with
  | owed settle | nd settle => exact (settled settle).holds
  | held settle _ held =>
    cases held with
    | owed | nd | idle => exact (settled settle).holds
    | due => exact (K.next (settled settle) (.due _)).holds
  | due settle _ _ _ _ _ _ tail => exact arp (K.next (settled settle) (.due _)) tail
  | idle settle _ _ _ tail => exact arp (settled settle) tail

/-- `emit` on a link whose clock already advanced. -/
private theorem emit_advanced (K : SendKeeperIf looks now P) {s s' : lm.State} {at_ : U64} {out out' : Slice U8}
    (old : Advanced now P s) (stays : LinkEffect.advancedLink s at_ = s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s at_ out = ok (s', out')) :
    P s' := by
  have steps := LinkEffect.emit_steps h
  rw [stays] at steps
  cases steps with
  | owed _ run => exact (K.next old (.popOwed run)).holds
  | nd _ run => exact (K.next old (.writeNd run)).holds
  | arp _ idle run =>
    have quiet := K.next old (.writeNd idle)
    exact K.step quiet.clock quiet.holds (.writeRequest run)

theorem emit_preserves (K : SendKeeperIf looks now P) {s s' : lm.State} {out out' : Slice U8}
    (old : P s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s now out =
      ok (s', out')) : P s' := by
  refine emit_advanced K (s := LinkEffect.advancedLink s now) (at_ := now) (out := out) (out' := out')
    (K.start old (LinkEffect.advance_eq lm.mem s now)) (LinkEffect.advancedLink_at (LinkEffect.advancedLink_reaches s now)) ?_
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at h ⊢
  rwa [LinkEffect.advance_eq, LinkEffect.advancedLink_at (LinkEffect.advancedLink_reaches s now),
    ← LinkEffect.advance_eq lm.mem s now]

private theorem drop_unsent_preserves (K : SendKeeperIf looks now P) {s s' : lm.State}
    (old : Advanced now P s) (h : Link.drop_unsent lm.mem s s.now = ok s') : P s' := by
  unfold Link.drop_unsent at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      dsimp only at h
      split at h
      · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
        obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
        rw [ok.injEq] at h; rw [← h]
        exact emit_advanced K old (LinkEffect.advancedLink_at (Nat.min_le_left _ _)) hs1
      · rw [ok.injEq] at h; rw [← h]; exact old.holds
    · obtain ⟨_, s1, hs1, h⟩ := bind_pair_ok_elim h
      have clock := request_header_now_eq hs1
      have looked : Advanced now P s1 := ⟨by rw [clock]; exact old.clock, K.step old.clock old.holds (.requestHeader hs1)⟩
      dsimp only at h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
          obtain ⟨s2, _, hs2, h⟩ := bind_pair_ok_elim h
          rw [ok.injEq] at h; rw [← h]
          exact emit_advanced K looked (LinkEffect.advancedLink_at (clock ▸ Nat.min_le_left _ _)) hs2
        · rw [ok.injEq] at h; rw [← h]; exact looked.holds
      · rw [ok.injEq] at h; rw [← h]; exact looked.holds
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    dsimp only at h
    split at h
    · obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
      obtain ⟨s1, _, hs1, h⟩ := bind_pair_ok_elim h
      rw [ok.injEq] at h; rw [← h]
      exact emit_advanced K old (LinkEffect.advancedLink_at (Nat.min_le_left _ _)) hs1
    · rw [ok.injEq] at h; rw [← h]; exact old.holds

theorem unsent_preserves (K : SendKeeperIf looks now P) {s s' : lm.State}
    {why : fictionet_interface_datagrams.SendRefusal} (old : P s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent lm.mem s now why =
      ok s') : P s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_elim h
  have advanced := K.start old hs1
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    split at h
    · exact (K.next advanced (.dadRefused h)).holds
    · exact drop_unsent_preserves K advanced h
  · exact drop_unsent_preserves K advanced h

/-- What `pull` does before it looks for a notice to hand up. -/
theorem swept_advanced (K : SendKeeperIf looks now P) {s timed swept : lm.State} (old : P s)
    (passes : LinkEffect.Swept lm.mem s now timed swept) : Advanced now P swept := by
  have advanced := K.start old (LinkEffect.advance_eq lm.mem s now)
  have ran := K.timed advanced passes.timers
  have clock : (LinkEffect.advancedLink s now).now.val ≤ timed.now.val := by
    have timers := passes.timers
    split at timers
    · exact (congrArg (·.val) (timers_step_kept timers).clock).ge
    · rw [← Library.ok_inj timers]
  have arp := passes.arp
  split at arp
  · exact ⟨by rw [(LinkEffect.fail_due_arp_keeps_parts lm.mem arp).now]; exact ran.clock,
      K.step ran.clock ran.holds (.failDueArp clock ‹_› arp)⟩
  · rw [← Library.ok_inj arp]; exact ran

end LinkLayerArp
