import LinkLayer.Lemmas.ResCap.Prepare
import LinkLayer.Step.DisabledV6Eth.Lift
import LinkLayer.Top.Deps.PlanUnsent
import LinkLayer.Top.Deps.PrepareRuns

/-! # What a link with IPv6 disabled sends

`prepare`, `emit` and `unsent` of the link, each from the same call at 1500 octets: an ARP request or an ARP reply of
60 octets, or nothing. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop LinkEffect LinkDriven

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s t : lm.State}
  {q r : _root_.Link.Calls.State} {now : U64} {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}

/-- The link itself is the link at 1500 octets with its own MTU again. -/
private theorem own_mtu (inv : DisabledV6EthInv c s q) : withMtu s.device_mtu (shadowLink s) = s := withMtu_self inv.s_link_mtu

/-- **`prepare`** does what is silent, and what it offers is planned at 1500 octets too. -/
theorem DisabledV6EthInv.prepares (inv : DisabledV6EthInv c s q) (now : U64) :
    ∃ header t es r, lm.layer.prepare s now = ok (header, t) ∧ DisabledRan c (advancedLink s now).now.val q [] [] t es r ∧
      t.now = (advancedLink s now).now ∧ ∀ hd, header = some hd → PlanAt AlmostRest (shadowLink t) hd := by
  obtain ⟨es1, q1, -, -, -, -, runs, silent, -, -, -, start, -⟩ := disabled_tick inv now
  change DisabledV6EthInv c (advancedLink s now) q1 at start
  obtain ⟨header, u, es2, r, run, quiet, -⟩ := settled_runs ((inv.still.mtu 1500#u32).settles now) start.shadow
  have goes := (inv.still.mtu 1500#u32).prepare_goesOn inv.shadow.owed_up_start_lt inv.shadow.owed_up_len_le run
  have cap := LinkLayerWakeProgress.prepare_preserves_resolution_capacity inv.shadow inv.cap run
  have silence {β : Type} {f : _root_.Link.Calls.Ev → List β} (none_ : ∀ e, LinkSilentAt (shadowCfg c) _ e → f e = []) :
      es2.flatMap f = [] := List.flatMap_eq_nil_iff.mpr fun e there => none_ e (quiet.silent e there)
  obtain ⟨es3, r', went⟩ := start.lift goes quiet.runs (silence fun _ is => is.below_nil) (silence fun _ is => is.above_nil)
    (silence fun _ is => is.up_nil) (silence fun _ is => is.down_nil) (by simp) (fun e there => (quiet.silent e there).time_eq)
    quiet.inv cap
  have before {β : Type} {f : _root_.Link.Calls.Ev → List β} (none_ : ∀ e ∈ es1, f e = []) : es1.flatMap f = [] :=
    List.flatMap_eq_nil_iff.mpr none_
  refine ⟨header, withMtu s.device_mtu u, es1 ++ es3, r', ?_, ⟨runs_append runs went.runs, ?_, ?_, ?_, ?_, ?_, went.inv⟩,
    goes.clock, ?_⟩
  · have real := ((inv.still.mtu 1500#u32).prepare_withMtu s.device_mtu run).1
    rwa [own_mtu inv] at real
  · rw [List.flatMap_append, went.below, before fun e there => (silent e there).1]; rfl
  · rw [List.flatMap_append, went.above, before fun e there => (silent e there).2.1]; rfl
  · rw [List.flatMap_append, went.up, before fun e there => (silent e there).2.2.1]; rfl
  · rw [List.flatMap_append, went.down, before fun e there => (silent e there).2.2.2.1]; rfl
  · exact fun e there => (List.mem_append.mp there).elim (fun there => (silent e there).2.2.2.2) (went.times e)
  · rintro hd rfl
    rw [shadowLink_withMtu, shadow_of_goesOn (s := advancedLink s now) goes]
    exact (plan_of_prepare inv.shadow run cap).1

/-- A frame planned is a frame of ARP. -/
theorem DisabledV6EthInv.plan_sixty (inv : DisabledV6EthInv c s q) (plan : PlanAt AlmostRest (shadowLink s) hd) :
    hd.len.val = 60 := by
  have still := inv.still.mtu 1500#u32
  cases plan with
  | nd _ _ due => exact absurd due still.early
  | arp _ _ _ goes => rw [goes.header, min_frame_eq]; rfl
  | @owed _ item _ _ _ _ _ some_ whole read measured =>
    have head := owed_head inv.shadow some_ whole read
    cases item with
    | Nd out => exact absurd (List.mem_of_getElem? head) (still.owed_no_nd out)
    | Arp arp =>
      obtain ⟨_, size⟩ := LinkLayerNdWire.owed_len_of_spec (lm := lm) (.Arp arp)
      obtain rfl := Library.ok_inj (measured.symm.trans size.run)
      exact congrArg UScalar.val ((size.arp_len arp rfl).trans min_frame_eq)

/-- **`emit`** writes the frame planned. -/
theorem DisabledV6EthInv.emits (inv : DisabledV6EthInv c s q) (held : min now.val (U64.max - 1) ≤ s.now.val)
    (plan : PlanAt AlmostRest (shadowLink s) hd) {out : Slice U8} (size : out.length = hd.len.val) :
    ∃ t out' es r, lm.layer.emit s now out = ok (t, out') ∧ out'.length = 60 ∧
      DisabledRan c s.now.val q [] [.frame (out'.val.map _root_.Link.ofWire)] t es r := by
  obtain ⟨u, out', es, r, went, -⟩ := plan_emits inv.shadow inv.solicit_inv held plan size
  have sixty : out'.length = 60 := went.out_len.trans (size.trans (inv.plan_sixty plan))
  have still : NdStill (shadowLink s) := inv.still.mtu 1500#u32
  have goes := still.emit_goesOn went.run
  rw [advancedLink_at (s := shadowLink s) held] at goes
  obtain ⟨es', r', ran⟩ := inv.lift goes went.runs went.below_nil went.above_nil went.up_nil went.down_eq
    (by simpa using sixty) went.time_ok went.inv (LinkLayerResCap.emit_preserves_resolution_capacity inv.cap went.run)
  have real := still.emit_withMtu s.device_mtu went.run
  rw [own_mtu inv] at real
  exact ⟨_, out', es', r', real, sixty, ran⟩

/-- A run that hands down only frames of the least length tests no address. -/
private theorem notDad_of_short {es : List _root_.Link.Calls.Ev}
    (runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es r)
    (short : ∀ w, .frame w ∈ es.flatMap (_root_.Link.Calls.rfc c).down → w.length ≤ 60) : FramesNotDad c es := by
  induction runs with
  | nil _ => exact fun _ none_ => absurd none_ List.not_mem_nil
  | snoc _ step ih =>
    rw [List.flatMap_append] at short
    intro e there sends
    rcases List.mem_append.mp there with before | last
    · exact ih (fun w inside => short w (List.mem_append_left _ inside)) e before sends
    · cases List.mem_singleton.mp last
      rintro _ _ _ _ _ _ w rfl
      obtain ⟨_, _, solicits⟩ := LinkStep.dadNs_iff.mp step
      exact absurd (short w (List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..))))
        (Nat.not_le.mpr (nd_wire_len_gt_60 solicits.encodes))

/-- **`unsent`** drops the frame planned, and the reading counts it as refused by the device. -/
theorem DisabledV6EthInv.unsents (inv : DisabledV6EthInv c s q) (held : min now.val (U64.max - 1) ≤ s.now.val)
    (plan : PlanAt AlmostRest (shadowLink s) hd) (f : fictionet_interface_datagrams.SendRefusal) :
    ∃ t es r, lm.layer.unsent s now f = ok t ∧
      DisabledRan c s.now.val q [.deviceRefused (readSendRefusal f)] [.deviceRequest] t es r := by
  have still : NdStill (shadowLink s) := inv.still.mtu 1500#u32
  obtain ⟨z, out, u, out', es, r, again, size, run, went, -⟩ :=
    plan_dropped inv.shadow inv.solicit_inv inv.cap held plan (fun test => still.early test.1) f
  have sixty : out'.length = 60 := went.out_len.trans (size.trans (inv.plan_sixty plan))
  have goes := still.unsent_goesOn inv.shadow.owed_up_start_lt inv.shadow.owed_up_len_le run
  rw [advancedLink_at (s := shadowLink s) held] at goes
  obtain ⟨es1, r', ran⟩ := inv.lift goes went.runs went.below_nil went.above_nil went.up_nil went.down_eq
    (by simpa using sixty) (by have times := went.time_ok; rw [again.clock] at times; exact times) went.inv
    (LinkLayerResCap.emit_preserves_resolution_capacity again.cap went.run)
  obtain ⟨es2, refused⟩ := unsent_run_of_emit_run ran.runs ran.below ran.above ran.up ran.down ran.times
    (notDad_of_short ran.runs (by rw [ran.down]; simp [sixty.le])) f
  have real := still.unsent_withMtu s.device_mtu run
  rw [own_mtu inv] at real
  exact ⟨_, es2, r', real, refused.runs, refused.below_eq, refused.above_nil, refused.up_nil, refused.down_eq, refused.time_ok,
    ran.inv⟩

/-- A link that waits for nothing owes nothing. -/
theorem DisabledV6EthInv.done (inv : DisabledV6EthInv c s q) {w : U64} (run : lm.layer.wake s = ok w) (never : w.val = U64.max) :
    _root_.Link.Calls.Done c q := by
  have plain := wake_max_plain lm.mem run never
  unfold plainWake at plain
  split at plain
  · rw [plain] at never
    exact absurd never (by have := u64_max_nat; simp; omega)
  · next none_ =>
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at none_
    refine ⟨⟨?_, inv.fresh⟩, ?_, inv.q_missed_false, fun on => by rw [inv.q_ipv6_disabled] at on; cases on⟩
    · change (shadowState q).arp.owed = []
      have owed := inv.shadow.owed_arp_rel
      rw [show (shadowLink s).owed_len = 0#usize from zero_of_not_pos none_.1] at owed
      simpa [ringElems, owedArps] using owed
    · change (shadowState q).nd.owedUp = []
      rw [inv.shadow.owed_up_eq, show (shadowLink s).owed_up_len = 0#usize from zero_of_not_pos none_.2]
      simp [ringElems]

end LinkLayerDisabledV6Eth
