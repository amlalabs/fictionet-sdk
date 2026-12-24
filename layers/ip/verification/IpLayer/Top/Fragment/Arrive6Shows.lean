import IpLayer.Top.Fragment.Arrive6

/-! # What the steps of an arriving IPv6 fragment show

They are a run of steps with their reasons, take the packet from the link once and show nothing else, and each has
the time of the call or none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {c₀ : Config} {st st' : IpEvolvedState} {now : U64}
  {address : TakenAddress} {router : Option U128}

/-- The steps `es` show `below` to the link's side, nothing else, and each is at `now` or has no time. -/
structure Shows6 (c₀ : Config) (now : Nat) (es : List IpNativeRoutedEv) (below : List Whole.Below) : Prop where
  below : es.flatMap (ipNativeRoutedBelow c₀) = below
  above : ∀ e ∈ es, ipNativeRoutedAbove c₀ e = []
  up : ∀ e ∈ es, ipNativeRoutedUp c₀ e = []
  down : ∀ e ∈ es, ipNativeRoutedDown c₀ e = []
  timed : ∀ e ∈ es, ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some now

theorem Shows6.append {now : Nat} {es fs : List IpNativeRoutedEv} {x y : List Whole.Below}
    (one : Shows6 c₀ now es x) (two : Shows6 c₀ now fs y) : Shows6 c₀ now (es ++ fs) (x ++ y) where
  below := by rw [List.flatMap_append, one.below, two.below]
  above := fun e member => (List.mem_append.mp member).elim (one.above e) (two.above e)
  up := fun e member => (List.mem_append.mp member).elim (one.up e) (two.up e)
  down := fun e member => (List.mem_append.mp member).elim (one.down e) (two.down e)
  timed := fun e member => (List.mem_append.mp member).elim (one.timed e) (two.timed e)

/-- `routedEv` shows what the event of the rules shows, whatever is taken in and by whatever router. -/
theorem routedEv_shows (ev : Whole.Ev) (now : U64) (address : TakenAddress) (router : Option U128) :
    ipNativeRoutedBelow c₀ (routedEv ev now address router) = ipNativeRoutedBelow c₀ (.evolved (.normal ev)) ∧
    ipNativeRoutedAbove c₀ (routedEv ev now address router) = ipNativeRoutedAbove c₀ (.evolved (.normal ev)) ∧
    ipNativeRoutedUp c₀ (routedEv ev now address router) = ipNativeRoutedUp c₀ (.evolved (.normal ev)) ∧
    ipNativeRoutedDown c₀ (routedEv ev now address router) = ipNativeRoutedDown c₀ (.evolved (.normal ev)) ∧
    ipNativeRoutedTime c₀ (routedEv ev now address router) = ipNativeRoutedTime c₀ (.evolved (.normal ev)) := by
  unfold routedEv
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases router <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem shows_one {now : Nat} {e : IpNativeRoutedEv} {below : List Whole.Below} (shown : ipNativeRoutedBelow c₀ e = below)
    (above : ipNativeRoutedAbove c₀ e = []) (up : ipNativeRoutedUp c₀ e = []) (down : ipNativeRoutedDown c₀ e = [])
    (timed : ipNativeRoutedTime c₀ e = none ∨ ipNativeRoutedTime c₀ e = some now) : Shows6 c₀ now [e] below := by
  constructor
  · rw [List.flatMap_singleton]; exact shown
  all_goals
    intro x member
    rw [List.mem_singleton.mp member]
    assumption

theorem Between.shows {now : Nat} {e : IpNativeRoutedEv} (quiet : Between now e) : Shows6 c₀ now [e] [] := by
  cases e with
  | orderedExpire4 at_ _ _ => exact shows_one rfl rfl rfl rfl (.inr (congrArg some quiet))
  | routedRedirect4 => exact quiet.elim
  | evolved ev =>
    cases ev <;> try exact quiet.elim
    all_goals
      rename Whole.Ev => ev
      cases ev <;> first | exact quiet.elim | exact shows_one rfl rfl rfl rfl (.inr (congrArg some quiet))

theorem Between.timed {now : Nat} {e : IpNativeRoutedEv} (quiet : Between now e) :
    ipNativeRoutedTime c₀ e = some now := by
  cases e with
  | orderedExpire4 at_ _ _ => exact congrArg some quiet
  | routedRedirect4 => exact quiet.elim
  | evolved ev =>
    cases ev <;> try exact quiet.elim
    all_goals
      rename Whole.Ev => ev
      cases ev <;> first | exact quiet.elim | exact congrArg some quiet

theorem shows_all {now : Nat} {es : List IpNativeRoutedEv} (each : ∀ e ∈ es, Shows6 c₀ now [e] []) :
    Shows6 c₀ now es [] := by
  induction es with
  | nil => exact ⟨rfl, fun _ no => (by cases no), fun _ no => (by cases no), fun _ no => (by cases no), fun _ no => (by cases no)⟩
  | cons e rest ih =>
    exact (each e List.mem_cons_self).append (ih fun x inside => each x (List.mem_cons_of_mem _ inside))

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h : Hosted} {p : List UInt8} {group : Bool}
  {a : fictionet_core.layer.Arrival RfcFormIpReading.IpLayerUp fictionet_interface_packets.Taken}
  {s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {es : List IpNativeRoutedEv}

theorem ReasonedRun.append {x y z : IpEvolvedState} {fs : List IpNativeRoutedEv} (one : ReasonedRun c₀ x es y)
    (two : ReasonedRun c₀ y fs z) : ReasonedRun c₀ x (es ++ fs) z := by
  induction two with
  | nil same => subst same; rwa [List.append_nil]
  | snoc _ step ih => rw [← List.append_assoc]; exact ih.snoc step

/-- The steps are a run, each with its reason. -/
theorem Fragment6.run (post : Fragment6 mem c₀ h now p group st a s' es st') : ReasonedRun c₀ st es st' := by
  cases post with
  | dropped first _ _ drop _ => exact first.snoc drop
  | kept first _ keep more _ last =>
    have two := ReasonedRun.append (first.snoc keep) more
    rcases last with ⟨_, rfl, rfl, _⟩ | ⟨_, _, room, st3, ev, router, rfl, run, _, _, _, step⟩ | ⟨_, rfl, rfl, _⟩
    · simpa using two
    · simpa using ReasonedRun.append two (run.snoc step)
    · simpa using two

/-- **They take the packet once and show nothing else.** -/
theorem Fragment6.shows (post : Fragment6 mem c₀ h now p group st a s' es st') :
    Shows6 c₀ now.val es [.input (.ipv6 p group)] := by
  have one (ev : Whole.Ev) (address router) {below}
      (shown : ipNativeRoutedBelow c₀ (.evolved (.normal ev)) = below)
      (above : ipNativeRoutedAbove c₀ (.evolved (.normal ev)) = [])
      (up : ipNativeRoutedUp c₀ (.evolved (.normal ev)) = [])
      (down : ipNativeRoutedDown c₀ (.evolved (.normal ev)) = [])
      (timed : ipNativeRoutedTime c₀ (.evolved (.normal ev)) = none ∨
        ipNativeRoutedTime c₀ (.evolved (.normal ev)) = some now.val) :
      Shows6 c₀ now.val [routedEv ev now address router] below := by
    obtain ⟨b, ab, u, d, t⟩ := routedEv_shows (c₀ := c₀) ev now address router
    exact shows_one (b.trans shown) (ab.trans above) (u.trans up) (d.trans down) (by rw [t]; exact timed)
  cases post with
  | dropped _ quiet kind _ _ =>
    refine (shows_all fun e member => (quiet e member).shows).append (x := []) ?_
    rcases kind with rfl | rfl
    · exact one _ _ _ rfl rfl rfl rfl (.inl rfl)
    · exact one _ _ _ rfl rfl rfl rfl (.inr rfl)
  | @kept a s' before turns after st0 st1 st2 st' position field _ quiet _ _ each last =>
    refine (shows_all fun e member => (quiet e member).shows).append (x := []) ?_
    refine (one (.frag6 now.val p group position field) _ none rfl rfl rfl rfl (.inr rfl)).append (y := []) ?_
    refine Shows6.append (x := []) (y := []) (shows_all fun e member => ?_) ?_
    · rcases each e member with between | ⟨k, full, g, position, field, rfl⟩
      · exact between.shows
      · exact one _ _ _ rfl rfl rfl rfl (.inr rfl)
    · rcases last with ⟨_, rfl, _⟩ | ⟨_, _, room, st3, ev, router, rfl, _, inside, ends, up, _⟩ | ⟨_, rfl, _⟩
      · exact shows_all fun _ no => by cases no
      · refine Shows6.append (x := []) (y := []) (shows_all fun e member => (inside e member).shows) ?_
        rw [(routedEv_shows (c₀ := c₀) ev now _ router).2.2.1] at up
        cases ev <;> first
          | exact ends.elim
          | exact one _ _ _ rfl rfl up rfl (.inl rfl)
          | exact one _ _ _ rfl rfl up rfl (.inr (congrArg some ends))
      · exact shows_all fun _ no => by cases no

/-- A run of no step stays where it is. -/
theorem ReasonedRun.stays (run : ReasonedRun c₀ st es st') (none_ : es = []) : st' = st := by
  cases run with
  | nil same => exact same
  | snoc _ _ => simp at none_

/-- Without a step that has a time, the state of the rules is as it was. -/
theorem Fragment6.still (post : Fragment6 mem c₀ h now p group st a s' es st')
    (untimed : ∀ e ∈ es, ipNativeRoutedTime c₀ e = none) : st' = st := by
  cases post with
  | @dropped _ before _ _ first quiet _ _ _ =>
    cases before with
    | nil => exact first.stays rfl
    | cons e rest =>
      have time := (quiet e List.mem_cons_self).timed (c₀ := c₀)
      rw [untimed e (List.mem_append_left _ List.mem_cons_self)] at time
      cases time
  | kept _ _ _ _ _ _ =>
    have time := untimed _ (List.mem_append_right _ List.mem_cons_self)
    rw [(routedEv_shows _ _ _ _).2.2.2.2] at time
    cases time

/-- The call answers that it is done, in a state between two calls, or it holds the packet put together. -/
theorem Fragment6.arrival (post : Fragment6 mem c₀ h now p group st a s' es st') :
    (a = .Done ∧ RoutedAt mem c₀ h s' st') ∨
      (a = .Held ∧ Holds6 mem c₀ h now (st.takenFor6 c₀ now p) s' st' ∧
        ∃ e ∈ es, ipNativeRoutedTime c₀ e = some now.val) := by
  cases post with
  | dropped _ _ _ _ left => exact .inl ⟨rfl, left⟩
  | kept _ _ _ _ _ last =>
    rcases last with ⟨rfl, _, _, left⟩ | ⟨rfl, left, _⟩ | ⟨rfl, _, _, held⟩
    · exact .inl ⟨rfl, left⟩
    · exact .inl ⟨rfl, left⟩
    · exact .inr ⟨rfl, held, _, List.mem_append_right _ List.mem_cons_self, (routedEv_shows _ _ _ _).2.2.2.2⟩

theorem finish_le_reach {f : Fragment} : ∀ {fragments : List Fragment}, f ∈ fragments →
    f.finish ≤ (fragments.map Fragment.finish).foldr max 0
  | g :: rest, member => by
    rw [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp member with rfl | later
    · exact Nat.le_max_left _ _
    · exact (finish_le_reach later).trans (Nat.le_max_right _ _)

/-- A packet put together is short (RFC 8200 4.5). -/
theorem _root_.IpLayerAcceptance.Runs.Completed6.short {q : State} {k : Key} {full : List UInt8} {group : Bool}
    (done : Completed6 q k full group) (whole : WellFormed6 full) : limit6 full ≤ U32.max := by
  obtain ⟨r, n, z, body, code, _, _, _, short, ⟨last, ⟨n', is_, cover⟩, zero⟩, ⟨size, _⟩, _, rfl, _⟩ := done
  obtain rfl : n = n' := Option.some.inj (last.symm.trans is_)
  have reach : n ≤ r.reach := by
    rcases Nat.eq_zero_or_pos n with none_ | some_
    · omega
    · obtain ⟨f, member, _, past⟩ := cover (n - 1) (by omega)
      have := finish_le_reach member
      unfold Reassembly.reach
      omega
  have fits : z.header.length - 40 + r.reach ≤ 65535 := Nat.le_of_not_lt fun long => short ⟨z, zero, long⟩
  have length : (rebuildEcn6 z body code).length = z.header.length + n := by
    simp [rebuildEcn6, rebuild, size]
  have inside := whole.2.2
  unfold limit6
  have large : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  omega

/-- The destination read as an address is written back as it stood. -/
theorem natBytes_destination6 {p : List UInt8} (long : 40 ≤ p.length) :
    natBytes 16 (addr6 (destination6 p)).toNat = destination6 p := by
  have small : v6Dst p < 2 ^ 128 := by unfold v6Dst; exact beNat_lt _ _ _
  have again : v6Dst p % 256 ^ 16 = v6Dst p := Nat.mod_eq_of_lt (by unfold v6Dst; exact beNat_lt _ _ _)
  have read : (addr6 (natBytes 16 (v6Dst p))).toNat = v6Dst p := by
    rw [addr6, BitVec.toNat_ofNat, beNat_natBytes, again, Nat.mod_eq_of_lt small]
  rw [IpLayerV6.destination6_eq p long, read]

#print axioms natBytes_destination6
#print axioms Fragment6.still
#print axioms Fragment6.arrival
#print axioms IpLayerAcceptance.Runs.Completed6.short
#print axioms Fragment6.run
#print axioms Fragment6.shows

end IpLayerTop
